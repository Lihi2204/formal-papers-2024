module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong T. M. Chu, Meixia Lin, Kim-Chuan Toh,
   "Wasserstein distributionally robust optimization and its tractable regularization
   formulations", arXiv:2402.03942, https://arxiv.org/abs/2402.03942. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03942.Equivalence
public import Papers.arxiv_2402_03942.ExtendedNorms
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Inv

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.Monotone

/-!
# Conditional Regularization Equivalence: Binary Cross-Entropy and Hard Sigmoid

This module formalizes the convex difference-quotient lemma and the two conditional WDRO
regularization examples (binary cross-entropy on `(0, 1)` and hard sigmoid / HardTanh on `ℝ^n`)
from *Wasserstein distributionally robust optimization and its tractable regularization
formulations* by Hong T. M. Chu, Meixia Lin, and Kim-Chuan Toh (`arXiv:2402.03942`), in Lean with
standard axioms.

1. **Convex `C^1` difference quotient on `(0, T)` (`T ∈ (0, ∞]`)**: open interval
   `openIntervalZero`, difference quotient `secantSlope` extended continuously across the anchor
   point by `deriv`, continuity and monotonicity on `(0, T)`, unconditional `EReal` endpoint
   limits `secantSlopeRightLim` and `secantSlopeLeftLim` with the extended supremum formula, and
   the finite real-limit `sSup` specialization on `(0, T_real)`.
2. **Binary cross-entropy on `(0, 1)`**: convexity, continuous differentiability, failure of global
   Lipschitz continuity on `(0, 1)`, positivity of the pointwise weak Lipschitz constant
   `bceLipConst`, weak Lipschitzness at `{zHat}` for `zHat ≤ 1 / 2`, exact regularization
   reformulation when `0 < δ < zHat`, and saturation at `0` when `δ ≥ zHat`.
3. **Hard sigmoid / HardTanh on `ℝ^n`**: non-convexity on `ℝ`, weak Lipschitzness and phase
   transition of the worst-case expected loss at `{0}` (cutoff `1 / ‖β‖_*`) and at
   `(-(3 / ϑ)) • α_β` (cutoff `4 / ϑ`) for an arbitrary finite-dimensional norm `e`, together with
   the two-point empirical witness instantiating the relaxed pointwise bounds with distinct
   pointwise Lipschitz constants `ϑ / 2 ≠ ϑ / 4`.

## Main declarations

- `Papers.arxiv_2402_03942.openIntervalZero`, `Papers.arxiv_2402_03942.secantSlope`,
  `Papers.arxiv_2402_03942.continuousOn_secantSlope`,
  `Papers.arxiv_2402_03942.monotoneOn_secantSlope`,
  `Papers.arxiv_2402_03942.secantSlopeRightLim`, `Papers.arxiv_2402_03942.secantSlopeLeftLim`,
  `Papers.arxiv_2402_03942.tendsto_secantSlope_zero_right`,
  `Papers.arxiv_2402_03942.tendsto_secantSlope_toReal_left`,
  `Papers.arxiv_2402_03942.tendsto_secantSlope_atTop`,
  `Papers.arxiv_2402_03942.iSup_abs_secantSlope_eq_max`,
  `Papers.arxiv_2402_03942.sSup_abs_secantSlope_Ioo_eq_max`.
- `Papers.arxiv_2402_03942.binaryCrossEntropy`, `Papers.arxiv_2402_03942.UnitOpenInterval`,
  `Papers.arxiv_2402_03942.unitIntervalAbsCost`,
  `Papers.arxiv_2402_03942.isCostFunction_unitIntervalAbsCost`,
  `Papers.arxiv_2402_03942.bceLoss`, `Papers.arxiv_2402_03942.bceLipConst`,
  `Papers.arxiv_2402_03942.convexOn_binaryCrossEntropy`,
  `Papers.arxiv_2402_03942.contDiffOn_binaryCrossEntropy`,
  `Papers.arxiv_2402_03942.not_lipschitzOnWith_binaryCrossEntropy`,
  `Papers.arxiv_2402_03942.bceLipConst_pos`,
  `Papers.arxiv_2402_03942.isWeakLipschitzAt_bceLoss`,
  `Papers.arxiv_2402_03942.wdroWorstCaseReal_bceLoss_lt`,
  `Papers.arxiv_2402_03942.wdroWorstCase_bceLoss_lt`,
  `Papers.arxiv_2402_03942.wdroWorstCaseReal_bceLoss_ge`,
  `Papers.arxiv_2402_03942.wdroWorstCase_bceLoss_ge`.
- `Papers.arxiv_2402_03942.hardSigmoid`, `Papers.arxiv_2402_03942.hardSigmoidLoss`,
  `Papers.arxiv_2402_03942.not_convexOn_hardSigmoid`,
  `Papers.arxiv_2402_03942.isWeakLipschitzAt_hardSigmoidLoss_zero`,
  `Papers.arxiv_2402_03942.wdroWorstCaseReal_hardSigmoidLoss_zero_le`,
  `Papers.arxiv_2402_03942.wdroWorstCase_hardSigmoidLoss_zero_le`,
  `Papers.arxiv_2402_03942.wdroWorstCaseReal_hardSigmoidLoss_zero_ge`,
  `Papers.arxiv_2402_03942.wdroWorstCase_hardSigmoidLoss_zero_ge`,
  `Papers.arxiv_2402_03942.isWeakLipschitzAt_hardSigmoidLoss_zBar`,
  `Papers.arxiv_2402_03942.wdroWorstCaseReal_hardSigmoidLoss_zBar_le`,
  `Papers.arxiv_2402_03942.wdroWorstCase_hardSigmoidLoss_zBar_le`,
  `Papers.arxiv_2402_03942.wdroWorstCaseReal_hardSigmoidLoss_zBar_ge`,
  `Papers.arxiv_2402_03942.wdroWorstCase_hardSigmoidLoss_zBar_ge`,
  `Papers.arxiv_2402_03942.wdroWorstCaseReal_hardSigmoidLoss_twoPoint_bounds`,
  `Papers.arxiv_2402_03942.wdroWorstCase_hardSigmoidLoss_twoPoint_bounds`.

## Source correspondence

- Appendix B, Lemma B.1 (`\label{lem:H}`, lines 1699–1719): `openIntervalZero`, `secantSlope`,
  `continuousOn_secantSlope`, `monotoneOn_secantSlope`, `secantSlopeRightLim`,
  `secantSlopeLeftLim`, `tendsto_secantSlope_zero_right`, `tendsto_secantSlope_toReal_left`,
  `tendsto_secantSlope_atTop`, `iSup_abs_secantSlope_eq_max`, `sSup_abs_secantSlope_Ioo_eq_max`.
- Section 3.2, Example 3.1 (`\label{exam:non-Lipschitz}`, lines 722–736) & Appendix B.1
  (`\label{sec: proof_ex31}`, lines 1721–1785): `binaryCrossEntropy`, `UnitOpenInterval`,
  `unitIntervalAbsCost`, `bceLoss`, `bceLipConst`, `convexOn_binaryCrossEntropy`,
  `contDiffOn_binaryCrossEntropy`, `not_lipschitzOnWith_binaryCrossEntropy`, `bceLipConst_pos`,
  `isWeakLipschitzAt_bceLoss`, `wdroWorstCaseReal_bceLoss_lt`, `wdroWorstCase_bceLoss_lt`,
  `wdroWorstCaseReal_bceLoss_ge`, `wdroWorstCase_bceLoss_ge`.
- Section 3.2, Example 3.2 (`\label{exam:remove_delta}`, lines 738–758), Remark 3.1
  (`\label{remark}`, lines 705–715), Appendix B.2 (`\label{sec: proof_ex32}`, lines 1787–1872), &
  Appendix C Theorem C.1 (`\label{thm:weaker_main_r1}`, lines 2150–2196): `hardSigmoid`,
  `hardSigmoidLoss`, `not_convexOn_hardSigmoid`, `isWeakLipschitzAt_hardSigmoidLoss_zero`,
  `wdroWorstCaseReal_hardSigmoidLoss_zero_le`, `wdroWorstCase_hardSigmoidLoss_zero_le`,
  `wdroWorstCaseReal_hardSigmoidLoss_zero_ge`, `wdroWorstCase_hardSigmoidLoss_zero_ge`,
  `isWeakLipschitzAt_hardSigmoidLoss_zBar`, `wdroWorstCaseReal_hardSigmoidLoss_zBar_le`,
  `wdroWorstCase_hardSigmoidLoss_zBar_le`, `wdroWorstCaseReal_hardSigmoidLoss_zBar_ge`,
  `wdroWorstCase_hardSigmoidLoss_zBar_ge`, `wdroWorstCaseReal_hardSigmoidLoss_twoPoint_bounds`,
  `wdroWorstCase_hardSigmoidLoss_twoPoint_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2402_03942

/-! ### 1. Convex `C^1` difference quotient on `(0, T)` -/

section DifferenceQuotient

/-- Open interval `(0, T) ⊆ ℝ` parameterized by `T : ℝ≥0∞` (`Set.Ioo 0 T` or `Set.Ioi 0`). -/
def openIntervalZero (T : ℝ≥0∞) : Set ℝ := {t : ℝ | 0 < t ∧ ENNReal.ofReal t < T}

/-- Definitional equation for `openIntervalZero`. -/
theorem openIntervalZero_def (T : ℝ≥0∞) :
    openIntervalZero T = {t : ℝ | 0 < t ∧ ENNReal.ofReal t < T} := rfl

/-- Membership characterization for `openIntervalZero`. -/
@[simp, grind =]
theorem mem_openIntervalZero_iff {T : ℝ≥0∞} {t : ℝ} :
    t ∈ openIntervalZero T ↔ 0 < t ∧ ENNReal.ofReal t < T := Iff.rfl

/-- At `T = ⊤`, `openIntervalZero ⊤` is the positive half-line `(0, ∞)`. -/
@[simp, grind =]
theorem openIntervalZero_top : openIntervalZero ⊤ = Set.Ioi 0 := by
  ext t; simp [ENNReal.ofReal_lt_top]

/-- For a positive real `T > 0`, `openIntervalZero (ENNReal.ofReal T)` is `Set.Ioo 0 T`. -/
theorem openIntervalZero_ofReal {T : ℝ} (hT : 0 < T) :
    openIntervalZero (ENNReal.ofReal T) = Set.Ioo 0 T := by
  ext t; simp only [mem_openIntervalZero_iff, Set.mem_Ioo]
  exact and_congr_right fun _ ↦ ENNReal.ofReal_lt_ofReal_iff hT

/-- For `0 < T < ⊤`, `openIntervalZero T` coincides with `Set.Ioo 0 T.toReal`. -/
theorem openIntervalZero_eq_Ioo_toReal {T : ℝ≥0∞} (h0 : 0 < T) (htop : T < ⊤) :
    openIntervalZero T = Set.Ioo 0 T.toReal := by
  conv_lhs => rw [← ENNReal.ofReal_toReal htop.ne]
  exact openIntervalZero_ofReal (ENNReal.toReal_pos h0.ne' htop.ne)

/-- `openIntervalZero T` is an open subset of `ℝ` for every `T : ℝ≥0∞`. -/
theorem isOpen_openIntervalZero (T : ℝ≥0∞) : IsOpen (openIntervalZero T) :=
  isOpen_Ioi.inter (isOpen_Iio.preimage ENNReal.continuous_ofReal)

/-- Difference quotient `(h t - h tHat) / (t - tHat)` for `t ≠ tHat`, extended by `deriv h tHat`. -/
def secantSlope (h : ℝ → ℝ) (tHat t : ℝ) : ℝ :=
  @ite _ (t ≠ tHat) (Classical.propDecidable _) ((h t - h tHat) / (t - tHat)) (deriv h tHat)

/-- Definitional equation for `secantSlope`. -/
theorem secantSlope_def (h : ℝ → ℝ) (tHat t : ℝ) :
    secantSlope h tHat t = @ite _ (t ≠ tHat) (Classical.propDecidable _)
      ((h t - h tHat) / (t - tHat)) (deriv h tHat) := rfl

/-- Off the anchor point `tHat`, `secantSlope h tHat t` is `(h t - h tHat) / (t - tHat)`. -/
theorem secantSlope_of_ne {h : ℝ → ℝ} {tHat t : ℝ} (ht : t ≠ tHat) :
    secantSlope h tHat t = (h t - h tHat) / (t - tHat) := ite_eq_left ht

/-- At the anchor point `tHat`, `secantSlope h tHat tHat` evaluates to `deriv h tHat`. -/
@[simp, grind =]
theorem secantSlope_self (h : ℝ → ℝ) (tHat : ℝ) :
    secantSlope h tHat tHat = deriv h tHat := ite_eq_right (not_not.2 rfl)

private lemma secantSlope_eq_slope_of_ne {h : ℝ → ℝ} {tHat t : ℝ} (ht : t ≠ tHat) :
    secantSlope h tHat t = slope h tHat t := by rw [secantSlope_of_ne ht, slope_def_field]

private lemma differentiableAt_of_contDiffOn_openIntervalZero {T : ℝ≥0∞} {h : ℝ → ℝ}
    (hdiff : ContDiffOn ℝ 1 h (openIntervalZero T)) {t : ℝ} (ht : t ∈ openIntervalZero T) :
    DifferentiableAt ℝ h t :=
  (hdiff.contDiffAt ((isOpen_openIntervalZero T).mem_nhds ht)).differentiableAt one_ne_zero

/-- Continuity of `secantSlope h tHat` on `openIntervalZero T` for continuously differentiable `h`
and anchor `tHat ∈ openIntervalZero T`. -/
theorem continuousOn_secantSlope {T : ℝ≥0∞} {h : ℝ → ℝ} {tHat : ℝ}
    (hdiff : ContDiffOn ℝ 1 h (openIntervalZero T)) (htHat : tHat ∈ openIntervalZero T) :
    ContinuousOn (secantSlope h tHat) (openIntervalZero T) := by
  intro t ht
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hne : t = tHat
  · subst hne
    have hsl : Tendsto (slope h t) (𝓝[≠] t) (𝓝 (deriv h t)) :=
      hasDerivAt_iff_tendsto_slope.1
        (differentiableAt_of_contDiffOn_openIntervalZero hdiff ht).hasDerivAt
    have hsec : Tendsto (secantSlope h t) (𝓝[≠] t) (𝓝 (secantSlope h t t)) := by
      rw [secantSlope_self]
      exact hsl.congr'
        (eventually_mem_nhdsWithin.mono fun u hu ↦ (secantSlope_eq_slope_of_ne hu).symm)
    intro s hs; rw [mem_map]
    obtain ⟨v, hv_open, htv, hv_sub⟩ := mem_nhdsWithin.1 (hsec hs)
    refine mem_of_superset (hv_open.mem_nhds htv) fun u hu ↦ ?_
    by_cases hut : u = t
    · subst hut; exact Set.mem_preimage.2 (mem_of_mem_nhds hs)
    · exact hv_sub ⟨hu, hut⟩
  · have hcont_h := (differentiableAt_of_contDiffOn_openIntervalZero hdiff ht).continuousAt
    have hquot : ContinuousAt (fun u ↦ (h u - h tHat) / (u - tHat)) t :=
      (hcont_h.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.2 hne)
    exact hquot.congr ((eventually_ne_nhds hne).mono fun u hu ↦ (secantSlope_of_ne hu).symm)

/-- Monotonicity of `secantSlope h tHat` on `openIntervalZero T` when `h` is convex and
continuously differentiable on `openIntervalZero T`. -/
theorem monotoneOn_secantSlope {T : ℝ≥0∞} {h : ℝ → ℝ} {tHat : ℝ}
    (hconv : ConvexOn ℝ (openIntervalZero T) h) (hdiff : ContDiffOn ℝ 1 h (openIntervalZero T))
    (htHat : tHat ∈ openIntervalZero T) :
    MonotoneOn (secantSlope h tHat) (openIntervalZero T) := by
  have hd := differentiableAt_of_contDiffOn_openIntervalZero hdiff htHat
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · by_cases hx_eq : x = tHat
    · subst hx_eq
      rw [secantSlope_self, secantSlope_eq_slope_of_ne hlt.ne']
      exact hconv.deriv_le_slope hx hy hlt hd
    · by_cases hy_eq : y = tHat
      · subst hy_eq
        rw [secantSlope_self, secantSlope_eq_slope_of_ne hx_eq, slope_comm]
        exact hconv.slope_le_deriv hx hy hlt hd
      · rw [secantSlope_eq_slope_of_ne hx_eq, secantSlope_eq_slope_of_ne hy_eq]
        exact hconv.slope_mono htHat ⟨hx, hx_eq⟩ ⟨hy, hy_eq⟩ hxy

/-- Right-hand endpoint limit `H^+_{h, tHat}(0) ∈ [-∞, +∞]` of `secantSlope h tHat` on
`openIntervalZero T`. -/
def secantSlopeRightLim (T : ℝ≥0∞) (h : ℝ → ℝ) (tHat : ℝ) : EReal :=
  ⨅ t ∈ openIntervalZero T, (secantSlope h tHat t : EReal)

/-- Definitional equation for `secantSlopeRightLim`. -/
theorem secantSlopeRightLim_def (T : ℝ≥0∞) (h : ℝ → ℝ) (tHat : ℝ) :
    secantSlopeRightLim T h tHat = ⨅ t ∈ openIntervalZero T, (secantSlope h tHat t : EReal) := rfl

/-- Left-hand upper-endpoint limit `H^-_{h, tHat}(T) ∈ [-∞, +∞]` of `secantSlope h tHat` on
`openIntervalZero T`. -/
def secantSlopeLeftLim (T : ℝ≥0∞) (h : ℝ → ℝ) (tHat : ℝ) : EReal :=
  ⨆ t ∈ openIntervalZero T, (secantSlope h tHat t : EReal)

/-- Definitional equation for `secantSlopeLeftLim`. -/
theorem secantSlopeLeftLim_def (T : ℝ≥0∞) (h : ℝ → ℝ) (tHat : ℝ) :
    secantSlopeLeftLim T h tHat = ⨆ t ∈ openIntervalZero T, (secantSlope h tHat t : EReal) := rfl

/-- As `t → 0⁺`, `(secantSlope h tHat t : EReal)` converges to `secantSlopeRightLim T h tHat`. -/
theorem tendsto_secantSlope_zero_right {T : ℝ≥0∞} {h : ℝ → ℝ} {tHat : ℝ}
    (hconv : ConvexOn ℝ (openIntervalZero T) h) (hdiff : ContDiffOn ℝ 1 h (openIntervalZero T))
    (htHat : tHat ∈ openIntervalZero T) :
    Tendsto (fun t ↦ (secantSlope h tHat t : EReal)) (𝓝[>] 0)
      (𝓝 (secantSlopeRightLim T h tHat)) := by
  let g : ℝ → EReal := fun t ↦ (secantSlope h tHat t : EReal)
  have hmono_g : MonotoneOn g (openIntervalZero T) := fun x hx y hy hxy ↦
    EReal.coe_le_coe_iff.2 (monotoneOn_secantSlope hconv hdiff htHat hx hy hxy)
  have hsub : Set.Ioo 0 tHat ⊆ openIntervalZero T := fun t ht ↦
    ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt htHat.2⟩
  have htend := (hmono_g.mono hsub).tendsto_nhdsWithin_Ioo_right
    ⟨tHat / 2, by linarith [htHat.1], by linarith [htHat.1]⟩
    (OrderBot.bddBelow (g '' Set.Ioo 0 tHat))
  suffices sInf (g '' Set.Ioo 0 tHat) = secantSlopeRightLim T h tHat by rwa [this] at htend
  rw [sInf_image, secantSlopeRightLim_def]
  refine le_antisymm (le_iInf₂ fun t ht ↦ ?_) (le_iInf₂ fun t ht ↦ iInf₂_le t (hsub ht))
  let u : ℝ := min (t / 2) (tHat / 2)
  have hu_mem : u ∈ Set.Ioo 0 tHat :=
    ⟨lt_min (by linarith [ht.1]) (by linarith [htHat.1]),
      (min_le_right _ _).trans_lt (by linarith [htHat.1])⟩
  exact (iInf₂_le u hu_mem).trans (hmono_g (hsub hu_mem) ht
    ((min_le_left _ _).trans (by linarith [ht.1])))

/-- When `T < ⊤`, as `t → T.toReal⁻`, `(secantSlope h tHat t : EReal)` converges to
`secantSlopeLeftLim T h tHat`. -/
theorem tendsto_secantSlope_toReal_left {T : ℝ≥0∞} {h : ℝ → ℝ} {tHat : ℝ} (htop : T < ⊤)
    (hconv : ConvexOn ℝ (openIntervalZero T) h) (hdiff : ContDiffOn ℝ 1 h (openIntervalZero T))
    (htHat : tHat ∈ openIntervalZero T) :
    Tendsto (fun t ↦ (secantSlope h tHat t : EReal)) (𝓝[<] T.toReal)
      (𝓝 (secantSlopeLeftLim T h tHat)) := by
  have hIoo := openIntervalZero_eq_Ioo_toReal (zero_le.trans_lt htHat.2) htop
  let g : ℝ → EReal := fun t ↦ (secantSlope h tHat t : EReal)
  have hmono_g : MonotoneOn g (Set.Ioo 0 T.toReal) := hIoo ▸ fun x hx y hy hxy ↦
    EReal.coe_le_coe_iff.2 (monotoneOn_secantSlope hconv hdiff htHat hx hy hxy)
  have htend := hmono_g.tendsto_nhdsWithin_Ioo_left ⟨tHat, hIoo ▸ htHat⟩
    (OrderTop.bddAbove (g '' Set.Ioo 0 T.toReal))
  rwa [← hIoo, sSup_image, ← secantSlopeLeftLim_def] at htend

/-- When `T = ⊤`, as `t → ∞`, `(secantSlope h tHat t : EReal)` converges to
`secantSlopeLeftLim T h tHat`. -/
theorem tendsto_secantSlope_atTop {T : ℝ≥0∞} {h : ℝ → ℝ} {tHat : ℝ} (hT : T = ⊤)
    (hconv : ConvexOn ℝ (openIntervalZero T) h) (hdiff : ContDiffOn ℝ 1 h (openIntervalZero T))
    (htHat : tHat ∈ openIntervalZero T) :
    Tendsto (fun t ↦ (secantSlope h tHat t : EReal)) atTop
      (𝓝 (secantSlopeLeftLim T h tHat)) := by
  let g : ℝ → EReal := fun t ↦ (secantSlope h tHat t : EReal)
  have hmono_g : MonotoneOn g (Set.Ioi 0) := by
    rw [← openIntervalZero_top, ← hT]
    exact fun x hx y hy hxy ↦
      EReal.coe_le_coe_iff.2 (monotoneOn_secantSlope hconv hdiff htHat hx hy hxy)
  rw [secantSlopeLeftLim_def, hT, openIntervalZero_top]
  refine tendsto_order.2 ⟨fun l hl ↦ ?_, fun m hm ↦ ?_⟩
  · obtain ⟨t₀, hl₀⟩ := lt_iSup_iff.1 hl
    obtain ⟨ht₀, hl₀'⟩ := lt_iSup_iff.1 hl₀
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact hl₀'.trans_le (hmono_g ht₀ (ht₀.trans_le ht) ht)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact (le_iSup₂ (f := fun u (_ : u ∈ Set.Ioi (0 : ℝ)) ↦ g u) t
      (zero_lt_one.trans_le ht)).trans_lt hm

private lemma ereal_iSup_abs_le {S : Set ℝ} (hne : S.Nonempty) (f : ℝ → ℝ) :
    (⨆ t ∈ S, (f t : EReal)).abs ≤ ⨆ t ∈ S, ENNReal.ofReal |f t| := by
  let M : ℝ≥0∞ := ⨆ t ∈ S, ENNReal.ofReal |f t|
  obtain ⟨t₀, ht₀⟩ := hne
  generalize hB : (⨆ t ∈ S, (f t : EReal)) = B
  have hB_ge : (f t₀ : EReal) ≤ B :=
    hB ▸ le_iSup₂ (f := fun u (_ : u ∈ S) ↦ (f u : EReal)) t₀ ht₀
  cases B with
  | bot => exact absurd hB_ge (not_le_of_gt (EReal.bot_lt_coe _))
  | top =>
    rw [EReal.abs_top, top_le_iff, eq_top_iff]
    refine ENNReal.le_of_forall_pos_le_add fun _ _ hM_top ↦ ?_
    let r : ℝ := M.toReal + 1
    have hr_pos : 0 < r := by positivity
    have hr_lt : ((r : ℝ) : EReal) < ⨆ t ∈ S, (f t : EReal) := by
      rw [hB]; exact EReal.coe_lt_top r
    obtain ⟨t, hlt⟩ := lt_iSup_iff.1 hr_lt
    obtain ⟨ht, hlt'⟩ := lt_iSup_iff.1 hlt
    rw [EReal.coe_lt_coe_iff] at hlt'
    have hle_M : ENNReal.ofReal r ≤ M :=
      (ENNReal.ofReal_le_ofReal (hlt'.le.trans (le_abs_self _))).trans
        (le_iSup₂ (f := fun u (_ : u ∈ S) ↦ ENNReal.ofReal |f u|) t ht)
    have hM_eq : ENNReal.ofReal M.toReal = M := ENNReal.ofReal_toReal hM_top.ne
    have hlt_r : M < ENNReal.ofReal r := by
      rw [← hM_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).2 (by dsimp [r]; linarith)
    exact absurd (hle_M.trans_lt hlt_r) (lt_irrefl _)
  | coe b =>
    rw [EReal.abs_def]
    rcases le_or_gt b 0 with hb | hb
    · rw [EReal.coe_le_coe_iff] at hB_ge
      have habs : |b| ≤ |f t₀| := by
        rw [abs_of_nonpos hb, abs_of_nonpos (hB_ge.trans hb)]; linarith
      exact (ENNReal.ofReal_le_ofReal habs).trans
        (le_iSup₂ (f := fun u (_ : u ∈ S) ↦ ENNReal.ofReal |f u|) t₀ ht₀)
    · rw [abs_of_pos hb]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.2 hε
      let c : ℝ := max 0 (b - (ε : ℝ))
      have hc_lt : ((c : ℝ) : EReal) < ⨆ t ∈ S, (f t : EReal) := by
        rw [hB, EReal.coe_lt_coe_iff]
        exact max_lt hb (by linarith)
      obtain ⟨t, hlt⟩ := lt_iSup_iff.1 hc_lt
      obtain ⟨ht, hlt'⟩ := lt_iSup_iff.1 hlt
      rw [EReal.coe_lt_coe_iff] at hlt'
      have hb_le : b ≤ |f t| + (ε : ℝ) := by
        have h1 : b - (ε : ℝ) ≤ c := le_max_right _ _
        have h2 : c ≤ |f t| := hlt'.le.trans (le_abs_self _)
        linarith
      calc
        ENNReal.ofReal b ≤ ENNReal.ofReal (|f t| + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hb_le
        _ = ENNReal.ofReal |f t| + ENNReal.ofReal (ε : ℝ) :=
          ENNReal.ofReal_add (abs_nonneg _) hε_pos.le
        _ ≤ M + ε := by
          rw [ENNReal.ofReal_coe_nnreal]
          exact add_le_add
            (le_iSup₂ (f := fun u (_ : u ∈ S) ↦ ENNReal.ofReal |f u|) t ht) le_rfl

private lemma ereal_neg_iSup_neg (S : Set ℝ) (f : ℝ → ℝ) :
    -(⨆ t ∈ S, ((-f t : ℝ) : EReal)) = ⨅ t ∈ S, (f t : EReal) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun t ht ↦ ?_
    have hle : ((-f t : ℝ) : EReal) ≤ ⨆ u ∈ S, ((-f u : ℝ) : EReal) :=
      le_iSup₂ (f := fun u (_ : u ∈ S) ↦ ((-f u : ℝ) : EReal)) t ht
    simpa [EReal.coe_neg] using EReal.neg_le_neg_iff.2 hle
  · rw [EReal.le_neg]
    refine iSup₂_le fun t ht ↦ ?_
    have hle : (⨅ u ∈ S, (f u : EReal)) ≤ (f t : EReal) :=
      iInf₂_le (f := fun u (_ : u ∈ S) ↦ (f u : EReal)) t ht
    simpa [EReal.coe_neg] using EReal.neg_le_neg_iff.2 hle

/-- Unconditional extended supremum identity on `openIntervalZero T`:
`⨆ t ∈ openIntervalZero T, |secantSlope h tHat t| = max |H^+(0)| |H^-(T)|` in `ℝ≥0∞`. -/
theorem iSup_abs_secantSlope_eq_max {T : ℝ≥0∞} (h : ℝ → ℝ) {tHat : ℝ}
    (htHat : tHat ∈ openIntervalZero T) :
    (⨆ t ∈ openIntervalZero T, ENNReal.ofReal |secantSlope h tHat t|) =
      max (secantSlopeRightLim T h tHat).abs (secantSlopeLeftLim T h tHat).abs := by
  have hne : (openIntervalZero T).Nonempty := ⟨tHat, htHat⟩
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun t ht ↦ ?_
    rcases le_or_gt 0 (secantSlope h tHat t) with hft | hft
    · refine le_trans ?_ (le_max_right _ _)
      generalize hB : secantSlopeLeftLim T h tHat = B
      have hle_B : (secantSlope h tHat t : EReal) ≤ B :=
        hB ▸ le_iSup₂ (f := fun u (_ : u ∈ openIntervalZero T) ↦
          (secantSlope h tHat u : EReal)) t ht
      cases B with
      | bot => exact absurd hle_B (not_le_of_gt (EReal.bot_lt_coe _))
      | top => simp
      | coe b =>
        rw [EReal.coe_le_coe_iff] at hle_B
        rw [EReal.abs_def, abs_of_nonneg hft, abs_of_nonneg (hft.trans hle_B)]
        exact ENNReal.ofReal_le_ofReal hle_B
    · refine le_trans ?_ (le_max_left _ _)
      generalize hA : secantSlopeRightLim T h tHat = A
      have hge_A : A ≤ (secantSlope h tHat t : EReal) :=
        hA ▸ iInf₂_le (f := fun u (_ : u ∈ openIntervalZero T) ↦
          (secantSlope h tHat u : EReal)) t ht
      cases A with
      | bot => simp
      | top => exact absurd hge_A (not_le_of_gt (EReal.coe_lt_top _))
      | coe a =>
        rw [EReal.coe_le_coe_iff] at hge_A
        rw [EReal.abs_def, abs_of_neg hft, abs_of_neg (hge_A.trans_lt hft)]
        exact ENNReal.ofReal_le_ofReal (neg_le_neg hge_A)
  · refine max_le ?_ (ereal_iSup_abs_le hne (secantSlope h tHat))
    have hA : secantSlopeRightLim T h tHat =
        -(⨆ t ∈ openIntervalZero T, ((-secantSlope h tHat t : ℝ) : EReal)) :=
      (ereal_neg_iSup_neg (openIntervalZero T) (secantSlope h tHat)).symm
    rw [hA, EReal.abs_neg]
    have hneg := ereal_iSup_abs_le hne (fun t ↦ -secantSlope h tHat t)
    simpa only [abs_neg] using hneg

private lemma iSup_ofReal_abs_secantSlope_Ioo {T_real : ℝ} (hT : 0 < T_real) {h : ℝ → ℝ}
    {tHat : ℝ} (hconv : ConvexOn ℝ (Set.Ioo 0 T_real) h)
    (hdiff : ContDiffOn ℝ 1 h (Set.Ioo 0 T_real))
    (htHat : tHat ∈ Set.Ioo 0 T_real) {L₀ L_T : ℝ}
    (hL₀ : Tendsto (secantSlope h tHat) (𝓝[>] 0) (𝓝 L₀))
    (hLT : Tendsto (secantSlope h tHat) (𝓝[<] T_real) (𝓝 L_T)) :
    (⨆ t ∈ Set.Ioo (0 : ℝ) T_real, ENNReal.ofReal |secantSlope h tHat t|) =
      ENNReal.ofReal (max |L₀| |L_T|) := by
  let T : ℝ≥0∞ := ENNReal.ofReal T_real
  have hIoo : openIntervalZero T = Set.Ioo 0 T_real := openIntervalZero_ofReal hT
  have hconv' : ConvexOn ℝ (openIntervalZero T) h := hIoo.symm ▸ hconv
  have hdiff' : ContDiffOn ℝ 1 h (openIntervalZero T) := hIoo.symm ▸ hdiff
  have htHat' : tHat ∈ openIntervalZero T := hIoo.symm ▸ htHat
  have hR_lim : secantSlopeRightLim T h tHat = (L₀ : EReal) := by
    have ht1 := tendsto_secantSlope_zero_right hconv' hdiff' htHat'
    have ht2 : Tendsto (fun t ↦ (secantSlope h tHat t : EReal)) (𝓝[>] 0) (𝓝 (L₀ : EReal)) :=
      (EReal.continuous_coe_iff.2 continuous_id).continuousAt.tendsto.comp hL₀
    exact tendsto_nhds_unique ht1 ht2
  have hL_lim : secantSlopeLeftLim T h tHat = (L_T : EReal) := by
    have htoReal : T.toReal = T_real := ENNReal.toReal_ofReal hT.le
    have ht1 := tendsto_secantSlope_toReal_left ENNReal.ofReal_lt_top hconv' hdiff' htHat'
    rw [htoReal] at ht1
    have ht2 : Tendsto (fun t ↦ (secantSlope h tHat t : EReal)) (𝓝[<] T_real) (𝓝 (L_T : EReal)) :=
      (EReal.continuous_coe_iff.2 continuous_id).continuousAt.tendsto.comp hLT
    exact tendsto_nhds_unique ht1 ht2
  have hiSup := iSup_abs_secantSlope_eq_max h htHat'
  rwa [hIoo, hR_lim, hL_lim, EReal.abs_def, EReal.abs_def, ← ENNReal.ofReal_max] at hiSup

private lemma abs_secantSlope_Ioo_le_max {T_real : ℝ} (hT : 0 < T_real) {h : ℝ → ℝ} {tHat : ℝ}
    (hconv : ConvexOn ℝ (Set.Ioo 0 T_real) h) (hdiff : ContDiffOn ℝ 1 h (Set.Ioo 0 T_real))
    (htHat : tHat ∈ Set.Ioo 0 T_real) {L₀ L_T : ℝ}
    (hL₀ : Tendsto (secantSlope h tHat) (𝓝[>] 0) (𝓝 L₀))
    (hLT : Tendsto (secantSlope h tHat) (𝓝[<] T_real) (𝓝 L_T)) :
    ∀ y ∈ (fun t ↦ |secantSlope h tHat t|) '' Set.Ioo 0 T_real, y ≤ max |L₀| |L_T| := by
  have hiSup := iSup_ofReal_abs_secantSlope_Ioo hT hconv hdiff htHat hL₀ hLT
  rintro _ ⟨t, ht, rfl⟩
  refine (ENNReal.ofReal_le_ofReal_iff (le_max_of_le_left (abs_nonneg L₀))).1 ?_
  rw [← hiSup]
  exact le_iSup₂ (f := fun u (_ : u ∈ Set.Ioo 0 T_real) ↦ ENNReal.ofReal |secantSlope h tHat u|)
    t ht

/-- Boundedness above of `|secantSlope h tHat ·|` on `Set.Ioo 0 T_real` when both real endpoint
limits exist. -/
theorem bddAbove_abs_secantSlope_Ioo {T_real : ℝ} (hT : 0 < T_real) {h : ℝ → ℝ} {tHat : ℝ}
    (hconv : ConvexOn ℝ (Set.Ioo 0 T_real) h) (hdiff : ContDiffOn ℝ 1 h (Set.Ioo 0 T_real))
    (htHat : tHat ∈ Set.Ioo 0 T_real) {L₀ L_T : ℝ}
    (hL₀ : Tendsto (secantSlope h tHat) (𝓝[>] 0) (𝓝 L₀))
    (hLT : Tendsto (secantSlope h tHat) (𝓝[<] T_real) (𝓝 L_T)) :
    BddAbove ((fun t ↦ |secantSlope h tHat t|) '' Set.Ioo 0 T_real) :=
  ⟨max |L₀| |L_T|, abs_secantSlope_Ioo_le_max hT hconv hdiff htHat hL₀ hLT⟩

/-- Finite real-limit specialization of the difference-quotient supremum on `Set.Ioo 0 T_real`:
when `secantSlope h tHat` converges to `L₀ : ℝ` at `0⁺` and to `L_T : ℝ` at `T_real⁻`,
`sSup ((fun t ↦ |secantSlope h tHat t|) '' Set.Ioo 0 T_real) = max |L₀| |L_T|`. -/
theorem sSup_abs_secantSlope_Ioo_eq_max {T_real : ℝ} (hT : 0 < T_real) {h : ℝ → ℝ} {tHat : ℝ}
    (hconv : ConvexOn ℝ (Set.Ioo 0 T_real) h) (hdiff : ContDiffOn ℝ 1 h (Set.Ioo 0 T_real))
    (htHat : tHat ∈ Set.Ioo 0 T_real) {L₀ L_T : ℝ}
    (hL₀ : Tendsto (secantSlope h tHat) (𝓝[>] 0) (𝓝 L₀))
    (hLT : Tendsto (secantSlope h tHat) (𝓝[<] T_real) (𝓝 L_T)) :
    sSup ((fun t ↦ |secantSlope h tHat t|) '' Set.Ioo 0 T_real) = max |L₀| |L_T| := by
  have hiSup := iSup_ofReal_abs_secantSlope_Ioo hT hconv hdiff htHat hL₀ hLT
  have hbdd := bddAbove_abs_secantSlope_Ioo hT hconv hdiff htHat hL₀ hLT
  refine le_antisymm
    (csSup_le ⟨_, tHat, htHat, rfl⟩ (abs_secantSlope_Ioo_le_max hT hconv hdiff htHat hL₀ hLT)) ?_
  have hsup_nn : 0 ≤ sSup ((fun t ↦ |secantSlope h tHat t|) '' Set.Ioo 0 T_real) :=
    (abs_nonneg (secantSlope h tHat tHat)).trans (le_csSup hbdd ⟨tHat, htHat, rfl⟩)
  rw [← ENNReal.ofReal_le_ofReal_iff hsup_nn, ← hiSup]
  exact iSup₂_le fun t ht ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨t, ht, rfl⟩)

end DifferenceQuotient

/-! ### Shared saturation helper for bounded losses on singleton Wasserstein balls -/

private lemma wdroWorstCase_dirac_eq_of_bdd_attain {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {z₀ : Z}
    {δ M : ℝ} {ℓ : Z → ℝ} (hint : ∀ P : ProbabilityMeasure Z, Integrable ℓ P.toMeasure)
    (hle : ∀ z : Z, ℓ z ≤ M)
    (hattain : ∀ ε : ℝ, 0 < ε → ∃ z' : Z, d z' z₀ ≤ ENNReal.ofReal δ ∧ M - ε ≤ ℓ z') :
    wdroWorstCaseReal d 1 (Measure.dirac z₀) δ ℓ = M ∧
      wdroWorstCase d 1 (Measure.dirac z₀) δ ℓ = (M : EReal) := by
  let S := (fun P : ProbabilityMeasure Z ↦ ∫ z, ℓ z ∂P.toMeasure) ''
    wassersteinBall d 1 (Measure.dirac z₀) δ
  have hne_ball : (wassersteinBall d 1 (Measure.dirac z₀) δ).Nonempty :=
    nonempty_wassersteinBall hd le_rfl ⟨Measure.dirac z₀, inferInstance⟩ δ
  have hub : ∀ y ∈ S, y ≤ M := by
    rintro _ ⟨P, _, rfl⟩
    calc
      ∫ z, ℓ z ∂P.toMeasure ≤ ∫ _, M ∂P.toMeasure :=
        integral_mono (hint P) (integrable_const M) hle
      _ = M := by simp
  have hbdd : BddAbove S := ⟨M, hub⟩
  have hreal : wdroWorstCaseReal d 1 (Measure.dirac z₀) δ ℓ = M := by
    rw [wdroWorstCaseReal_def]
    refine le_antisymm (csSup_le (hne_ball.image _) hub) ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨z', hdz', hℓz'⟩ := hattain ε hε
    let P' : ProbabilityMeasure Z := ⟨Measure.dirac z', inferInstance⟩
    have hP'_to : P'.toMeasure = Measure.dirac z' := rfl
    have hP'_mem : P' ∈ wassersteinBall d 1 (Measure.dirac z₀) δ := by
      rw [mem_wassersteinBall_iff, hP'_to,
        wassersteinDiscrepancy_dirac_dirac z' z₀ le_rfl hd.measurable]
      exact hdz'
    have hP'_int : ∫ z, ℓ z ∂P'.toMeasure = ℓ z' := by
      rw [hP'_to, integral_dirac]
    have hle_sup : ℓ z' ≤ sSup S := hP'_int ▸ le_csSup hbdd ⟨P', hP'_mem, rfl⟩
    linarith
  refine ⟨hreal, ?_⟩
  rw [wdroWorstCase_eq_coe_wdroWorstCaseReal_of_bddAbove hne_ball (fun P _ ↦ hint P) hbdd, hreal]

/-! ### 2. Binary cross-entropy loss on `(0, 1)` -/

section BinaryCrossEntropy

/-- Univariate binary cross-entropy generator `h(t) = t log t + (1 - t) log (1 - t)`. -/
def binaryCrossEntropy (t : ℝ) : ℝ :=
  t * Real.log t + (1 - t) * Real.log (1 - t)

/-- Definitional equation for `binaryCrossEntropy`. -/
theorem binaryCrossEntropy_def (t : ℝ) :
    binaryCrossEntropy t = t * Real.log t + (1 - t) * Real.log (1 - t) := rfl

/-- `binaryCrossEntropy` vanishes at `0`. -/
@[simp, grind =]
theorem binaryCrossEntropy_zero : binaryCrossEntropy 0 = 0 := by simp [binaryCrossEntropy_def]

/-- `binaryCrossEntropy` vanishes at `1`. -/
@[simp, grind =]
theorem binaryCrossEntropy_one : binaryCrossEntropy 1 = 0 := by simp [binaryCrossEntropy_def]

/-- Continuity of `binaryCrossEntropy` on `ℝ` (under Mathlib's `0 * log 0 = 0`). -/
theorem continuous_binaryCrossEntropy : Continuous binaryCrossEntropy := by
  change Continuous fun t : ℝ ↦ t * Real.log t + (1 - t) * Real.log (1 - t)
  exact Real.continuous_mul_log.add
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))

private lemma binaryCrossEntropy_neg_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    binaryCrossEntropy t < 0 := by
  rw [binaryCrossEntropy_def]
  exact add_neg (Real.mul_log_neg ht.1 ht.2)
    (Real.mul_log_neg (sub_pos.2 ht.2) (sub_lt_self 1 ht.1))

private lemma binaryCrossEntropy_nonpos_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    binaryCrossEntropy t ≤ 0 := by
  rw [binaryCrossEntropy_def]
  exact add_nonpos (Real.mul_log_nonpos ht.1 ht.2)
    (Real.mul_log_nonpos (sub_nonneg.2 ht.2) (sub_le_self 1 ht.1))

/-- `binaryCrossEntropy` is convex on `(0, 1)`. -/
theorem convexOn_binaryCrossEntropy : ConvexOn ℝ (Set.Ioo 0 1) binaryCrossEntropy := by
  have h1 : ConvexOn ℝ (Set.Ioo 0 1) (fun t : ℝ ↦ t * Real.log t) :=
    Real.convexOn_mul_log.subset (fun _ ht ↦ ht.1.le) (convex_Ioo 0 1)
  let φ : ℝ →ᵃ[ℝ] ℝ := AffineMap.const ℝ ℝ 1 - AffineMap.id ℝ ℝ
  have h2_pre : ConvexOn ℝ (φ ⁻¹' Set.Ici 0) (fun t : ℝ ↦ (1 - t) * Real.log (1 - t)) :=
    Real.convexOn_mul_log.comp_affineMap φ
  have h2 : ConvexOn ℝ (Set.Ioo 0 1) (fun t : ℝ ↦ (1 - t) * Real.log (1 - t)) :=
    h2_pre.subset (fun t ht ↦ sub_nonneg.2 ht.2.le) (convex_Ioo 0 1)
  exact h1.add h2

/-- `binaryCrossEntropy` is continuously differentiable (`C^1`) on `(0, 1)`. -/
theorem contDiffOn_binaryCrossEntropy : ContDiffOn ℝ 1 binaryCrossEntropy (Set.Ioo 0 1) := by
  intro t ht
  refine ContDiffAt.contDiffWithinAt ?_
  change ContDiffAt ℝ 1 (fun u : ℝ ↦ u * Real.log u + (1 - u) * Real.log (1 - u)) t
  have hlog1 : ContDiffAt ℝ 1 Real.log t := Real.contDiffAt_log.2 ht.1.ne'
  have hlog2 : ContDiffAt ℝ 1 (fun u : ℝ ↦ Real.log (1 - u)) t :=
    (Real.contDiffAt_log.2 (sub_ne_zero.2 ht.2.ne')).comp t
      (contDiffAt_const.sub contDiffAt_id)
  exact (contDiffAt_id.mul hlog1).add ((contDiffAt_const.sub contDiffAt_id).mul hlog2)

private lemma hasDerivAt_binaryCrossEntropy {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt binaryCrossEntropy (Real.log t - Real.log (1 - t)) t := by
  change HasDerivAt (fun x : ℝ ↦ x * Real.log x + (1 - x) * Real.log (1 - x))
    (Real.log t - Real.log (1 - t)) t
  have h1 : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (Real.log t + 1) t :=
    Real.hasDerivAt_mul_log ht.1.ne'
  have h2_in : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
    · ext x; rfl
    · norm_num
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) * Real.log (1 - x))
      ((Real.log (1 - t) + 1) * (-1)) t :=
    (Real.hasDerivAt_mul_log (sub_pos.2 ht.2).ne').comp t h2_in
  convert h1.add h2 using 1
  ring

/-- `binaryCrossEntropy` is not globally Lipschitz on `(0, 1)`. -/
theorem not_lipschitzOnWith_binaryCrossEntropy :
    ¬ ∃ K : ℝ≥0, LipschitzOnWith K binaryCrossEntropy (Set.Ioo 0 1) := by
  rintro ⟨K, hLip⟩
  let t : ℝ := (1 / 2) * Real.exp (-(K : ℝ) - 1)
  have hexp_pos : 0 < Real.exp (-(K : ℝ) - 1) := Real.exp_pos _
  have hexp_lt_one : Real.exp (-(K : ℝ) - 1) < 1 :=
    Real.exp_lt_one_iff.2 (by linarith [K.coe_nonneg])
  have ht_lt_half : t < 1 / 2 := by dsimp [t]; linarith
  have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, ht_lt_half.trans (by norm_num)⟩
  have hslope_tend : Tendsto (fun u ↦ |slope binaryCrossEntropy t u|) (𝓝[≠] t)
      (𝓝 |Real.log t - Real.log (1 - t)|) :=
    continuous_abs.continuousAt.tendsto.comp
      (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_binaryCrossEntropy ht_mem))
  have hslope_le : ∀ᶠ u in 𝓝[≠] t, |slope binaryCrossEntropy t u| ≤ (K : ℝ) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht_mem)] with u hu_ne hu_mem
    have hdist := (lipschitzOnWith_iff_dist_le_mul.1 hLip) u hu_mem t ht_mem
    rw [Real.dist_eq, Real.dist_eq] at hdist
    rw [slope_def_field, abs_div]
    exact (div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hu_ne))).2 hdist
  have hderiv_le : |Real.log t - Real.log (1 - t)| ≤ (K : ℝ) :=
    le_of_tendsto hslope_tend hslope_le
  have hlog_t : Real.log t = Real.log (1 / 2) - (K : ℝ) - 1 := by
    dsimp [t]
    rw [Real.log_mul (by norm_num) hexp_pos.ne', Real.log_exp]
    ring
  have hlog_one_sub : Real.log (1 / 2) < Real.log (1 - t) :=
    Real.log_lt_log (by norm_num) (by linarith)
  have hneg : Real.log t - Real.log (1 - t) < 0 := by linarith [K.coe_nonneg]
  rw [abs_of_neg hneg] at hderiv_le
  linarith

/-- Open unit interval `(0, 1)` as a subtype of `ℝ`, carrying its subtype measurable space. -/
abbrev UnitOpenInterval : Type := Set.Ioo (0 : ℝ) 1

/-- Absolute-difference cost `d(z', z) = |z' - z|` on `UnitOpenInterval`. -/
def unitIntervalAbsCost (z' z : UnitOpenInterval) : ℝ≥0∞ :=
  ENNReal.ofReal |(z' : ℝ) - (z : ℝ)|

/-- Definitional equation for `unitIntervalAbsCost`. -/
theorem unitIntervalAbsCost_def (z' z : UnitOpenInterval) :
    unitIntervalAbsCost z' z = ENNReal.ofReal |(z' : ℝ) - (z : ℝ)| := rfl

/-- `unitIntervalAbsCost` is a cost function on `UnitOpenInterval`. -/
theorem isCostFunction_unitIntervalAbsCost : IsCostFunction unitIntervalAbsCost := by
  refine ⟨?_, fun z ↦ by simp [unitIntervalAbsCost_def]⟩
  exact ENNReal.continuous_ofReal.measurable.comp
    (continuous_abs.measurable.comp
      ((measurable_subtype_coe.comp measurable_fst).sub
        (measurable_subtype_coe.comp measurable_snd)))

/-- Binary cross-entropy parameterized loss `ℓ(z; β) = ψ_β(z) = h(β z)` on `(0, 1) × (0, 1)`. -/
def bceLoss (β z : UnitOpenInterval) : ℝ :=
  binaryCrossEntropy ((β : ℝ) * (z : ℝ))

/-- Definitional equation for `bceLoss`. -/
theorem bceLoss_def (β z : UnitOpenInterval) :
    bceLoss β z = binaryCrossEntropy ((β : ℝ) * (z : ℝ)) := rfl

/-- Measurability of `bceLoss β` on `UnitOpenInterval`. -/
@[fun_prop]
theorem measurable_bceLoss (β : UnitOpenInterval) : Measurable (bceLoss β) :=
  continuous_binaryCrossEntropy.measurable.comp
    ((measurable_const (a := (β : ℝ))).mul measurable_subtype_coe)

/-- Pointwise weak Lipschitz constant
`L_β^{{zHat}} = -β log(β zHat) - (1 / zHat - β) log(1 - β zHat)` for `bceLoss`. -/
def bceLipConst (β zHat : UnitOpenInterval) : ℝ :=
  -(β : ℝ) * Real.log ((β : ℝ) * (zHat : ℝ)) -
    (1 / (zHat : ℝ) - (β : ℝ)) * Real.log (1 - (β : ℝ) * (zHat : ℝ))

/-- Definitional equation for `bceLipConst`. -/
theorem bceLipConst_def (β zHat : UnitOpenInterval) :
    bceLipConst β zHat =
      -(β : ℝ) * Real.log ((β : ℝ) * (zHat : ℝ)) -
        (1 / (zHat : ℝ) - (β : ℝ)) * Real.log (1 - (β : ℝ) * (zHat : ℝ)) := rfl

private lemma mul_mem_Ioo_unit (β z : UnitOpenInterval) :
    (β : ℝ) * (z : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨mul_pos β.2.1 z.2.1, (mul_lt_mul'' β.2.2 z.2.2 β.2.1.le z.2.1.le).trans_eq (one_mul 1)⟩

private lemma bceLoss_nonpos (β z : UnitOpenInterval) : bceLoss β z ≤ 0 :=
  binaryCrossEntropy_nonpos_of_mem_Icc
    ⟨(mul_mem_Ioo_unit β z).1.le, (mul_mem_Ioo_unit β z).2.le⟩

private lemma integrable_bceLoss (β : UnitOpenInterval) (P : Measure UnitOpenInterval)
    [IsProbabilityMeasure P] : Integrable (bceLoss β) P := by
  refine Integrable.of_bound (measurable_bceLoss β).aestronglyMeasurable 2
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonpos (bceLoss_nonpos β z), bceLoss_def, binaryCrossEntropy_def]
  have ht := mul_mem_Ioo_unit β z
  have hsub : 0 ≤ 1 - (β : ℝ) * (z : ℝ) := sub_nonneg.2 ht.2.le
  linarith [Real.self_sub_one_le_mul_log ht.1.le, ht.1,
    Real.self_sub_one_le_mul_log hsub, hsub]

private lemma bceLipConst_eq_neg_div (β zHat : UnitOpenInterval) :
    bceLipConst β zHat = -binaryCrossEntropy ((β : ℝ) * (zHat : ℝ)) / (zHat : ℝ) := by
  have hz : (zHat : ℝ) ≠ 0 := zHat.2.1.ne'
  rw [bceLipConst_def, binaryCrossEntropy_def]
  field_simp [hz]
  ring

/-- `bceLipConst β zHat` is strictly positive for all `β, zHat ∈ (0, 1)`. -/
theorem bceLipConst_pos (β zHat : UnitOpenInterval) : 0 < bceLipConst β zHat := by
  rw [bceLipConst_eq_neg_div]
  exact div_pos (neg_pos.2 (binaryCrossEntropy_neg_of_mem_Ioo (mul_mem_Ioo_unit β zHat)))
    zHat.2.1

private lemma tendsto_secantSlope_bce_zero {tHat : ℝ} (htHat : tHat ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (secantSlope binaryCrossEntropy tHat) (𝓝[>] 0)
      (𝓝 (binaryCrossEntropy tHat / tHat)) := by
  have hcont_num : Tendsto (fun t ↦ binaryCrossEntropy t - binaryCrossEntropy tHat) (𝓝 0)
      (𝓝 (0 - binaryCrossEntropy tHat)) := by
    simpa [binaryCrossEntropy_zero] using
      (continuous_binaryCrossEntropy.tendsto 0).sub tendsto_const_nhds
  have hquot : Tendsto (fun t ↦ (binaryCrossEntropy t - binaryCrossEntropy tHat) / (t - tHat))
      (𝓝 0) (𝓝 ((0 - binaryCrossEntropy tHat) / (0 - tHat))) :=
    hcont_num.div ((continuous_id.tendsto 0).sub tendsto_const_nhds) (by linarith [htHat.1])
  rw [show (0 - binaryCrossEntropy tHat) / (0 - tHat) = binaryCrossEntropy tHat / tHat by ring]
    at hquot
  refine (hquot.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT htHat.1] with t ht
  exact (secantSlope_of_ne ht.2.ne).symm

private lemma tendsto_secantSlope_bce_one {tHat : ℝ} (htHat : tHat ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (secantSlope binaryCrossEntropy tHat) (𝓝[<] 1)
      (𝓝 (-binaryCrossEntropy tHat / (1 - tHat))) := by
  have hcont_num : Tendsto (fun t ↦ binaryCrossEntropy t - binaryCrossEntropy tHat) (𝓝 1)
      (𝓝 (0 - binaryCrossEntropy tHat)) := by
    simpa [binaryCrossEntropy_one] using
      (continuous_binaryCrossEntropy.tendsto 1).sub tendsto_const_nhds
  have hquot : Tendsto (fun t ↦ (binaryCrossEntropy t - binaryCrossEntropy tHat) / (t - tHat))
      (𝓝 1) (𝓝 ((0 - binaryCrossEntropy tHat) / (1 - tHat))) :=
    hcont_num.div ((continuous_id.tendsto 1).sub tendsto_const_nhds) (sub_ne_zero.2 htHat.2.ne')
  rw [zero_sub] at hquot
  refine (hquot.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT htHat.2] with t ht
  exact (secantSlope_of_ne ht.1.ne').symm

private lemma bce_mul_slope_zero_eq_lipConst (β zHat : UnitOpenInterval) :
    -(β : ℝ) * (binaryCrossEntropy ((β : ℝ) * (zHat : ℝ)) / ((β : ℝ) * (zHat : ℝ))) =
      bceLipConst β zHat := by
  rw [bceLipConst_eq_neg_div]
  have hb : (β : ℝ) ≠ 0 := β.2.1.ne'
  have hz0 : (zHat : ℝ) ≠ 0 := zHat.2.1.ne'
  field_simp [hb, hz0]

/-- For any `β, zHat ∈ (0, 1)` with `(zHat : ℝ) ≤ 1 / 2`, `bceLoss β` is weakly
`(bceLipConst β zHat, unitIntervalAbsCost)`-Lipschitz at `{zHat}`. -/
theorem isWeakLipschitzAt_bceLoss (β zHat : UnitOpenInterval) (hzHat : (zHat : ℝ) ≤ 1 / 2) :
    IsWeakLipschitzAt unitIntervalAbsCost {zHat} (bceLipConst β zHat) (bceLoss β) := by
  refine ⟨(bceLipConst_pos β zHat).le, ?_⟩
  intro z hz z'; rw [Set.mem_singleton_iff] at hz; rw [hz]
  by_cases hne : z' = zHat
  · rw [hne]; simp [unitIntervalAbsCost_def]
  · have hne_real : (z' : ℝ) ≠ (zHat : ℝ) := fun h ↦ hne (Subtype.ext h)
    let tHat : ℝ := (β : ℝ) * (zHat : ℝ)
    let t' : ℝ := (β : ℝ) * (z' : ℝ)
    have htHat : tHat ∈ Set.Ioo (0 : ℝ) 1 := mul_mem_Ioo_unit β zHat
    have ht' : t' ∈ Set.Ioo (0 : ℝ) 1 := mul_mem_Ioo_unit β z'
    have ht_ne : t' ≠ tHat := fun h ↦ hne_real (mul_left_cancel₀ β.2.1.ne' h)
    let L₀ : ℝ := binaryCrossEntropy tHat / tHat
    let L₁ : ℝ := -binaryCrossEntropy tHat / (1 - tHat)
    have hL₀_tend := tendsto_secantSlope_bce_zero htHat
    have hL₁_tend := tendsto_secantSlope_bce_one htHat
    have hsSup := sSup_abs_secantSlope_Ioo_eq_max zero_lt_one convexOn_binaryCrossEntropy
      contDiffOn_binaryCrossEntropy htHat hL₀_tend hL₁_tend
    have hbdd := bddAbove_abs_secantSlope_Ioo zero_lt_one convexOn_binaryCrossEntropy
      contDiffOn_binaryCrossEntropy htHat hL₀_tend hL₁_tend
    have htHat_lt_half : tHat < 1 / 2 := by nlinarith [β.2.1, β.2.2, zHat.2.1, hzHat]
    have hhbce_neg : binaryCrossEntropy tHat < 0 := binaryCrossEntropy_neg_of_mem_Ioo htHat
    have hmax_eq : max |L₀| |L₁| = -L₀ := by
      rw [abs_of_neg (div_neg_of_neg_of_pos hhbce_neg htHat.1),
        abs_of_pos (div_pos (neg_pos.2 hhbce_neg) (sub_pos.2 htHat.2)), max_eq_left_iff]
      change -binaryCrossEntropy tHat / (1 - tHat) ≤ -(binaryCrossEntropy tHat / tHat)
      rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ htHat.1 (sub_pos.2 htHat.2)]
      nlinarith
    have hsec_le : |secantSlope binaryCrossEntropy tHat t'| ≤ -L₀ := by
      rw [← hmax_eq, ← hsSup]; exact le_csSup hbdd ⟨t', ht', rfl⟩
    have hdiff_eq : |bceLoss β z' - bceLoss β zHat| =
        (β : ℝ) * |(z' : ℝ) - (zHat : ℝ)| * |secantSlope binaryCrossEntropy tHat t'| := by
      rw [bceLoss_def, bceLoss_def, secantSlope_of_ne ht_ne]
      have hsub : t' - tHat = (β : ℝ) * ((z' : ℝ) - (zHat : ℝ)) := by dsimp [t', tHat]; ring
      calc
        |binaryCrossEntropy t' - binaryCrossEntropy tHat| =
            |(t' - tHat) * ((binaryCrossEntropy t' - binaryCrossEntropy tHat) / (t' - tHat))| := by
          rw [mul_div_cancel₀ _ (sub_ne_zero.2 ht_ne)]
        _ = (β : ℝ) * |(z' : ℝ) - (zHat : ℝ)| *
              |(binaryCrossEntropy t' - binaryCrossEntropy tHat) / (t' - tHat)| := by
          rw [abs_mul, hsub, abs_mul, abs_of_pos β.2.1]
    have hmul_L₀ : (β : ℝ) * (-L₀) = bceLipConst β zHat := by
      simpa [L₀, tHat] using bce_mul_slope_zero_eq_lipConst β zHat
    rw [unitIntervalAbsCost_def, ← ENNReal.ofReal_mul (bceLipConst_pos β zHat).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hdiff_eq, ← hmul_L₀]
    exact (mul_le_mul_of_nonneg_left hsec_le (mul_nonneg β.2.1.le (abs_nonneg _))).trans_eq
      (by ring)

/-- Approximate slope-attainment condition for `bceLoss β` at `{zHat}` whenever `δ < (zHat : ℝ)`. -/
theorem isApproxTightAtRadius_bceLoss (β zHat : UnitOpenInterval) {δ : ℝ}
    (hδ_lt : δ < (zHat : ℝ)) :
    IsApproxTightAtRadius unitIntervalAbsCost {zHat} (bceLipConst β zHat) δ (bceLoss β) := by
  intro ε hε z hz; rw [Set.mem_singleton_iff] at hz; rw [hz]
  let tHat : ℝ := (β : ℝ) * (zHat : ℝ)
  have htHat : tHat ∈ Set.Ioo (0 : ℝ) 1 := mul_mem_Ioo_unit β zHat
  let L₀ : ℝ := binaryCrossEntropy tHat / tHat
  have hεb_pos : 0 < ε / (β : ℝ) := div_pos hε.1 β.2.1
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), secantSlope binaryCrossEntropy tHat t < L₀ + ε / (β : ℝ) :=
    (tendsto_secantSlope_bce_zero htHat).eventually (Iio_mem_nhds (by linarith))
  have hev2 := Ioo_mem_nhdsGT (lt_min htHat.1 (mul_pos β.2.1 (sub_pos.2 hδ_lt)))
  obtain ⟨t, ht_slope, ht_Ioo⟩ := (hev1.and hev2).exists
  let z_val : ℝ := t / (β : ℝ)
  have ht_lt_tHat : t < tHat := ht_Ioo.2.trans_le (min_le_left _ _)
  have hz_lt_zHat : z_val < (zHat : ℝ) :=
    (div_lt_iff₀ β.2.1).2 (by simpa [tHat, mul_comm] using ht_lt_tHat)
  have hz_lt_sub : z_val < (zHat : ℝ) - δ :=
    (div_lt_iff₀ β.2.1).2 (by simpa [mul_comm] using ht_Ioo.2.trans_le (min_le_right _ _))
  let zTilde : UnitOpenInterval := ⟨z_val, ⟨div_pos ht_Ioo.1 β.2.1, hz_lt_zHat.trans zHat.2.2⟩⟩
  have hdist_val : |(zTilde : ℝ) - (zHat : ℝ)| = (zHat : ℝ) - z_val := by
    change |z_val - (zHat : ℝ)| = (zHat : ℝ) - z_val
    rw [abs_of_neg (sub_neg.2 hz_lt_zHat)]; ring
  have hdist_pos : 0 < (zHat : ℝ) - z_val := sub_pos.2 hz_lt_zHat
  refine ⟨zTilde, ?_, ?_, ?_⟩
  · rw [unitIntervalAbsCost_def, hdist_val]; exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [unitIntervalAbsCost_def]; exact ENNReal.ofReal_lt_top
  · rw [unitIntervalAbsCost_def, hdist_val, ENNReal.toReal_ofReal hdist_pos.le,
      bceLoss_def, bceLoss_def]
    have hbz : (β : ℝ) * (zTilde : ℝ) = t := mul_div_cancel₀ t β.2.1.ne'
    rw [hbz]
    have ht_ne : t ≠ tHat := ht_lt_tHat.ne
    have hsub_t : t - tHat = -(β : ℝ) * ((zHat : ℝ) - z_val) := by
      dsimp [tHat]; rw [← hbz]; ring
    have hdiff_bce : binaryCrossEntropy t - binaryCrossEntropy tHat =
        -(β : ℝ) * ((zHat : ℝ) - z_val) * secantSlope binaryCrossEntropy tHat t := by
      rw [secantSlope_of_ne ht_ne, ← hsub_t, mul_div_cancel₀ _ (sub_ne_zero.2 ht_ne)]
    calc
      (bceLipConst β zHat - ε) * ((zHat : ℝ) - z_val)
        = -(β : ℝ) * ((zHat : ℝ) - z_val) * (L₀ + ε / (β : ℝ)) := by
          rw [← bce_mul_slope_zero_eq_lipConst β zHat]; dsimp [L₀, tHat]
          have hb : (β : ℝ) ≠ 0 := β.2.1.ne'; field_simp [hb]; ring
      _ ≤ -(β : ℝ) * ((zHat : ℝ) - z_val) * secantSlope binaryCrossEntropy tHat t := by
          linarith [mul_lt_mul_of_pos_left ht_slope (mul_pos β.2.1 hdist_pos)]
      _ = binaryCrossEntropy t - binaryCrossEntropy tHat := hdiff_bce.symm

/-- **Exact binary cross-entropy regularization reformulation for small radius (`ℝ` form)**:
when `(zHat : ℝ) ≤ 1 / 2` and `0 < δ < (zHat : ℝ)`,
`wdroWorstCaseReal unitIntervalAbsCost 1 (Measure.dirac zHat) δ (bceLoss β)` equals
`bceLoss β zHat + bceLipConst β zHat * δ`. -/
theorem wdroWorstCaseReal_bceLoss_lt (β zHat : UnitOpenInterval) (hzHat : (zHat : ℝ) ≤ 1 / 2)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ : δ < (zHat : ℝ)) :
    wdroWorstCaseReal unitIntervalAbsCost 1 (Measure.dirac zHat) δ (bceLoss β) =
      bceLoss β zHat + bceLipConst β zHat * δ :=
  wdroWorstCaseReal_dirac_one_eq isCostFunction_unitIntervalAbsCost (bceLipConst_pos β zHat) hδ₀
    zHat (measurable_bceLoss β) (isWeakLipschitzAt_bceLoss β zHat hzHat)
    (isApproxTightAtRadius_bceLoss β zHat hδ)

/-- **Exact binary cross-entropy regularization reformulation for small radius (`EReal` form)**:
when `(zHat : ℝ) ≤ 1 / 2` and `0 < δ < (zHat : ℝ)`,
`wdroWorstCase unitIntervalAbsCost 1 (Measure.dirac zHat) δ (bceLoss β)` equals
`((bceLoss β zHat + bceLipConst β zHat * δ : ℝ) : EReal)`. -/
theorem wdroWorstCase_bceLoss_lt (β zHat : UnitOpenInterval) (hzHat : (zHat : ℝ) ≤ 1 / 2)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ : δ < (zHat : ℝ)) :
    wdroWorstCase unitIntervalAbsCost 1 (Measure.dirac zHat) δ (bceLoss β) =
      ((bceLoss β zHat + bceLipConst β zHat * δ : ℝ) : EReal) := by
  rw [← wdroSingletonWorstCase_def]
  exact wdroSingletonWorstCase_one_eq isCostFunction_unitIntervalAbsCost (bceLipConst_pos β zHat)
    hδ₀ zHat (measurable_bceLoss β) (isWeakLipschitzAt_bceLoss β zHat hzHat)
    (isApproxTightAtRadius_bceLoss β zHat hδ)

private lemma bceLoss_saturation_aux (β zHat : UnitOpenInterval) {δ : ℝ} (hδ : (zHat : ℝ) ≤ δ) :
    wdroWorstCaseReal unitIntervalAbsCost 1 (Measure.dirac zHat) δ (bceLoss β) = 0 ∧
      wdroWorstCase unitIntervalAbsCost 1 (Measure.dirac zHat) δ (bceLoss β) = 0 := by
  have hres := wdroWorstCase_dirac_eq_of_bdd_attain isCostFunction_unitIntervalAbsCost
    (z₀ := zHat) (δ := δ) (M := 0) (fun P ↦ integrable_bceLoss β P.toMeasure)
    (bceLoss_nonpos β) fun ε hε ↦ ?_
  · simpa using hres
  · have hcont : Continuous (fun u : ℝ ↦ binaryCrossEntropy ((β : ℝ) * u)) :=
      continuous_binaryCrossEntropy.comp (continuous_const.mul continuous_id)
    have htend : Tendsto (fun u : ℝ ↦ binaryCrossEntropy ((β : ℝ) * u)) (𝓝 0) (𝓝 0) := by
      simpa [binaryCrossEntropy_zero] using hcont.tendsto 0
    have hev1 : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 - ε ≤ binaryCrossEntropy ((β : ℝ) * u) :=
      (htend.mono_left nhdsWithin_le_nhds).eventually (Ici_mem_nhds (by linarith))
    obtain ⟨u, hu_ge, hu_Ioo⟩ := (hev1.and (Ioo_mem_nhdsGT zHat.2.1)).exists
    refine ⟨⟨u, ⟨hu_Ioo.1, hu_Ioo.2.trans zHat.2.2⟩⟩, ?_, hu_ge⟩
    rw [unitIntervalAbsCost_def]
    change ENNReal.ofReal |u - (zHat : ℝ)| ≤ ENNReal.ofReal δ
    rw [abs_of_neg (sub_neg.2 hu_Ioo.2)]
    exact ENNReal.ofReal_le_ofReal (by linarith [hu_Ioo.1])

/-- **Binary cross-entropy worst-case loss saturation for large radius (`ℝ` form)**:
when `(zHat : ℝ) ≤ δ`, `wdroWorstCaseReal unitIntervalAbsCost 1 (Measure.dirac zHat) δ (bceLoss β)`
saturates at `0`. -/
theorem wdroWorstCaseReal_bceLoss_ge (β zHat : UnitOpenInterval) {δ : ℝ}
    (hδ : (zHat : ℝ) ≤ δ) :
    wdroWorstCaseReal unitIntervalAbsCost 1 (Measure.dirac zHat) δ (bceLoss β) = 0 :=
  (bceLoss_saturation_aux β zHat hδ).1

/-- **Binary cross-entropy worst-case loss saturation for large radius (`EReal` form)**:
when `(zHat : ℝ) ≤ δ`, `wdroWorstCase unitIntervalAbsCost 1 (Measure.dirac zHat) δ (bceLoss β)`
saturates at `0`. -/
theorem wdroWorstCase_bceLoss_ge (β zHat : UnitOpenInterval) {δ : ℝ}
    (hδ : (zHat : ℝ) ≤ δ) :
    wdroWorstCase unitIntervalAbsCost 1 (Measure.dirac zHat) δ (bceLoss β) = 0 :=
  (bceLoss_saturation_aux β zHat hδ).2

end BinaryCrossEntropy

/-! ### 3. Hard sigmoid / HardTanh loss on `ℝ^n` and two-point relaxed-bounds witness -/

section HardSigmoid

/-- Univariate hard sigmoid / HardTanh activation `h(t) = max 0 (min 1 ((t + 1) / 2))`. -/
def hardSigmoid (t : ℝ) : ℝ :=
  max 0 (min 1 ((t + 1) / 2))

/-- Definitional equation for `hardSigmoid`. -/
theorem hardSigmoid_def (t : ℝ) :
    hardSigmoid t = max 0 (min 1 ((t + 1) / 2)) := rfl

/-- Evaluation of `hardSigmoid` at `0`. -/
@[simp, grind =]
theorem hardSigmoid_zero : hardSigmoid 0 = 1 / 2 := by rw [hardSigmoid_def]; norm_num

/-- Evaluation of `hardSigmoid` for `1 ≤ t`. -/
theorem hardSigmoid_of_one_le {t : ℝ} (ht : 1 ≤ t) : hardSigmoid t = 1 := by
  rw [hardSigmoid_def, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- Evaluation of `hardSigmoid` for `t ≤ -1`. -/
theorem hardSigmoid_of_le_neg_one {t : ℝ} (ht : t ≤ -1) : hardSigmoid t = 0 := by
  rw [hardSigmoid_def, min_eq_right (by linarith), max_eq_left (by linarith)]

/-- `hardSigmoid` takes values in `[0, 1]`. -/
theorem hardSigmoid_mem_Icc (t : ℝ) : hardSigmoid t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Continuity of `hardSigmoid` on `ℝ`. -/
theorem continuous_hardSigmoid : Continuous hardSigmoid := by
  change Continuous fun t : ℝ ↦ max 0 (min 1 ((t + 1) / 2))
  exact continuous_const.max
    (continuous_const.min ((continuous_id.add continuous_const).div_const 2))

/-- Benchmark non-convexity: `hardSigmoid` is not convex on `ℝ`. -/
theorem not_convexOn_hardSigmoid : ¬ ConvexOn ℝ Set.univ hardSigmoid := by
  intro hconv
  have hmid := @hconv.2 (0 : ℝ) trivial (2 : ℝ) trivial (1 / 2 : ℝ) (1 / 2 : ℝ)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add] at hmid
  rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, hardSigmoid_of_one_le le_rfl,
    hardSigmoid_zero, hardSigmoid_of_one_le (by norm_num)] at hmid
  linarith

private lemma abs_hardSigmoid_sub_half_le (t : ℝ) :
    |hardSigmoid t - 1 / 2| ≤ |t| / 2 := by
  rcases le_or_gt t (-1) with ht1 | ht1
  · rw [hardSigmoid_of_le_neg_one ht1, abs_of_neg (by norm_num), abs_of_neg (by linarith)]
    linarith
  · rcases le_or_gt 1 t with ht2 | ht2
    · rw [hardSigmoid_of_one_le ht2, abs_of_pos (by norm_num), abs_of_pos (by linarith)]
      linarith
    · have hmid : hardSigmoid t = (t + 1) / 2 := by
        rw [hardSigmoid_def, min_eq_right (by linarith), max_eq_right (by linarith)]
      rw [hmid, show (t + 1) / 2 - 1 / 2 = t / 2 by ring, abs_div]
      norm_num

private lemma abs_hardSigmoid_le_quarter_abs_add_three (t : ℝ) :
    |hardSigmoid t| ≤ |t + 3| / 4 := by
  rw [abs_of_nonneg (hardSigmoid_mem_Icc t).1]
  rcases le_or_gt t (-1) with ht1 | ht1
  · rw [hardSigmoid_of_le_neg_one ht1]; positivity
  · rcases le_or_gt 1 t with ht2 | ht2
    · rw [hardSigmoid_of_one_le ht2, abs_of_pos (by linarith)]; linarith
    · have hmid : hardSigmoid t = (t + 1) / 2 := by
        rw [hardSigmoid_def, min_eq_right (by linarith), max_eq_right (by linarith)]
      rw [hmid, abs_of_pos (by linarith)]; linarith

/-- Linear-predictor hard sigmoid loss `ℓ(z; β) = ψ_β(z) = hardSigmoid ⟨β, z⟩` on `ℝ^n`. -/
def hardSigmoidLoss {n : ℕ} (β z : Fin n → ℝ) : ℝ :=
  hardSigmoid (dotProduct β z)

/-- Definitional equation for `hardSigmoidLoss`. -/
theorem hardSigmoidLoss_def {n : ℕ} (β z : Fin n → ℝ) :
    hardSigmoidLoss β z = hardSigmoid (dotProduct β z) := rfl

/-- Evaluation of `hardSigmoidLoss β` at the origin `0`. -/
@[simp, grind =]
theorem hardSigmoidLoss_zero {n : ℕ} (β : Fin n → ℝ) :
    hardSigmoidLoss β 0 = 1 / 2 := by simp [hardSigmoidLoss_def]

/-- Continuity of `hardSigmoidLoss β` on `Fin n → ℝ`. -/
theorem continuous_hardSigmoidLoss {n : ℕ} (β : Fin n → ℝ) :
    Continuous (hardSigmoidLoss β) := by
  have hsum : ∀ s : Finset (Fin n), Continuous (fun z : Fin n → ℝ ↦ ∑ i ∈ s, β i * z i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (continuous_const.mul (continuous_apply i)).add ih
  exact continuous_hardSigmoid.comp (hsum Finset.univ)

/-- Measurability of `hardSigmoidLoss β` on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_hardSigmoidLoss {n : ℕ} (β : Fin n → ℝ) :
    Measurable (hardSigmoidLoss β) :=
  (continuous_hardSigmoidLoss β).measurable

private lemma integrable_hardSigmoidLoss {n : ℕ} (β : Fin n → ℝ)
    (P : Measure (Fin n → ℝ)) [IsProbabilityMeasure P] :
    Integrable (hardSigmoidLoss β) P := by
  refine Integrable.of_bound (measurable_hardSigmoidLoss β).aestronglyMeasurable 1
    (Eventually.of_forall fun z ↦ ?_)
  have hmem := hardSigmoid_mem_Icc (dotProduct β z)
  rw [hardSigmoidLoss_def, Real.norm_eq_abs, abs_of_nonneg hmem.1]
  exact hmem.2

private lemma coordExtendedNorm_smul_unit {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin n → ℝ)) {α_β : Fin n → ℝ} (hα : ‖e.symm α_β‖ = 1)
    {c : ℝ} (hc : 0 ≤ c) : coordExtendedNorm e (c • α_β) = ENNReal.ofReal c := by
  rw [coordExtendedNorm_def, map_smul, norm_smul, Real.norm_of_nonneg hc, hα, mul_one]

private lemma hardSigmoidLoss_inv_smul_eq_one {n : ℕ} {β α_β : Fin n → ℝ} {ϑ : ℝ} (hϑ : 0 < ϑ)
    (hdot : dotProduct α_β β = ϑ) : hardSigmoidLoss β ((1 / ϑ) • α_β) = 1 := by
  rw [hardSigmoidLoss_def, dotProduct_smul, smul_eq_mul, dotProduct_comm, hdot,
    one_div_mul_cancel hϑ.ne', hardSigmoid_of_one_le le_rfl]

private lemma bddAbove_hardSigmoidLoss_ball {n : ℕ} (β : Fin n → ℝ)
    (B : Set (ProbabilityMeasure (Fin n → ℝ))) :
    BddAbove ((fun P : ProbabilityMeasure (Fin n → ℝ) ↦ ∫ z, hardSigmoidLoss β z ∂P.toMeasure) ''
      B) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨P, _, rfl⟩
  exact (integral_mono (integrable_hardSigmoidLoss β P.toMeasure) (integrable_const 1)
    fun z ↦ (hardSigmoid_mem_Icc _).2).trans_eq (by simp)

section AtOrigin

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `hardSigmoidLoss β` is weakly `(dualNorm e β / 2, d)`-Lipschitz at `{0}` for any linear
coordinate norm identification `e : E ≃ₗ[ℝ] (Fin n → ℝ)` and vector `β : Fin n → ℝ`. -/
theorem isWeakLipschitzAt_hardSigmoidLoss_zero (e : E ≃ₗ[ℝ] (Fin n → ℝ)) (β : Fin n → ℝ) :
    IsWeakLipschitzAt (fun z' z ↦ coordExtendedNorm e (z' - z)) {0} (dualNorm e β / 2)
      (hardSigmoidLoss β) := by
  refine ⟨div_nonneg (dualNorm_nonneg e β) zero_le_two, ?_⟩
  rintro _ rfl z'; dsimp only
  rw [hardSigmoidLoss_zero, hardSigmoidLoss_def, sub_zero, coordExtendedNorm_def,
    ← ENNReal.ofReal_mul (div_nonneg (dualNorm_nonneg e β) zero_le_two)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    |hardSigmoid (dotProduct β z') - 1 / 2| ≤ |dotProduct β z'| / 2 := abs_hardSigmoid_sub_half_le _
    _ ≤ (dualNorm e β * ‖e.symm z'‖) / 2 :=
        div_le_div_of_nonneg_right (abs_dotProduct_le_dualNorm_mul_norm_symm e β z') zero_le_two
    _ = dualNorm e β / 2 * ‖e.symm z'‖ := by ring

private lemma nonempty_fin_of_dualNorm_pos {e : E ≃ₗ[ℝ] (Fin n → ℝ)} {β : Fin n → ℝ}
    (hpos : 0 < dualNorm e β) : Nonempty (Fin n) :=
  (Function.ne_iff.1 ((dualNorm_pos_iff e β).1 hpos)).elim fun i _ ↦ ⟨i⟩

/-- Approximate slope-attainment condition for `hardSigmoidLoss β` at `{0}` when
`0 < dualNorm e β` and `δ ≤ 1 / dualNorm e β`. -/
theorem isApproxTightAtRadius_hardSigmoidLoss_zero (e : E ≃ₗ[ℝ] (Fin n → ℝ)) {β : Fin n → ℝ}
    (hpos : 0 < dualNorm e β) {δ : ℝ} (hδ : δ ≤ 1 / dualNorm e β) :
    IsApproxTightAtRadius (fun z' z ↦ coordExtendedNorm e (z' - z)) {0}
      (dualNorm e β / 2) δ (hardSigmoidLoss β) := by
  have : Nonempty (Fin n) := nonempty_fin_of_dualNorm_pos hpos
  obtain ⟨α_β, hα_norm, hα_dot⟩ := exists_unit_norm_dotProduct_eq_dualNorm e β
  rintro ε hε _ rfl
  let c : ℝ := 1 / dualNorm e β
  have hc_pos : 0 < c := one_div_pos.2 hpos
  have hd_eq : coordExtendedNorm e ((c • α_β) - 0) = ENNReal.ofReal c := by
    rw [sub_zero]; exact coordExtendedNorm_smul_unit e hα_norm hc_pos.le
  refine ⟨c • α_β, ?_, ?_, ?_⟩
  · dsimp only; rw [hd_eq]; exact ENNReal.ofReal_le_ofReal hδ
  · dsimp only; rw [hd_eq]; exact ENNReal.ofReal_lt_top
  · dsimp only
    rw [hd_eq, ENNReal.toReal_ofReal hc_pos.le, hardSigmoidLoss_zero,
      hardSigmoidLoss_inv_smul_eq_one hpos hα_dot]
    have hmul : (dualNorm e β / 2 - ε) * c = 1 / 2 - ε * c := by
      dsimp [c]; have hne : dualNorm e β ≠ 0 := hpos.ne'; field_simp [hne]
    linarith [mul_pos hε.1 hc_pos]

/-- **Hard sigmoid exact regularization at `{0}` for small radius (`ℝ` form)**:
given `0 < ϑ₁`, `ϑ₁ ≤ dualNorm e β`, `dualNorm e β ≤ ϑ₂`, and `0 < δ ≤ 1 / ϑ₂`,
`wdroWorstCaseReal` equals `hardSigmoidLoss β 0 + dualNorm e β / 2 * δ`. -/
theorem wdroWorstCaseReal_hardSigmoidLoss_zero_le (e : E ≃ₗ[ℝ] (Fin n → ℝ)) {ϑ₁ ϑ₂ : ℝ}
    (hϑ₁ : 0 < ϑ₁) {β : Fin n → ℝ} (hβ₁ : ϑ₁ ≤ dualNorm e β) (hβ₂ : dualNorm e β ≤ ϑ₂)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / ϑ₂) :
    wdroWorstCaseReal (fun z' z ↦ coordExtendedNorm e (z' - z)) 1 (Measure.dirac 0) δ
      (hardSigmoidLoss β) = hardSigmoidLoss β 0 + dualNorm e β / 2 * δ := by
  have hpos : 0 < dualNorm e β := hϑ₁.trans_le hβ₁
  exact wdroWorstCaseReal_dirac_one_eq (isCostFunction_coordExtendedNorm_sub e)
    (half_pos hpos) hδ₀ 0 (measurable_hardSigmoidLoss β)
    (isWeakLipschitzAt_hardSigmoidLoss_zero e β)
    (isApproxTightAtRadius_hardSigmoidLoss_zero e hpos
      (hδ.trans (one_div_le_one_div_of_le hpos hβ₂)))

/-- **Hard sigmoid exact regularization at `{0}` for small radius (`EReal` form)**:
given `0 < ϑ₁`, `ϑ₁ ≤ dualNorm e β`, `dualNorm e β ≤ ϑ₂`, and `0 < δ ≤ 1 / ϑ₂`,
`wdroWorstCase` equals `((hardSigmoidLoss β 0 + dualNorm e β / 2 * δ : ℝ) : EReal)`. -/
theorem wdroWorstCase_hardSigmoidLoss_zero_le (e : E ≃ₗ[ℝ] (Fin n → ℝ)) {ϑ₁ ϑ₂ : ℝ}
    (hϑ₁ : 0 < ϑ₁) {β : Fin n → ℝ} (hβ₁ : ϑ₁ ≤ dualNorm e β) (hβ₂ : dualNorm e β ≤ ϑ₂)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / ϑ₂) :
    wdroWorstCase (fun z' z ↦ coordExtendedNorm e (z' - z)) 1 (Measure.dirac 0) δ
      (hardSigmoidLoss β) =
      ((hardSigmoidLoss β 0 + dualNorm e β / 2 * δ : ℝ) : EReal) := by
  have hpos : 0 < dualNorm e β := hϑ₁.trans_le hβ₁
  rw [← wdroSingletonWorstCase_def]
  exact wdroSingletonWorstCase_one_eq (isCostFunction_coordExtendedNorm_sub e)
    (half_pos hpos) hδ₀ 0 (measurable_hardSigmoidLoss β)
    (isWeakLipschitzAt_hardSigmoidLoss_zero e β)
    (isApproxTightAtRadius_hardSigmoidLoss_zero e hpos
      (hδ.trans (one_div_le_one_div_of_le hpos hβ₂)))

private lemma hardSigmoidLoss_zero_saturation_aux (e : E ≃ₗ[ℝ] (Fin n → ℝ)) {ϑ₁ : ℝ}
    (hϑ₁ : 0 < ϑ₁) {β : Fin n → ℝ} (hβ₁ : ϑ₁ ≤ dualNorm e β) {δ : ℝ} (hδ : 1 / ϑ₁ ≤ δ) :
    wdroWorstCaseReal (fun z' z ↦ coordExtendedNorm e (z' - z)) 1 (Measure.dirac 0) δ
        (hardSigmoidLoss β) = hardSigmoidLoss β 0 + 1 / 2 ∧
      wdroWorstCase (fun z' z ↦ coordExtendedNorm e (z' - z)) 1 (Measure.dirac 0) δ
        (hardSigmoidLoss β) = ((hardSigmoidLoss β 0 + 1 / 2 : ℝ) : EReal) := by
  have hpos : 0 < dualNorm e β := hϑ₁.trans_le hβ₁
  have : Nonempty (Fin n) := nonempty_fin_of_dualNorm_pos hpos
  obtain ⟨α_β, hα_norm, hα_dot⟩ := exists_unit_norm_dotProduct_eq_dualNorm e β
  rw [show hardSigmoidLoss β 0 + 1 / 2 = 1 by rw [hardSigmoidLoss_zero]; norm_num]
  exact wdroWorstCase_dirac_eq_of_bdd_attain (isCostFunction_coordExtendedNorm_sub e)
    (z₀ := 0) (δ := δ) (M := 1) (fun P ↦ integrable_hardSigmoidLoss β P.toMeasure)
    (fun z ↦ (hardSigmoid_mem_Icc _).2) fun ε hε ↦
      ⟨(1 / dualNorm e β) • α_β, by
        rw [sub_zero, coordExtendedNorm_smul_unit e hα_norm (one_div_pos.2 hpos).le]
        exact ENNReal.ofReal_le_ofReal ((one_div_le_one_div_of_le hϑ₁ hβ₁).trans hδ),
      by rw [hardSigmoidLoss_inv_smul_eq_one hpos hα_dot]; linarith⟩

/-- **Hard sigmoid worst-case saturation at `{0}` for large radius (`ℝ` form)**:
given `0 < ϑ₁`, `ϑ₁ ≤ dualNorm e β`, and `1 / ϑ₁ ≤ δ`,
`wdroWorstCaseReal` equals `hardSigmoidLoss β 0 + 1 / 2`. -/
theorem wdroWorstCaseReal_hardSigmoidLoss_zero_ge (e : E ≃ₗ[ℝ] (Fin n → ℝ)) {ϑ₁ : ℝ}
    (hϑ₁ : 0 < ϑ₁) {β : Fin n → ℝ} (hβ₁ : ϑ₁ ≤ dualNorm e β) {δ : ℝ} (hδ : 1 / ϑ₁ ≤ δ) :
    wdroWorstCaseReal (fun z' z ↦ coordExtendedNorm e (z' - z)) 1 (Measure.dirac 0) δ
      (hardSigmoidLoss β) = hardSigmoidLoss β 0 + 1 / 2 :=
  (hardSigmoidLoss_zero_saturation_aux e hϑ₁ hβ₁ hδ).1

/-- **Hard sigmoid worst-case saturation at `{0}` for large radius (`EReal` form)**:
given `0 < ϑ₁`, `ϑ₁ ≤ dualNorm e β`, and `1 / ϑ₁ ≤ δ`,
`wdroWorstCase` equals `((hardSigmoidLoss β 0 + 1 / 2 : ℝ) : EReal)`. -/
theorem wdroWorstCase_hardSigmoidLoss_zero_ge (e : E ≃ₗ[ℝ] (Fin n → ℝ)) {ϑ₁ : ℝ}
    (hϑ₁ : 0 < ϑ₁) {β : Fin n → ℝ} (hβ₁ : ϑ₁ ≤ dualNorm e β) {δ : ℝ} (hδ : 1 / ϑ₁ ≤ δ) :
    wdroWorstCase (fun z' z ↦ coordExtendedNorm e (z' - z)) 1 (Measure.dirac 0) δ
      (hardSigmoidLoss β) = ((hardSigmoidLoss β 0 + 1 / 2 : ℝ) : EReal) :=
  (hardSigmoidLoss_zero_saturation_aux e hϑ₁ hβ₁ hδ).2

end AtOrigin

section AtZBar

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hardSigmoidLoss_zBar_eq_zero {β α_β : Fin n → ℝ} {ϑ : ℝ} (hϑ_pos : 0 < ϑ)
    (hα_dot : dotProduct α_β β = ϑ) : hardSigmoidLoss β ((-(3 / ϑ)) • α_β) = 0 := by
  rw [hardSigmoidLoss_def, dotProduct_smul, smul_eq_mul, dotProduct_comm, hα_dot]
  have hne : ϑ ≠ 0 := hϑ_pos.ne'
  rw [show -(3 / ϑ) * ϑ = -3 by field_simp [hne]]
  exact hardSigmoid_of_le_neg_one (by norm_num)

/-- At `zBar = (-(3 / ϑ)) • α_β` where `dualNorm e β = ϑ > 0` and `dotProduct α_β β = ϑ`,
`hardSigmoidLoss β` is weakly `(ϑ / 4, d)`-Lipschitz at `{zBar}`. -/
theorem isWeakLipschitzAt_hardSigmoidLoss_zBar (e : E ≃ₗ[ℝ] (Fin n → ℝ)) {β α_β : Fin n → ℝ}
    {ϑ : ℝ} (hϑ_pos : 0 < ϑ) (hϑ : dualNorm e β = ϑ) (hα_dot : dotProduct α_β β = ϑ) :
    IsWeakLipschitzAt (fun z' z ↦ coordExtendedNorm e (z' - z)) {(-(3 / ϑ)) • α_β} (ϑ / 4)
      (hardSigmoidLoss β) := by
  let zBar : Fin n → ℝ := (-(3 / ϑ)) • α_β
  refine ⟨by positivity, ?_⟩
  intro z hz z'; rw [Set.mem_singleton_iff] at hz; rw [hz]; dsimp only
  rw [hardSigmoidLoss_zBar_eq_zero hϑ_pos hα_dot, sub_zero, hardSigmoidLoss_def,
    coordExtendedNorm_def, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hadd : dotProduct β z' + 3 = dotProduct β (z' - zBar) := by
    dsimp [zBar]; rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm β α_β, hα_dot]
    have hne : ϑ ≠ 0 := hϑ_pos.ne'; field_simp [hne]; ring
  calc
    |hardSigmoid (dotProduct β z')|
      ≤ |dotProduct β z' + 3| / 4 := abs_hardSigmoid_le_quarter_abs_add_three _
    _ = |dotProduct β (z' - zBar)| / 4 := by rw [hadd]
    _ ≤ (dualNorm e β * ‖e.symm (z' - zBar)‖) / 4 :=
        div_le_div_of_nonneg_right (abs_dotProduct_le_dualNorm_mul_norm_symm e β (z' - zBar))
          (by norm_num)
    _ = ϑ / 4 * ‖e.symm (z' - zBar)‖ := by rw [hϑ]; ring

/-- Approximate slope-attainment condition for `hardSigmoidLoss β` at `{(-(3 / ϑ)) • α_β}` when
`0 < ϑ`, `‖e.symm α_β‖ = 1`, `dotProduct α_β β = ϑ`, and `δ ≤ 4 / ϑ`. -/
theorem isApproxTightAtRadius_hardSigmoidLoss_zBar (e : E ≃ₗ[ℝ] (Fin n → ℝ))
    {β α_β : Fin n → ℝ} {ϑ : ℝ} (hϑ_pos : 0 < ϑ) (hα_norm : ‖e.symm α_β‖ = 1)
    (hα_dot : dotProduct α_β β = ϑ) {δ : ℝ} (hδ : δ ≤ 4 / ϑ) :
    IsApproxTightAtRadius (fun z' z ↦ coordExtendedNorm e (z' - z)) {(-(3 / ϑ)) • α_β}
      (ϑ / 4) δ (hardSigmoidLoss β) := by
  let zBar : Fin n → ℝ := (-(3 / ϑ)) • α_β
  have hc_pos : 0 < 4 / ϑ := div_pos (by norm_num) hϑ_pos
  have hd_eq : coordExtendedNorm e ((1 / ϑ) • α_β - zBar) = ENNReal.ofReal (4 / ϑ) := by
    rw [show (1 / ϑ) • α_β - zBar = (4 / ϑ) • α_β by dsimp [zBar]; rw [← sub_smul]; congr 1; ring]
    exact coordExtendedNorm_smul_unit e hα_norm hc_pos.le
  intro ε hε z hz; rw [Set.mem_singleton_iff] at hz; rw [hz]
  refine ⟨(1 / ϑ) • α_β, ?_, ?_, ?_⟩
  · dsimp only; rw [hd_eq]; exact ENNReal.ofReal_le_ofReal hδ
  · dsimp only; rw [hd_eq]; exact ENNReal.ofReal_lt_top
  · dsimp only
    rw [hd_eq, ENNReal.toReal_ofReal hc_pos.le, hardSigmoidLoss_zBar_eq_zero hϑ_pos hα_dot,
      sub_zero, hardSigmoidLoss_inv_smul_eq_one hϑ_pos hα_dot]
    have hmul : (ϑ / 4 - ε) * (4 / ϑ) = 1 - ε * (4 / ϑ) := by
      have hne : ϑ ≠ 0 := hϑ_pos.ne'; field_simp [hne]
    linarith [mul_pos hε.1 hc_pos]

/-- **Hard sigmoid exact regularization at `zBar` for small radius (`ℝ` form)**:
given `0 < ϑ`, `dualNorm e β = ϑ`, `‖e.symm α_β‖ = 1`, `dotProduct α_β β = ϑ`, and
`0 < δ ≤ 4 / ϑ`, `wdroWorstCaseReal` at `zBar = (-(3 / ϑ)) • α_β` equals
`hardSigmoidLoss β zBar + ϑ / 4 * δ`. -/
theorem wdroWorstCaseReal_hardSigmoidLoss_zBar_le (e : E ≃ₗ[ℝ] (Fin n → ℝ))
    {β α_β : Fin n → ℝ} {ϑ : ℝ} (hϑ_pos : 0 < ϑ) (hϑ : dualNorm e β = ϑ)
    (hα_norm : ‖e.symm α_β‖ = 1) (hα_dot : dotProduct α_β β = ϑ) {δ : ℝ} (hδ₀ : 0 < δ)
    (hδ : δ ≤ 4 / ϑ) :
    let zBar := (-(3 / ϑ)) • α_β
    wdroWorstCaseReal (fun z' z ↦ coordExtendedNorm e (z' - z)) 1 (Measure.dirac zBar) δ
      (hardSigmoidLoss β) = hardSigmoidLoss β zBar + ϑ / 4 * δ :=
  wdroWorstCaseReal_dirac_one_eq (isCostFunction_coordExtendedNorm_sub e) (by positivity) hδ₀
    ((-(3 / ϑ)) • α_β) (measurable_hardSigmoidLoss β)
    (isWeakLipschitzAt_hardSigmoidLoss_zBar e hϑ_pos hϑ hα_dot)
    (isApproxTightAtRadius_hardSigmoidLoss_zBar e hϑ_pos hα_norm hα_dot hδ)

/-- **Hard sigmoid exact regularization at `zBar` for small radius (`EReal` form)**:
given `0 < ϑ`, `dualNorm e β = ϑ`, `‖e.symm α_β‖ = 1`, `dotProduct α_β β = ϑ`, and
`0 < δ ≤ 4 / ϑ`, `wdroWorstCase` at `zBar = (-(3 / ϑ)) • α_β` equals
`((hardSigmoidLoss β zBar + ϑ / 4 * δ : ℝ) : EReal)`. -/
theorem wdroWorstCase_hardSigmoidLoss_zBar_le (e : E ≃ₗ[ℝ] (Fin n → ℝ))
    {β α_β : Fin n → ℝ} {ϑ : ℝ} (hϑ_pos : 0 < ϑ) (hϑ : dualNorm e β = ϑ)
    (hα_norm : ‖e.symm α_β‖ = 1) (hα_dot : dotProduct α_β β = ϑ) {δ : ℝ} (hδ₀ : 0 < δ)
    (hδ : δ ≤ 4 / ϑ) :
    let zBar := (-(3 / ϑ)) • α_β
    wdroWorstCase (fun z' z ↦ coordExtendedNorm e (z' - z)) 1 (Measure.dirac zBar) δ
      (hardSigmoidLoss β) = ((hardSigmoidLoss β zBar + ϑ / 4 * δ : ℝ) : EReal) := by
  dsimp only; rw [← wdroSingletonWorstCase_def]
  exact wdroSingletonWorstCase_one_eq (isCostFunction_coordExtendedNorm_sub e) (by positivity)
    hδ₀ ((-(3 / ϑ)) • α_β) (measurable_hardSigmoidLoss β)
    (isWeakLipschitzAt_hardSigmoidLoss_zBar e hϑ_pos hϑ hα_dot)
    (isApproxTightAtRadius_hardSigmoidLoss_zBar e hϑ_pos hα_norm hα_dot hδ)

private lemma hardSigmoidLoss_zBar_saturation_aux (e : E ≃ₗ[ℝ] (Fin n → ℝ))
    {β α_β : Fin n → ℝ} {ϑ : ℝ} (hϑ_pos : 0 < ϑ) (hα_norm : ‖e.symm α_β‖ = 1)
    (hα_dot : dotProduct α_β β = ϑ) {δ : ℝ} (hδ : 4 / ϑ ≤ δ) :
    let zBar := (-(3 / ϑ)) • α_β
    wdroWorstCaseReal (fun z' z ↦ coordExtendedNorm e (z' - z)) 1 (Measure.dirac zBar) δ
        (hardSigmoidLoss β) = hardSigmoidLoss β zBar + 1 ∧
      wdroWorstCase (fun z' z ↦ coordExtendedNorm e (z' - z)) 1 (Measure.dirac zBar) δ
        (hardSigmoidLoss β) = ((hardSigmoidLoss β zBar + 1 : ℝ) : EReal) := by
  dsimp only
  let zBar : Fin n → ℝ := (-(3 / ϑ)) • α_β
  rw [hardSigmoidLoss_zBar_eq_zero hϑ_pos hα_dot, zero_add]
  exact wdroWorstCase_dirac_eq_of_bdd_attain (isCostFunction_coordExtendedNorm_sub e)
    (z₀ := zBar) (δ := δ) (M := 1) (fun P ↦ integrable_hardSigmoidLoss β P.toMeasure)
    (fun z ↦ (hardSigmoid_mem_Icc _).2) fun ε hε ↦
      ⟨(1 / ϑ) • α_β, by
        rw [show (1 / ϑ) • α_β - zBar = (4 / ϑ) • α_β by
            dsimp [zBar]; rw [← sub_smul]; congr 1; ring,
          coordExtendedNorm_smul_unit e hα_norm (div_pos (by norm_num) hϑ_pos).le]
        exact ENNReal.ofReal_le_ofReal hδ,
      by rw [hardSigmoidLoss_inv_smul_eq_one hϑ_pos hα_dot]; linarith⟩

/-- **Hard sigmoid worst-case saturation at `zBar` for large radius (`ℝ` form)**:
given `0 < ϑ`, `‖e.symm α_β‖ = 1`, `dotProduct α_β β = ϑ`, and `4 / ϑ ≤ δ`,
`wdroWorstCaseReal` at `zBar = (-(3 / ϑ)) • α_β` equals `hardSigmoidLoss β zBar + 1`. -/
theorem wdroWorstCaseReal_hardSigmoidLoss_zBar_ge (e : E ≃ₗ[ℝ] (Fin n → ℝ))
    {β α_β : Fin n → ℝ} {ϑ : ℝ} (hϑ_pos : 0 < ϑ) (hα_norm : ‖e.symm α_β‖ = 1)
    (hα_dot : dotProduct α_β β = ϑ) {δ : ℝ} (hδ : 4 / ϑ ≤ δ) :
    let zBar := (-(3 / ϑ)) • α_β
    wdroWorstCaseReal (fun z' z ↦ coordExtendedNorm e (z' - z)) 1 (Measure.dirac zBar) δ
      (hardSigmoidLoss β) = hardSigmoidLoss β zBar + 1 :=
  (hardSigmoidLoss_zBar_saturation_aux e hϑ_pos hα_norm hα_dot hδ).1

/-- **Hard sigmoid worst-case saturation at `zBar` for large radius (`EReal` form)**:
given `0 < ϑ`, `‖e.symm α_β‖ = 1`, `dotProduct α_β β = ϑ`, and `4 / ϑ ≤ δ`,
`wdroWorstCase` at `zBar = (-(3 / ϑ)) • α_β` equals
`((hardSigmoidLoss β zBar + 1 : ℝ) : EReal)`. -/
theorem wdroWorstCase_hardSigmoidLoss_zBar_ge (e : E ≃ₗ[ℝ] (Fin n → ℝ))
    {β α_β : Fin n → ℝ} {ϑ : ℝ} (hϑ_pos : 0 < ϑ) (hα_norm : ‖e.symm α_β‖ = 1)
    (hα_dot : dotProduct α_β β = ϑ) {δ : ℝ} (hδ : 4 / ϑ ≤ δ) :
    let zBar := (-(3 / ϑ)) • α_β
    wdroWorstCase (fun z' z ↦ coordExtendedNorm e (z' - z)) 1 (Measure.dirac zBar) δ
      (hardSigmoidLoss β) = ((hardSigmoidLoss β zBar + 1 : ℝ) : EReal) :=
  (hardSigmoidLoss_zBar_saturation_aux e hϑ_pos hα_norm hα_dot hδ).2

/-! #### Two-point non-constant pointwise Lipschitz witness for relaxed bounds -/

private lemma isWeightVec_half_pair :
    MeasureTheory.IsWeightVec (![1 / 2, 1 / 2] : Fin 2 → ℝ) :=
  ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩

/-- **Two-point non-constant pointwise Lipschitz instantiation (`ℝ` form)**: on the uniform
two-point empirical dataset `Z_data = ![0, (-(3 / ϑ)) • α_β]` with `μ = ![1 / 2, 1 / 2]`, the
pointwise weak Lipschitz vector `L_vec = ![ϑ / 2, ϑ / 4]` satisfies `L_vec 0 ≠ L_vec 1`, and for
every `0 < δ ≤ 1 / ϑ`, `wdroWorstCaseReal_one_relaxed_bounds` yields the closed-form two-sided
bounds `1 / 4 + 3 * ϑ / 8 * δ ≤ wdroWorstCaseReal ... ≤ 1 / 4 + ϑ / 2 * δ`. -/
theorem wdroWorstCaseReal_hardSigmoidLoss_twoPoint_bounds (e : E ≃ₗ[ℝ] (Fin n → ℝ))
    {β α_β : Fin n → ℝ} {ϑ : ℝ} (hϑ_pos : 0 < ϑ) (hϑ : dualNorm e β = ϑ)
    (hα_norm : ‖e.symm α_β‖ = 1) (hα_dot : dotProduct α_β β = ϑ) {δ : ℝ} (hδ₀ : 0 < δ)
    (hδ : δ ≤ 1 / ϑ) :
    let Z_data : Fin 2 → Fin n → ℝ := ![0, (-(3 / ϑ)) • α_β]
    let μ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let L_vec : Fin 2 → ℝ := ![ϑ / 2, ϑ / 4]
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    L_vec 0 ≠ L_vec 1 ∧
      1 / 4 + 3 * ϑ / 8 * δ ≤
        wdroWorstCaseReal (fun z' z ↦ coordExtendedNorm e (z' - z)) 1 P_N δ
          (hardSigmoidLoss β) ∧
      wdroWorstCaseReal (fun z' z ↦ coordExtendedNorm e (z' - z)) 1 P_N δ
        (hardSigmoidLoss β) ≤ 1 / 4 + ϑ / 2 * δ := by
  dsimp only
  let zBar : Fin n → ℝ := (-(3 / ϑ)) • α_β
  let Z_data : Fin 2 → Fin n → ℝ := ![0, zBar]
  let μ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let L_vec : Fin 2 → ℝ := ![ϑ / 2, ϑ / 4]
  let d := fun z' z : Fin n → ℝ ↦ coordExtendedNorm e (z' - z)
  have hL_pos : ∀ i : Fin 2, 0 < L_vec i := fun i ↦ by fin_cases i <;> dsimp [L_vec] <;> linarith
  have hLip : ∀ i : Fin 2, IsWeakLipschitzAt d {Z_data i} (L_vec i) (hardSigmoidLoss β) := by
    intro i; fin_cases i
    · dsimp [Z_data, L_vec, d]; rw [← hϑ]; exact isWeakLipschitzAt_hardSigmoidLoss_zero e β
    · exact isWeakLipschitzAt_hardSigmoidLoss_zBar e hϑ_pos hϑ hα_dot
  have hA2 : ∀ i : Fin 2, IsApproxTightAtRadius d {Z_data i} (L_vec i) δ (hardSigmoidLoss β) := by
    intro i; fin_cases i
    · dsimp [Z_data, L_vec, d]; rw [← hϑ] at hϑ_pos hδ ⊢
      exact isApproxTightAtRadius_hardSigmoidLoss_zero e hϑ_pos hδ
    · exact isApproxTightAtRadius_hardSigmoidLoss_zBar e hϑ_pos hα_norm hα_dot
        (hδ.trans (div_le_div_of_nonneg_right (by norm_num) hϑ_pos.le))
  obtain ⟨hlow, hupp⟩ := wdroWorstCaseReal_one_relaxed_bounds Z_data isWeightVec_half_pair
    (isCostFunction_coordExtendedNorm_sub e) L_vec hL_pos hδ₀ (measurable_hardSigmoidLoss β) hLip
    ((isApproxTightAtRadius_iff_forall_lt_inf' Z_data Finset.univ_nonempty d L_vec hL_pos δ
      (hardSigmoidLoss β)).1 hA2)
  have hint_PN : ∫ z, hardSigmoidLoss β z ∂MeasureTheory.finiteProbMeasure Z_data μ = 1 / 4 := by
    rw [MeasureTheory.integral_finiteProbMeasure Z_data isWeightVec_half_pair.nonneg]
    simp only [Fin.sum_univ_two, Z_data, zBar, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, hardSigmoidLoss_zero,
      hardSigmoidLoss_zBar_eq_zero hϑ_pos hα_dot]; norm_num [μ]
  have hsum_L : ∑ i : Fin 2, μ i * L_vec i = 3 * ϑ / 8 := by
    simp only [Fin.sum_univ_two, μ, L_vec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; ring
  have hsup_L : Finset.univ.sup' (Finset.univ_nonempty_iff.2 isWeightVec_half_pair.nonempty)
      L_vec = ϑ / 2 :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> dsimp [L_vec] <;> linarith)
      (Finset.le_sup' L_vec (Finset.mem_univ (0 : Fin 2)))
  rw [hint_PN, hsum_L] at hlow; rw [hint_PN, hsup_L] at hupp
  exact ⟨by dsimp [L_vec]; linarith, hlow, hupp⟩

/-- **Two-point non-constant pointwise Lipschitz instantiation (`EReal` form)**: on the uniform
two-point empirical dataset `Z_data = ![0, (-(3 / ϑ)) • α_β]` with `μ = ![1 / 2, 1 / 2]` and
`0 < δ ≤ 1 / ϑ`, `wdroWorstCase` is sandwiched between `1 / 4 + 3 * ϑ / 8 * δ` and
`1 / 4 + ϑ / 2 * δ`. -/
theorem wdroWorstCase_hardSigmoidLoss_twoPoint_bounds (e : E ≃ₗ[ℝ] (Fin n → ℝ))
    {β α_β : Fin n → ℝ} {ϑ : ℝ} (hϑ_pos : 0 < ϑ) (hϑ : dualNorm e β = ϑ)
    (hα_norm : ‖e.symm α_β‖ = 1) (hα_dot : dotProduct α_β β = ϑ) {δ : ℝ} (hδ₀ : 0 < δ)
    (hδ : δ ≤ 1 / ϑ) :
    let Z_data : Fin 2 → Fin n → ℝ := ![0, (-(3 / ϑ)) • α_β]
    let μ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    ((1 / 4 + 3 * ϑ / 8 * δ : ℝ) : EReal) ≤
        wdroWorstCase (fun z' z ↦ coordExtendedNorm e (z' - z)) 1 P_N δ (hardSigmoidLoss β) ∧
      wdroWorstCase (fun z' z ↦ coordExtendedNorm e (z' - z)) 1 P_N δ (hardSigmoidLoss β) ≤
        ((1 / 4 + ϑ / 2 * δ : ℝ) : EReal) := by
  dsimp only
  let Z_data : Fin 2 → Fin n → ℝ := ![0, (-(3 / ϑ)) • α_β]
  let P_N := MeasureTheory.finiteProbMeasure Z_data ![1 / 2, 1 / 2]
  have hPN_prob : IsProbabilityMeasure P_N :=
    MeasureTheory.isProbabilityMeasure_finiteProbMeasure Z_data isWeightVec_half_pair
  have hne :
      (wassersteinBall (fun z' z ↦ coordExtendedNorm e (z' - z)) 1 P_N δ).Nonempty :=
    nonempty_wassersteinBall (isCostFunction_coordExtendedNorm_sub e) le_rfl ⟨P_N, hPN_prob⟩ δ
  obtain ⟨_, hlow, hupp⟩ := wdroWorstCaseReal_hardSigmoidLoss_twoPoint_bounds e hϑ_pos hϑ
    hα_norm hα_dot hδ₀ hδ
  rw [wdroWorstCase_eq_coe_wdroWorstCaseReal_of_bddAbove hne
    (fun P _ ↦ integrable_hardSigmoidLoss β P.toMeasure) (bddAbove_hardSigmoidLoss_ball β _)]
  exact ⟨EReal.coe_le_coe_iff.2 hlow, EReal.coe_le_coe_iff.2 hupp⟩

end AtZBar

end HardSigmoid

end Papers.arxiv_2402_03942
