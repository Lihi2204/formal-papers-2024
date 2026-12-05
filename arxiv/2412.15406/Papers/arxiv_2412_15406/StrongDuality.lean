module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eilyan Bitar, "Distributionally Robust
   Regret Minimization", arXiv:2412.15406, https://arxiv.org/abs/2412.15406v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15406.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Strong Duality for Type-1 Wasserstein Ambiguity Balls

Formalization of Section 2.1, Theorem 1 (`thm:strong_duality`, Eq. 6 `eq:strong_duality`) of
Eilyan Bitar, *Distributionally Robust Regret Minimization* (`arXiv:2412.15406v1`), establishing
Gao--Kleywegt strong duality for worst-case expectations over type-1 Wasserstein ambiguity balls
of positive radius `r > 0` under standard Lean axioms:

1. **Lagrangian dual inner supremum (`dualInner`) and dual objective (`wassersteinDualValue`)**:
   the extended-real inner supremum `sup_{z ∈ W} { f(z) - λ ‖z - w‖ }`, its lower semicontinuity
   and Borel measurability, and the dual objective
   `λ r + 𝔼_{P₀}[sup_{z ∈ W} { f(z) - λ ‖z - w‖ }]`.
2. **Weak duality (`erealExpectation_le_wassersteinDualValue`,
   `iSup_erealExpectation_le_iInf_wassersteinDualValue`)**: for every radius `r ≥ 0`, every
   distribution `P` in the type-1 Wasserstein ball `wassersteinBall P₀ r`, and every multiplier
   `λ ≥ 0`, `𝔼_P[f] ≤ wassersteinDualValue P₀ r f λ`.
3. **Strong duality (`strong_duality`, Theorem 1)**: for every radius `r > 0`, every nominal
   probability measure `P₀ ∈ FiniteFirstMomentMeasures (W := W)`, and every Borel-measurable
   `P₀`-integrable function `f : W → ℝ`,
   `sup_{P ∈ 𝒫} 𝔼_P[f] = inf_{λ ≥ 0} 𝔼_{P₀}[sup_{z ∈ W} { f(z) + λ (r - ‖z - w‖) }]`.
4. **Non-vacuity (`strong_duality_dirac_zero_id`)**: explicit verification on `ℝ` for
   `P₀ = Measure.dirac 0`, `r = 1`, and `f = id`, where both sides equal `1`.

## Main declarations

- `Papers.arxiv_2412_15406.dualInner`, `Papers.arxiv_2412_15406.dualInner_def`,
  `Papers.arxiv_2412_15406.coe_le_dualInner`,
  `Papers.arxiv_2412_15406.lowerSemicontinuous_dualInner`,
  `Papers.arxiv_2412_15406.measurable_dualInner`.
- `Papers.arxiv_2412_15406.erealExpectationEReal`,
  `Papers.arxiv_2412_15406.wassersteinDualValue`,
  `Papers.arxiv_2412_15406.wassersteinDualValue_def`.
- `Papers.arxiv_2412_15406.erealExpectation_le_wassersteinDualValue`,
  `Papers.arxiv_2412_15406.iSup_erealExpectation_le_iInf_wassersteinDualValue`.
- `Papers.arxiv_2412_15406.strong_duality`,
  `Papers.arxiv_2412_15406.strong_duality_dirac_zero_id`.

## Source correspondence

- `formulation.tex` (Section 2.1, Theorem 1 `thm:strong_duality`, Eq. 6 `eq:strong_duality`):
  `dualInner`, `wassersteinDualValue`, `erealExpectation_le_wassersteinDualValue`,
  `iSup_erealExpectation_le_iInf_wassersteinDualValue`, `strong_duality`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_15406

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Lagrangian dual inner supremum and dual objective -/

section DualDefinitions

variable {W : Type*}

/-- Extended-real expectation `𝔼_P[g]` of an `EReal`-valued measurable function `g : W → EReal`. -/
@[expose] noncomputable def erealExpectationEReal [MeasurableSpace W] (P : Measure W)
    (g : W → EReal) : EReal :=
  ((∫⁻ w, (g w).toENNReal ∂P : ℝ≥0∞) : EReal) -
    ((∫⁻ w, (-g w).toENNReal ∂P : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `erealExpectationEReal`. -/
theorem erealExpectationEReal_def [MeasurableSpace W] (P : Measure W) (g : W → EReal) :
    erealExpectationEReal P g =
      ((∫⁻ w, (g w).toENNReal ∂P : ℝ≥0∞) : EReal) -
        ((∫⁻ w, (-g w).toENNReal ∂P : ℝ≥0∞) : EReal) :=
  rfl

/-- `erealExpectationEReal` agrees with `erealExpectation` on real-valued functions coerced to
`EReal`. -/
@[simp]
theorem erealExpectationEReal_coe [MeasurableSpace W] (P : Measure W) (g : W → ℝ) :
    erealExpectationEReal P (fun w ↦ (g w : EReal)) = erealExpectation P g := by
  simp only [erealExpectationEReal_def, erealExpectation_def, ← EReal.coe_neg]
  rfl

variable [NormedAddCommGroup W]

/-- The Lagrangian dual inner supremum `sup_{z ∈ W} { f(z) - λ ‖z - w‖ }` in `EReal`. -/
@[expose] noncomputable def dualInner (f : W → ℝ) (lam : ℝ) (w : W) : EReal :=
  ⨆ z : W, ((f z - lam * ‖z - w‖ : ℝ) : EReal)

/-- Definitional unfolding of `dualInner`. -/
theorem dualInner_def (f : W → ℝ) (lam : ℝ) (w : W) :
    dualInner f lam w = ⨆ z : W, ((f z - lam * ‖z - w‖ : ℝ) : EReal) :=
  rfl

/-- Evaluating at `z = w` gives `f w ≤ dualInner f lam w`. -/
theorem coe_le_dualInner (f : W → ℝ) (lam : ℝ) (w : W) :
    ((f w : ℝ) : EReal) ≤ dualInner f lam w := by
  rw [dualInner_def]
  refine le_iSup_of_le w ?_
  simp

/-- Equivalence between `λ r + dualInner f lam w` and the unshifted inner supremum
`sup_{z ∈ W} { f(z) + λ (r - ‖z - w‖) }` appearing in Eq. 6 (`eq:strong_duality`). -/
theorem coe_mul_add_dualInner_eq_iSup (f : W → ℝ) (r lam : ℝ) (w : W) :
    ((lam * r : ℝ) : EReal) + dualInner f lam w =
      ⨆ z : W, ((f z + lam * (r - ‖z - w‖) : ℝ) : EReal) := by
  rw [dualInner_def]
  refine le_antisymm ?_ ?_
  · have hleft : (⨆ z : W, ((f z - lam * ‖z - w‖ : ℝ) : EReal)) ≤
        ((-(lam * r) : ℝ) : EReal) +
          ⨆ z : W, ((f z + lam * (r - ‖z - w‖) : ℝ) : EReal) := by
      refine iSup_le fun z ↦ ?_
      refine le_trans ?_ (add_le_add_right
        (le_iSup (fun u : W ↦ ((f u + lam * (r - ‖u - w‖) : ℝ) : EReal)) z) _)
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
    have hadd := add_le_add_right hleft ((lam * r : ℝ) : EReal)
    rwa [← add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, zero_add] at hadd
  · refine iSup_le fun z ↦ ?_
    have h1 : ((f z + lam * (r - ‖z - w‖) : ℝ) : EReal) =
        ((lam * r : ℝ) : EReal) + ((f z - lam * ‖z - w‖ : ℝ) : EReal) := by
      rw [← EReal.coe_add]
      congr 1
      ring
    rw [h1]
    exact add_le_add_right
      (le_iSup (fun u : W ↦ ((f u - lam * ‖u - w‖ : ℝ) : EReal)) z) _

/-- `w ↦ dualInner f lam w` is lower semicontinuous as a pointwise supremum of continuous
functions. -/
theorem lowerSemicontinuous_dualInner (f : W → ℝ) (lam : ℝ) :
    LowerSemicontinuous (dualInner f lam) := by
  refine lowerSemicontinuous_iSup fun z : W ↦ Continuous.lowerSemicontinuous ?_
  have hcont : Continuous fun w : W ↦ f z - lam * ‖z - w‖ :=
    continuous_const.sub (continuous_const.mul ((continuous_const.sub continuous_id).norm))
  exact EReal.continuous_coe_iff.mpr hcont

/-- `w ↦ dualInner f lam w` is Borel measurable on any `OpensMeasurableSpace`. -/
theorem measurable_dualInner [MeasurableSpace W] [OpensMeasurableSpace W] (f : W → ℝ) (lam : ℝ) :
    Measurable (dualInner f lam) :=
  (lowerSemicontinuous_dualInner f lam).measurable

/-- The Lagrangian dual objective value
`λ r + 𝔼_{P₀}[sup_{z ∈ W} { f(z) - λ ‖z - w‖ }]` (`formulation.tex`, Eq. 6). -/
@[expose] noncomputable def wassersteinDualValue [MeasurableSpace W] (P₀ : Measure W) (r : ℝ)
    (f : W → ℝ) (lam : ℝ) : EReal :=
  ((lam * r : ℝ) : EReal) + erealExpectationEReal P₀ (dualInner f lam)

/-- Definitional unfolding of `wassersteinDualValue`. -/
theorem wassersteinDualValue_def [MeasurableSpace W] (P₀ : Measure W) (r : ℝ)
    (f : W → ℝ) (lam : ℝ) :
    wassersteinDualValue P₀ r f lam =
      ((lam * r : ℝ) : EReal) + erealExpectationEReal P₀ (dualInner f lam) :=
  rfl

private lemma toENNReal_coe_real (x : ℝ) : ((x : ℝ) : EReal).toENNReal = ENNReal.ofReal x :=
  rfl

private lemma lintegral_neg_dualInner_lt_top [MeasurableSpace W] {P₀ : Measure W} {f : W → ℝ}
    (hf_int : Integrable f P₀) (lam : ℝ) :
    (∫⁻ w, (-dualInner f lam w).toENNReal ∂P₀) < ⊤ := by
  refine lt_of_le_of_lt (lintegral_mono fun w ↦ ?_) hf_int.neg.lintegral_lt_top
  have h1 : -dualInner f lam w ≤ -((f w : ℝ) : EReal) :=
    EReal.neg_le_neg_iff.mpr (coe_le_dualInner f lam w)
  exact (EReal.toENNReal_le_toENNReal h1).trans_eq rfl

/-- If `f` is `P₀`-integrable and `∫⁻ w, (dualInner f lam w).toENNReal ∂P₀ = ⊤`, then
`wassersteinDualValue P₀ r f lam = ⊤`. -/
theorem wassersteinDualValue_eq_top_of_lintegral_eq_top [MeasurableSpace W] {P₀ : Measure W}
    {f : W → ℝ} (hf_int : Integrable f P₀) (r lam : ℝ)
    (htop : (∫⁻ w, (dualInner f lam w).toENNReal ∂P₀) = ⊤) :
    wassersteinDualValue P₀ r f lam = ⊤ := by
  have hneg_lt : (∫⁻ w, (-dualInner f lam w).toENNReal ∂P₀) < ⊤ :=
    lintegral_neg_dualInner_lt_top hf_int lam
  rw [wassersteinDualValue_def, erealExpectationEReal_def, htop, EReal.coe_ennreal_top,
    ← EReal.coe_ennreal_toReal hneg_lt.ne, EReal.top_sub_coe, EReal.coe_add_top]

/-- When `dualInner f lam w < ⊤` everywhere, `wassersteinDualValue P₀ r f lam` reduces to
`((lam * r : ℝ) : EReal) + erealExpectation P₀ (fun w ↦ (dualInner f lam w).toReal)`. -/
theorem wassersteinDualValue_eq_add_erealExpectation_toReal [MeasurableSpace W] (P₀ : Measure W)
    (r : ℝ) (f : W → ℝ) (lam : ℝ) (hfin : ∀ w : W, dualInner f lam w < ⊤) :
    wassersteinDualValue P₀ r f lam =
      ((lam * r : ℝ) : EReal) + erealExpectation P₀ (fun w ↦ (dualInner f lam w).toReal) := by
  have hcoe : dualInner f lam = fun w ↦ (((dualInner f lam w).toReal : ℝ) : EReal) := by
    ext w
    have hbot : dualInner f lam w ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe (f w)) (coe_le_dualInner f lam w))
    exact (EReal.coe_toReal (hfin w).ne hbot).symm
  rw [wassersteinDualValue_def]
  conv_lhs => rw [hcoe]
  rw [erealExpectationEReal_coe]

/-- When `dualInner f lam w < ⊤` everywhere and `w ↦ (dualInner f lam w).toReal` is
`P₀`-integrable, `wassersteinDualValue P₀ r f lam` equals
`((lam * r + ∫ w, (dualInner f lam w).toReal ∂P₀ : ℝ) : EReal)`. -/
theorem wassersteinDualValue_eq_coe_add_integral [MeasurableSpace W] {P₀ : Measure W}
    (r : ℝ) {f : W → ℝ} (lam : ℝ) (hfin : ∀ w : W, dualInner f lam w < ⊤)
    (hint : Integrable (fun w ↦ (dualInner f lam w).toReal) P₀) :
    wassersteinDualValue P₀ r f lam =
      ((lam * r + ∫ w, (dualInner f lam w).toReal ∂P₀ : ℝ) : EReal) := by
  rw [wassersteinDualValue_eq_add_erealExpectation_toReal P₀ r f lam hfin,
    erealExpectation_eq_coe_integral hint, ← EReal.coe_add]

end DualDefinitions

/-! ### Weak duality -/

section WeakDuality

variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W]
  [OpensMeasurableSpace W] [SecondCountableTopology W]

private lemma measurable_ereal_toENNReal : Measurable EReal.toENNReal :=
  Monotone.measurable fun _ _ hab ↦ EReal.toENNReal_le_toENNReal hab

private lemma measurable_ereal_toReal : Measurable EReal.toReal := by
  refine measurable_of_Ioi fun t ↦ ?_
  by_cases ht : 0 ≤ t
  · have heq : (EReal.toReal ⁻¹' Set.Ioi t) = Set.Ioo (t : EReal) ⊤ := by
      ext x
      induction x using EReal.rec with
      | bot => simp [ht]
      | coe r => simp [EReal.coe_lt_coe_iff]
      | top => simp [ht]
    rw [heq]
    exact measurableSet_Ioo
  · push Not at ht
    have heq : (EReal.toReal ⁻¹' Set.Ioi t) = Set.Iic (⊥ : EReal) ∪ Set.Ioi (t : EReal) := by
      ext x
      induction x using EReal.rec with
      | bot => simp [ht]
      | coe r => simp [EReal.coe_lt_coe_iff]
      | top => simp [ht]
    rw [heq]
    exact measurableSet_Iic.union measurableSet_Ioi

private lemma toENNReal_add_coe_le (a : EReal) {b : ℝ} (_hb : 0 ≤ b) :
    (a + (b : EReal)).toENNReal ≤ a.toENNReal + ENNReal.ofReal b := by
  induction a using EReal.rec with
  | bot => simp
  | coe x =>
    rw [← EReal.coe_add, toENNReal_coe_real, toENNReal_coe_real]
    exact ENNReal.ofReal_add_le
  | top => simp

private lemma coe_sub_top_eq_bot (x : ℝ) : ((x : ℝ) : EReal) - ⊤ = ⊥ :=
  rfl

private lemma lintegral_ofReal_pos_lt_top_of_dualInner_lt_top
    {P₀ P : Measure W} {r lam : ℝ} (hr : 0 ≤ r) (hlam : 0 ≤ lam)
    (hP_dist : TauCeti.wassersteinEDist 1 P P₀ ≤ ENNReal.ofReal r)
    {f : W → ℝ} (hf_meas : Measurable f)
    (hdual_lt : (∫⁻ w, (dualInner f lam w).toENNReal ∂P₀) < ⊤) :
    (∫⁻ w, ENNReal.ofReal (f w) ∂P) < ⊤ := by
  have hlt : TauCeti.wassersteinEDist 1 P P₀ < ENNReal.ofReal (r + 1) :=
    hP_dist.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith))
  obtain ⟨π, hπ, hπ_lt⟩ := TauCeti.wassersteinEDist_lt_iff.mp hlt
  have hae_edist : AEStronglyMeasurable (fun z : W × W ↦ edist z.1 z.2) π :=
    measurable_edist.aestronglyMeasurable
  have hlin_edist : (∫⁻ z, edist z.1 z.2 ∂π) < ENNReal.ofReal (r + 1) := by
    simpa [eLpNorm_one_eq_lintegral_eNorm hae_edist, eNorm_eq_self] using hπ_lt
  have hpt : ∀ z : W × W,
      ENNReal.ofReal (f z.1) ≤
        (dualInner f lam z.2).toENNReal + ENNReal.ofReal (lam * ‖z.1 - z.2‖) :=
    fun z ↦ by
      have h1 : ((f z.1 : ℝ) : EReal) ≤
          dualInner f lam z.2 + ((lam * ‖z.1 - z.2‖ : ℝ) : EReal) := by
        have h2 : ((f z.1 : ℝ) : EReal) =
            ((f z.1 - lam * ‖z.1 - z.2‖ : ℝ) : EReal) + ((lam * ‖z.1 - z.2‖ : ℝ) : EReal) := by
          rw [← EReal.coe_add]
          congr 1
          ring
        rw [h2]
        exact add_le_add_left (le_iSup (fun u : W ↦ ((f u - lam * ‖u - z.2‖ : ℝ) : EReal)) z.1) _
      have h3 := EReal.toENNReal_le_toENNReal h1
      rw [toENNReal_coe_real] at h3
      exact h3.trans (toENNReal_add_coe_le _ (mul_nonneg hlam (norm_nonneg _)))
  have hmeas_dual : Measurable (fun w ↦ (dualInner f lam w).toENNReal) :=
    measurable_ereal_toENNReal.comp (measurable_dualInner f lam)
  have hfst_eq : π.map Prod.fst = P := hπ.1
  have hsnd_eq : π.map Prod.snd = P₀ := hπ.2
  have hmap_fst : (∫⁻ w, ENNReal.ofReal (f w) ∂P) = ∫⁻ z, ENNReal.ofReal (f z.1) ∂π := by
    rw [← hfst_eq,
      lintegral_map (f := fun w ↦ ENNReal.ofReal (f w)) (ENNReal.measurable_ofReal.comp hf_meas)
        measurable_fst]
  have hmap_snd : (∫⁻ z, (dualInner f lam z.2).toENNReal ∂π) =
      ∫⁻ w, (dualInner f lam w).toENNReal ∂P₀ := by
    rw [← hsnd_eq,
      lintegral_map (f := fun w ↦ (dualInner f lam w).toENNReal) hmeas_dual measurable_snd]
  have hnorm_lint : (∫⁻ z, ENNReal.ofReal (lam * ‖z.1 - z.2‖) ∂π) < ⊤ := by
    have heq : (fun z : W × W ↦ ENNReal.ofReal (lam * ‖z.1 - z.2‖)) =
        fun z : W × W ↦ ENNReal.ofReal lam * edist z.1 z.2 := by
      ext z
      rw [ENNReal.ofReal_mul hlam, edist_dist, dist_eq_norm, ofReal_norm]
    rw [heq, lintegral_const_mul _ measurable_edist]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hlin_edist.trans_le le_top)
  rw [hmap_fst]
  refine lt_of_le_of_lt (lintegral_mono hpt) ?_
  rw [lintegral_add_left (f := fun z : W × W ↦ (dualInner f lam z.2).toENNReal)
    (hmeas_dual.comp measurable_snd) (fun z : W × W ↦ ENNReal.ofReal (lam * ‖z.1 - z.2‖)),
    hmap_snd]
  exact ENNReal.add_lt_top.mpr ⟨hdual_lt, hnorm_lint⟩

/-- **Pointwise weak duality** (`formulation.tex`, Section 2.1): for every `r ≥ 0`, every
`P ∈ wassersteinBall P₀ r`, and every `λ ≥ 0`, `𝔼_P[f] ≤ wassersteinDualValue P₀ r f λ`. -/
theorem erealExpectation_le_wassersteinDualValue {P₀ P : Measure W} {r lam : ℝ}
    (hr : 0 ≤ r) (hP : P ∈ wassersteinBall P₀ r) (hlam : 0 ≤ lam)
    {f : W → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f P₀) :
    erealExpectation P f ≤ wassersteinDualValue P₀ r f lam := by
  rcases mem_wassersteinBall_iff.mp hP with ⟨_, _, hP_dist⟩
  by_cases htop : (∫⁻ w, (dualInner f lam w).toENNReal ∂P₀) = ⊤
  · rw [wassersteinDualValue_eq_top_of_lintegral_eq_top hf_int r lam htop]
    exact le_top
  have hdual_lt : (∫⁻ w, (dualInner f lam w).toENNReal ∂P₀) < ⊤ := lt_top_iff_ne_top.mpr htop
  have hpos_lt : (∫⁻ w, ENNReal.ofReal (f w) ∂P) < ⊤ :=
    lintegral_ofReal_pos_lt_top_of_dualInner_lt_top hr hlam hP_dist hf_meas hdual_lt
  by_cases hneg_top : (∫⁻ w, ENNReal.ofReal (-f w) ∂P) = ⊤
  · rw [erealExpectation_def, hneg_top, EReal.coe_ennreal_top,
      ← EReal.coe_ennreal_toReal hpos_lt.ne, coe_sub_top_eq_bot]
    exact bot_le
  have hneg_lt : (∫⁻ w, ENNReal.ofReal (-f w) ∂P) < ⊤ := lt_top_iff_ne_top.mpr hneg_top
  have hfP_int : Integrable f P := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hsum_lt : (∫⁻ w, (ENNReal.ofReal (f w) + ENNReal.ofReal (-f w)) ∂P) < ⊤ := by
      rw [lintegral_add_left (f := fun w ↦ ENNReal.ofReal (f w))
        (ENNReal.measurable_ofReal.comp hf_meas) (fun w ↦ ENNReal.ofReal (-f w))]
      exact ENNReal.add_lt_top.mpr ⟨hpos_lt, hneg_lt⟩
    refine lt_of_le_of_lt (lintegral_mono fun w ↦ ?_) hsum_lt
    rw [← ofReal_norm, Real.norm_eq_abs]
    rcases le_total 0 (f w) with hw | hw
    · rw [abs_of_nonneg hw]
      exact le_self_add
    · rw [abs_of_nonpos hw]
      exact le_add_self
  have hae_fin : ∀ᵐ w ∂P₀, dualInner f lam w < ⊤ := by
    filter_upwards [ae_lt_top (measurable_ereal_toENNReal.comp (measurable_dualInner f lam))
      hdual_lt.ne] with w hw
    by_contra hnot
    rw [not_lt, top_le_iff] at hnot
    simp [hnot] at hw
  have hae_eq : ∀ᵐ w ∂P₀, dualInner f lam w = (((dualInner f lam w).toReal : ℝ) : EReal) := by
    filter_upwards [hae_fin] with w hw
    have hbot : dualInner f lam w ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe (f w)) (coe_le_dualInner f lam w))
    exact (EReal.coe_toReal hw.ne hbot).symm
  let g : W → ℝ := fun w ↦ (dualInner f lam w).toReal
  have hg_meas : Measurable g := measurable_ereal_toReal.comp (measurable_dualInner f lam)
  have hg_int : Integrable g P₀ := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hpos_g : (∫⁻ w, ENNReal.ofReal (g w) ∂P₀) < ⊤ := by
      refine lt_of_le_of_lt (lintegral_mono_ae ?_) hdual_lt
      filter_upwards [hae_eq] with w hw
      conv_rhs => rw [hw]
      exact (toENNReal_coe_real (g w)).ge
    have hneg_g : (∫⁻ w, ENNReal.ofReal (-g w) ∂P₀) < ⊤ := by
      refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lintegral_neg_dualInner_lt_top hf_int lam)
      filter_upwards [hae_eq] with w hw
      conv_rhs => rw [hw]
      rw [← EReal.coe_neg]
      exact (toENNReal_coe_real (-g w)).ge
    have hsum_lt : (∫⁻ w, (ENNReal.ofReal (g w) + ENNReal.ofReal (-g w)) ∂P₀) < ⊤ := by
      rw [lintegral_add_left (f := fun w ↦ ENNReal.ofReal (g w))
        (ENNReal.measurable_ofReal.comp hg_meas) (fun w ↦ ENNReal.ofReal (-g w))]
      exact ENNReal.add_lt_top.mpr ⟨hpos_g, hneg_g⟩
    refine lt_of_le_of_lt (lintegral_mono fun w ↦ ?_) hsum_lt
    rw [← ofReal_norm, Real.norm_eq_abs]
    rcases le_total 0 (g w) with hw | hw
    · rw [abs_of_nonneg hw]
      exact le_self_add
    · rw [abs_of_nonpos hw]
      exact le_add_self
  have hdual_eq : wassersteinDualValue P₀ r f lam = ((lam * r + ∫ w, g w ∂P₀ : ℝ) : EReal) := by
    rw [wassersteinDualValue_def, erealExpectationEReal_def]
    have h1 : (∫⁻ w, (dualInner f lam w).toENNReal ∂P₀) = ∫⁻ w, ENNReal.ofReal (g w) ∂P₀ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae_eq] with w hw
      conv_lhs => rw [hw]
      rfl
    have h2 : (∫⁻ w, (-dualInner f lam w).toENNReal ∂P₀) = ∫⁻ w, ENNReal.ofReal (-g w) ∂P₀ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae_eq] with w hw
      conv_lhs => rw [hw]
      rw [← EReal.coe_neg]
      rfl
    rw [h1, h2, ← erealExpectation_def, erealExpectation_eq_coe_integral hg_int, ← EReal.coe_add]
  rw [erealExpectation_eq_coe_integral hfP_int, hdual_eq, EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let δ' : ℝ := δ / (lam + 1)
  have hδ' : 0 < δ' := div_pos hδ (by linarith)
  have hlt : TauCeti.wassersteinEDist 1 P P₀ < ENNReal.ofReal (r + δ') :=
    hP_dist.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith))
  obtain ⟨π, hπ, hπ_lt⟩ := TauCeti.wassersteinEDist_lt_iff.mp hlt
  have hae_edist : AEStronglyMeasurable (fun z : W × W ↦ edist z.1 z.2) π :=
    measurable_edist.aestronglyMeasurable
  have hlin_edist : (∫⁻ z, edist z.1 z.2 ∂π) < ENNReal.ofReal (r + δ') := by
    simpa [eLpNorm_one_eq_lintegral_eNorm hae_edist, eNorm_eq_self] using hπ_lt
  have hint_norm : Integrable (fun z : W × W ↦ ‖z.1 - z.2‖) π := by
    refine ⟨((continuous_fst.sub continuous_snd).norm).measurable.aestronglyMeasurable, ?_⟩
    have hlin_norm : (∫⁻ z, ‖z.1 - z.2‖ₑ ∂π) < ENNReal.ofReal (r + δ') := by
      simpa only [eDist_eq_eNorm_sub] using hlin_edist
    simpa [HasFiniteIntegral] using hlin_norm.trans_le le_top
  have hint_norm_le : ∫ z, ‖z.1 - z.2‖ ∂π ≤ r + δ' := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all π fun z : W × W ↦ norm_nonneg (z.1 - z.2))
      hint_norm.aestronglyMeasurable]
    have hle_lint : (∫⁻ z, ENNReal.ofReal ‖z.1 - z.2‖ ∂π) ≤ ENNReal.ofReal (r + δ') := by
      have hlin_norm : (∫⁻ z, ‖z.1 - z.2‖ₑ ∂π) < ENNReal.ofReal (r + δ') := by
        simpa only [eDist_eq_eNorm_sub] using hlin_edist
      simpa only [ofReal_norm] using hlin_norm.le
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) hle_lint
  have hint_fst : Integrable (fun z : W × W ↦ f z.1) π := hπ.integrable_comp_fst hfP_int
  have hint_snd : Integrable (fun z : W × W ↦ g z.2) π := hπ.integrable_comp_snd hg_int
  have hae_π : ∀ᵐ z ∂π, dualInner f lam z.2 = ((g z.2 : ℝ) : EReal) :=
    hπ.measurePreserving_snd.quasiMeasurePreserving.ae hae_eq
  have hae_ineq : ∀ᵐ z ∂π, f z.1 - lam * ‖z.1 - z.2‖ ≤ g z.2 := by
    filter_upwards [hae_π] with z hz
    have hle := le_iSup (fun u : W ↦ ((f u - lam * ‖u - z.2‖ : ℝ) : EReal)) z.1
    rw [← dualInner_def, hz, EReal.coe_le_coe_iff] at hle
    exact hle
  have hint_mono : ∫ z, (f z.1 - lam * ‖z.1 - z.2‖) ∂π ≤ ∫ z, g z.2 ∂π :=
    integral_mono_ae (hint_fst.sub (hint_norm.const_mul lam)) hint_snd hae_ineq
  rw [integral_sub hint_fst (hint_norm.const_mul lam), integral_const_mul,
    hπ.integral_comp_fst hfP_int.aestronglyMeasurable,
    hπ.integral_comp_snd hg_int.aestronglyMeasurable] at hint_mono
  have hmul_le : lam * ∫ z, ‖z.1 - z.2‖ ∂π ≤ lam * (r + δ') :=
    mul_le_mul_of_nonneg_left hint_norm_le hlam
  have hlam_δ : lam * δ' ≤ δ := by
    have hle1 : lam / (lam + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc
      lam * δ' = (lam / (lam + 1)) * δ := by dsimp [δ']; ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hle1 hδ.le
      _ = δ := one_mul δ
  linarith

/-- **Sup--inf weak duality**: for every `r ≥ 0` and every Borel-measurable `P₀`-integrable
function `f : W → ℝ`, the primal worst-case expectation supremum over `wassersteinBall P₀ r`
never exceeds the Lagrangian dual infimum over `λ ≥ 0`. -/
theorem iSup_erealExpectation_le_iInf_wassersteinDualValue {P₀ : Measure W} {r : ℝ}
    (hr : 0 ≤ r) {f : W → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f P₀) :
    (⨆ P ∈ wassersteinBall P₀ r, erealExpectation P f) ≤
      ⨅ (lam : ℝ) (_ : 0 ≤ lam), wassersteinDualValue P₀ r f lam :=
  iSup₂_le fun _ hP ↦ le_iInf₂ fun _ hlam ↦
    erealExpectation_le_wassersteinDualValue hr hP hlam hf_meas hf_int

end WeakDuality

/-! ### Strong duality (Theorem 1) -/

section StrongDuality

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

private def AdmCoupling (P₀ : Measure W) (f : W → ℝ) (π : Measure (W × W)) : Prop :=
  IsProbabilityMeasure π ∧ π.map Prod.snd = P₀ ∧
    Integrable (fun z : W × W ↦ ‖z.1 - z.2‖) π ∧
    Integrable (fun z : W × W ↦ f z.1) π

private lemma fst_mem_wassersteinBall_of_admCoupling {P₀ : Measure W}
    (hP₀ : P₀ ∈ FiniteFirstMomentMeasures (W := W)) {r : ℝ} {f : W → ℝ}
    {π : Measure (W × W)} (hπ : AdmCoupling P₀ f π)
    (hcost : ∫ z, ‖z.1 - z.2‖ ∂π ≤ r) :
    π.map Prod.fst ∈ wassersteinBall P₀ r := by
  rcases hπ with ⟨hπ_prob, hπ_snd, hint_norm, _⟩
  rcases hP₀ with ⟨_, hP₀_mom⟩
  have hfst_prob : IsProbabilityMeasure (π.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr hπ_prob
  have hint_snd_norm : Integrable (fun z : W × W ↦ ‖z.2‖) π := by
    have hnormP₀ : Integrable (fun w : W ↦ ‖w‖) P₀ := (hP₀_mom.memLp_id.integrable le_rfl).norm
    rw [← hπ_snd] at hnormP₀
    exact (integrable_map_measure hnormP₀.aestronglyMeasurable measurable_snd.aemeasurable).mp
      hnormP₀
  have hint_fst_norm : Integrable (fun w : W ↦ ‖w‖) (π.map Prod.fst) := by
    refine (integrable_map_measure continuous_norm.aestronglyMeasurable
      measurable_fst.aemeasurable).mpr ?_
    refine Integrable.mono' (hint_norm.add hint_snd_norm)
      continuous_fst.norm.aestronglyMeasurable ?_
    filter_upwards with z
    change |‖z.1‖| ≤ ‖z.1 - z.2‖ + ‖z.2‖
    rw [abs_of_nonneg (norm_nonneg _)]
    calc
      ‖z.1‖ = ‖(z.1 - z.2) + z.2‖ := by simp
      _ ≤ ‖z.1 - z.2‖ + ‖z.2‖ := norm_add_le _ _
  have hfst_mom : TauCeti.HasFiniteMoment 1 (π.map Prod.fst) := by
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero ENNReal.one_ne_top
      (0 : W) (π.map Prod.fst)]
    simp only [ENNReal.toReal_one, ENNReal.rpow_one, edist_zero_left]
    convert hint_fst_norm.lintegral_lt_top.ne using 2
    ext y
    exact (ofReal_norm y).symm
  have hcoup : TauCeti.IsCoupling π (π.map Prod.fst) P₀ := ⟨rfl, hπ_snd⟩
  have hW : TauCeti.wassersteinEDist 1 (π.map Prod.fst) P₀ ≤ ENNReal.ofReal r := by
    have h1 := TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist one_ne_zero
      ENNReal.one_ne_top hcoup
    simp only [ENNReal.toReal_one, ENNReal.rpow_one] at h1
    have hlint : (∫⁻ z, edist z.1 z.2 ∂π) = ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ∂π) := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all π fun z : W × W ↦ norm_nonneg (z.1 - z.2))
        hint_norm.aestronglyMeasurable,
        ENNReal.ofReal_toReal hint_norm.lintegral_lt_top.ne]
      congr 1
      ext z
      rw [edist_dist, dist_eq_norm, ofReal_norm]
    exact h1.trans (hlint ▸ ENNReal.ofReal_le_ofReal hcost)
  exact mem_wassersteinBall_iff.mpr ⟨hfst_prob, hfst_mom, hW⟩

private def dualitySepSet (P₀ : Measure W) (r V : ℝ) (f : W → ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ π : Measure (W × W), AdmCoupling P₀ f π ∧
    p = WithLp.toLp 2 ![∫ z, ‖z.1 - z.2‖ ∂π - r, ∫ z, f z.1 ∂π - V]}

omit [NormedSpace ℝ W] [FiniteDimensional ℝ W] [BorelSpace W] in
private lemma dualitySepSet_convex (P₀ : Measure W) (r V : ℝ) (f : W → ℝ) :
    Convex ℝ (dualitySepSet P₀ r V f) := by
  rintro _ ⟨π₁, ⟨hprob₁, hsnd₁, hnorm₁, hf₁⟩, rfl⟩
    _ ⟨π₂, ⟨hprob₂, hsnd₂, hnorm₂, hf₂⟩, rfl⟩ s t hs ht hst
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [zero_add] at hst
    subst hst
    simpa using ⟨π₂, ⟨hprob₂, hsnd₂, hnorm₂, hf₂⟩, rfl⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [add_zero] at hst
    subst hst
    simpa using ⟨π₁, ⟨hprob₁, hsnd₁, hnorm₁, hf₁⟩, rfl⟩
  let π : Measure (W × W) := ENNReal.ofReal s • π₁ + ENNReal.ofReal t • π₂
  have hπ_prob : IsProbabilityMeasure π := by
    refine ⟨?_⟩
    simp [π, hprob₁.measure_univ, hprob₂.measure_univ,
      ← ENNReal.ofReal_add hs ht, hst]
  have hπ_snd : π.map Prod.snd = P₀ := by
    ext A hA
    rw [Measure.map_apply measurable_snd hA]
    have h1 : π₁ (Prod.snd ⁻¹' A) = P₀ A := by
      rw [← Measure.map_apply measurable_snd hA, hsnd₁]
    have h2 : π₂ (Prod.snd ⁻¹' A) = P₀ A := by
      rw [← Measure.map_apply measurable_snd hA, hsnd₂]
    simp [π, h1, h2, ← add_mul, ← ENNReal.ofReal_add hs ht, hst]
  have hπ_norm : Integrable (fun z : W × W ↦ ‖z.1 - z.2‖) π :=
    (hnorm₁.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hnorm₂.smul_measure ENNReal.ofReal_ne_top)
  have hπ_f : Integrable (fun z : W × W ↦ f z.1) π :=
    (hf₁.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hf₂.smul_measure ENNReal.ofReal_ne_top)
  have hint_lin : ∀ {g : W × W → ℝ}, Integrable g π₁ → Integrable g π₂ →
      ∫ z, g z ∂π = s * ∫ z, g z ∂π₁ + t * ∫ z, g z ∂π₂ := fun {g} hg₁ hg₂ ↦ by
    dsimp [π]
    rw [integral_add_measure (hg₁.smul_measure ENNReal.ofReal_ne_top)
      (hg₂.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hs, ENNReal.toReal_ofReal ht, smul_eq_mul, smul_eq_mul]
  refine ⟨π, ⟨hπ_prob, hπ_snd, hπ_norm, hπ_f⟩, ?_⟩
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  funext k
  fin_cases k
  · simp only [Fin.isValue, Fin.zero_eta, WithLp.equiv_apply, PiLp.add_apply, PiLp.smul_apply,
      Matrix.cons_val_zero, smul_eq_mul, hint_lin hnorm₁ hnorm₂]
    calc
      s * (∫ z, ‖z.1 - z.2‖ ∂π₁ - r) + t * (∫ z, ‖z.1 - z.2‖ ∂π₂ - r) =
          (s * ∫ z, ‖z.1 - z.2‖ ∂π₁ + t * ∫ z, ‖z.1 - z.2‖ ∂π₂) - (s + t) * r := by ring
      _ = (s * ∫ z, ‖z.1 - z.2‖ ∂π₁ + t * ∫ z, ‖z.1 - z.2‖ ∂π₂) - r := by rw [hst, one_mul]
  · simp only [Fin.isValue, Fin.mk_one, WithLp.equiv_apply, PiLp.add_apply, PiLp.smul_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, hint_lin hf₁ hf₂]
    calc
      s * (∫ z, f z.1 ∂π₁ - V) + t * (∫ z, f z.1 ∂π₂ - V) =
          (s * ∫ z, f z.1 ∂π₁ + t * ∫ z, f z.1 ∂π₂) - (s + t) * V := by ring
      _ = (s * ∫ z, f z.1 ∂π₁ + t * ∫ z, f z.1 ∂π₂) - V := by rw [hst, one_mul]

private lemma exists_dual_multiplier_and_coupling_bound {P₀ : Measure W}
    (hP₀ : P₀ ∈ FiniteFirstMomentMeasures (W := W)) {r V : ℝ} (hr : 0 < r)
    {f : W → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f P₀)
    (hV_sup : ∀ P ∈ wassersteinBall P₀ r, erealExpectation P f ≤ (V : EReal)) :
    ∃ lam : ℝ, 0 ≤ lam ∧
      ∀ π : Measure (W × W), AdmCoupling P₀ f π →
        ∫ z, (f z.1 - lam * ‖z.1 - z.2‖) ∂π ≤ V - lam * r := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := dualitySepSet P₀ r V f
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {q : EuclideanSpace ℝ (Fin 2) | q.ofLp 0 < 0 ∧ 0 < q.ofLp 1}
  have hU_conv : Convex ℝ U := by
    rintro q₁ ⟨hq₁0, hq₁1⟩ q₂ ⟨hq₂0, hq₂1⟩ a b ha hb hab
    refine ⟨?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hab; subst hab; simpa using hq₂0
      · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha_pos hq₁0)
          (mul_nonpos_of_nonneg_of_nonpos hb hq₂0.le)
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hab; subst hab; simpa using hq₂1
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hq₁1)
          (mul_nonneg hb hq₂1.le)
  have hU_open : IsOpen U := by
    have h0 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp 0) :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp 1) :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact (isOpen_lt h0 continuous_const).inter (isOpen_lt continuous_const h1)
  have hdisj : Disjoint U K := by
    rw [Set.disjoint_left]
    rintro _ ⟨hu0, hu1⟩ ⟨π, hπ, rfl⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      sub_lt_zero, sub_pos] at hu0 hu1
    have hP_mem : π.map Prod.fst ∈ wassersteinBall P₀ r :=
      fst_mem_wassersteinBall_of_admCoupling hP₀ hπ hu0.le
    have hf_fst : Integrable f (π.map Prod.fst) :=
      (integrable_map_measure hf_meas.aestronglyMeasurable measurable_fst.aemeasurable).mpr hπ.2.2.2
    have hle := hV_sup (π.map Prod.fst) hP_mem
    rw [erealExpectation_eq_coe_integral hf_fst, EReal.coe_le_coe_iff,
      integral_map (f := f) measurable_fst.aemeasurable hf_meas.aestronglyMeasurable] at hle
    linarith
  obtain ⟨φ, c, hφU, hφK⟩ :=
    geometric_hahn_banach_open hU_conv hU_open (dualitySepSet_convex P₀ r V f) hdisj
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let a : ℝ := φ e0
  let b : ℝ := φ e1
  have hφ_eval : ∀ x y : ℝ, φ (WithLp.toLp 2 ![x, y]) = a * x + b * y := fun x y ↦ by
    have hvec : WithLp.toLp 2 ![x, y] = x • e0 + y • e1 := by
      apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
      funext k
      fin_cases k <;> simp [e0, e1]
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hU_ineq : ∀ {u v : ℝ}, u < 0 → 0 < v → a * u + b * v < c := fun {u v} hu hv ↦ by
    have hmem : WithLp.toLp 2 ![u, v] ∈ U := by
      simp [U, hu, hv]
    have h := hφU _ hmem
    rwa [hφ_eval] at h
  have hc_nonneg : 0 ≤ c := by
    refine neg_nonpos.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    have h1 := hU_ineq (u := -(ε / (|a| + |b| + 1))) (v := ε / (|a| + |b| + 1))
      (neg_lt_zero.mpr (div_pos hε (by positivity))) (div_pos hε (by positivity))
    have hbound : -ε ≤ a * (-(ε / (|a| + |b| + 1))) + b * (ε / (|a| + |b| + 1)) := by
      have hpos : 0 < |a| + |b| + 1 := by positivity
      have hdiv_nonneg : 0 ≤ ε / (|a| + |b| + 1) := div_nonneg hε.le hpos.le
      have hle1 : (a - b) * (ε / (|a| + |b| + 1)) ≤ (|a| + |b| + 1) * (ε / (|a| + |b| + 1)) := by
        refine mul_le_mul_of_nonneg_right ?_ hdiv_nonneg
        linarith [le_abs_self a, neg_le_abs b]
      rw [mul_div_cancel₀ _ hpos.ne'] at hle1
      linarith
    linarith
  have ha_nonneg : 0 ≤ a := by
    by_contra ha_neg
    push Not at ha_neg
    let M : ℝ := (|b - c| + 1) / (-a)
    have hM : 0 < M := div_pos (by positivity) (neg_pos.mpr ha_neg)
    have h1 := hU_ineq (u := -M) (v := 1) (neg_lt_zero.mpr hM) zero_lt_one
    have haM : (-a) * M = |b - c| + 1 := mul_div_cancel₀ _ (neg_pos.mpr ha_neg).ne'
    linarith [neg_le_abs (b - c)]
  have hb_nonpos : b ≤ 0 := by
    by_contra hb_pos
    push Not at hb_pos
    let M : ℝ := (|a + c| + 1) / b
    have hM : 0 < M := div_pos (by positivity) hb_pos
    have h1 := hU_ineq (u := -1) (v := M) (by linarith) hM
    have hbM : b * M = |a + c| + 1 := mul_div_cancel₀ _ hb_pos.ne'
    linarith [le_abs_self (a + c)]
  let diag : W → W × W := fun w ↦ (w, w)
  have hdiag_meas : Measurable diag := measurable_id.prodMk measurable_id
  let π₀ : Measure (W × W) := P₀.map diag
  have hπ₀_prob : IsProbabilityMeasure π₀ := by
    rcases hP₀ with ⟨hP₀_prob, _⟩
    exact (Measure.isProbabilityMeasure_map_iff hdiag_meas.aemeasurable).mpr hP₀_prob
  have hπ₀_snd : π₀.map Prod.snd = P₀ := by
    rw [Measure.map_map measurable_snd hdiag_meas]
    exact Measure.map_id
  have hπ₀_norm : Integrable (fun z : W × W ↦ ‖z.1 - z.2‖) π₀ := by
    refine (integrable_map_measure (continuous_fst.sub continuous_snd).norm.aestronglyMeasurable
      hdiag_meas.aemeasurable).mpr ?_
    simp [Function.comp_def, diag]
  have hπ₀_f : Integrable (fun z : W × W ↦ f z.1) π₀ := by
    refine (integrable_map_measure (hf_meas.comp measurable_fst).aestronglyMeasurable
      hdiag_meas.aemeasurable).mpr ?_
    simpa [Function.comp_def, diag] using hf_int
  have hnorm_π₀ : ∫ z, ‖z.1 - z.2‖ ∂π₀ = 0 := by
    dsimp [π₀]
    rw [integral_map (f := fun z : W × W ↦ ‖z.1 - z.2‖) hdiag_meas.aemeasurable
      (continuous_fst.sub continuous_snd).norm.aestronglyMeasurable]
    simp [diag]
  have hf_π₀ : ∫ z, f z.1 ∂π₀ = ∫ w, f w ∂P₀ := by
    dsimp [π₀]
    rw [integral_map (f := fun z : W × W ↦ f z.1) hdiag_meas.aemeasurable
      (hf_meas.comp measurable_fst).aestronglyMeasurable]
  have hge0 : 0 ≤ a * (-r) + b * (∫ w, f w ∂P₀ - V) := by
    have hge := hφK _ ⟨π₀, ⟨hπ₀_prob, hπ₀_snd, hπ₀_norm, hπ₀_f⟩, rfl⟩
    rw [hφ_eval, hnorm_π₀, zero_sub, hf_π₀] at hge
    exact hc_nonneg.trans hge
  have hb_neg : b < 0 := by
    refine lt_of_le_of_ne hb_nonpos fun hb0 ↦ ?_
    rw [hb0, zero_mul, add_zero] at hge0
    have ha0 : a = 0 := by nlinarith
    have hU0 := hU_ineq (u := -1) (v := 1) (by linarith) zero_lt_one
    rw [ha0, hb0, zero_mul, zero_mul, add_zero] at hU0
    have hK0 := hφK _ ⟨π₀, ⟨hπ₀_prob, hπ₀_snd, hπ₀_norm, hπ₀_f⟩, rfl⟩
    rw [hφ_eval, ha0, hb0, zero_mul, zero_mul, add_zero] at hK0
    linarith
  let lam : ℝ := a / (-b)
  have hlam : 0 ≤ lam := div_nonneg ha_nonneg (neg_pos.mpr hb_neg).le
  refine ⟨lam, hlam, fun π hπ ↦ ?_⟩
  have hge := hφK _ ⟨π, hπ, rfl⟩
  rw [hφ_eval] at hge
  have hge0' : 0 ≤ a * (∫ z, ‖z.1 - z.2‖ ∂π - r) + b * (∫ z, f z.1 ∂π - V) :=
    hc_nonneg.trans hge
  have hdiv := mul_nonneg (inv_nonneg.mpr (neg_pos.mpr hb_neg).le) hge0'
  have hb_ne : b ≠ 0 := hb_neg.ne
  have hrew : (-b)⁻¹ * (a * (∫ z, ‖z.1 - z.2‖ ∂π - r) + b * (∫ z, f z.1 ∂π - V)) =
      (V - lam * r) - ((∫ z, f z.1 ∂π) - lam * (∫ z, ‖z.1 - z.2‖ ∂π)) := by
    dsimp [lam]
    field_simp
    ring
  rw [hrew, sub_nonneg] at hdiv
  rw [integral_sub hπ.2.2.2 (hπ.2.2.1.const_mul lam), integral_const_mul]
  exact hdiv

private lemma integrable_norm_sub_id_of_bdd {P₀ : Measure W} [IsProbabilityMeasure P₀]
    {ψ : W → W} (hψ_meas : Measurable ψ) (hψ_bdd : ∃ C : ℝ, ∀ w : W, ‖ψ w - w‖ ≤ C) :
    Integrable (fun w : W ↦ ‖ψ w - w‖) P₀ := by
  obtain ⟨C, hC⟩ := hψ_bdd
  refine (integrable_const C).mono'
    (continuous_norm.measurable.comp (hψ_meas.sub measurable_id)).aestronglyMeasurable ?_
  filter_upwards with w
  change |‖ψ w - w‖| ≤ C
  rw [abs_of_nonneg (norm_nonneg _)]
  exact hC w

private lemma integral_sub_mul_norm_le_of_coupling_bound {P₀ : Measure W} {r V lam : ℝ}
    {f : W → ℝ} (hf_meas : Measurable f)
    (hcoup : ∀ π : Measure (W × W), AdmCoupling P₀ f π →
      ∫ z, (f z.1 - lam * ‖z.1 - z.2‖) ∂π ≤ V - lam * r)
    {ψ : W → W} (hψ_meas : Measurable ψ) (hψ_bdd : ∃ C : ℝ, ∀ w : W, ‖ψ w - w‖ ≤ C)
    (hψ_int : Integrable (fun w : W ↦ f (ψ w)) P₀) [IsProbabilityMeasure P₀] :
    ∫ w, (f (ψ w) - lam * ‖ψ w - w‖) ∂P₀ ≤ V - lam * r := by
  let g : W → W × W := fun w ↦ (ψ w, w)
  have hg_meas : Measurable g := hψ_meas.prodMk measurable_id
  let π : Measure (W × W) := P₀.map g
  have hπ_prob : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff hg_meas.aemeasurable).mpr ‹_›
  have hπ_snd : π.map Prod.snd = P₀ := by
    rw [Measure.map_map measurable_snd hg_meas]
    exact Measure.map_id
  have hπ_norm : Integrable (fun z : W × W ↦ ‖z.1 - z.2‖) π :=
    (integrable_map_measure (continuous_fst.sub continuous_snd).norm.aestronglyMeasurable
      hg_meas.aemeasurable).mpr (integrable_norm_sub_id_of_bdd hψ_meas hψ_bdd)
  have hπ_f : Integrable (fun z : W × W ↦ f z.1) π :=
    (integrable_map_measure (hf_meas.comp measurable_fst).aestronglyMeasurable
      hg_meas.aemeasurable).mpr hψ_int
  have hobj_meas : AEStronglyMeasurable (fun z : W × W ↦ f z.1 - lam * ‖z.1 - z.2‖) π :=
    ((hf_meas.comp measurable_fst).sub
      (measurable_const.mul
        (continuous_fst.sub continuous_snd).norm.measurable)).aestronglyMeasurable
  have hmap_int : ∫ z, (f z.1 - lam * ‖z.1 - z.2‖) ∂π =
      ∫ w, (f (ψ w) - lam * ‖ψ w - w‖) ∂P₀ := by
    dsimp [π]
    rw [integral_map (f := fun z : W × W ↦ f z.1 - lam * ‖z.1 - z.2‖)
      hg_meas.aemeasurable hobj_meas]
  rw [← hmap_int]
  exact hcoup π ⟨hπ_prob, hπ_snd, hπ_norm, hπ_f⟩

private lemma exists_linear_upper_bound_of_test_bound {P₀ : Measure W} [IsProbabilityMeasure P₀]
    {r V lam : ℝ} (hlam : 0 ≤ lam) {f : W → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f P₀)
    (htest : ∀ ψ : W → W, Measurable ψ → (∃ C : ℝ, ∀ w : W, ‖ψ w - w‖ ≤ C) →
      Integrable (fun w : W ↦ f (ψ w)) P₀ →
      ∫ w, (f (ψ w) - lam * ‖ψ w - w‖) ∂P₀ ≤ V - lam * r) :
    ∃ C₁ : ℝ, ∀ z₀ : W, f z₀ ≤ C₁ + lam * ‖z₀‖ := by
  classical
  have huniv : (⋃ n : ℕ, Metric.closedBall (0 : W) (n : ℝ)) = Set.univ := by
    ext w
    simp only [Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right, Set.mem_univ, iff_true]
    exact ⟨⌈‖w‖⌉₊, Nat.le_ceil ‖w‖⟩
  have hex : ∃ R₀ : ℕ, P₀ (Metric.closedBall (0 : W) (R₀ : ℝ)) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : P₀ (⋃ n : ℕ, Metric.closedBall (0 : W) (n : ℝ)) = 0 :=
      measure_iUnion_null hall
    rw [huniv, measure_univ] at h0
    exact one_ne_zero h0
  obtain ⟨R₀, hR₀⟩ := hex
  let B₀ : Set W := Metric.closedBall (0 : W) (R₀ : ℝ)
  have hB₀_meas : MeasurableSet B₀ := measurableSet_closedBall
  have hB₀_pos : 0 < P₀.real B₀ := ENNReal.toReal_pos hR₀ (measure_ne_top P₀ B₀)
  let C₁ : ℝ := (V - lam * r - ∫ w in B₀ᶜ, f w ∂P₀) / P₀.real B₀ + lam * (R₀ : ℝ)
  refine ⟨C₁, fun z₀ ↦ ?_⟩
  let ψ : W → W := fun w ↦ if w ∈ B₀ then z₀ else w
  have hψ_meas : Measurable ψ :=
    Measurable.ite hB₀_meas measurable_const measurable_id
  have hψ_bdd : ∃ C : ℝ, ∀ w : W, ‖ψ w - w‖ ≤ C := by
    refine ⟨‖z₀‖ + (R₀ : ℝ), fun w ↦ ?_⟩
    dsimp [ψ]
    split_ifs with hw
    · simp only [B₀, Metric.mem_closedBall, dist_zero_right] at hw
      calc
        ‖z₀ - w‖ ≤ ‖z₀‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ ‖z₀‖ + (R₀ : ℝ) := add_le_add_right hw _
    · simp only [sub_self, norm_zero]
      positivity
  have hψ_int : Integrable (fun w : W ↦ f (ψ w)) P₀ := by
    refine ((integrable_const |f z₀|).add hf_int.norm).mono'
      (hf_meas.comp hψ_meas).aestronglyMeasurable ?_
    filter_upwards with w
    change |f (ψ w)| ≤ |f z₀| + ‖f w‖
    dsimp [ψ]
    split_ifs
    · exact le_add_of_nonneg_right (norm_nonneg (f w))
    · exact le_add_of_nonneg_left (abs_nonneg (f z₀))
  have hint_le := htest ψ hψ_meas hψ_bdd hψ_int
  have hint_obj : Integrable (fun w : W ↦ f (ψ w) - lam * ‖ψ w - w‖) P₀ :=
    hψ_int.sub ((integrable_norm_sub_id_of_bdd hψ_meas hψ_bdd).const_mul lam)
  rw [← integral_add_compl hB₀_meas hint_obj] at hint_le
  have hcompl_eq : ∫ w in B₀ᶜ, (f (ψ w) - lam * ‖ψ w - w‖) ∂P₀ = ∫ w in B₀ᶜ, f w ∂P₀ := by
    refine setIntegral_congr_fun hB₀_meas.compl fun w hw ↦ ?_
    have hψw : ψ w = w := ite_eq_right_iff.mpr fun h ↦ absurd h hw
    simp only [hψw, sub_self, norm_zero, mul_zero, sub_zero]
  have hball_ge : P₀.real B₀ * (f z₀ - lam * (‖z₀‖ + (R₀ : ℝ))) ≤
      ∫ w in B₀, (f (ψ w) - lam * ‖ψ w - w‖) ∂P₀ := by
    have hconst : ∫ _w in B₀, (f z₀ - lam * (‖z₀‖ + (R₀ : ℝ))) ∂P₀ =
        P₀.real B₀ * (f z₀ - lam * (‖z₀‖ + (R₀ : ℝ))) := by
      rw [setIntegral_const, smul_eq_mul]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (measure_ne_top P₀ B₀))
      hint_obj.integrableOn hB₀_meas fun w hw ↦ ?_
    have hw_norm : ‖w‖ ≤ (R₀ : ℝ) := by simpa [B₀, Metric.mem_closedBall] using hw
    have hdist : ‖z₀ - w‖ ≤ ‖z₀‖ + (R₀ : ℝ) :=
      (norm_sub_le z₀ w).trans (add_le_add_right hw_norm _)
    have hmul : lam * ‖z₀ - w‖ ≤ lam * (‖z₀‖ + (R₀ : ℝ)) :=
      mul_le_mul_of_nonneg_left hdist hlam
    simp only [ψ, hw, ↓reduceIte]
    linarith
  have hdiv : f z₀ - lam * (‖z₀‖ + (R₀ : ℝ)) ≤
      (V - lam * r - ∫ w in B₀ᶜ, f w ∂P₀) / P₀.real B₀ :=
    (le_div_iff₀ hB₀_pos).mpr (by linarith [hcompl_eq, hball_ge, hint_le])
  dsimp [C₁]
  linarith

omit [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
private lemma dualInner_eq_coe_toReal_of_linear_bound {f : W → ℝ} {lam C₁ : ℝ}
    (hlam : 0 ≤ lam) (hbdd : ∀ z : W, f z ≤ C₁ + lam * ‖z‖) (w : W) :
    dualInner f lam w = (((dualInner f lam w).toReal : ℝ) : EReal) ∧
      f w ≤ (dualInner f lam w).toReal ∧
      (dualInner f lam w).toReal ≤ C₁ + lam * ‖w‖ := by
  have hupper : dualInner f lam w ≤ ((C₁ + lam * ‖w‖ : ℝ) : EReal) := by
    rw [dualInner_def]
    refine iSup_le fun z ↦ EReal.coe_le_coe_iff.mpr ?_
    have h1 := hbdd z
    have h2 : ‖z‖ - ‖w‖ ≤ ‖z - w‖ := norm_sub_norm_le z w
    have h3 : lam * (‖z‖ - ‖w‖) ≤ lam * ‖z - w‖ := mul_le_mul_of_nonneg_left h2 hlam
    linarith
  have hlower := coe_le_dualInner f lam w
  have htop : dualInner f lam w ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hupper (EReal.coe_lt_top _))
  have hbot : dualInner f lam w ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hlower)
  have hcoe : dualInner f lam w = (((dualInner f lam w).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal htop hbot).symm
  rw [hcoe, EReal.coe_le_coe_iff] at hlower hupper
  exact ⟨hcoe, hlower, hupper⟩

omit [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
private lemma dualInner_toReal_le_add_mul_norm {f : W → ℝ} {lam C₁ : ℝ}
    (hlam : 0 ≤ lam) (hbdd : ∀ z : W, f z ≤ C₁ + lam * ‖z‖) (w₁ w₂ : W) :
    (dualInner f lam w₁).toReal ≤ (dualInner f lam w₂).toReal + lam * ‖w₁ - w₂‖ := by
  have h1 := (dualInner_eq_coe_toReal_of_linear_bound hlam hbdd w₁).1
  have h2 := (dualInner_eq_coe_toReal_of_linear_bound hlam hbdd w₂).1
  have hsup : dualInner f lam w₁ ≤ dualInner f lam w₂ + ((lam * ‖w₁ - w₂‖ : ℝ) : EReal) := by
    rw [dualInner_def]
    refine iSup_le fun z ↦ ?_
    have hpt : ((f z - lam * ‖z - w₁‖ : ℝ) : EReal) ≤
        ((f z - lam * ‖z - w₂‖ : ℝ) : EReal) + ((lam * ‖w₁ - w₂‖ : ℝ) : EReal) := by
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      have htri : ‖z - w₂‖ ≤ ‖z - w₁‖ + ‖w₁ - w₂‖ := by
        simpa using norm_add_le (z - w₁) (w₁ - w₂)
      have hmul : lam * ‖z - w₂‖ ≤ lam * (‖z - w₁‖ + ‖w₁ - w₂‖) :=
        mul_le_mul_of_nonneg_left htri hlam
      linarith
    exact hpt.trans (add_le_add_left
      (le_iSup (fun u : W ↦ ((f u - lam * ‖u - w₂‖ : ℝ) : EReal)) z) _)
  rw [h1, h2, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsup
  exact hsup

private noncomputable def greedyListSelector (f : W → ℝ) (lam : ℝ) : List W → W → W
  | [], w => w
  | z :: zs, w =>
    let acc := greedyListSelector f lam zs w
    if f acc - lam * ‖acc - w‖ < f z - lam * ‖z - w‖ then z else acc

private lemma measurable_greedyListSelector {f : W → ℝ} (hf_meas : Measurable f) (lam : ℝ)
    (l : List W) :
    Measurable (greedyListSelector f lam l) := by
  induction l with
  | nil => exact measurable_id
  | cons z zs ih =>
    dsimp [greedyListSelector]
    have hleft : Measurable (fun w : W ↦ f (greedyListSelector f lam zs w) -
        lam * ‖greedyListSelector f lam zs w - w‖) :=
      (hf_meas.comp ih).sub
        (measurable_const.mul (continuous_norm.measurable.comp (ih.sub measurable_id)))
    have hright : Measurable (fun w : W ↦ f z - lam * ‖z - w‖) :=
      measurable_const.sub
        (measurable_const.mul
          (continuous_norm.measurable.comp ((measurable_const (a := z)).sub measurable_id)))
    exact Measurable.ite (measurableSet_lt hleft hright) measurable_const ih

omit [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
private lemma greedyListSelector_mem (f : W → ℝ) (lam : ℝ) (l : List W) (w : W) :
    greedyListSelector f lam l w = w ∨ greedyListSelector f lam l w ∈ l := by
  induction l with
  | nil => exact Or.inl rfl
  | cons z zs ih =>
    dsimp [greedyListSelector]
    split_ifs
    · exact Or.inr (List.mem_cons_self ..)
    · rcases ih with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem z h)

omit [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
private lemma le_greedyListSelector_of_mem (f : W → ℝ) (lam : ℝ) (l : List W) (w : W)
    {z : W} (hz : z ∈ l) :
    f z - lam * ‖z - w‖ ≤
      f (greedyListSelector f lam l w) - lam * ‖greedyListSelector f lam l w - w‖ := by
  induction l with
  | nil => cases hz
  | cons u us ih =>
    dsimp [greedyListSelector]
    rcases List.mem_cons.mp hz with rfl | hz_us
    · split_ifs with hlt
      · exact le_rfl
      · exact not_lt.mp hlt
    · split_ifs with hlt
      · exact (ih hz_us).trans hlt.le
      · exact ih hz_us

private lemma integral_dualInner_toReal_le_of_test_bound {P₀ : Measure W}
    (hP₀ : P₀ ∈ FiniteFirstMomentMeasures (W := W)) {r V lam : ℝ} (hlam : 0 ≤ lam)
    {f : W → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f P₀)
    (htest : ∀ ψ : W → W, Measurable ψ → (∃ C : ℝ, ∀ w : W, ‖ψ w - w‖ ≤ C) →
      Integrable (fun w : W ↦ f (ψ w)) P₀ →
      ∫ w, (f (ψ w) - lam * ‖ψ w - w‖) ∂P₀ ≤ V - lam * r) :
    (∀ w : W, dualInner f lam w < ⊤) ∧
      Integrable (fun w : W ↦ (dualInner f lam w).toReal) P₀ ∧
      ∫ w, (dualInner f lam w).toReal ∂P₀ ≤ V - lam * r := by
  classical
  rcases hP₀ with ⟨hP₀_prob, hP₀_mom⟩
  obtain ⟨C₁, hbdd⟩ := exists_linear_upper_bound_of_test_bound hlam hf_meas hf_int htest
  have hfin : ∀ w : W, dualInner f lam w < ⊤ := fun w ↦ by
    rw [(dualInner_eq_coe_toReal_of_linear_bound hlam hbdd w).1]
    exact EReal.coe_lt_top _
  have hnorm_int : Integrable (fun w : W ↦ ‖w‖) P₀ := (hP₀_mom.memLp_id.integrable le_rfl).norm
  have hg_meas : Measurable (fun w ↦ (dualInner f lam w).toReal) :=
    measurable_ereal_toReal.comp (measurable_dualInner f lam)
  have hg_int : Integrable (fun w ↦ (dualInner f lam w).toReal) P₀ := by
    refine ((hf_int.norm.add (integrable_const |C₁|)).add (hnorm_int.const_mul lam)).mono'
      hg_meas.aestronglyMeasurable ?_
    filter_upwards with w
    rcases dualInner_eq_coe_toReal_of_linear_bound hlam hbdd w with ⟨_, hlow, hup⟩
    have hfw : ‖f w‖ = |f w| := Real.norm_eq_abs (f w)
    have h1 := neg_abs_le (f w)
    have h2 := neg_abs_le C₁
    have h3 := le_abs_self (f w)
    have h4 := le_abs_self C₁
    have h5 : 0 ≤ lam * ‖w‖ := mul_nonneg hlam (norm_nonneg w)
    change |(dualInner f lam w).toReal| ≤ ‖f w‖ + |C₁| + lam * ‖w‖
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith
    · linarith
  have hball_bound : ∀ (R : ℕ) (δ : ℝ), 0 < δ →
      (∫ w in Metric.closedBall (0 : W) (R : ℝ), (dualInner f lam w).toReal ∂P₀) +
        (∫ w in (Metric.closedBall (0 : W) (R : ℝ))ᶜ, f w ∂P₀) ≤
          V - lam * r + (1 + 2 * lam) * δ := by
    intro R δ hδ
    let B : Set W := Metric.closedBall (0 : W) (R : ℝ)
    have hB_meas : MeasurableSet B := measurableSet_closedBall
    have hB_tb : TotallyBounded B := (isCompact_closedBall (0 : W) (R : ℝ)).totallyBounded
    obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hB_tb δ hδ
    let T : Finset W := ht_fin.toFinset
    have hnear : ∀ y : W, ∃ z : W,
        (dualInner f lam y).toReal - δ < f z - lam * ‖z - y‖ := fun y ↦ by
      have hself : (((dualInner f lam y).toReal : ℝ) : EReal) = dualInner f lam y :=
        (dualInner_eq_coe_toReal_of_linear_bound hlam hbdd y).1.symm
      have hlt : (((dualInner f lam y).toReal - δ : ℝ) : EReal) < dualInner f lam y := by
        conv_rhs => rw [← hself]
        rw [EReal.coe_lt_coe_iff]
        linarith
      rw [dualInner_def, lt_iSup_iff] at hlt
      obtain ⟨z, hz⟩ := hlt
      exact ⟨z, EReal.coe_lt_coe_iff.mp hz⟩
    choose zOf hzOf using hnear
    let cand : List W := (T.image zOf).toList
    let ψ : W → W := fun w ↦ if w ∈ B then greedyListSelector f lam cand w else w
    have hψ_meas : Measurable ψ :=
      Measurable.ite hB_meas (measurable_greedyListSelector hf_meas lam cand) (fun ⦃_⦄ h ↦ h)
    have hψ_bdd : ∃ C : ℝ, ∀ w : W, ‖ψ w - w‖ ≤ C := by
      refine ⟨2 * (R : ℝ) + ∑ z ∈ T.image zOf, ‖z‖, fun w ↦ ?_⟩
      dsimp [ψ]
      split_ifs with hw
      · have hw_norm : ‖w‖ ≤ (R : ℝ) := by simpa [B, Metric.mem_closedBall] using hw
        have hmem := greedyListSelector_mem f lam cand w
        have hsum_nonneg : 0 ≤ ∑ z ∈ T.image zOf, ‖z‖ :=
          Finset.sum_nonneg fun z _ ↦ norm_nonneg z
        have hcand_norm : ‖greedyListSelector f lam cand w‖ ≤
            (R : ℝ) + ∑ z ∈ T.image zOf, ‖z‖ := by
          rcases hmem with heq | hmem_list
          · rw [heq]
            linarith
          · have hmem_fin : greedyListSelector f lam cand w ∈ T.image zOf :=
              Finset.mem_toList.mp hmem_list
            have hle_sum : ‖greedyListSelector f lam cand w‖ ≤ ∑ z ∈ T.image zOf, ‖z‖ :=
              Finset.single_le_sum (f := fun z ↦ ‖z‖) (fun z _ ↦ norm_nonneg z) hmem_fin
            linarith
        calc
          ‖greedyListSelector f lam cand w - w‖ ≤
              ‖greedyListSelector f lam cand w‖ + ‖w‖ := norm_sub_le _ _
          _ ≤ ((R : ℝ) + ∑ z ∈ T.image zOf, ‖z‖) + (R : ℝ) := add_le_add hcand_norm hw_norm
          _ = 2 * (R : ℝ) + ∑ z ∈ T.image zOf, ‖z‖ := by ring
      · simp only [sub_self, norm_zero]
        have hsum_nonneg : 0 ≤ ∑ z ∈ T.image zOf, ‖z‖ :=
          Finset.sum_nonneg fun z _ ↦ norm_nonneg z
        positivity
    have hψ_int : Integrable (fun w : W ↦ f (ψ w)) P₀ := by
      refine (hf_int.norm.add (integrable_const (∑ z ∈ T.image zOf, |f z|))).mono'
        (hf_meas.comp hψ_meas).aestronglyMeasurable ?_
      filter_upwards with w
      have hfw : ‖f w‖ = |f w| := Real.norm_eq_abs (f w)
      have hsum_nonneg : 0 ≤ ∑ z ∈ T.image zOf, |f z| :=
        Finset.sum_nonneg fun z _ ↦ abs_nonneg (f z)
      change |f (ψ w)| ≤ ‖f w‖ + ∑ z ∈ T.image zOf, |f z|
      dsimp [ψ]
      split_ifs with hw
      · rcases greedyListSelector_mem f lam cand w with heq | hmem_list
        · rw [heq]
          linarith
        · have hmem_fin : greedyListSelector f lam cand w ∈ T.image zOf :=
            Finset.mem_toList.mp hmem_list
          have hle_sum : |f (greedyListSelector f lam cand w)| ≤ ∑ z ∈ T.image zOf, |f z| :=
            Finset.single_le_sum (f := fun z ↦ |f z|) (fun z _ ↦ abs_nonneg _) hmem_fin
          linarith [norm_nonneg (f w)]
      · linarith
    have hint_le := htest ψ hψ_meas hψ_bdd hψ_int
    have hint_obj : Integrable (fun w : W ↦ f (ψ w) - lam * ‖ψ w - w‖) P₀ :=
      hψ_int.sub ((integrable_norm_sub_id_of_bdd hψ_meas hψ_bdd).const_mul lam)
    rw [← integral_add_compl hB_meas hint_obj] at hint_le
    have hcompl_eq : ∫ w in Bᶜ, (f (ψ w) - lam * ‖ψ w - w‖) ∂P₀ = ∫ w in Bᶜ, f w ∂P₀ := by
      refine setIntegral_congr_fun hB_meas.compl fun w hw ↦ ?_
      have hψw : ψ w = w := ite_eq_right_iff.mpr fun h ↦ absurd h hw
      simp only [hψw, sub_self, norm_zero, mul_zero, sub_zero]
    have hball_ge : (∫ w in B, (dualInner f lam w).toReal ∂P₀) - (1 + 2 * lam) * δ ≤
        ∫ w in B, (f (ψ w) - lam * ‖ψ w - w‖) ∂P₀ := by
      have hpt_ball : ∀ w ∈ B,
          (dualInner f lam w).toReal - (1 + 2 * lam) * δ ≤ f (ψ w) - lam * ‖ψ w - w‖ := by
        intro w hw
        have hw_cov := ht_cov hw
        simp only [Set.mem_iUnion, Metric.mem_ball] at hw_cov
        obtain ⟨y, hy_t, hy_dist⟩ := hw_cov
        have hy_T : y ∈ T := ht_fin.mem_toFinset.mpr hy_t
        have hz_cand : zOf y ∈ cand := Finset.mem_toList.mpr (Finset.mem_image_of_mem zOf hy_T)
        have hgreedy := le_greedyListSelector_of_mem f lam cand w hz_cand
        have hlip := dualInner_toReal_le_add_mul_norm hlam hbdd w y
        have hwy : ‖w - y‖ ≤ δ := by
          rw [← dist_eq_norm]
          exact hy_dist.le
        have hzy : ‖zOf y - w‖ ≤ ‖zOf y - y‖ + ‖w - y‖ := by
          have htri : ‖(zOf y - y) + (y - w)‖ ≤ ‖zOf y - y‖ + ‖y - w‖ :=
            norm_add_le (zOf y - y) (y - w)
          have heq1 : (zOf y - y) + (y - w) = zOf y - w := by abel
          rw [heq1, norm_sub_rev y w] at htri
          exact htri
        have hmul1 : lam * ‖w - y‖ ≤ lam * δ := mul_le_mul_of_nonneg_left hwy hlam
        have hmul2 : lam * ‖zOf y - w‖ ≤ lam * ‖zOf y - y‖ + lam * δ := by
          have h1 : lam * ‖zOf y - w‖ ≤ lam * (‖zOf y - y‖ + δ) :=
            mul_le_mul_of_nonneg_left (hzy.trans (add_le_add_right hwy _)) hlam
          linarith
        have hnear_y := hzOf y
        simp only [ψ, hw, ↓reduceIte]
        calc
          (dualInner f lam w).toReal - (1 + 2 * lam) * δ
            ≤ ((dualInner f lam y).toReal + lam * ‖w - y‖) - (1 + 2 * lam) * δ := by
              linarith [hlip]
          _ ≤ ((dualInner f lam y).toReal + lam * δ) - (1 + 2 * lam) * δ := by
              linarith [hmul1]
          _ = ((dualInner f lam y).toReal - δ) - lam * δ := by ring
          _ ≤ (f (zOf y) - lam * ‖zOf y - y‖) - lam * δ := by
              linarith [hnear_y]
          _ ≤ f (zOf y) - lam * ‖zOf y - w‖ := by
              linarith [hmul2]
          _ ≤ f (greedyListSelector f lam cand w) - lam * ‖greedyListSelector f lam cand w - w‖ :=
              hgreedy
      have hsub_int :
          (∫ w in B, ((dualInner f lam w).toReal - (1 + 2 * lam) * δ) ∂P₀) =
            (∫ w in B, (dualInner f lam w).toReal ∂P₀) -
              (∫ _w in B, (1 + 2 * lam) * δ ∂P₀) :=
        integral_sub hg_int.integrableOn (integrableOn_const (measure_ne_top P₀ B))
      have hconst_int : (∫ _w in B, (1 + 2 * lam) * δ ∂P₀) = P₀.real B * ((1 + 2 * lam) * δ) := by
        rw [setIntegral_const, smul_eq_mul]
      have hmono := setIntegral_mono_on
        (hg_int.integrableOn.sub (integrableOn_const (measure_ne_top P₀ B)))
        hint_obj.integrableOn hB_meas hpt_ball
      change (∫ w in B, ((dualInner f lam w).toReal - (1 + 2 * lam) * δ) ∂P₀) ≤
        ∫ w in B, (f (ψ w) - lam * ‖ψ w - w‖) ∂P₀ at hmono
      have hprob_le : P₀.real B ≤ 1 := by
        have h1 : P₀ B ≤ ENNReal.ofReal 1 := by
          rw [ENNReal.ofReal_one, ← measure_univ (μ := P₀)]
          exact measure_mono (Set.subset_univ B)
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one h1
      have hmul_prob : P₀.real B * ((1 + 2 * lam) * δ) ≤ 1 * ((1 + 2 * lam) * δ) :=
        mul_le_mul_of_nonneg_right hprob_le (by positivity)
      linarith [hsub_int, hconst_int, hmono, hmul_prob]
    linarith
  have hball_lim : ∀ R : ℕ,
      (∫ w in Metric.closedBall (0 : W) (R : ℝ), (dualInner f lam w).toReal ∂P₀) +
        (∫ w in (Metric.closedBall (0 : W) (R : ℝ))ᶜ, f w ∂P₀) ≤ V - lam * r := fun R ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hpos : 0 < 1 + 2 * lam := by positivity
    have hδ : 0 < ε / (1 + 2 * lam) := div_pos hε hpos
    have hb := hball_bound R (ε / (1 + 2 * lam)) hδ
    have hmul : (1 + 2 * lam) * (ε / (1 + 2 * lam)) = ε := mul_div_cancel₀ ε hpos.ne'
    linarith
  let g : W → ℝ := fun w ↦ (dualInner f lam w).toReal
  have htend1 : Tendsto
      (fun R : ℕ ↦ ∫ w in Metric.closedBall (0 : W) (R : ℝ), g w ∂P₀)
      atTop (𝓝 (∫ w, g w ∂P₀)) := by
    have heq : (fun R : ℕ ↦ ∫ w in Metric.closedBall (0 : W) (R : ℝ), g w ∂P₀) =
        fun R : ℕ ↦ ∫ w, (Metric.closedBall (0 : W) (R : ℝ)).indicator g w ∂P₀ := by
      ext R
      rw [integral_indicator measurableSet_closedBall]
    rw [heq]
    refine tendsto_integral_filter_of_dominated_convergence (fun w ↦ ‖g w‖)
      (Eventually.of_forall fun R ↦ hg_int.aestronglyMeasurable.indicator measurableSet_closedBall)
      (Eventually.of_forall fun R ↦ Eventually.of_forall fun w ↦ ?_)
      hg_int.norm (Eventually.of_forall fun w ↦ ?_)
    · exact norm_indicator_le_norm_self g w
    · refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [eventually_ge_atTop ⌈‖w‖⌉₊] with R hR
      have hw_mem : w ∈ Metric.closedBall (0 : W) (R : ℝ) := by
        simp only [Metric.mem_closedBall, dist_zero_right]
        exact (Nat.le_ceil ‖w‖).trans (Nat.cast_le.mpr hR)
      exact Set.indicator_of_mem hw_mem g
  have htend2 : Tendsto
      (fun R : ℕ ↦ ∫ w in (Metric.closedBall (0 : W) (R : ℝ))ᶜ, f w ∂P₀)
      atTop (𝓝 0) := by
    have heq : (fun R : ℕ ↦ ∫ w in (Metric.closedBall (0 : W) (R : ℝ))ᶜ, f w ∂P₀) =
        fun R : ℕ ↦ ∫ w, ((Metric.closedBall (0 : W) (R : ℝ))ᶜ).indicator f w ∂P₀ := by
      ext R
      rw [integral_indicator measurableSet_closedBall.compl]
    rw [heq, ← integral_zero W ℝ (μ := P₀)]
    refine tendsto_integral_filter_of_dominated_convergence (fun w ↦ ‖f w‖)
      (Eventually.of_forall fun R ↦
        hf_int.aestronglyMeasurable.indicator measurableSet_closedBall.compl)
      (Eventually.of_forall fun R ↦ Eventually.of_forall fun w ↦ ?_)
      hf_int.norm (Eventually.of_forall fun w ↦ ?_)
    · exact norm_indicator_le_norm_self f w
    · refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [eventually_ge_atTop ⌈‖w‖⌉₊] with R hR
      have hw_mem : w ∈ Metric.closedBall (0 : W) (R : ℝ) := by
        simp only [Metric.mem_closedBall, dist_zero_right]
        exact (Nat.le_ceil ‖w‖).trans (Nat.cast_le.mpr hR)
      exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hw_mem) f
  have htend_sum := htend1.add htend2
  rw [add_zero] at htend_sum
  exact ⟨hfin, hg_int, le_of_tendsto' htend_sum hball_lim⟩

/-- **Strong Duality for Type-1 Wasserstein Ambiguity Balls** (`formulation.tex`, Section 2.1,
Theorem 1 `thm:strong_duality`, Eq. 6 `eq:strong_duality`): for any radius `r > 0`, any
nominal distribution `P₀ ∈ FiniteFirstMomentMeasures (W := W)`, and any Borel-measurable
`P₀`-integrable function `f : W → ℝ`,
`sup_{P ∈ 𝒫} 𝔼_P[f] = inf_{λ ≥ 0} 𝔼_{P₀}[sup_{z ∈ W} { f(z) + λ (r - ‖z - w‖) }]`. -/
theorem strong_duality {P₀ : Measure W} (hP₀ : P₀ ∈ FiniteFirstMomentMeasures (W := W))
    {r : ℝ} (hr : 0 < r) {f : W → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f P₀) :
    (⨆ P ∈ wassersteinBall P₀ r, erealExpectation P f) =
      ⨅ (lam : ℝ) (_ : 0 ≤ lam), wassersteinDualValue P₀ r f lam := by
  refine le_antisymm
    (iSup_erealExpectation_le_iInf_wassersteinDualValue hr.le hf_meas hf_int) ?_
  set V_prim : EReal := ⨆ P ∈ wassersteinBall P₀ r, erealExpectation P f
  rcases eq_top_or_lt_top V_prim with htop | hlt_top
  · rw [htop]
    exact le_top
  have hP₀_mem : P₀ ∈ wassersteinBall P₀ r := self_mem_wassersteinBall hP₀ r
  have hP₀_le : ((∫ w, f w ∂P₀ : ℝ) : EReal) ≤ V_prim := by
    rw [← erealExpectation_eq_coe_integral hf_int]
    exact le_iSup₂_of_le P₀ hP₀_mem le_rfl
  have hbot : V_prim ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hP₀_le)
  set V : ℝ := V_prim.toReal
  have hV_eq : V_prim = (V : EReal) := (EReal.coe_toReal hlt_top.ne hbot).symm
  have hV_sup : ∀ P ∈ wassersteinBall P₀ r, erealExpectation P f ≤ (V : EReal) := fun P hP ↦ by
    rw [← hV_eq]
    exact le_iSup₂_of_le P hP le_rfl
  obtain ⟨lam, hlam, hcoup⟩ :=
    exists_dual_multiplier_and_coupling_bound hP₀ hr hf_meas hf_int hV_sup
  rcases hP₀ with ⟨hP₀_prob, hP₀_mom⟩
  have htest : ∀ ψ : W → W, Measurable ψ → (∃ C : ℝ, ∀ w : W, ‖ψ w - w‖ ≤ C) →
      Integrable (fun w : W ↦ f (ψ w)) P₀ →
      ∫ w, (f (ψ w) - lam * ‖ψ w - w‖) ∂P₀ ≤ V - lam * r :=
    fun ψ hψ_meas hψ_bdd hψ_int ↦
      integral_sub_mul_norm_le_of_coupling_bound hf_meas hcoup hψ_meas hψ_bdd hψ_int
  obtain ⟨hfin, hg_int, hdual_le⟩ :=
    integral_dualInner_toReal_le_of_test_bound ⟨hP₀_prob, hP₀_mom⟩ hlam hf_meas hf_int htest
  refine iInf₂_le_of_le lam hlam ?_
  rw [wassersteinDualValue_eq_coe_add_integral r lam hfin hg_int, hV_eq, EReal.coe_le_coe_iff,
    add_comm]
  exact (add_le_add_left hdual_le (lam * r)).trans_eq (sub_add_cancel V (lam * r))

/-! ### Non-vacuity witness on `ℝ` -/

/-- Non-vacuity witness on `ℝ`: for `P₀ = Measure.dirac 0`, `r = 1`, and `f = id`, both the
primal worst-case expectation and the Lagrangian dual infimum equal `(1 : EReal)`. -/
theorem strong_duality_dirac_zero_id :
    (⨆ P ∈ wassersteinBall (Measure.dirac (0 : ℝ)) 1, erealExpectation P id) = (1 : EReal) ∧
      (⨅ (lam : ℝ) (_ : 0 ≤ lam), wassersteinDualValue (Measure.dirac (0 : ℝ)) 1 id lam) =
        (1 : EReal) := by
  have hP₀ : (Measure.dirac (0 : ℝ)) ∈ FiniteFirstMomentMeasures (W := ℝ) :=
    mem_finiteFirstMomentMeasures_iff.mpr ⟨inferInstance, TauCeti.hasFiniteMoment_dirac 1 0⟩
  have hsd := strong_duality hP₀ zero_lt_one measurable_id (integrable_dirac (by simp))
  have hprim : (⨆ P ∈ wassersteinBall (Measure.dirac (0 : ℝ)) 1, erealExpectation P id) =
      (1 : EReal) := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun P hP ↦ ?_
      rcases mem_wassersteinBall_iff.mp hP with ⟨hP_prob, hP_mom, hP_dist⟩
      have hid_int : Integrable (id : ℝ → ℝ) P := hP_mom.memLp_id.integrable le_rfl
      rw [erealExpectation_eq_coe_integral hid_int]
      change ((∫ w : ℝ, id w ∂P : ℝ) : EReal) ≤ ((1 : ℝ) : EReal)
      rw [EReal.coe_le_coe_iff]
      have hdirac := TauCeti.wassersteinEDist_dirac_right measurable_edist 1 P (0 : ℝ)
      rw [hdirac] at hP_dist
      have hae : AEStronglyMeasurable (fun y : ℝ ↦ edist y (0 : ℝ)) P :=
        (continuous_id.edist continuous_const).aestronglyMeasurable
      have hlint : (∫⁻ y, ‖y‖ₑ ∂P) ≤ 1 := by
        rw [eLpNorm_one_eq_lintegral_eNorm hae] at hP_dist
        simpa only [edist_zero_right, ENNReal.ofReal_one, eNorm_eNorm] using hP_dist
      calc
        ∫ y : ℝ, id y ∂P ≤ ∫ y : ℝ, ‖y‖ ∂P :=
          integral_mono hid_int hid_int.norm fun y ↦ Real.le_norm_self y
        _ ≤ 1 := by
          rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all P fun y : ℝ ↦ norm_nonneg y)
            hid_int.norm.aestronglyMeasurable]
          have h1 : (∫⁻ y, ENNReal.ofReal ‖y‖ ∂P) ≤ ENNReal.ofReal 1 := by
            rw [ENNReal.ofReal_one]
            simpa only [ofReal_norm] using hlint
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one h1
    · have hdir1 : (Measure.dirac (1 : ℝ)) ∈ wassersteinBall (Measure.dirac (0 : ℝ)) 1 := by
        refine mem_wassersteinBall_iff.mpr ⟨inferInstance, TauCeti.hasFiniteMoment_dirac 1 1, ?_⟩
        rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero (1 : ℝ) 0]
        simp
      refine le_iSup₂_of_le (Measure.dirac (1 : ℝ)) hdir1 ?_
      rw [erealExpectation_eq_coe_integral (integrable_dirac (by simp))]
      simp
  exact ⟨hprim, hsd.symm.trans hprim⟩

end StrongDuality

end Papers.arxiv_2412_15406
