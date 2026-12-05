module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuxiao Liu, Xiao Zhang, "Spherically
   symmetric Einstein-scalar-field equations for slowly particle-like decaying null infinity",
   arXiv:2404.19493 (v1), https://arxiv.org/abs/2404.19493. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.19493/README.md.
-/

public import Papers.arxiv_2404_19493.IncomingCharacteristics
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linearized Characteristic Transport Well-Posedness

Proves existence and uniqueness of the linearized step `IsLinearizedStep h₀ hn hn1` via
integration along incoming null characteristics (`\eqref{hn}`) and derives the radial derivative
transport equation (`\eqref{G}`–`\eqref{phn}`) inside `Papers.«arxiv-2404.19493»`.

## Main declarations

- `charCoeffP`, `linearizedSourceS`, `linearizedStepSourceF1`, `linearizedStepFormula`
- `transport_eq_char_integral`, `linearizedStep_eq_char_integral`,
  `isLinearizedStep_linearizedStepFormula`, `existsUnique_linearizedStep`,
  `derivWithin_linearizedStep_r_eq_integral`

## Source correspondence

Formalizes the characteristic representation and linearized step transport well-posedness in
Section 2 (lines 459–489, `\eqref{hn}`–`\eqref{phn}`) of Chuxiao Liu and Xiao Zhang,
*Spherically symmetric Einstein-scalar-field equations for slowly particle-like decaying null
infinity*, `sesf-lz241221-final.tex` (`arXiv:2404.19493v1`,
`CC0 1.0`), under standard Lean axioms.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_19493

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Interval NNReal

/-! ### Joint calculus and parametric integral utilities -/

private lemma hasFDerivAt_prod_of_continuous_partials {f fu fr : ℝ → ℝ → ℝ}
    (hdu : ∀ u r, HasDerivAt (fun u' ↦ f u' r) (fu u r) u)
    (hdr : ∀ u r, HasDerivAt (fun r' ↦ f u r') (fr u r) r)
    (hcu : Continuous (uncurry fu)) (hcr : Continuous (uncurry fr)) (u₀ r₀ : ℝ) :
    HasFDerivAt (uncurry f)
      (fu u₀ r₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + fr u₀ r₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (u₀, r₀) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousAt_iff.mp (hcu.continuousAt (x := (u₀, r₀)))
    (c / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousAt_iff.mp (hcr.continuousAt (x := (u₀, r₀)))
    (c / 2) (by positivity)
  refine eventually_of_mem (Metric.ball_mem_nhds 0 (lt_min hδ₁ hδ₂)) fun h hh ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh₁ : dist h 0 < δ₁ := by rw [dist_zero_right]; exact hh.trans_le (min_le_left _ _)
  have hh₂ : dist h 0 < δ₂ := by rw [dist_zero_right]; exact hh.trans_le (min_le_right _ _)
  have hm₁ : ‖(fun t : ℝ ↦ f (u₀ + t * h.1) (r₀ + h.2) - t * h.1 * fu u₀ r₀) 1 -
      (fun t : ℝ ↦ f (u₀ + t * h.1) (r₀ + h.2) - t * h.1 * fu u₀ r₀) 0‖ ≤
      (c / 2 * |h.1|) * ‖(1 : ℝ) - 0‖ := by
    refine (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ ↦ f (u₀ + t * h.1) (r₀ + h.2) - t * h.1 * fu u₀ r₀)
      (f' := fun t ↦ (fu (u₀ + t * h.1) (r₀ + h.2) - fu u₀ r₀) * h.1)
      (fun t _ ↦ ?_) (fun t ht ↦ ?_) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    · have ht' : HasDerivAt (fun t : ℝ ↦ u₀ + t * h.1) h.1 t := by
        simpa using ((hasDerivAt_id t).mul_const h.1).const_add u₀
      have hsub := ((hdu (u₀ + t * h.1) (r₀ + h.2)).comp t ht').sub
        (((hasDerivAt_id t).mul_const h.1).mul_const (fu u₀ r₀))
      exact (hsub.congr_deriv (by simp; ring)).hasDerivWithinAt
    · have hdt : dist (u₀ + t * h.1, r₀ + h.2) (u₀, r₀) ≤ ‖h‖ := by
        simp only [Prod.dist_eq, Real.dist_eq, add_sub_cancel_left]
        have hle1 : |t * h.1| ≤ |h.1| := by
          rw [abs_mul, abs_of_nonneg ht.1]
          exact mul_le_of_le_one_left (abs_nonneg _) ht.2
        exact max_le (hle1.trans (le_max_left _ _)) (le_max_right _ _)
      have hlt : dist (u₀ + t * h.1, r₀ + h.2) (u₀, r₀) < δ₁ :=
        hdt.trans_lt (by simpa [dist_zero_right] using hh₁)
      have hdiff := (hb₁ hlt).le
      rw [Real.dist_eq, uncurry, uncurry] at hdiff
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
  have hm₂ : ‖(fun t : ℝ ↦ f u₀ (r₀ + t * h.2) - t * h.2 * fr u₀ r₀) 1 -
      (fun t : ℝ ↦ f u₀ (r₀ + t * h.2) - t * h.2 * fr u₀ r₀) 0‖ ≤
      (c / 2 * |h.2|) * ‖(1 : ℝ) - 0‖ := by
    refine (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ ↦ f u₀ (r₀ + t * h.2) - t * h.2 * fr u₀ r₀)
      (f' := fun t ↦ (fr u₀ (r₀ + t * h.2) - fr u₀ r₀) * h.2)
      (fun t _ ↦ ?_) (fun t ht ↦ ?_) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    · have ht' : HasDerivAt (fun t : ℝ ↦ r₀ + t * h.2) h.2 t := by
        simpa using ((hasDerivAt_id t).mul_const h.2).const_add r₀
      have hsub := ((hdr u₀ (r₀ + t * h.2)).comp t ht').sub
        (((hasDerivAt_id t).mul_const h.2).mul_const (fr u₀ r₀))
      exact (hsub.congr_deriv (by simp; ring)).hasDerivWithinAt
    · have hdt : dist (u₀, r₀ + t * h.2) (u₀, r₀) ≤ ‖h‖ := by
        simp only [Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left]
        have hle2 : |t * h.2| ≤ |h.2| := by
          rw [abs_mul, abs_of_nonneg ht.1]
          exact mul_le_of_le_one_left (abs_nonneg _) ht.2
        exact max_le ((abs_nonneg _).trans (le_max_left _ _)) (hle2.trans (le_max_right _ _))
      have hlt : dist (u₀, r₀ + t * h.2) (u₀, r₀) < δ₂ :=
        hdt.trans_lt (by simpa [dist_zero_right] using hh₂)
      have hdiff := (hb₂ hlt).le
      rw [Real.dist_eq, uncurry, uncurry] at hdiff
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
  simp only [one_mul, zero_mul, add_zero, sub_zero, norm_one, mul_one] at hm₁ hm₂
  rw [Real.norm_eq_abs] at hm₁ hm₂ ⊢
  dsimp only [uncurry]
  simp only [Prod.fst_add, Prod.snd_add, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  have h1 : |h.1| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_fst_le h
  have h2 : |h.2| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_snd_le h
  have hcomb : |f (u₀ + h.1) (r₀ + h.2) - f u₀ r₀ - (fu u₀ r₀ * h.1 + fr u₀ r₀ * h.2)| ≤
      |f (u₀ + h.1) (r₀ + h.2) - h.1 * fu u₀ r₀ - f u₀ (r₀ + h.2)| +
        |f u₀ (r₀ + h.2) - h.2 * fr u₀ r₀ - f u₀ r₀| := by
    rw [show f (u₀ + h.1) (r₀ + h.2) - f u₀ r₀ - (fu u₀ r₀ * h.1 + fr u₀ r₀ * h.2) =
      (f (u₀ + h.1) (r₀ + h.2) - h.1 * fu u₀ r₀ - f u₀ (r₀ + h.2)) +
        (f u₀ (r₀ + h.2) - h.2 * fr u₀ r₀ - f u₀ r₀) from by ring]
    exact abs_add_le _ _
  calc |f (u₀ + h.1) (r₀ + h.2) - f u₀ r₀ - (fu u₀ r₀ * h.1 + fr u₀ r₀ * h.2)|
      ≤ c / 2 * |h.1| + c / 2 * |h.2| := hcomb.trans (add_le_add hm₁ hm₂)
    _ ≤ c / 2 * ‖h‖ + c / 2 * ‖h‖ := by gcongr
    _ = c * ‖h‖ := by ring

/-- Continuity of a parametric interval integral `p ↦ ∫ θ in a p..b p, G (θ, p)`. -/
theorem continuous_intervalIntegral_param {P : Type*} [PseudoMetricSpace P] [ProperSpace P]
    {G : ℝ × P → ℝ} (hG : Continuous G) (a b : P → ℝ) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun p ↦ ∫ θ in a p..b p, G (θ, p)) := by
  rw [Metric.continuous_iff]
  intro p₀ ε hε
  let R : ℝ := max |a p₀| |b p₀| + 1
  have hR_pos : 0 < R := by positivity
  let K : Set (ℝ × P) := Icc (-R) R ×ˢ closedBall p₀ 1
  have hK_cpct : IsCompact K := isCompact_Icc.prod (isCompact_closedBall p₀ 1)
  obtain ⟨M, hM_nn, hM⟩ : ∃ M ≥ 0, ∀ q ∈ K, |G q| ≤ M := by
    rcases hK_cpct.bddAbove_image hG.abs.continuousOn with ⟨M, hM⟩
    refine ⟨max M 0, le_max_right _ _, fun q hq ↦ (hM ⟨q, hq, rfl⟩).trans (le_max_left _ _)⟩
  let η : ℝ := ε / (3 * (2 * R + 2))
  have hη_pos : 0 < η := by positivity
  obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_cpct.uniformContinuousOn_of_continuous hG.continuousOn) η hη_pos
  obtain ⟨δa, hδa, hba⟩ := Metric.continuousAt_iff.mp (ha.continuousAt (x := p₀))
    (min (1 / 2) (ε / (3 * (M + 1)))) (lt_min (by norm_num) (by positivity))
  obtain ⟨δb, hδb, hbb⟩ := Metric.continuousAt_iff.mp (hb.continuousAt (x := p₀))
    (min (1 / 2) (ε / (3 * (M + 1)))) (lt_min (by norm_num) (by positivity))
  refine ⟨min (min 1 δ₀) (min δa δb), lt_min (lt_min one_pos hδ₀) (lt_min hδa hδb), fun p hp ↦ ?_⟩
  have hp1 : dist p p₀ < 1 := hp.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hpδ : dist p p₀ < δ₀ := hp.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hda : |a p - a p₀| < min (1 / 2) (ε / (3 * (M + 1))) := by
    simpa [Real.dist_eq] using hba (hp.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hdb : |b p - b p₀| < min (1 / 2) (ε / (3 * (M + 1))) := by
    simpa [Real.dist_eq] using hbb (hp.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have ha_mem : |a p| ≤ R := by
    have := hda.le.trans (min_le_left _ _)
    linarith [abs_sub_abs_le_abs_sub (a p) (a p₀), le_max_left |a p₀| |b p₀|]
  have hb_mem : |b p| ≤ R := by
    have := hdb.le.trans (min_le_left _ _)
    linarith [abs_sub_abs_le_abs_sub (b p) (b p₀), le_max_right |a p₀| |b p₀|]
  have ha0_mem : |a p₀| ≤ R := by linarith [le_max_left |a p₀| |b p₀|]
  have hb0_mem : |b p₀| ≤ R := by linarith [le_max_right |a p₀| |b p₀|]
  have hint_p : IntervalIntegrable (fun θ ↦ G (θ, p)) volume (a p) (b p) :=
    (hG.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have hint_p0 : IntervalIntegrable (fun θ ↦ G (θ, p₀)) volume (a p) (b p) :=
    (hG.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have hint0 (x y : ℝ) : IntervalIntegrable (fun θ ↦ G (θ, p₀)) volume x y :=
    (hG.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have hsplit : (∫ θ in a p..b p, G (θ, p₀)) - ∫ θ in a p₀..b p₀, G (θ, p₀) =
      (∫ θ in b p₀..b p, G (θ, p₀)) - ∫ θ in a p₀..a p, G (θ, p₀) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint0 (a p) (a p₀)) (hint0 (a p₀) (b p₀))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint0 (a p) (b p₀)) (hint0 (b p₀) (b p))
    have hsym := intervalIntegral.integral_symm (f := fun θ ↦ G (θ, p₀)) (μ := volume)
      (a p₀) (a p)
    linarith
  have huIcc_sub {x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) : uIcc x y ⊆ Icc (-R) R := by
    intro θ hθ; rcases mem_uIcc.mp hθ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact ⟨by linarith [neg_abs_le x, neg_abs_le y], by linarith [le_abs_self x, le_abs_self y]⟩
  have ht1 : |∫ θ in a p..b p, (G (θ, p) - G (θ, p₀))| < ε / 3 := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := η)
      (f := fun θ ↦ G (θ, p) - G (θ, p₀)) (a := a p) (b := b p) fun θ hθ ↦ by
        have hθR : θ ∈ Icc (-R) R := huIcc_sub ha_mem hb_mem (uIoc_subset_uIcc hθ)
        have hd_lt : dist (θ, p) (θ, p₀) < δ₀ := by simpa [Prod.dist_eq] using hpδ
        exact (huc (θ, p) ⟨hθR, hp1.le⟩ (θ, p₀) ⟨hθR, by simp⟩ hd_lt).le
    rw [Real.norm_eq_abs] at hbd
    have hba_le : |b p - a p| ≤ 2 * R := by linarith [abs_sub (b p) (a p)]
    calc |∫ θ in a p..b p, (G (θ, p) - G (θ, p₀))|
        ≤ η * |b p - a p| := hbd
      _ ≤ η * (2 * R) := mul_le_mul_of_nonneg_left hba_le hη_pos.le
      _ < η * (2 * R + 2) := mul_lt_mul_of_pos_left (by linarith) hη_pos
      _ = ε / 3 := by dsimp [η]; field_simp [(by positivity : 2 * R + 2 ≠ 0)]
  have ht2 : |∫ θ in b p₀..b p, G (θ, p₀)| < ε / 3 := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (f := fun θ ↦ G (θ, p₀)) (a := b p₀) (b := b p) fun θ hθ ↦ by
        have hθR : θ ∈ Icc (-R) R := huIcc_sub hb0_mem hb_mem (uIoc_subset_uIcc hθ)
        simpa [Real.norm_eq_abs] using hM (θ, p₀) ⟨hθR, by simp⟩
    rw [Real.norm_eq_abs] at hbd
    have hdb_lt : |b p - b p₀| < ε / (3 * (M + 1)) := hdb.trans_le (min_le_right _ _)
    calc |∫ θ in b p₀..b p, G (θ, p₀)|
        ≤ M * |b p - b p₀| := hbd
      _ ≤ (M + 1) * |b p - b p₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (M + 1) * (ε / (3 * (M + 1))) := mul_lt_mul_of_pos_left hdb_lt (by positivity)
      _ = ε / 3 := by field_simp [(by positivity : M + 1 ≠ 0)]
  have ht3 : |∫ θ in a p₀..a p, G (θ, p₀)| < ε / 3 := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (f := fun θ ↦ G (θ, p₀)) (a := a p₀) (b := a p) fun θ hθ ↦ by
        have hθR : θ ∈ Icc (-R) R := huIcc_sub ha0_mem ha_mem (uIoc_subset_uIcc hθ)
        simpa [Real.norm_eq_abs] using hM (θ, p₀) ⟨hθR, by simp⟩
    rw [Real.norm_eq_abs] at hbd
    have hda_lt : |a p - a p₀| < ε / (3 * (M + 1)) := hda.trans_le (min_le_right _ _)
    calc |∫ θ in a p₀..a p, G (θ, p₀)|
        ≤ M * |a p - a p₀| := hbd
      _ ≤ (M + 1) * |a p - a p₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (M + 1) * (ε / (3 * (M + 1))) := mul_lt_mul_of_pos_left hda_lt (by positivity)
      _ = ε / 3 := by field_simp [(by positivity : M + 1 ≠ 0)]
  rw [Real.dist_eq, show (∫ θ in a p..b p, G (θ, p)) - ∫ θ in a p₀..b p₀, G (θ, p₀) =
    (∫ θ in a p..b p, (G (θ, p) - G (θ, p₀))) +
      ((∫ θ in b p₀..b p, G (θ, p₀)) - ∫ θ in a p₀..a p, G (θ, p₀)) by
    rw [intervalIntegral.integral_sub hint_p hint_p0, ← hsplit]; ring]
  linarith [abs_add_le (∫ θ in a p..b p, (G (θ, p) - G (θ, p₀)))
    ((∫ θ in b p₀..b p, G (θ, p₀)) - ∫ θ in a p₀..a p, G (θ, p₀)),
    abs_sub (∫ θ in b p₀..b p, G (θ, p₀)) (∫ θ in a p₀..a p, G (θ, p₀))]

private lemma hasDerivAt_intervalIntegral_param {F Ft : ℝ → ℝ → ℝ}
    (hF : Continuous (uncurry F)) (hFt : Continuous (uncurry Ft))
    (hderiv : ∀ θ t, HasDerivAt (F θ) (Ft θ t) t) (a b t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ θ in a..b, F θ t) (∫ θ in a..b, Ft θ t₀) t₀ := by
  let A : ℝ := min a b - 1
  let B : ℝ := max a b + 1
  have hA : a ∈ Icc A B := ⟨by linarith [min_le_left a b], by linarith [le_max_left a b]⟩
  have hB : b ∈ Icc A B := ⟨by linarith [min_le_right a b], by linarith [le_max_right a b]⟩
  have hd := intervalIntegral.hasDerivAt_integral_of_continuousOn
    (r := fun _ ↦ a) (s := fun _ ↦ b) (A := A) (B := B) (δ := 1) (t₀ := t₀)
    one_pos hF.continuousOn hFt.continuousOn (fun θ _ t _ ↦ hderiv θ t)
    (Eventually.of_forall fun _ ↦ hA) (Eventually.of_forall fun _ ↦ hB)
    (hasDerivAt_const t₀ a) (hasDerivAt_const t₀ b)
  simpa using hd

private lemma integral_mul_integral_swap {A B : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T)) :
    (∫ u in (0 : ℝ)..T, A u * ∫ θ in (0 : ℝ)..u, B θ) =
      ∫ θ in (0 : ℝ)..T, B θ * ∫ u in θ..T, A u := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp
  · let IA : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, A u
    let IB : ℝ → ℝ := fun t ↦ ∫ θ in (0 : ℝ)..t, B θ
    have hIA_cont : ContinuousOn IA (Icc 0 T) := fun x hx ↦
      ((intervalIntegral.continuousOn_primitive_Icc (μ := volume) hA.integrableOn_Icc).congr
        fun y hy ↦ by
          dsimp only [IA]; rw [intervalIntegral.integral_of_le hy.1, ← integral_Icc_eq_integral_Ioc]
        ) x hx
    have hIB_cont : ContinuousOn IB (Icc 0 T) := fun x hx ↦
      ((intervalIntegral.continuousOn_primitive_Icc (μ := volume) hB.integrableOn_Icc).congr
        fun y hy ↦ by
          dsimp only [IB]; rw [intervalIntegral.integral_of_le hy.1, ← integral_Icc_eq_integral_Ioc]
        ) x hx
    have hA_Ioo : ContinuousOn (fun u ↦ A u * IB u) (Icc 0 T) := hA.mul hIB_cont
    have hB_Ioo : ContinuousOn (fun θ ↦ B θ * IA θ) (Icc 0 T) := hB.mul hIA_cont
    let F : ℝ → ℝ := fun t ↦
      (∫ u in (0 : ℝ)..t, A u * IB u) + (∫ θ in (0 : ℝ)..t, B θ * IA θ) - IB t * IA t
    have hF_cont : ContinuousOn F (Icc 0 T) := by
      have h1 : ContinuousOn (fun t ↦ ∫ u in (0 : ℝ)..t, A u * IB u) (Icc 0 T) := fun x hx ↦
        ((intervalIntegral.continuousOn_primitive_Icc (μ := volume) hA_Ioo.integrableOn_Icc).congr
          fun y hy ↦ by rw [intervalIntegral.integral_of_le hy.1, ← integral_Icc_eq_integral_Ioc]
          ) x hx
      have h2 : ContinuousOn (fun t ↦ ∫ θ in (0 : ℝ)..t, B θ * IA θ) (Icc 0 T) := fun x hx ↦
        ((intervalIntegral.continuousOn_primitive_Icc (μ := volume) hB_Ioo.integrableOn_Icc).congr
          fun y hy ↦ by rw [intervalIntegral.integral_of_le hy.1, ← integral_Icc_eq_integral_Ioc]
          ) x hx
      exact (h1.add h2).sub (hIB_cont.mul hIA_cont)
    have hF_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt F 0 t := fun t ht ↦ by
      have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2.le
      have hIA_d : HasDerivAt IA (A t) t := intervalIntegral.integral_hasDerivAt_right
        ((hA.mono hsub).intervalIntegrable_of_Icc ht.1.le)
        ((hA.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
        (hA.continuousAt (Icc_mem_nhds ht.1 ht.2))
      have hIB_d : HasDerivAt IB (B t) t := intervalIntegral.integral_hasDerivAt_right
        ((hB.mono hsub).intervalIntegrable_of_Icc ht.1.le)
        ((hB.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
        (hB.continuousAt (Icc_mem_nhds ht.1 ht.2))
      have h1_d : HasDerivAt (fun x ↦ ∫ u in (0 : ℝ)..x, A u * IB u) (A t * IB t) t :=
        intervalIntegral.integral_hasDerivAt_right
          ((hA_Ioo.mono hsub).intervalIntegrable_of_Icc ht.1.le)
          ((hA_Ioo.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
          (hA_Ioo.continuousAt (Icc_mem_nhds ht.1 ht.2))
      have h2_d : HasDerivAt (fun x ↦ ∫ θ in (0 : ℝ)..x, B θ * IA θ) (B t * IA t) t :=
        intervalIntegral.integral_hasDerivAt_right
          ((hB_Ioo.mono hsub).intervalIntegrable_of_Icc ht.1.le)
          ((hB_Ioo.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
          (hB_Ioo.continuousAt (Icc_mem_nhds ht.1 ht.2))
      exact ((h1_d.add h2_d).sub (hIB_d.mul hIA_d)).congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hT_pos hF_deriv
      intervalIntegrable_const ((hF_cont 0 (left_mem_Icc.mpr hT)).mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hT_pos) Ioo_subset_Icc_self)))
      ((hF_cont T (right_mem_Icc.mpr hT)).mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hT_pos) Ioo_subset_Icc_self)))
    have hF0 : F 0 = 0 := by simp [F, IA, IB]
    rw [intervalIntegral.integral_zero, hF0, sub_zero] at hftc
    have hsum : (∫ u in (0 : ℝ)..T, A u * IB u) = IB T * IA T - ∫ θ in (0 : ℝ)..T, B θ * IA θ := by
      dsimp only [F] at hftc; linarith
    have hIB_mul : IB T * IA T = ∫ θ in (0 : ℝ)..T, B θ * IA T :=
      (intervalIntegral.integral_mul_const (IA T) _).symm
    have hsub_int := (intervalIntegral.integral_sub
      ((hB.mul (continuousOn_const (c := IA T))).intervalIntegrable_of_Icc (μ := volume) hT)
      (hB_Ioo.intervalIntegrable_of_Icc (μ := volume) hT)).symm
    dsimp only [Pi.mul_apply] at hsub_int
    rw [hsum, hIB_mul, hsub_int]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le hT] at hθ
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hA.mono (Icc_subset_Icc_right hθ.2)).intervalIntegrable_of_Icc (μ := volume) hθ.1)
      ((hA.mono (Icc_subset_Icc_left hθ.1)).intervalIntegrable_of_Icc (μ := volume) hθ.2)
    change B θ * IA T - B θ * IA θ = B θ * ∫ u in θ..T, A u
    dsimp only [IA]; rw [← hsplit]; ring

/-! ### Linearized coefficients and characteristic solution formula -/

/-- Linearized radial damping coefficient `(g_n - \bar g_n) / (2 r)` on `[0, ∞) × [0, ∞)`. -/
noncomputable def charCoeffP (h : ℝ → ℝ → ℝ) (u r : ℝ) : ℝ :=
  divRadius (fun s ↦ metricG h u s - metricQ h u s) r / 2

/-- Defining equation for `charCoeffP`. -/
theorem charCoeffP_def (h : ℝ → ℝ → ℝ) (u r : ℝ) :
    charCoeffP h u r = divRadius (fun s ↦ metricG h u s - metricQ h u s) r / 2 := by
  rw [charCoeffP]

/-- Linearized transport source term `-((g_n - \bar g_n) / (2 r)) * \bar h_n`. -/
noncomputable def linearizedSourceS (h : ℝ → ℝ → ℝ) (u r : ℝ) : ℝ :=
  -charCoeffP h u r * radialAvg (h u) r

/-- Defining equation for `linearizedSourceS`. -/
theorem linearizedSourceS_def (h : ℝ → ℝ → ℝ) (u r : ℝ) :
    linearizedSourceS h u r = -charCoeffP h u r * radialAvg (h u) r := by
  rw [linearizedSourceS]

/-- Source term `f₁` in the radial derivative transport equation `\eqref{G}`. -/
noncomputable def linearizedStepSourceF1 (hn hn1 : ℝ → ℝ → ℝ) (u r : ℝ) : ℝ :=
  (1 / 2) * metricQSecondDerivFormula hn u r * (hn1 u r - radialAvg (hn u) r) -
    charCoeffP hn u r * radialSlope hn u r

/-- Defining equation for `linearizedStepSourceF1`. -/
theorem linearizedStepSourceF1_def (hn hn1 : ℝ → ℝ → ℝ) (u r : ℝ) :
    linearizedStepSourceF1 hn hn1 u r =
      (1 / 2) * metricQSecondDerivFormula hn u r * (hn1 u r - radialAvg (hn u) r) -
        charCoeffP hn u r * radialSlope hn u r := by
  rw [linearizedStepSourceF1]

/-- Characteristic integral solution `\eqref{hn}` for `IsLinearizedStep h₀ hn hn1`. -/
noncomputable def linearizedStepFormula (h₀ : ℝ → ℝ) (hn : ℝ → ℝ → ℝ) (u₁ r₁ : ℝ) : ℝ :=
  h₀ (incomingChar hn u₁ r₁ 0) *
      Real.exp (∫ θ in (0 : ℝ)..u₁, charCoeffP hn θ (incomingChar hn u₁ r₁ θ)) +
    ∫ u in (0 : ℝ)..u₁, linearizedSourceS hn u (incomingChar hn u₁ r₁ u) *
      Real.exp (∫ θ in u..u₁, charCoeffP hn θ (incomingChar hn u₁ r₁ θ))

/-- Defining equation for `linearizedStepFormula`. -/
theorem linearizedStepFormula_def (h₀ : ℝ → ℝ) (hn : ℝ → ℝ → ℝ) (u₁ r₁ : ℝ) :
    linearizedStepFormula h₀ hn u₁ r₁ =
      h₀ (incomingChar hn u₁ r₁ 0) *
          Real.exp (∫ θ in (0 : ℝ)..u₁, charCoeffP hn θ (incomingChar hn u₁ r₁ θ)) +
        ∫ u in (0 : ℝ)..u₁, linearizedSourceS hn u (incomingChar hn u₁ r₁ u) *
          Real.exp (∫ θ in u..u₁, charCoeffP hn θ (incomingChar hn u₁ r₁ θ)) := by
  rw [linearizedStepFormula]

private lemma extIciC1_eq_max_min (f : ℝ → ℝ) (d0 y : ℝ) :
    extIciC1 f d0 y = f (max y 0) + min y 0 * d0 := by
  rw [extIciC1_def]; by_cases hy : 0 ≤ y
  · simp [hy]
  · have hy' : y ≤ 0 := le_of_not_ge hy; simp [hy, hy']

private noncomputable def pExt (hn : ℝ → ℝ → ℝ) (u y : ℝ) : ℝ :=
  extIciC1 (charCoeffP hn (max u 0)) (metricQSecondDerivFormula hn (max u 0) 0 / 2) y

private noncomputable def pExtDeriv (hn : ℝ → ℝ → ℝ) (u y : ℝ) : ℝ :=
  metricQSecondDerivFormula hn (max u 0) (max y 0) / 2

private noncomputable def sExt (hn : ℝ → ℝ → ℝ) (u y : ℝ) : ℝ :=
  extIciC1 (linearizedSourceS hn (max u 0))
    (-(metricQSecondDerivFormula hn (max u 0) 0 / 2) * radialAvg (hn (max u 0)) 0 -
      charCoeffP hn (max u 0) 0 * radialSlope hn (max u 0) 0) y

private noncomputable def sExtDeriv (hn : ℝ → ℝ → ℝ) (u y : ℝ) : ℝ :=
  -(metricQSecondDerivFormula hn (max u 0) (max y 0) / 2) *
      radialAvg (hn (max u 0)) (max y 0) -
    charCoeffP hn (max u 0) (max y 0) * radialSlope hn (max u 0) (max y 0)

private noncomputable def h0Ext (h₀ : ℝ → ℝ) (y : ℝ) : ℝ :=
  extIciC1 h₀ (derivWithin h₀ (Ici 0) 0) y

/-- Identification `charCoeffP hn u r = ∂_r \bar g_n / 2` on `[0, ∞) × [0, ∞)`. -/
theorem charCoeffP_eq_derivWithin {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    charCoeffP hn u r = derivWithin (metricQ hn u) (Ici 0) r / 2 := by
  rw [charCoeffP_def, derivWithin_metricQ_eq_divRadius hε₀ hε₁ hh hu hr]

/-- Joint continuity of `charCoeffP hn` on `[0, ∞) × [0, ∞)` for `hn ∈ X`. -/
theorem continuousOn_charCoeffP {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) :
    ContinuousOn (uncurry (charCoeffP hn)) (Ici 0 ×ˢ Ici 0) :=
  ((continuousOn_derivWithin_metricQ hε₀ hε₁ hh).div_const 2).congr fun _ hp ↦
    charCoeffP_eq_derivWithin hε₀ hε₁ hh hp.1 hp.2

/-- Joint continuity of `metricQSecondDerivFormula hn` on `[0, ∞) × [0, ∞)` for `hn ∈ X`. -/
theorem continuousOn_metricQSecondDerivFormula {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) :
    ContinuousOn (uncurry (metricQSecondDerivFormula hn)) (Ici 0 ×ˢ Ici 0) :=
  (((continuousOn_const.mul ((continuousOn_radialSlope hh).pow 2)).mul
    (continuousOn_metricG hε₀ hε₁ hh)).sub
      (continuousOn_const.mul (continuousOn_metricQQuadIntegral hε₀ hε₁ hh))).congr
    fun _ _ ↦ metricQSecondDerivFormula_def _ _ _

/-- Joint continuity of `(u, r) ↦ radialAvg (hn u) r` on `[0, ∞) × [0, ∞)` for `hn ∈ X`. -/
theorem continuousOn_radialAvg_slice {ε : ℝ} {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) :
    ContinuousOn (fun p : ℝ × ℝ ↦ radialAvg (hn p.1) p.2) (Ici 0 ×ˢ Ici 0) := by
  refine (continuousOn_unit_param_integral (F := fun (p : ℝ × ℝ) (t : ℝ) ↦ hn p.1 (t * p.2))
    (hh.1.continuousOn.comp continuousOn_scale_prod
      fun _ hq ↦ ⟨hq.1.1, mul_nonneg hq.2.1 hq.1.2⟩)).congr fun p hp ↦ ?_
  exact radialAvg_eq_integral_unit_of_nonneg hp.2
    ((contDiffOn_slice_of_inSpaceX hh hp.1).continuousOn.mono Icc_subset_Ici_self)

private lemma continuous_pExt {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) : Continuous (uncurry (pExt hn)) := by
  have heq : uncurry (pExt hn) = fun p : ℝ × ℝ ↦
      charCoeffP hn (max p.1 0) (max p.2 0) +
        min p.2 0 * (metricQSecondDerivFormula hn (max p.1 0) 0 / 2) := by
    ext ⟨u, y⟩; exact extIciC1_eq_max_min _ _ _
  rw [heq]
  have hc1 := (continuousOn_charCoeffP hε₀ hε₁ hh).comp_continuous continuous_clamp
    fun p ↦ ⟨le_max_right p.1 0, le_max_right p.2 0⟩
  have hc2 := ((continuousOn_metricQSecondDerivFormula hε₀ hε₁ hh).div_const 2).comp_continuous
    (((continuous_fst : Continuous fun p : ℝ × ℝ ↦ p.1).max continuous_const).prodMk
      (continuous_const : Continuous fun _ : ℝ × ℝ ↦ (0 : ℝ)))
    fun p ↦ ⟨le_max_right p.1 0, le_rfl⟩
  exact hc1.add ((continuous_snd.min continuous_const).mul hc2)

private lemma continuous_pExtDeriv {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) : Continuous (uncurry (pExtDeriv hn)) :=
  ((continuousOn_metricQSecondDerivFormula hε₀ hε₁ hh).div_const 2).comp_continuous
    continuous_clamp fun p ↦ ⟨le_max_right p.1 0, le_max_right p.2 0⟩

private lemma hasDerivAt_pExt {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) (u y : ℝ) :
    HasDerivAt (pExt hn u) (pExtDeriv hn u y) y := by
  have hd := hasDerivAt_extIciC1 (f := charCoeffP hn (max u 0))
    (f' := fun r ↦ metricQSecondDerivFormula hn (max u 0) r / 2) (fun r hr ↦ by
      have hp := (hasDerivWithinAt_derivWithin_metricQ hε₀ hε₁ hh (le_max_right u 0) hr).div_const 2
      exact hp.congr_of_mem
        (fun s hs ↦ charCoeffP_eq_derivWithin hε₀ hε₁ hh (le_max_right u 0) hs) hr) y
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by rw [pExt])

private lemma continuous_sExt {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) : Continuous (uncurry (sExt hn)) := by
  have hsc : ContinuousOn (uncurry (linearizedSourceS hn)) (Ici 0 ×ˢ Ici 0) :=
    (((continuousOn_charCoeffP hε₀ hε₁ hh).neg).mul (continuousOn_radialAvg_slice hh)).congr
      fun _ _ ↦ (linearizedSourceS_def _ _ _).symm
  have h0c : Continuous (fun u : ℝ ↦
      -(metricQSecondDerivFormula hn (max u 0) 0 / 2) * radialAvg (hn (max u 0)) 0 -
        charCoeffP hn (max u 0) 0 * radialSlope hn (max u 0) 0) := by
    have ha := ((continuousOn_metricQSecondDerivFormula hε₀ hε₁ hh).div_const 2).comp_continuous
      ((continuous_id.max continuous_const).prodMk continuous_const)
      fun u ↦ ⟨le_max_right u 0, le_rfl⟩
    have hb := (continuousOn_radialAvg_slice hh).comp_continuous
      ((continuous_id.max continuous_const).prodMk continuous_const)
      fun u ↦ ⟨le_max_right u 0, le_rfl⟩
    have hc := (continuousOn_charCoeffP hε₀ hε₁ hh).comp_continuous
      ((continuous_id.max continuous_const).prodMk continuous_const)
      fun u ↦ ⟨le_max_right u 0, le_rfl⟩
    have hd := (continuousOn_radialSlope hh).comp_continuous
      ((continuous_id.max continuous_const).prodMk continuous_const)
      fun u ↦ ⟨le_max_right u 0, le_rfl⟩
    exact (ha.neg.mul hb).sub (hc.mul hd)
  have heq : uncurry (sExt hn) = fun p : ℝ × ℝ ↦
      linearizedSourceS hn (max p.1 0) (max p.2 0) +
        min p.2 0 * (-(metricQSecondDerivFormula hn (max p.1 0) 0 / 2) *
          radialAvg (hn (max p.1 0)) 0 -
          charCoeffP hn (max p.1 0) 0 * radialSlope hn (max p.1 0) 0) := by
    ext ⟨u, y⟩; exact extIciC1_eq_max_min _ _ _
  rw [heq]
  exact (hsc.comp_continuous continuous_clamp fun p ↦ ⟨le_max_right p.1 0, le_max_right p.2 0⟩
    ).add ((continuous_snd.min continuous_const).mul (h0c.comp continuous_fst))

private lemma continuous_sExtDeriv {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) : Continuous (uncurry (sExtDeriv hn)) := by
  have ha := ((continuousOn_metricQSecondDerivFormula hε₀ hε₁ hh).div_const 2).comp_continuous
    continuous_clamp fun p ↦ ⟨le_max_right p.1 0, le_max_right p.2 0⟩
  have hb := (continuousOn_radialAvg_slice hh).comp_continuous
    continuous_clamp fun p ↦ ⟨le_max_right p.1 0, le_max_right p.2 0⟩
  have hc := (continuousOn_charCoeffP hε₀ hε₁ hh).comp_continuous
    continuous_clamp fun p ↦ ⟨le_max_right p.1 0, le_max_right p.2 0⟩
  have hd := (continuousOn_radialSlope hh).comp_continuous
    continuous_clamp fun p ↦ ⟨le_max_right p.1 0, le_max_right p.2 0⟩
  exact (ha.neg.mul hb).sub (hc.mul hd)

private lemma hasDerivAt_sExt {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) (u y : ℝ) :
    HasDerivAt (sExt hn u) (sExtDeriv hn u y) y := by
  have hd := hasDerivAt_extIciC1 (f := linearizedSourceS hn (max u 0))
    (f' := fun r ↦ -(metricQSecondDerivFormula hn (max u 0) r / 2) *
        radialAvg (hn (max u 0)) r -
      charCoeffP hn (max u 0) r * radialSlope hn (max u 0) r)
    (fun r hr ↦ by
      have hp := (hasDerivWithinAt_derivWithin_metricQ hε₀ hε₁ hh (le_max_right u 0) hr).div_const 2
      have hp' := hp.congr_of_mem (f₁ := charCoeffP hn (max u 0))
        (fun s hs ↦ charCoeffP_eq_derivWithin hε₀ hε₁ hh (le_max_right u 0) hs) hr
      have hravg := (hasDerivWithinAt_radialAvg_eq_integral
        (contDiffOn_slice_of_inSpaceX hh (le_max_right u 0)) hr).congr_deriv
        (radialSlope_def _ _ _).symm
      have hprod := ((hp'.neg.mul hravg).congr_deriv
        (show (- (metricQSecondDerivFormula hn (max u 0) r / 2)) *
            radialAvg (hn (max u 0)) r +
            (-charCoeffP hn (max u 0) r) * radialSlope hn (max u 0) r =
          -(metricQSecondDerivFormula hn (max u 0) r / 2) * radialAvg (hn (max u 0)) r -
            charCoeffP hn (max u 0) r * radialSlope hn (max u 0) r from by ring)).congr_of_mem
        (fun s _ ↦ (linearizedSourceS_def _ _ _).symm) hr
      exact hprod) y
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by rw [sExt])

private lemma hasDerivAt_h0Ext {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0)) (y : ℝ) :
    HasDerivAt (h0Ext h₀) (derivWithin h₀ (Ici 0) (max y 0)) y :=
  (hasDerivAt_extIciC1 (fun r hr ↦ (hh₀.differentiableOn one_ne_zero r hr).hasDerivWithinAt) y
    ).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by rw [h0Ext])

private lemma continuous_h0Ext {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0)) :
    Continuous (h0Ext h₀) :=
  continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_h0Ext hh₀ y).continuousAt

private lemma continuous_h0ExtDeriv {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0)) :
    Continuous (fun y ↦ derivWithin h₀ (Ici 0) (max y 0)) :=
  (hh₀.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).comp_continuous
    (continuous_id.max continuous_const) fun y ↦ le_max_right y 0

/-! ### Characteristic kernel, extended solution, and PDE verification -/

private noncomputable def charExpE (hn : ℝ → ℝ → ℝ) (a b r : ℝ) : ℝ :=
  Real.exp (∫ θ in (0 : ℝ)..a, pExt hn θ (incomingChar hn b r θ))

private noncomputable def charIntJ (h₀ : ℝ → ℝ) (hn : ℝ → ℝ → ℝ) (a b r : ℝ) : ℝ :=
  h0Ext h₀ (incomingChar hn b r 0) +
    ∫ u in (0 : ℝ)..a, sExt hn u (incomingChar hn b r u) / charExpE hn u b r

private noncomputable def charSolL (h₀ : ℝ → ℝ) (hn : ℝ → ℝ → ℝ) (a b r : ℝ) : ℝ :=
  charExpE hn a b r * charIntJ h₀ hn a b r

private noncomputable def charIntIpDeriv (hn : ℝ → ℝ → ℝ) (a b r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..a, pExtDeriv hn θ (incomingChar hn b r θ) * charSensitivity hn b r θ

private noncomputable def charExpEDeriv (hn : ℝ → ℝ → ℝ) (a b r : ℝ) : ℝ :=
  charExpE hn a b r * charIntIpDeriv hn a b r

private noncomputable def charIntJDeriv (h₀ : ℝ → ℝ) (hn : ℝ → ℝ → ℝ) (a b r : ℝ) : ℝ :=
  derivWithin h₀ (Ici 0) (max (incomingChar hn b r 0) 0) * charSensitivity hn b r 0 +
    ∫ u in (0 : ℝ)..a,
      (sExtDeriv hn u (incomingChar hn b r u) * charSensitivity hn b r u / charExpE hn u b r -
        (sExt hn u (incomingChar hn b r u) / charExpE hn u b r) * charIntIpDeriv hn u b r)

private noncomputable def charSolLDerivR (h₀ : ℝ → ℝ) (hn : ℝ → ℝ → ℝ) (a b r : ℝ) : ℝ :=
  charExpEDeriv hn a b r * charIntJ h₀ hn a b r +
    charExpE hn a b r * charIntJDeriv h₀ hn a b r

/-- Composition continuity of `incomingChar` with arbitrary continuous parameter maps. -/
theorem continuous_incomingChar_comp {P : Type*} [TopologicalSpace P] {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn)
    {f g k : P → ℝ} (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous (fun p ↦ incomingChar hn (f p) (g p) (k p)) :=
  (continuous_incomingChar hε₀ hε₁ hh).comp (hf.prodMk (hg.prodMk hk))

private lemma continuous_pExt_comp {P : Type*} [TopologicalSpace P] {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn)
    {f g : P → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p ↦ pExt hn (f p) (g p)) := by
  change Continuous ((uncurry (pExt hn)) ∘ fun p ↦ (f p, g p))
  exact (continuous_pExt hε₀ hε₁ hh).comp (hf.prodMk hg)

private lemma continuous_pExtDeriv_comp {P : Type*} [TopologicalSpace P] {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn)
    {f g : P → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p ↦ pExtDeriv hn (f p) (g p)) := by
  change Continuous ((uncurry (pExtDeriv hn)) ∘ fun p ↦ (f p, g p))
  exact (continuous_pExtDeriv hε₀ hε₁ hh).comp (hf.prodMk hg)

private lemma continuous_sExt_comp {P : Type*} [TopologicalSpace P] {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn)
    {f g : P → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p ↦ sExt hn (f p) (g p)) := by
  change Continuous ((uncurry (sExt hn)) ∘ fun p ↦ (f p, g p))
  exact (continuous_sExt hε₀ hε₁ hh).comp (hf.prodMk hg)

private lemma continuous_sExtDeriv_comp {P : Type*} [TopologicalSpace P] {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn)
    {f g : P → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p ↦ sExtDeriv hn (f p) (g p)) := by
  change Continuous ((uncurry (sExtDeriv hn)) ∘ fun p ↦ (f p, g p))
  exact (continuous_sExtDeriv hε₀ hε₁ hh).comp (hf.prodMk hg)

private lemma continuous_charSensitivity {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) :
    Continuous (fun q : (ℝ × ℝ) × ℝ ↦ charSensitivity hn q.1.1 q.1.2 q.2) := by
  have heq : (fun q : (ℝ × ℝ) × ℝ ↦ charSensitivity hn q.1.1 q.1.2 q.2) =
      fun q : (ℝ × ℝ) × ℝ ↦ Real.exp (∫ s in q.2..q.1.1,
        -charVecFieldDeriv hn s (incomingChar hn q.1.1 q.1.2 s)) := by
    ext q; exact charSensitivity_def _ _ _ _
  rw [heq]
  have hχ : Continuous (fun p : ℝ × ((ℝ × ℝ) × ℝ) ↦
      incomingChar hn p.2.1.1 p.2.1.2 p.1) :=
    continuous_incomingChar_comp hε₀ hε₁ hh
      (continuous_fst.comp (continuous_fst.comp continuous_snd))
      (continuous_snd.comp (continuous_fst.comp continuous_snd)) continuous_fst
  have hG : Continuous (fun p : ℝ × ((ℝ × ℝ) × ℝ) ↦
      -charVecFieldDeriv hn p.1 (incomingChar hn p.2.1.1 p.2.1.2 p.1)) :=
    ((continuous_charVecFieldDeriv hε₀ hε₁ hh).comp (continuous_fst.prodMk hχ)).neg
  exact Real.continuous_exp.comp
    (continuous_intervalIntegral_param hG (fun q ↦ q.2) (fun q ↦ q.1.1)
      continuous_snd (continuous_fst.comp continuous_fst))

private lemma continuous_charSensitivity_comp {P : Type*} [TopologicalSpace P] {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn)
    {f g k : P → ℝ} (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous (fun p ↦ charSensitivity hn (f p) (g p) (k p)) :=
  (continuous_charSensitivity hε₀ hε₁ hh).comp ((hf.prodMk hg).prodMk hk)

private lemma continuous_incomingChar_param {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) :
    Continuous (fun p : ℝ × (ℝ × ℝ × ℝ) ↦ incomingChar hn p.2.2.1 p.2.2.2 p.1) :=
  continuous_incomingChar_comp hε₀ hε₁ hh
    (continuous_fst.comp (continuous_snd.comp continuous_snd))
    (continuous_snd.comp (continuous_snd.comp continuous_snd)) continuous_fst

private lemma continuous_charExpE {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ charExpE hn q.1 q.2.1 q.2.2) := by
  have hχ := continuous_incomingChar_param hε₀ hε₁ hh
  have hG : Continuous (fun p : ℝ × (ℝ × ℝ × ℝ) ↦
      pExt hn p.1 (incomingChar hn p.2.2.1 p.2.2.2 p.1)) :=
    continuous_pExt_comp hε₀ hε₁ hh continuous_fst hχ
  exact Real.continuous_exp.comp
    (continuous_intervalIntegral_param hG (fun _ ↦ 0) (fun q ↦ q.1)
      continuous_const continuous_fst)

private lemma continuous_charExpE_comp {P : Type*} [TopologicalSpace P] {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn)
    {f g k : P → ℝ} (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous (fun p ↦ charExpE hn (f p) (g p) (k p)) :=
  (continuous_charExpE hε₀ hε₁ hh).comp (hf.prodMk (hg.prodMk hk))

private lemma continuous_charIntIpDeriv {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ charIntIpDeriv hn q.1 q.2.1 q.2.2) := by
  have hχ := continuous_incomingChar_param hε₀ hε₁ hh
  have hG : Continuous (fun p : ℝ × (ℝ × ℝ × ℝ) ↦
      pExtDeriv hn p.1 (incomingChar hn p.2.2.1 p.2.2.2 p.1) *
        charSensitivity hn p.2.2.1 p.2.2.2 p.1) :=
    (continuous_pExtDeriv_comp hε₀ hε₁ hh continuous_fst hχ).mul
      (continuous_charSensitivity_comp hε₀ hε₁ hh
        (continuous_fst.comp (continuous_snd.comp continuous_snd))
        (continuous_snd.comp (continuous_snd.comp continuous_snd)) continuous_fst)
  exact continuous_intervalIntegral_param hG (fun _ ↦ 0) (fun q ↦ q.1)
    continuous_const continuous_fst

private lemma continuous_charIntIpDeriv_comp {P : Type*} [TopologicalSpace P] {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn)
    {f g k : P → ℝ} (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous (fun p ↦ charIntIpDeriv hn (f p) (g p) (k p)) :=
  (continuous_charIntIpDeriv hε₀ hε₁ hh).comp (hf.prodMk (hg.prodMk hk))

private lemma continuous_charIntJ {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0)) {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ charIntJ h₀ hn q.1 q.2.1 q.2.2) := by
  have hc0 : Continuous (fun q : ℝ × ℝ × ℝ ↦ h0Ext h₀ (incomingChar hn q.2.1 q.2.2 0)) :=
    (continuous_h0Ext hh₀).comp (continuous_incomingChar_comp hε₀ hε₁ hh
      (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd) continuous_const)
  have hχ := continuous_incomingChar_param hε₀ hε₁ hh
  have hG : Continuous (fun p : ℝ × (ℝ × ℝ × ℝ) ↦
      sExt hn p.1 (incomingChar hn p.2.2.1 p.2.2.2 p.1) /
        charExpE hn p.1 p.2.2.1 p.2.2.2) :=
    (continuous_sExt_comp hε₀ hε₁ hh continuous_fst hχ).div
      (continuous_charExpE_comp hε₀ hε₁ hh continuous_fst
        (continuous_fst.comp (continuous_snd.comp continuous_snd))
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))
      fun _ ↦ (Real.exp_pos _).ne'
  exact hc0.add (continuous_intervalIntegral_param hG (fun _ ↦ 0) (fun q ↦ q.1)
    continuous_const continuous_fst)

private lemma continuous_charIntJDeriv {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0)) {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ charIntJDeriv h₀ hn q.1 q.2.1 q.2.2) := by
  have hχ0 : Continuous (fun q : ℝ × ℝ × ℝ ↦ incomingChar hn q.2.1 q.2.2 0) :=
    continuous_incomingChar_comp hε₀ hε₁ hh
      (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd) continuous_const
  have hc0 : Continuous (fun q : ℝ × ℝ × ℝ ↦
      derivWithin h₀ (Ici 0) (max (incomingChar hn q.2.1 q.2.2 0) 0) *
        charSensitivity hn q.2.1 q.2.2 0) :=
    ((continuous_h0ExtDeriv hh₀).comp hχ0).mul (continuous_charSensitivity_comp hε₀ hε₁ hh
      (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd) continuous_const)
  have hχ := continuous_incomingChar_param hε₀ hε₁ hh
  have he : Continuous (fun p : ℝ × (ℝ × ℝ × ℝ) ↦ charExpE hn p.1 p.2.2.1 p.2.2.2) :=
    continuous_charExpE_comp hε₀ hε₁ hh continuous_fst
      (continuous_fst.comp (continuous_snd.comp continuous_snd))
      (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hG : Continuous (fun p : ℝ × (ℝ × ℝ × ℝ) ↦
      sExtDeriv hn p.1 (incomingChar hn p.2.2.1 p.2.2.2 p.1) *
        charSensitivity hn p.2.2.1 p.2.2.2 p.1 / charExpE hn p.1 p.2.2.1 p.2.2.2 -
      (sExt hn p.1 (incomingChar hn p.2.2.1 p.2.2.2 p.1) / charExpE hn p.1 p.2.2.1 p.2.2.2) *
        charIntIpDeriv hn p.1 p.2.2.1 p.2.2.2) :=
    (((continuous_sExtDeriv_comp hε₀ hε₁ hh continuous_fst hχ).mul
      (continuous_charSensitivity_comp hε₀ hε₁ hh
        (continuous_fst.comp (continuous_snd.comp continuous_snd))
        (continuous_snd.comp (continuous_snd.comp continuous_snd)) continuous_fst)
      ).div he fun _ ↦ (Real.exp_pos _).ne').sub
      (((continuous_sExt_comp hε₀ hε₁ hh continuous_fst hχ).div he fun _ ↦ (Real.exp_pos _).ne'
        ).mul (continuous_charIntIpDeriv_comp hε₀ hε₁ hh continuous_fst
          (continuous_fst.comp (continuous_snd.comp continuous_snd))
          (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  exact hc0.add (continuous_intervalIntegral_param hG (fun _ ↦ 0) (fun q ↦ q.1)
    continuous_const continuous_fst)

private lemma continuous_charSolL {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0)) {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ charSolL h₀ hn q.1 q.2.1 q.2.2) :=
  (continuous_charExpE hε₀ hε₁ hh).mul (continuous_charIntJ hε₀ hε₁ hh₀ hh)

private lemma continuous_charSolL_comp {P : Type*} [TopologicalSpace P] {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0))
    {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn)
    {f g k : P → ℝ} (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous (fun p ↦ charSolL h₀ hn (f p) (g p) (k p)) :=
  (continuous_charSolL hε₀ hε₁ hh₀ hh).comp (hf.prodMk (hg.prodMk hk))

private lemma continuous_charSolLDerivR {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0)) {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ charSolLDerivR h₀ hn q.1 q.2.1 q.2.2) :=
  ((continuous_charExpE hε₀ hε₁ hh).mul (continuous_charIntIpDeriv hε₀ hε₁ hh)).mul
    (continuous_charIntJ hε₀ hε₁ hh₀ hh) |>.add
    ((continuous_charExpE hε₀ hε₁ hh).mul (continuous_charIntJDeriv hε₀ hε₁ hh₀ hh))

private lemma continuous_charSolLDerivR_comp {P : Type*} [TopologicalSpace P] {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0))
    {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn)
    {f g k : P → ℝ} (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous (fun p ↦ charSolLDerivR h₀ hn (f p) (g p) (k p)) :=
  (continuous_charSolLDerivR hε₀ hε₁ hh₀ hh).comp (hf.prodMk (hg.prodMk hk))

private lemma hasDerivAt_charSolL_a {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) (a b r : ℝ) :
    HasDerivAt (fun a' ↦ charSolL h₀ hn a' b r)
      (pExt hn a (incomingChar hn b r a) * charSolL h₀ hn a b r +
        sExt hn a (incomingChar hn b r a)) a := by
  have hχ : Continuous (fun θ ↦ incomingChar hn b r θ) :=
    continuous_incomingChar_comp hε₀ hε₁ hh continuous_const continuous_const continuous_id
  have hp_c : Continuous (fun θ ↦ pExt hn θ (incomingChar hn b r θ)) :=
    continuous_pExt_comp hε₀ hε₁ hh continuous_id hχ
  have he_c : Continuous (fun u ↦ charExpE hn u b r) :=
    continuous_charExpE_comp hε₀ hε₁ hh continuous_id continuous_const continuous_const
  have hs_c : Continuous (fun u ↦ sExt hn u (incomingChar hn b r u) / charExpE hn u b r) :=
    (continuous_sExt_comp hε₀ hε₁ hh continuous_id hχ).div he_c fun _ ↦ (Real.exp_pos _).ne'
  have hE_d : HasDerivAt (fun a' ↦ charExpE hn a' b r)
      (charExpE hn a b r * pExt hn a (incomingChar hn b r a)) a :=
    (intervalIntegral.integral_hasDerivAt_right (hp_c.intervalIntegrable 0 a)
      (hp_c.stronglyMeasurableAtFilter volume (𝓝 a)) hp_c.continuousAt).exp
  have hJ_d : HasDerivAt (fun a' ↦ charIntJ h₀ hn a' b r)
      (sExt hn a (incomingChar hn b r a) / charExpE hn a b r) a :=
    (intervalIntegral.integral_hasDerivAt_right (hs_c.intervalIntegrable 0 a)
      (hs_c.stronglyMeasurableAtFilter volume (𝓝 a)) hs_c.continuousAt).const_add _
  refine (hE_d.mul hJ_d).congr_deriv ?_
  have hne : charExpE hn a b r ≠ 0 := (Real.exp_pos _).ne'
  change charExpE hn a b r * pExt hn a (incomingChar hn b r a) * charIntJ h₀ hn a b r +
    charExpE hn a b r * (sExt hn a (incomingChar hn b r a) / charExpE hn a b r) = _
  rw [charSolL]; field_simp [hne]

private lemma hasDerivAt_charExpE_r {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) (a b r : ℝ) :
    HasDerivAt (fun r' ↦ charExpE hn a b r') (charExpEDeriv hn a b r) r := by
  have hχ : Continuous (fun p : ℝ × ℝ ↦ incomingChar hn b p.2 p.1) :=
    continuous_incomingChar_comp hε₀ hε₁ hh continuous_const continuous_snd continuous_fst
  have hF : Continuous (uncurry fun θ r' ↦ pExt hn θ (incomingChar hn b r' θ)) :=
    continuous_pExt_comp hε₀ hε₁ hh continuous_fst hχ
  have hFt : Continuous (uncurry fun θ r' ↦
      pExtDeriv hn θ (incomingChar hn b r' θ) * charSensitivity hn b r' θ) :=
    (continuous_pExtDeriv_comp hε₀ hε₁ hh continuous_fst hχ).mul
      (continuous_charSensitivity_comp hε₀ hε₁ hh continuous_const continuous_snd continuous_fst)
  exact (hasDerivAt_intervalIntegral_param hF hFt
    (fun θ r' ↦ (hasDerivAt_pExt hε₀ hε₁ hh θ _).comp r'
      (hasDerivAt_incomingChar_r1 hε₀ hε₁ hh b r' θ)) 0 a r).exp

private lemma hasDerivAt_charSolL_r {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0)) {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn)
    (a b r : ℝ) :
    HasDerivAt (fun r' ↦ charSolL h₀ hn a b r') (charSolLDerivR h₀ hn a b r) r := by
  have hχ : Continuous (fun p : ℝ × ℝ ↦ incomingChar hn b p.2 p.1) :=
    continuous_incomingChar_comp hε₀ hε₁ hh continuous_const continuous_snd continuous_fst
  have he : Continuous (fun p : ℝ × ℝ ↦ charExpE hn p.1 b p.2) :=
    continuous_charExpE_comp hε₀ hε₁ hh continuous_fst continuous_const continuous_snd
  have hcs : Continuous (fun p : ℝ × ℝ ↦ charSensitivity hn b p.2 p.1) :=
    continuous_charSensitivity_comp hε₀ hε₁ hh continuous_const continuous_snd continuous_fst
  have hip : Continuous (fun p : ℝ × ℝ ↦ charIntIpDeriv hn p.1 b p.2) :=
    continuous_charIntIpDeriv_comp hε₀ hε₁ hh continuous_fst continuous_const continuous_snd
  have hF : Continuous (uncurry fun u r' ↦
      sExt hn u (incomingChar hn b r' u) / charExpE hn u b r') :=
    (continuous_sExt_comp hε₀ hε₁ hh continuous_fst hχ).div he fun _ ↦ (Real.exp_pos _).ne'
  have hFt : Continuous (uncurry fun u r' ↦
      sExtDeriv hn u (incomingChar hn b r' u) * charSensitivity hn b r' u / charExpE hn u b r' -
        (sExt hn u (incomingChar hn b r' u) / charExpE hn u b r') * charIntIpDeriv hn u b r') :=
    (((continuous_sExtDeriv_comp hε₀ hε₁ hh continuous_fst hχ).mul hcs).div he
      fun _ ↦ (Real.exp_pos _).ne').sub
      (((continuous_sExt_comp hε₀ hε₁ hh continuous_fst hχ).div he
        fun _ ↦ (Real.exp_pos _).ne').mul hip)
  have hd_term (u r' : ℝ) :
      HasDerivAt (fun t ↦ sExt hn u (incomingChar hn b t u) / charExpE hn u b t)
        (sExtDeriv hn u (incomingChar hn b r' u) *
          charSensitivity hn b r' u / charExpE hn u b r' -
          (sExt hn u (incomingChar hn b r' u) / charExpE hn u b r') *
            charIntIpDeriv hn u b r') r' := by
    have hnum : HasDerivAt (fun t ↦ sExt hn u (incomingChar hn b t u))
        (sExtDeriv hn u (incomingChar hn b r' u) * charSensitivity hn b r' u) r' :=
      (hasDerivAt_sExt hε₀ hε₁ hh u _).comp r' (hasDerivAt_incomingChar_r1 hε₀ hε₁ hh b r' u)
    have hden := hasDerivAt_charExpE_r hε₀ hε₁ hh u b r'
    refine (hnum.div hden (Real.exp_pos _).ne').congr_deriv ?_
    have hne : charExpE hn u b r' ≠ 0 := (Real.exp_pos _).ne'
    change (sExtDeriv hn u (incomingChar hn b r' u) * charSensitivity hn b r' u *
      charExpE hn u b r' - sExt hn u (incomingChar hn b r' u) * charExpEDeriv hn u b r') /
      charExpE hn u b r' ^ 2 = _
    rw [charExpEDeriv]; field_simp [hne]
  have hI := hasDerivAt_intervalIntegral_param hF hFt hd_term 0 a r
  have h0 := (hasDerivAt_h0Ext hh₀ _).comp r (hasDerivAt_incomingChar_r1 hε₀ hε₁ hh b r 0)
  exact (hasDerivAt_charExpE_r hε₀ hε₁ hh a b r).mul (h0.add hI)

private lemma charSolL_flow {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) (a b b' r : ℝ) :
    charSolL h₀ hn a b' r = charSolL h₀ hn a b (incomingChar hn b' r b) := by
  have heq : ∀ s, incomingChar hn b' r s = incomingChar hn b (incomingChar hn b' r b) s :=
    fun s ↦ (incomingChar_flow hε₀ hε₁ hh b' r b s).symm
  dsimp only [charSolL, charExpE, charIntJ]
  congr 1
  · congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ by rw [heq θ]
  · congr 1
    · rw [heq 0]
    · refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [heq u]; congr 2
      exact intervalIntegral.integral_congr fun θ _ ↦ by rw [heq θ]

private lemma hasDerivAt_charSolL_b {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0)) {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn)
    (a b r : ℝ) :
    HasDerivAt (fun b' ↦ charSolL h₀ hn a b' r)
      ((metricQ hn (max b 0) (max r 0) / 2) * charSolLDerivR h₀ hn a b r) b := by
  have hr_eq := incomingChar_self hn b r
  have houter : HasDerivAt (fun r' ↦ charSolL h₀ hn a b r') (charSolLDerivR h₀ hn a b r)
      (incomingChar hn b r b) := by
    rw [hr_eq]; exact hasDerivAt_charSolL_r hε₀ hε₁ hh₀ hh a b r
  have hd_comp := HasDerivAt.comp (h := fun b' ↦ incomingChar hn b' r b) b houter
    (hasDerivAt_incomingChar_u1 hε₀ hε₁ hh b r b)
  dsimp only [Function.comp_def] at hd_comp
  have hcs1 : charSensitivity hn b r b = 1 := by simp [charSensitivity_def]
  have hcv : -charVecField hn b r = metricQ hn (max b 0) (max r 0) / 2 := by
    rw [charVecField_def, neg_neg]
  have hev : (fun b' ↦ charSolL h₀ hn a b (incomingChar hn b' r b)) =
      fun b' ↦ charSolL h₀ hn a b' r := funext fun b' ↦ (charSolL_flow hε₀ hε₁ hh a b b' r).symm
  rw [hev, hcs1, one_mul, hcv, mul_comm] at hd_comp
  exact hd_comp

private lemma charSolL_diag_contDiff_and_pde {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0)) {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) :
    ContDiff ℝ 1 (uncurry fun u r ↦ charSolL h₀ hn u u r) ∧
      (∀ u r, HasDerivAt (fun r' ↦ charSolL h₀ hn u u r') (charSolLDerivR h₀ hn u u r) r) ∧
      (∀ u ≥ 0, ∀ r ≥ 0,
        incomingDeriv (metricQ hn) (fun u r ↦ charSolL h₀ hn u u r) u r -
          charCoeffP hn u r * charSolL h₀ hn u u r = linearizedSourceS hn u r) := by
  let g : ℝ → ℝ → ℝ := fun u r ↦ charSolL h₀ hn u u r
  let gu : ℝ → ℝ → ℝ := fun u r ↦
    pExt hn u (incomingChar hn u r u) * charSolL h₀ hn u u r + sExt hn u (incomingChar hn u r u) +
      (metricQ hn (max u 0) (max r 0) / 2) * charSolLDerivR h₀ hn u u r
  let gr : ℝ → ℝ → ℝ := fun u r ↦ charSolLDerivR h₀ hn u u r
  have hgu_d : ∀ u r, HasDerivAt (fun u' ↦ g u' r) (gu u r) u := fun u r ↦ by
    have hχr : Continuous (fun p : ℝ × ℝ ↦ incomingChar hn p.2 r p.1) :=
      continuous_incomingChar_comp hε₀ hε₁ hh continuous_snd continuous_const continuous_fst
    have hfu_c : Continuous (uncurry fun a b ↦
        pExt hn a (incomingChar hn b r a) * charSolL h₀ hn a b r +
          sExt hn a (incomingChar hn b r a)) :=
      ((continuous_pExt_comp hε₀ hε₁ hh continuous_fst hχr).mul
        (continuous_charSolL_comp hε₀ hε₁ hh₀ hh continuous_fst continuous_snd continuous_const)
      ).add (continuous_sExt_comp hε₀ hε₁ hh continuous_fst hχr)
    have hfr_c : Continuous (uncurry fun a b ↦
        (metricQ hn (max b 0) (max r 0) / 2) * charSolLDerivR h₀ hn a b r) :=
      (((continuousOn_metricQ hε₀ hε₁ hh).comp_continuous
        ((continuous_snd.max continuous_const).prodMk continuous_const)
        fun p ↦ ⟨le_max_right p.2 0, le_max_right r 0⟩).div_const 2).mul
        (continuous_charSolLDerivR_comp hε₀ hε₁ hh₀ hh
          continuous_fst continuous_snd continuous_const)
    have hf := hasFDerivAt_prod_of_continuous_partials
      (f := fun a b ↦ charSolL h₀ hn a b r)
      (fu := fun a b ↦ pExt hn a (incomingChar hn b r a) * charSolL h₀ hn a b r +
        sExt hn a (incomingChar hn b r a))
      (fr := fun a b ↦ (metricQ hn (max b 0) (max r 0) / 2) * charSolLDerivR h₀ hn a b r)
      (fun a b ↦ hasDerivAt_charSolL_a hε₀ hε₁ hh a b r)
      (fun a b ↦ hasDerivAt_charSolL_b hε₀ hε₁ hh₀ hh a b r) hfu_c hfr_c u u
    exact (hf.comp_hasDerivAt (f := fun t : ℝ ↦ (t, t)) u
      ((hasDerivAt_id u).prodMk (hasDerivAt_id u))).congr_deriv (by
        dsimp [gu]; simp [incomingChar_self])
  have hgr_d : ∀ u r, HasDerivAt (fun r' ↦ g u r') (gr u r) r :=
    fun u r ↦ hasDerivAt_charSolL_r hε₀ hε₁ hh₀ hh u u r
  have hgu_c : Continuous (uncurry gu) := by
    have hχ : Continuous (fun p : ℝ × ℝ ↦ incomingChar hn p.1 p.2 p.1) :=
      continuous_incomingChar_comp hε₀ hε₁ hh continuous_fst continuous_snd continuous_fst
    have h1 := (continuous_pExt_comp hε₀ hε₁ hh continuous_fst hχ).mul
      (continuous_charSolL_comp hε₀ hε₁ hh₀ hh continuous_fst continuous_fst continuous_snd)
    have h2 := continuous_sExt_comp hε₀ hε₁ hh continuous_fst hχ
    have h3 := (((continuousOn_metricQ hε₀ hε₁ hh).comp_continuous continuous_clamp
      fun p ↦ ⟨le_max_right p.1 0, le_max_right p.2 0⟩).div_const 2).mul
      (continuous_charSolLDerivR_comp hε₀ hε₁ hh₀ hh continuous_fst continuous_fst continuous_snd)
    exact (h1.add h2).add h3
  have hgr_c : Continuous (uncurry gr) :=
    continuous_charSolLDerivR_comp hε₀ hε₁ hh₀ hh continuous_fst continuous_fst continuous_snd
  have hcd : ContDiff ℝ 1 (uncurry g) := by
    rw [contDiff_one_iff_hasFDerivAt]
    refine ⟨fun p ↦ gu p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      gr p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ, ?_, fun ⟨u, r⟩ ↦
      hasFDerivAt_prod_of_continuous_partials hgu_d hgr_d hgu_c hgr_c u r⟩
    exact (hgu_c.smul continuous_const).add (hgr_c.smul continuous_const)
  refine ⟨hcd, hgr_d, fun u hu r hr ↦ ?_⟩
  rw [incomingDeriv_def, (hgu_d u r).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 u hu),
    (hgr_d u r).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 r hr)]
  dsimp only [gu, gr]
  rw [incomingChar_self, max_eq_left hu, max_eq_left hr]
  have hp_eq : pExt hn u r = charCoeffP hn u r := by simp [pExt, extIciC1_def, hu, hr]
  have hs_eq : sExt hn u r = linearizedSourceS hn u r := by simp [sExt, extIciC1_def, hu, hr]
  rw [hp_eq, hs_eq]; ring

private lemma linearizedStepFormula_eq_charSolL {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) {u₁ r₁ : ℝ} (hu₁ : 0 ≤ u₁)
    (hr₁ : 0 ≤ r₁) :
    linearizedStepFormula h₀ hn u₁ r₁ = charSolL h₀ hn u₁ u₁ r₁ := by
  have hp_c : Continuous (fun θ ↦ pExt hn θ (incomingChar hn u₁ r₁ θ)) :=
    continuous_pExt_comp hε₀ hε₁ hh continuous_id
      (continuous_incomingChar_comp hε₀ hε₁ hh continuous_const continuous_const continuous_id)
  have he_mul : ∀ u ∈ uIcc 0 u₁,
      charExpE hn u₁ u₁ r₁ / charExpE hn u u₁ r₁ =
        Real.exp (∫ θ in u..u₁, charCoeffP hn θ (incomingChar hn u₁ r₁ θ)) := fun u hu ↦ by
    rw [uIcc_of_le hu₁] at hu
    rw [charExpE, charExpE, ← Real.exp_sub]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hp_c.intervalIntegrable (μ := volume) 0 u) (hp_c.intervalIntegrable (μ := volume) u u₁)
    have hsub : (∫ θ in (0 : ℝ)..u₁, pExt hn θ (incomingChar hn u₁ r₁ θ)) -
        (∫ θ in (0 : ℝ)..u, pExt hn θ (incomingChar hn u₁ r₁ θ)) =
        ∫ θ in u..u₁, pExt hn θ (incomingChar hn u₁ r₁ θ) := by linarith
    rw [hsub]; congr 1
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le hu.2] at hθ
    have hθ0 : 0 ≤ θ := hu.1.trans hθ.1
    have hχ : 0 ≤ incomingChar hn u₁ r₁ θ := incomingChar_nonneg hε₀ hε₁ hh hθ0 hθ.2 hr₁
    simp [pExt, extIciC1_def, hθ0, hχ]
  have h0_eq : h0Ext h₀ (incomingChar hn u₁ r₁ 0) = h₀ (incomingChar hn u₁ r₁ 0) := by
    have := incomingChar_nonneg hε₀ hε₁ hh le_rfl hu₁ hr₁
    simp [h0Ext, extIciC1_def, this]
  have he1_eq : charExpE hn u₁ u₁ r₁ =
      Real.exp (∫ θ in (0 : ℝ)..u₁, charCoeffP hn θ (incomingChar hn u₁ r₁ θ)) := by
    have := he_mul 0 left_mem_uIcc
    simpa [charExpE] using this
  rw [charSolL, charIntJ, mul_add, h0_eq, ← intervalIntegral.integral_const_mul,
    linearizedStepFormula_def, ← he1_eq, mul_comm (h₀ _)]
  congr 1; refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le hu₁] at hu
  have hχ : 0 ≤ incomingChar hn u₁ r₁ u := incomingChar_nonneg hε₀ hε₁ hh hu.1 hu.2 hr₁
  have hs_eq : sExt hn u (incomingChar hn u₁ r₁ u) =
      linearizedSourceS hn u (incomingChar hn u₁ r₁ u) := by
    simp [sExt, extIciC1_def, hu.1, hχ]
  rw [← he_mul u (uIcc_of_le hu₁ ▸ hu), hs_eq]; ring

/-- General characteristic solution formula for any `C¹` solution `w` of the linear transport PDE
`D_n w - charCoeffP hn * w = F` on `[0, ∞) × [0, ∞)` with continuous source `F`. -/
theorem transport_eq_char_integral {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn w F : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn)
    (hw : ContDiffOn ℝ 1 (uncurry w) (Ici 0 ×ˢ Ici 0))
    (hF : ContinuousOn (uncurry F) (Ici 0 ×ˢ Ici 0))
    (hpde : ∀ u ≥ 0, ∀ r ≥ 0,
      incomingDeriv (metricQ hn) w u r - charCoeffP hn u r * w u r = F u r)
    {u₁ r₁ : ℝ} (hu₁ : 0 ≤ u₁) (hr₁ : 0 ≤ r₁) :
    w u₁ r₁ =
      w 0 (incomingChar hn u₁ r₁ 0) *
          Real.exp (∫ θ in (0 : ℝ)..u₁, charCoeffP hn θ (incomingChar hn u₁ r₁ θ)) +
        ∫ u in (0 : ℝ)..u₁, F u (incomingChar hn u₁ r₁ u) *
          Real.exp (∫ θ in u..u₁, charCoeffP hn θ (incomingChar hn u₁ r₁ θ)) := by
  rcases eq_or_lt_of_le hu₁ with rfl | hu₁_pos
  · simp [incomingChar_self]
  · let χ : ℝ → ℝ := incomingChar hn u₁ r₁
    let E : ℝ → ℝ := fun s ↦ Real.exp (∫ θ in (0 : ℝ)..s, pExt hn θ (χ θ))
    let Φ : ℝ → ℝ := fun s ↦ w s (χ s) / E s
    have hχ_c : Continuous χ :=
      continuous_incomingChar_comp hε₀ hε₁ hh continuous_const continuous_const continuous_id
    have hp_c : Continuous (fun θ ↦ pExt hn θ (χ θ)) :=
      continuous_pExt_comp hε₀ hε₁ hh continuous_id hχ_c
    have hE_c : Continuous E :=
      Real.continuous_exp.comp (continuous_intervalIntegral_param
        (hp_c.comp continuous_fst) (fun _ ↦ 0) id continuous_const continuous_id)
    have hχ_mem : ∀ s ∈ Icc 0 u₁, (s, χ s) ∈ Ici 0 ×ˢ Ici 0 := fun s hs ↦
      ⟨hs.1, incomingChar_nonneg hε₀ hε₁ hh hs.1 hs.2 hr₁⟩
    have hΦ_c : ContinuousOn Φ (Icc 0 u₁) :=
      (hw.continuousOn.comp (continuous_id.prodMk hχ_c).continuousOn hχ_mem).div hE_c.continuousOn
        fun _ _ ↦ (Real.exp_pos _).ne'
    have hΦ_d : ∀ s ∈ Ioo 0 u₁, HasDerivAt Φ (F s (χ s) / E s) s := fun s hs ↦ by
      have hs0 : 0 < s := hs.1
      have hχ_pos : 0 < χ s := by
        have hlb := incomingChar_lower_bound hε₀ hε₁ hh le_rfl hs.1.le hs.2.le hr₁
        have hk := estK_pos ε (xNorm ε hn)
        have hsub : 0 < u₁ - s := sub_pos.mpr hs.2
        nlinarith
      have hopen : (s, χ s) ∈ interior (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) := by
        rw [interior_prod_eq, interior_Ici]; exact ⟨hs0, hχ_pos⟩
      have hnhds : Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) ∈ 𝓝 (s, χ s) :=
        mem_of_superset (isOpen_interior.mem_nhds hopen) interior_subset
      have hf_at : HasFDerivAt (uncurry w)
          (fderivWithin ℝ (uncurry w) (Ici 0 ×ˢ Ici 0) (s, χ s)) (s, χ s) :=
        (hw.differentiableOn one_ne_zero (s, χ s) ⟨hs0.le, hχ_pos.le⟩).hasFDerivWithinAt.hasFDerivAt
          hnhds
      have hdu : derivWithin (fun u' ↦ w u' (χ s)) (Ici 0) s =
          fderivWithin ℝ (uncurry w) (Ici 0 ×ˢ Ici 0) (s, χ s) (1, 0) :=
        (HasFDerivWithinAt.comp (f := fun u' ↦ (u', χ s)) (g := uncurry w) (t := Ici 0 ×ˢ Ici 0) s
          hf_at.hasFDerivWithinAt
          ((hasFDerivAt_prodMk_left s (χ s)).hasFDerivWithinAt (s := Ici 0))
          fun _ hu' ↦ ⟨hu', hχ_pos.le⟩).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Ici 0 s hs0.le)
      have hdr : derivWithin (w s) (Ici 0) (χ s) =
          fderivWithin ℝ (uncurry w) (Ici 0 ×ˢ Ici 0) (s, χ s) (0, 1) :=
        (HasFDerivWithinAt.comp (f := fun r' ↦ (s, r')) (g := uncurry w) (t := Ici 0 ×ˢ Ici 0)
          (χ s) hf_at.hasFDerivWithinAt
          ((hasFDerivAt_prodMk_right s (χ s)).hasFDerivWithinAt (s := Ici 0))
          fun _ hr' ↦ ⟨hs0.le, hr'⟩).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Ici 0 (χ s) hχ_pos.le)
      have hp_d : HasDerivAt (fun u ↦ (u, χ u)) (1, -(metricQ hn s (χ s) / 2)) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_incomingChar hε₀ hε₁ hh hs0.le hs.2.le hr₁)
      have hw_d : HasDerivAt (fun u ↦ w u (χ u)) (incomingDeriv (metricQ hn) w s (χ s)) s := by
        refine (hf_at.comp_hasDerivAt (f := fun u ↦ (u, χ u)) s hp_d).congr_deriv ?_
        have hlin : fderivWithin ℝ (uncurry w) (Ici 0 ×ˢ Ici 0) (s, χ s)
            (1, -(metricQ hn s (χ s) / 2)) =
            fderivWithin ℝ (uncurry w) (Ici 0 ×ˢ Ici 0) (s, χ s) (1, 0) -
              (metricQ hn s (χ s) / 2) *
                fderivWithin ℝ (uncurry w) (Ici 0 ×ˢ Ici 0) (s, χ s) (0, 1) := by
          have hvec : ((1 : ℝ), -(metricQ hn s (χ s) / 2)) =
              ((1 : ℝ), (0 : ℝ)) + (-(metricQ hn s (χ s) / 2)) • ((0 : ℝ), (1 : ℝ)) := by
            ext <;> simp
          rw [hvec, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, smul_eq_mul]; ring
        change fderivWithin ℝ (uncurry w) (Ici 0 ×ˢ Ici 0) (s, χ s)
          (1, -(metricQ hn s (χ s) / 2)) = _
        rw [hlin, ← hdu, ← hdr, incomingDeriv_def]
      have hE_d : HasDerivAt E (E s * pExt hn s (χ s)) s :=
        (intervalIntegral.integral_hasDerivAt_right (hp_c.intervalIntegrable 0 s)
          (hp_c.stronglyMeasurableAtFilter volume (𝓝 s)) hp_c.continuousAt).exp
      refine (hw_d.div hE_d (Real.exp_pos _).ne').congr_deriv ?_
      have hp_eq : pExt hn s (χ s) = charCoeffP hn s (χ s) := by
        simp [pExt, extIciC1_def, hs0.le, hχ_pos.le]
      have hne : E s ≠ 0 := (Real.exp_pos _).ne'
      have hpde_s := hpde s hs0.le (χ s) hχ_pos.le
      rw [hp_eq]; field_simp [hne]; rw [← hpde_s]; ring
    have hint_c : ContinuousOn (fun s ↦ F s (χ s) / E s) (Icc 0 u₁) :=
      (hF.comp (continuous_id.prodMk hχ_c).continuousOn hχ_mem).div hE_c.continuousOn
        fun _ _ ↦ (Real.exp_pos _).ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hu₁_pos hΦ_d
      (hint_c.intervalIntegrable_of_Icc hu₁_pos.le)
      ((hΦ_c 0 (left_mem_Icc.mpr hu₁_pos.le)).mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hu₁_pos) Ioo_subset_Icc_self)))
      ((hΦ_c u₁ (right_mem_Icc.mpr hu₁_pos.le)).mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hu₁_pos) Ioo_subset_Icc_self)))
    have he_mul : ∀ u ∈ uIcc 0 u₁,
        E u₁ / E u = Real.exp (∫ θ in u..u₁, charCoeffP hn θ (χ θ)) := fun u hu ↦ by
      rw [uIcc_of_le hu₁] at hu
      rw [← Real.exp_sub]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hp_c.intervalIntegrable (μ := volume) 0 u) (hp_c.intervalIntegrable (μ := volume) u u₁)
      have hsub : (∫ θ in (0 : ℝ)..u₁, pExt hn θ (χ θ)) - (∫ θ in (0 : ℝ)..u, pExt hn θ (χ θ)) =
          ∫ θ in u..u₁, pExt hn θ (χ θ) := by linarith
      rw [hsub]; congr 1
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le hu.2] at hθ
      have hθ0 : 0 ≤ θ := hu.1.trans hθ.1
      have hχθ : 0 ≤ χ θ := incomingChar_nonneg hε₀ hε₁ hh hθ0 hθ.2 hr₁
      simp [pExt, extIciC1_def, hθ0, hχθ]
    have hΦ0 : Φ 0 = w 0 (χ 0) := by simp [Φ, E]
    have hΦ1 : Φ u₁ = w u₁ r₁ / E u₁ := by simp [Φ, χ, incomingChar_self]
    have hmul : w u₁ r₁ = w 0 (χ 0) * E u₁ + E u₁ * ∫ u in (0 : ℝ)..u₁, F u (χ u) / E u := by
      have hne : E u₁ ≠ 0 := (Real.exp_pos _).ne'
      rw [hΦ1, hΦ0] at hftc
      have h1 : w u₁ r₁ / E u₁ = w 0 (χ 0) + ∫ u in (0 : ℝ)..u₁, F u (χ u) / E u := by linarith
      calc w u₁ r₁ = E u₁ * (w u₁ r₁ / E u₁) := by field_simp [hne]
        _ = w 0 (χ 0) * E u₁ + E u₁ * ∫ u in (0 : ℝ)..u₁, F u (χ u) / E u := by rw [h1]; ring
    have he1 := he_mul 0 (left_mem_uIcc)
    have hE0 : E 0 = 1 := by simp [E]
    rw [hE0, div_one] at he1
    have hmul' : w u₁ r₁ =
        w 0 (χ 0) * Real.exp (∫ θ in (0 : ℝ)..u₁, charCoeffP hn θ (χ θ)) +
          E u₁ * ∫ u in (0 : ℝ)..u₁, F u (χ u) / E u := by
      rw [hmul, he1]
    rw [hmul', ← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [← he_mul u hu]; ring

/-- Representation `\eqref{hn}` for every classical solution of `IsLinearizedStep h₀ hn hn1`. -/
theorem linearizedStep_eq_char_integral {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} {hn hn1 : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn)
    (hstep : IsLinearizedStep h₀ hn hn1) {u₁ r₁ : ℝ} (hu₁ : 0 ≤ u₁) (hr₁ : 0 ≤ r₁) :
    hn1 u₁ r₁ = linearizedStepFormula h₀ hn u₁ r₁ := by
  rw [isLinearizedStep_iff] at hstep
  have hS : ContinuousOn (uncurry (linearizedSourceS hn)) (Ici 0 ×ˢ Ici 0) :=
    (((continuousOn_charCoeffP hε₀ hε₁ hh).neg).mul (continuousOn_radialAvg_slice hh)).congr
      fun _ _ ↦ (linearizedSourceS_def _ _ _).symm
  have hw := transport_eq_char_integral hε₀ hε₁ hh hstep.1 hS (fun u hu r hr ↦ by
    simpa [charCoeffP_def, linearizedSourceS_def] using hstep.2.2 u hu r hr) hu₁ hr₁
  rw [hw, linearizedStepFormula_def, hstep.2.1 _ (incomingChar_nonneg hε₀ hε₁ hh le_rfl hu₁ hr₁)]

/-- `linearizedStepFormula h₀ hn` solves `IsLinearizedStep h₀ hn`. -/
theorem isLinearizedStep_linearizedStepFormula {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0)) {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) :
    IsLinearizedStep h₀ hn (linearizedStepFormula h₀ hn) := by
  obtain ⟨hcd, _, hpde⟩ := charSolL_diag_contDiff_and_pde hε₀ hε₁ hh₀ hh
  rw [isLinearizedStep_iff]
  have heq : EqOn (uncurry (linearizedStepFormula h₀ hn))
      (uncurry fun u r ↦ charSolL h₀ hn u u r) (Ici 0 ×ˢ Ici 0) :=
    fun p hp ↦ linearizedStepFormula_eq_charSolL hε₀ hε₁ hh hp.1 hp.2
  have hcd' : ContDiffOn ℝ 1 (uncurry (linearizedStepFormula h₀ hn)) (Ici 0 ×ˢ Ici 0) :=
    hcd.contDiffOn.congr heq
  refine ⟨hcd', fun r hr ↦ ?_, fun u hu r hr ↦ ?_⟩
  · simp [linearizedStepFormula_def, incomingChar_self]
  · have hdu : derivWithin (fun u' ↦ linearizedStepFormula h₀ hn u' r) (Ici 0) u =
        derivWithin (fun u' ↦ charSolL h₀ hn u' u' r) (Ici 0) u :=
      derivWithin_congr
        (fun u' (hu' : 0 ≤ u') ↦ heq (show (u', r) ∈ Ici 0 ×ˢ Ici 0 from ⟨hu', hr⟩))
        (heq (show (u, r) ∈ Ici 0 ×ˢ Ici 0 from ⟨hu, hr⟩))
    have hdr : derivWithin (linearizedStepFormula h₀ hn u) (Ici 0) r =
        derivWithin (fun r' ↦ charSolL h₀ hn u u r') (Ici 0) r :=
      derivWithin_congr
        (fun r' (hr' : 0 ≤ r') ↦ heq (show (u, r') ∈ Ici 0 ×ˢ Ici 0 from ⟨hu, hr'⟩))
        (heq (show (u, r) ∈ Ici 0 ×ˢ Ici 0 from ⟨hu, hr⟩))
    have hu_eq : linearizedStepFormula h₀ hn u r = charSolL h₀ hn u u r :=
      heq (show (u, r) ∈ Ici 0 ×ˢ Ici 0 from ⟨hu, hr⟩)
    rw [incomingDeriv_def, hdu, hdr, hu_eq]
    simpa [charCoeffP_def, linearizedSourceS_def, incomingDeriv_def] using hpde u hu r hr

/-- Existence and uniqueness on `[0, ∞) × [0, ∞)` for the linearized step equation `\eqref{l-1}`. -/
theorem existsUnique_linearizedStep {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0)) {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) :
    IsLinearizedStep h₀ hn (linearizedStepFormula h₀ hn) ∧
      ∀ hn1, IsLinearizedStep h₀ hn hn1 → ∀ u ≥ 0, ∀ r ≥ 0,
        hn1 u r = linearizedStepFormula h₀ hn u r :=
  ⟨isLinearizedStep_linearizedStepFormula hε₀ hε₁ hh₀ hh,
    fun _ hstep _ hu _ hr ↦ linearizedStep_eq_char_integral hε₀ hε₁ hh hstep hu hr⟩

/-- Exact characteristic integral formula `\eqref{phn}` for `∂_r h_{n+1}` on `[0, ∞) × [0, ∞)`. -/
theorem derivWithin_linearizedStep_r_eq_integral {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0)) {hn hn1 : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn)
    (hstep : IsLinearizedStep h₀ hn hn1) {u₁ r₁ : ℝ} (hu₁ : 0 ≤ u₁) (hr₁ : 0 ≤ r₁) :
    derivWithin (hn1 u₁) (Ici 0) r₁ =
      derivWithin h₀ (Ici 0) (incomingChar hn u₁ r₁ 0) *
          Real.exp (∫ θ in (0 : ℝ)..u₁, 2 * charCoeffP hn θ (incomingChar hn u₁ r₁ θ)) +
        ∫ u in (0 : ℝ)..u₁, linearizedStepSourceF1 hn hn1 u (incomingChar hn u₁ r₁ u) *
          Real.exp (∫ θ in u..u₁, 2 * charCoeffP hn θ (incomingChar hn u₁ r₁ θ)) := by
  obtain ⟨_, hgr_d, _⟩ := charSolL_diag_contDiff_and_pde hε₀ hε₁ hh₀ hh
  have heq : EqOn (hn1 u₁) (fun r' ↦ charSolL h₀ hn u₁ u₁ r') (Ici 0) := fun r' hr' ↦
    (linearizedStep_eq_char_integral hε₀ hε₁ hh hstep hu₁ hr').trans
      (linearizedStepFormula_eq_charSolL hε₀ hε₁ hh hu₁ hr')
  rw [derivWithin_congr heq (heq hr₁),
    (hgr_d u₁ r₁).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 r₁ hr₁)]
  let χ : ℝ → ℝ := incomingChar hn u₁ r₁
  let E : ℝ → ℝ := fun u ↦ charExpE hn u u₁ r₁
  let K : ℝ → ℝ := fun θ ↦ charSensitivity hn u₁ r₁ θ
  let A : ℝ → ℝ := fun u ↦ sExt hn u (χ u) / E u
  let B : ℝ → ℝ := fun θ ↦ pExtDeriv hn θ (χ θ) * K θ
  let C : ℝ → ℝ := fun u ↦ sExtDeriv hn u (χ u) * K u / E u
  have hχ_c : Continuous χ :=
    continuous_incomingChar_comp hε₀ hε₁ hh continuous_const continuous_const continuous_id
  have hp_c : Continuous (fun θ ↦ pExt hn θ (χ θ)) :=
    continuous_pExt_comp hε₀ hε₁ hh continuous_id hχ_c
  have hE_c : Continuous E :=
    continuous_charExpE_comp hε₀ hε₁ hh continuous_id continuous_const continuous_const
  have hK_c : Continuous K :=
    continuous_charSensitivity_comp hε₀ hε₁ hh continuous_const continuous_const continuous_id
  have hA_c : Continuous A :=
    (continuous_sExt_comp hε₀ hε₁ hh continuous_id hχ_c).div hE_c fun _ ↦ (Real.exp_pos _).ne'
  have hB_c : Continuous B :=
    (continuous_pExtDeriv_comp hε₀ hε₁ hh continuous_id hχ_c).mul hK_c
  have hC_c : Continuous C :=
    ((continuous_sExtDeriv_comp hε₀ hε₁ hh continuous_id hχ_c).mul hK_c).div hE_c
      fun _ ↦ (Real.exp_pos _).ne'
  have hAB_c : Continuous (fun u ↦ A u * ∫ θ in (0 : ℝ)..u, B θ) :=
    hA_c.mul (continuous_intervalIntegral_param (hB_c.comp continuous_fst)
      (fun _ ↦ 0) id continuous_const continuous_id)
  have hK_eq : ∀ u ∈ uIcc 0 u₁, K u = E u₁ / E u := fun u hu ↦ by
    rw [uIcc_of_le hu₁] at hu
    dsimp only [K, E, charExpE]
    rw [charSensitivity_def, ← Real.exp_sub]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hp_c.intervalIntegrable (μ := volume) 0 u) (hp_c.intervalIntegrable (μ := volume) u u₁)
    have hsub : (∫ θ in (0 : ℝ)..u₁, pExt hn θ (χ θ)) - (∫ θ in (0 : ℝ)..u, pExt hn θ (χ θ)) =
        ∫ θ in u..u₁, pExt hn θ (χ θ) := by linarith
    rw [hsub]; congr 1
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le hu.2] at hθ
    have hθ0 : 0 ≤ θ := hu.1.trans hθ.1
    have hχθ : 0 ≤ χ θ := incomingChar_nonneg hε₀ hε₁ hh hθ0 hθ.2 hr₁
    rw [charVecFieldDeriv_def, max_eq_left hθ0, max_eq_left hχθ,
      ← charCoeffP_eq_derivWithin hε₀ hε₁ hh hθ0 hχθ, neg_neg]
    simp [pExt, extIciC1_def, hθ0, hχθ]
  have hE_sq : ∀ u ∈ uIcc 0 u₁, E u₁ * (K u / E u) =
      Real.exp (∫ θ in u..u₁, 2 * charCoeffP hn θ (χ θ)) := fun u hu ↦ by
    have hK_exp : E u₁ / E u = Real.exp (∫ θ in u..u₁, charCoeffP hn θ (χ θ)) := by
      rw [← hK_eq u hu]
      rw [uIcc_of_le hu₁] at hu
      dsimp only [K]
      rw [charSensitivity_def]
      congr 1; refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le hu.2] at hθ
      have hθ0 : 0 ≤ θ := hu.1.trans hθ.1
      have hχθ : 0 ≤ χ θ := incomingChar_nonneg hε₀ hε₁ hh hθ0 hθ.2 hr₁
      rw [charVecFieldDeriv_def, max_eq_left hθ0, max_eq_left hχθ,
        ← charCoeffP_eq_derivWithin hε₀ hε₁ hh hθ0 hχθ, neg_neg]
    rw [hK_eq u hu, show E u₁ * (E u₁ / E u / E u) = (E u₁ / E u) ^ 2 by ring,
      hK_exp, show (Real.exp (∫ θ in u..u₁, charCoeffP hn θ (χ θ))) ^ 2 =
        Real.exp (2 * ∫ θ in u..u₁, charCoeffP hn θ (χ θ)) by
        rw [sq, ← Real.exp_add, two_mul],
      intervalIntegral.integral_const_mul]
  have hswap := integral_mul_integral_swap hu₁ hA_c.continuousOn hB_c.continuousOn
  have hIp : ∀ u, charIntIpDeriv hn u u₁ r₁ = ∫ θ in (0 : ℝ)..u, B θ := fun _ ↦ rfl
  have hJ : charIntJ h₀ hn u₁ u₁ r₁ = h0Ext h₀ (χ 0) + ∫ u in (0 : ℝ)..u₁, A u := rfl
  have hJ_d : charIntJDeriv h₀ hn u₁ u₁ r₁ =
      derivWithin h₀ (Ici 0) (max (χ 0) 0) * K 0 +
        ((∫ u in (0 : ℝ)..u₁, C u) - ∫ u in (0 : ℝ)..u₁, A u * ∫ θ in (0 : ℝ)..u, B θ) := by
    rw [charIntJDeriv, ← intervalIntegral.integral_sub (hC_c.intervalIntegrable 0 u₁)
      (hAB_c.intervalIntegrable 0 u₁)]
    congr 1
  have hexp_L : charSolLDerivR h₀ hn u₁ u₁ r₁ =
      E u₁ * (derivWithin h₀ (Ici 0) (max (χ 0) 0) * K 0) +
        (E u₁ * ∫ u in (0 : ℝ)..u₁, C u) +
        E u₁ * ((∫ θ in (0 : ℝ)..u₁, B θ) * (h0Ext h₀ (χ 0) + ∫ u in (0 : ℝ)..u₁, A u) -
          ∫ θ in (0 : ℝ)..u₁, B θ * ∫ u in θ..u₁, A u) := by
    rw [charSolLDerivR, charExpEDeriv, hJ, hJ_d, hIp, hswap]; ring
  have hsub_int : (∫ θ in (0 : ℝ)..u₁, B θ) * (h0Ext h₀ (χ 0) + ∫ u in (0 : ℝ)..u₁, A u) -
      ∫ θ in (0 : ℝ)..u₁, B θ * ∫ u in θ..u₁, A u =
      ∫ θ in (0 : ℝ)..u₁, B θ * (h0Ext h₀ (χ 0) + ∫ u in (0 : ℝ)..θ, A u) := by
    rw [← intervalIntegral.integral_mul_const]
    have hBC_c : Continuous (fun θ ↦ B θ * (h0Ext h₀ (χ 0) + ∫ u in (0 : ℝ)..u₁, A u)) :=
      hB_c.mul continuous_const
    have hBI_c : Continuous (fun θ ↦ B θ * ∫ u in θ..u₁, A u) :=
      hB_c.mul (continuous_intervalIntegral_param (hA_c.comp continuous_fst) id
        (fun _ ↦ u₁) continuous_id continuous_const)
    rw [← intervalIntegral.integral_sub (hBC_c.intervalIntegrable 0 u₁)
      (hBI_c.intervalIntegrable 0 u₁)]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le hu₁] at hθ
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hA_c.intervalIntegrable (μ := volume) 0 θ) (hA_c.intervalIntegrable (μ := volume) θ u₁)
    rw [← hsp]; ring
  have hL_flow : ∀ θ ∈ uIcc 0 u₁,
      E θ * (h0Ext h₀ (χ 0) + ∫ u in (0 : ℝ)..θ, A u) = hn1 θ (χ θ) := fun θ hθ ↦ by
    rw [uIcc_of_le hu₁] at hθ
    have hθ0 := hθ.1
    have hχθ := incomingChar_nonneg hε₀ hε₁ hh hθ0 hθ.2 hr₁
    have h1 : E θ * (h0Ext h₀ (χ 0) + ∫ u in (0 : ℝ)..θ, A u) = charSolL h₀ hn θ u₁ r₁ := rfl
    rw [h1, charSolL_flow hε₀ hε₁ hh θ θ u₁ r₁,
      ← linearizedStepFormula_eq_charSolL hε₀ hε₁ hh hθ0 hχθ]
    exact (linearizedStep_eq_char_integral hε₀ hε₁ hh hstep hθ0 hχθ).symm
  have h_sum_int := (intervalIntegral.integral_add
    ((hC_c.const_mul (E u₁)).intervalIntegrable (μ := volume) 0 u₁)
    (((hB_c.mul ((continuous_const (y := h0Ext h₀ (χ 0))).add (continuous_intervalIntegral_param
      (hA_c.comp continuous_fst) (fun _ ↦ 0) id continuous_const continuous_id))
      ).const_mul (E u₁)).intervalIntegrable (μ := volume) 0 u₁)).symm
  dsimp only [Pi.mul_apply, Pi.add_apply, id_eq, Function.comp_apply] at h_sum_int
  rw [hexp_L, hsub_int, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, add_assoc (E u₁ * _), h_sum_int]
  have h0_mem : 0 ∈ uIcc 0 u₁ := left_mem_uIcc
  have hχ0 := incomingChar_nonneg hε₀ hε₁ hh le_rfl hu₁ hr₁
  have hE0 : E 0 = 1 := by simp [E, charExpE]
  have ht1 : E u₁ * (derivWithin h₀ (Ici 0) (max (χ 0) 0) * K 0) =
      derivWithin h₀ (Ici 0) (χ 0) *
        Real.exp (∫ θ in (0 : ℝ)..u₁, 2 * charCoeffP hn θ (χ θ)) := by
    have hs := hE_sq 0 h0_mem
    rw [hE0, div_one] at hs
    rw [max_eq_left hχ0]; linear_combination derivWithin h₀ (Ici 0) (χ 0) * hs
  rw [ht1]; congr 1
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  have hu_mem := hu
  rw [uIcc_of_le hu₁] at hu
  have hu0 : 0 ≤ u := hu.1
  have hχu : 0 ≤ χ u := incomingChar_nonneg hε₀ hε₁ hh hu0 hu.2 hr₁
  have hEs := hE_sq u hu_mem
  have hKs := hK_eq u hu_mem
  have hLs := hL_flow u hu_mem
  have hne : E u ≠ 0 := (Real.exp_pos _).ne'
  have hB_eq : B u = (metricQSecondDerivFormula hn u (χ u) / 2) * K u := by
    simp [B, pExtDeriv, max_eq_left hu0, max_eq_left hχu]
  have hC_eq : C u = (-(metricQSecondDerivFormula hn u (χ u) / 2) * radialAvg (hn u) (χ u) -
      charCoeffP hn u (χ u) * radialSlope hn u (χ u)) * K u / E u := by
    simp [C, sExtDeriv, max_eq_left hu0, max_eq_left hχu]
  have hE_B : E u₁ * (B u * (h0Ext h₀ (χ 0) + ∫ s in (0 : ℝ)..u, A s)) =
      (metricQSecondDerivFormula hn u (χ u) / 2) * hn1 u (χ u) *
        Real.exp (∫ θ in u..u₁, 2 * charCoeffP hn θ (χ θ)) := by
    rw [hB_eq, show E u₁ * ((metricQSecondDerivFormula hn u (χ u) / 2 * K u) *
        (h0Ext h₀ (χ 0) + ∫ s in (0 : ℝ)..u, A s)) =
      (metricQSecondDerivFormula hn u (χ u) / 2) *
        (E u * (h0Ext h₀ (χ 0) + ∫ s in (0 : ℝ)..u, A s)) * (E u₁ * (K u / E u)) from by
      field_simp [hne], hLs, hEs]
  have hE_C : E u₁ * C u =
      (-(metricQSecondDerivFormula hn u (χ u) / 2) * radialAvg (hn u) (χ u) -
        charCoeffP hn u (χ u) * radialSlope hn u (χ u)) *
        Real.exp (∫ θ in u..u₁, 2 * charCoeffP hn θ (χ θ)) := by
    rw [hC_eq, show E u₁ * ((-(metricQSecondDerivFormula hn u (χ u) / 2) * radialAvg (hn u) (χ u) -
        charCoeffP hn u (χ u) * radialSlope hn u (χ u)) * K u / E u) =
      (-(metricQSecondDerivFormula hn u (χ u) / 2) * radialAvg (hn u) (χ u) -
        charCoeffP hn u (χ u) * radialSlope hn u (χ u)) * (E u₁ * (K u / E u)) from by ring, hEs]
  rw [hE_C, hE_B, linearizedStepSourceF1_def]; ring

/-- Continuity on `[0, u₁]` of
`u ↦ exp(∫ θ in u..u₁, c * charCoeffP hn θ (incomingChar hn u₁ r₁ θ))` along an incoming null
characteristic with `r₁ ≥ 0`. -/
theorem continuousOn_exp_integral_charCoeffP {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn : ℝ → ℝ → ℝ} (hh : InSpaceX ε hn) {u₁ r₁ : ℝ} (hr₁ : 0 ≤ r₁) (c : ℝ) :
    ContinuousOn
      (fun u ↦ Real.exp (∫ θ in u..u₁, c * charCoeffP hn θ (incomingChar hn u₁ r₁ θ)))
      (Icc 0 u₁) := by
  have hχ_c := continuous_incomingChar_comp hε₀ hε₁ hh
    (continuous_const (y := u₁)) (continuous_const (y := r₁)) continuous_id
  have hI_c : Continuous (fun u ↦ ∫ θ in u..u₁, c * pExt hn θ (incomingChar hn u₁ r₁ θ)) :=
    continuous_intervalIntegral_param
      ((continuous_const.mul (continuous_pExt_comp hε₀ hε₁ hh continuous_id hχ_c)).comp
        continuous_fst)
      id (fun _ ↦ u₁) continuous_id continuous_const
  refine (Real.continuous_exp.comp hI_c).continuousOn.congr fun u hu ↦ ?_
  congr 1; refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [uIcc_of_le hu.2] at hθ
  have hθ0 := hu.1.trans hθ.1
  simp [pExt, extIciC1_def, hθ0, incomingChar_nonneg hε₀ hε₁ hh hθ0 hθ.2 hr₁]

end Papers.arxiv_2404_19493
