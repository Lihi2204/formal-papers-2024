module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Schild, Mario Räth, Klaus Hallatschek,
   Katharina Kormann, "Convergence of Splitting Methods on Rotating Grids for the Magnetized
   Vlasov Equation", arXiv:2406.09941, https://arxiv.org/abs/2406.09941, DOI:
   https://doi.org/10.1137/24m1659327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09941.RotatingStepMerging

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local $O(|h|^3)$ Residual Bounds for Rotating-Frame Strang Splitting (`arXiv:2406.09941`)

Proves explicit third-order local truncation bounds on `‖R₁(h) + R₃(h)‖`, `‖R₂(h)‖`, and the full
single-step residual `‖R(h)‖ = ‖rotStrangFlow - rotVlasovFlow‖` in the rotating velocity frame.

## Main declarations

- `rotResidualR13Const`, `norm_rotResidualR1_add_R3_le`.
- `rotResidualR2Const`, `norm_rotResidualR2_le`.
- `rotResidualConst`, `norm_rotResidual_le`, `norm_rotStrangFlow_sub_rotVlasovFlow_le`.

## Source correspondence

- `Paper.tex` (`arXiv:2406.09941`): Section 3.3, paragraphs
  *Residuals $R_1(h) + R_3(h)$* and *Residual $R_2(h)$* (lines 877–926).

-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2406_09941

private lemma abs_sub_le_of_mem_uIcc {t₀ h s : ℝ} (hs : s ∈ uIcc t₀ (t₀ + h)) :
    |s - t₀| ≤ |h| := by
  rcases le_total t₀ (t₀ + h) with hle | hge
  · rw [uIcc_of_le hle] at hs
    have h0 : 0 ≤ h := by linarith
    have hs0 : 0 ≤ s - t₀ := by linarith [hs.1]
    rw [abs_of_nonneg hs0, abs_of_nonneg h0]; linarith [hs.2]
  · rw [uIcc_of_ge hge] at hs
    have h0 : h ≤ 0 := by linarith
    have hs0 : s - t₀ ≤ 0 := by linarith [hs.2]
    rw [abs_of_nonpos hs0, abs_of_nonpos h0]; linarith [hs.1]

private lemma half_mem_uIcc {t₀ h : ℝ} : t₀ + h / 2 ∈ uIcc t₀ (t₀ + h) := by
  rcases le_total 0 h with hh | hh
  · rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩
  · rw [uIcc_of_ge (by linarith)]; exact ⟨by linarith, by linarith⟩

private lemma uIcc_half_subset {t₀ h : ℝ} : uIcc t₀ (t₀ + h / 2) ⊆ uIcc t₀ (t₀ + h) :=
  uIcc_subset_uIcc left_mem_uIcc half_mem_uIcc

private lemma uIcc_second_half_subset {t₀ h : ℝ} : uIcc (t₀ + h / 2) (t₀ + h) ⊆ uIcc t₀ (t₀ + h) :=
  uIcc_subset_uIcc half_mem_uIcc right_mem_uIcc

private lemma mem_uIcc_of_mem_uIoc {a b s : ℝ} (hs : s ∈ uIoc a b) : s ∈ uIcc a b :=
  uIoc_subset_uIcc hs

private lemma uIcc_sub_subset {t₀ h s : ℝ} (hs : s ∈ uIcc t₀ (t₀ + h)) :
    uIcc t₀ s ⊆ uIcc t₀ (t₀ + h) :=
  uIcc_subset_uIcc left_mem_uIcc hs

private lemma norm_taylor_remainder_fderiv_le
    {E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {K₂ : ℝ≥0} (hEdiff : Differentiable ℝ E) (hEf : LipschitzWith K₂ (fderiv ℝ E))
    (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖E y - E x - fderiv ℝ E x (y - x)‖ ≤ (K₂ : ℝ) * ‖y - x‖ ^ 2 := by
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun z ↦ E z - E x - fderiv ℝ E x (z - x)
  have hg_deriv : ∀ z ∈ convexHull ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 3))),
      HasFDerivWithinAt g (fderiv ℝ E z - fderiv ℝ E x)
        (convexHull ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 3)))) z := fun z _ ↦ by
    have h1 := (hEdiff z).hasFDerivAt
    have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ E x + fderiv ℝ E x (w - x))
        (fderiv ℝ E x) z := by
      have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ w - x)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) z :=
        (hasFDerivAt_id z).sub_const x
      have hlin := (fderiv ℝ E x).hasFDerivAt.comp z hsub
      have hlin' : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ E x + fderiv ℝ E x (w - x))
          ((fderiv ℝ E x).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) z :=
        hlin.const_add (E x)
      simpa only [ContinuousLinearMap.comp_id] using hlin'
    have heq : g = fun w ↦ E w - (E x + fderiv ℝ E x (w - x)) := by
      funext w; dsimp [g]; abel
    rw [heq]; exact (h1.sub h2).hasFDerivWithinAt
  have hbound : ∀ z ∈ convexHull ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 3))),
      ‖fderiv ℝ E z - fderiv ℝ E x‖ ≤ (K₂ : ℝ) * ‖y - x‖ := fun z hz ↦ by
    have hseg : convexHull ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 3))) = segment ℝ x y :=
      convexHull_pair x y
    rw [hseg, segment_eq_image] at hz
    obtain ⟨θ, hθ, rfl⟩ := hz
    have hdiff : ‖((1 - θ) • x + θ • y) - x‖ = |θ| * ‖y - x‖ := by
      have hvec : (1 - θ) • x + θ • y - x = θ • (y - x) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [hvec, norm_smul, Real.norm_eq_abs]
    have hlip : ‖fderiv ℝ E ((1 - θ) • x + θ • y) - fderiv ℝ E x‖ ≤
        (K₂ : ℝ) * ‖((1 - θ) • x + θ • y) - x‖ := by
      simpa only [dist_eq_norm] using hEf.dist_le_mul ((1 - θ) • x + θ • y) x
    calc ‖fderiv ℝ E ((1 - θ) • x + θ • y) - fderiv ℝ E x‖
        ≤ (K₂ : ℝ) * (|θ| * ‖y - x‖) := by rwa [hdiff] at hlip
      _ ≤ (K₂ : ℝ) * (1 * ‖y - x‖) := by
          have hθ1 : |θ| ≤ 1 := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hθ1 (norm_nonneg _)) K₂.coe_nonneg
      _ = (K₂ : ℝ) * ‖y - x‖ := by rw [one_mul]
  have hx_mem : x ∈ convexHull ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 3))) :=
    subset_convexHull ℝ {x, y} (Set.mem_insert x {y})
  have hy_mem : y ∈ convexHull ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 3))) :=
    subset_convexHull ℝ {x, y} (Set.mem_insert_of_mem x (Set.mem_singleton y))
  have hmvt := (convex_convexHull ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 3))))
    |>.norm_image_sub_le_of_norm_hasFDerivWithin_le hg_deriv hbound hx_mem hy_mem
  have hg_x : g x = 0 := by simp [g]
  change ‖g y‖ ≤ (K₂ : ℝ) * ‖y - x‖ ^ 2
  rw [← sub_zero (g y), ← hg_x]
  calc ‖g y - g x‖ ≤ (K₂ : ℝ) * ‖y - x‖ * ‖y - x‖ := hmvt
    _ = (K₂ : ℝ) * ‖y - x‖ ^ 2 := by ring

private lemma norm_integral_le_linear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {a b C : ℝ} (hf : ContinuousOn f (uIcc a b))
    (hbd : ∀ r ∈ uIcc a b, ‖f r‖ ≤ C * |r - a|) :
    ‖∫ r in a..b, f r‖ ≤ (C / 2) * |b - a| ^ 2 := by
  have hint_norm : IntervalIntegrable (fun r ↦ C * |r - a|) volume a b :=
    (continuous_const.mul ((continuous_id.sub continuous_const).abs)).intervalIntegrable a b
  have hsc : ∫ r in a..b, |r - a| = (b - a) * |b - a| / 2 := by
    have hshift := intervalIntegral.integral_comp_sub_right (fun y : ℝ ↦ |y|) a (a := a) (b := b)
    simp only [sub_self] at hshift
    rw [hshift]
    rcases le_total 0 (b - a) with h0 | h0
    · have hc : ∫ y in (0 : ℝ)..(b - a), |y| = ∫ y in (0 : ℝ)..(b - a), y := by
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [uIcc_of_le h0] at hy; exact abs_of_nonneg hy.1
      rw [hc, integral_id, abs_of_nonneg h0]; ring
    · have hc : ∫ y in (0 : ℝ)..(b - a), |y| = ∫ y in (0 : ℝ)..(b - a), (-y) := by
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [uIcc_of_ge h0] at hy; exact abs_of_nonpos hy.2
      rw [hc, intervalIntegral.integral_neg, integral_id, abs_of_nonpos h0]; ring
  rcases le_total a b with hab | hba
  · have hn : ‖∫ r in a..b, f r‖ ≤ ∫ r in a..b, ‖f r‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    have hnorm_ab : IntervalIntegrable (fun r ↦ ‖f r‖) volume a b :=
      (hf.norm).intervalIntegrable (a := a) (b := b)
    have hmono := intervalIntegral.integral_mono_on hab hnorm_ab hint_norm
      (fun r hr ↦ hbd r (by rwa [uIcc_of_le hab]))
    rw [intervalIntegral.integral_const_mul, hsc, abs_of_nonneg (sub_nonneg.mpr hab)] at hmono
    calc ‖∫ r in a..b, f r‖
        ≤ ∫ r in a..b, ‖f r‖ := hn
      _ ≤ C * ((b - a) * (b - a) / 2) := hmono
      _ = (C / 2) * |b - a| ^ 2 := by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; ring
  · have hsymm_f : ∫ r in a..b, f r = -(∫ r in b..a, f r) := by
      rw [intervalIntegral.integral_symm b a]
    rw [hsymm_f, norm_neg]
    have hn : ‖∫ r in b..a, f r‖ ≤ ∫ r in b..a, ‖f r‖ :=
      intervalIntegral.norm_integral_le_integral_norm hba
    have hnorm_ba : IntervalIntegrable (fun r ↦ ‖f r‖) volume b a :=
      ((hf.norm).intervalIntegrable (a := a) (b := b)).symm
    have hint_ba : IntervalIntegrable (fun r ↦ C * |r - a|) volume b a := hint_norm.symm
    have hmono := intervalIntegral.integral_mono_on hba hnorm_ba
      hint_ba (fun r hr ↦ hbd r (by rwa [uIcc_of_ge hba]))
    rw [intervalIntegral.integral_const_mul] at hmono
    have hsymm_g : ∫ r in b..a, |r - a| = -(∫ r in a..b, |r - a|) := by
      rw [intervalIntegral.integral_symm a b]
    rw [hsymm_g, hsc, abs_of_nonpos (sub_nonpos.mpr hba)] at hmono
    calc ‖∫ r in b..a, f r‖
        ≤ ∫ r in b..a, ‖f r‖ := hn
      _ ≤ C * (-((b - a) * -(b - a) / 2)) := hmono
      _ = (C / 2) * |b - a| ^ 2 := by rw [abs_of_nonpos (sub_nonpos.mpr hba)]; ring

/-- Explicit polynomial constant `C₁₃` bounding `‖R₁(h) + R₃(h)‖ ≤ C₁₃ * |h| ^ 3`. -/
noncomputable def rotResidualR13Const (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (KE K₂ : ℝ≥0)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (h : ℝ) : ℝ :=
  let B := rotTrajBound qm E KE z h
  let C_X := |qm| * (‖E z.1‖ + (KE : ℝ) * B * |h|) / 2
  let C_Xbar := |qm| * ‖E z.1‖ / 2
  |qm| * ((K₂ : ℝ) * (B ^ 2 + (‖z.2‖ + |qm| * ‖E z.1‖ * (|h| / 2)) ^ 2 / 2) +
    (KE : ℝ) * (C_X + C_Xbar / 2) +
    (KE : ℝ) * ‖z.2‖ * |ω| * (9 / 4))

theorem rotResidualR13Const_def (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (KE K₂ : ℝ≥0)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    rotResidualR13Const qm ω E KE K₂ z h =
      let B := rotTrajBound qm E KE z h
      let C_X := |qm| * (‖E z.1‖ + (KE : ℝ) * B * |h|) / 2
      let C_Xbar := |qm| * ‖E z.1‖ / 2
      |qm| * ((K₂ : ℝ) * (B ^ 2 + (‖z.2‖ + |qm| * ‖E z.1‖ * (|h| / 2)) ^ 2 / 2) +
        (KE : ℝ) * (C_X + C_Xbar / 2) +
        (KE : ℝ) * ‖z.2‖ * |ω| * (9 / 4)) := rfl

/-- Nonnegativity of `rotResidualR13Const`. -/
theorem rotResidualR13Const_nonneg (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (KE K₂ : ℝ≥0)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    0 ≤ rotResidualR13Const qm ω E KE K₂ z h := by
  rw [rotResidualR13Const_def]
  have hB := rotTrajBound_nonneg qm E KE z h
  positivity

private lemma norm_cyclotronRotEquiv_symm_sub_le (ω t₁ t₂ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ‖(cyclotronRotEquiv ω t₂).symm v - (cyclotronRotEquiv ω t₁).symm v‖ ≤
      |ω| * |t₂ - t₁| * ‖v‖ := by
  simpa only [cyclotronRotEquiv_symm, cyclotronRotEquiv_neg_freq, abs_neg] using
    norm_cyclotronRotEquiv_sub_le (-ω) t₁ t₂ v

/-- **Local cubic bound for `R₁(h) + R₃(h)` (lines 877–904)**: assuming `E` is differentiable,
`KE`-Lipschitz, and `fderiv ℝ E` is `K₂`-Lipschitz,
`‖rotResidualR1 ... + rotResidualR3 ...‖ ≤ rotResidualR13Const qm ω E KE K₂ z h * |h|^3`. -/
theorem norm_rotResidualR1_add_R3_le (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE K₂ : ℝ≥0}
    (hEdiff : Differentiable ℝ E) (hE : LipschitzWith KE E)
    (hEf : LipschitzWith K₂ (fderiv ℝ E)) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖rotResidualR1 qm ω E hE t₀ h z + rotResidualR3 qm ω E hE t₀ h z‖ ≤
      rotResidualR13Const qm ω E KE K₂ z h * |h| ^ 3 := by
  have hf_norm : ‖fderiv ℝ E z.1‖ ≤ (KE : ℝ) := norm_fderiv_le_of_lipschitz ℝ hE
  let B := rotTrajBound qm E KE z h
  have hB_nn : 0 ≤ B := rotTrajBound_nonneg qm E KE z h
  let C_X := |qm| * (‖E z.1‖ + (KE : ℝ) * B * |h|) / 2
  let C_Xbar := |qm| * ‖E z.1‖ / 2
  let Ipos : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ ∫ s' in t₀..s, (cyclotronRotEquiv ω s').symm z.2
  have hIpos_sub_bd : ∀ s ∈ uIcc t₀ (t₀ + h),
      ‖Ipos s - (s - t₀) • (cyclotronRotEquiv ω t₀).symm z.2‖ ≤
        (|ω| * ‖z.2‖ / 2) * |s - t₀| ^ 2 := fun s _ ↦ by
    have hconst : (s - t₀) • (cyclotronRotEquiv ω t₀).symm z.2 =
        ∫ _ in t₀..s, (cyclotronRotEquiv ω t₀).symm z.2 := by
      rw [intervalIntegral.integral_const]
    rw [hconst, ← intervalIntegral.integral_sub
      ((continuous_rot_symm_apply ω z.2).intervalIntegrable t₀ s)
      (continuous_const.intervalIntegrable t₀ s)]
    exact norm_integral_le_linear
      ((continuous_rot_symm_apply ω z.2).sub continuous_const).continuousOn fun r _ ↦ by
        exact (norm_cyclotronRotEquiv_symm_sub_le ω t₀ r z.2).trans_eq (by ring)
  let X := fun s ↦ (rotVlasovFlow qm ω E hE s t₀ z).1
  let Xbar := rotStrangMidPos qm ω E t₀ h z
  have hX_cont := continuous_rotVlasovFlow_fst qm ω E hE t₀ z
  have hXbar_bd : ‖Xbar - z.1‖ ≤ (‖z.2‖ + |qm| * ‖E z.1‖ * (|h| / 2)) * |h| := by
    dsimp only [Xbar]
    rw [rotStrangMidPos_def, add_sub_cancel_left]
    have hvbar : ‖rotStrangMidVel qm ω E t₀ h z‖ ≤ ‖z.2‖ + |qm| * ‖E z.1‖ * (|h| / 2) := by
      rw [rotStrangMidVel_def]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t₀ + h / 2)
        (C := |qm| * ‖E z.1‖) (f := fun s' ↦ cyclotronRotEquiv ω s' (qm • E z.1)) fun _ _ ↦ by
          rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs]
      have hb' : ‖∫ s' in t₀..(t₀ + h / 2), cyclotronRotEquiv ω s' (qm • E z.1)‖ ≤
          |qm| * ‖E z.1‖ * (|h| / 2) := by
        simpa [add_sub_cancel_left, abs_div] using hb
      linarith [norm_add_le z.2 (∫ s' in t₀..(t₀ + h / 2), cyclotronRotEquiv ω s' (qm • E z.1))]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t₀ + h)
      (C := ‖z.2‖ + |qm| * ‖E z.1‖ * (|h| / 2))
      (f := fun s' ↦ (cyclotronRotEquiv ω s').symm (rotStrangMidVel qm ω E t₀ h z)) fun _ _ ↦ by
        rw [LinearIsometryEquiv.norm_map]; exact hvbar
    simpa only [add_sub_cancel_left] using hb
  let f₁ : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ cyclotronRotEquiv ω s (qm • (E (X s) - E z.1))
  let g₁ : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ cyclotronRotEquiv ω t₀
      (qm • fderiv ℝ E z.1 ((s - t₀) • (cyclotronRotEquiv ω t₀).symm z.2))
  let f₃ : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ cyclotronRotEquiv ω s (qm • (E (X s) - E Xbar))
  let g₃ : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ cyclotronRotEquiv ω t₀
      (qm • fderiv ℝ E z.1 (((s - t₀) - h) • (cyclotronRotEquiv ω t₀).symm z.2))
  have hf₁_cont : Continuous f₁ :=
    continuous_rot_curve ω (((hE.continuous.comp hX_cont).sub continuous_const).const_smul qm)
  have hf₃_cont : Continuous f₃ :=
    continuous_rot_curve ω (((hE.continuous.comp hX_cont).sub continuous_const).const_smul qm)
  have hg₁_cont : Continuous g₁ := by
    have hlin : Continuous fun s : ℝ ↦
        qm • fderiv ℝ E z.1 ((s - t₀) • (cyclotronRotEquiv ω t₀).symm z.2) := by
      have hsc : Continuous fun s : ℝ ↦
          ((s - t₀) * qm) • fderiv ℝ E z.1 ((cyclotronRotEquiv ω t₀).symm z.2) :=
        ((continuous_id.sub continuous_const).mul continuous_const).smul continuous_const
      exact hsc.congr fun s ↦ by rw [map_smul, smul_smul, mul_comm]
    exact (cyclotronRotEquiv ω t₀).continuous.comp hlin
  have hg₃_cont : Continuous g₃ := by
    have hlin : Continuous fun s : ℝ ↦
        qm • fderiv ℝ E z.1 (((s - t₀) - h) • (cyclotronRotEquiv ω t₀).symm z.2) := by
      have hsc : Continuous fun s : ℝ ↦
          (((s - t₀) - h) * qm) • fderiv ℝ E z.1 ((cyclotronRotEquiv ω t₀).symm z.2) :=
        (((continuous_id.sub continuous_const).sub continuous_const).mul continuous_const).smul
          continuous_const
      exact hsc.congr fun s ↦ by rw [map_smul, smul_smul, mul_comm]
    exact (cyclotronRotEquiv ω t₀).continuous.comp hlin
  have hcancel : (∫ s in t₀..(t₀ + h / 2), g₁ s) + (∫ s in (t₀ + h / 2)..(t₀ + h), g₃ s) = 0 := by
    let w₀ : EuclideanSpace ℝ (Fin 3) :=
      cyclotronRotEquiv ω t₀ (qm • fderiv ℝ E z.1 ((cyclotronRotEquiv ω t₀).symm z.2))
    have hg₁_eq : g₁ = fun s ↦ (s - t₀) • w₀ := by
      funext s; simp only [g₁, w₀, map_smul, smul_smul, mul_comm]
    have hg₃_eq : g₃ = fun s ↦ ((s - t₀) - h) • w₀ := by
      funext s; simp only [g₃, w₀, map_smul, smul_smul, mul_comm]
    rw [hg₁_eq, hg₃_eq, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_smul_const, ← add_smul]
    have hi1 : ∫ s in t₀..(t₀ + h / 2), (s - t₀) = h ^ 2 / 8 := by
      have hsh := intervalIntegral.integral_comp_sub_right (fun y : ℝ ↦ y) t₀
        (a := t₀) (b := t₀ + h / 2)
      simp only [sub_self, add_sub_cancel_left] at hsh
      rw [hsh, integral_id]; ring
    have hi3 : ∫ s in (t₀ + h / 2)..(t₀ + h), ((s - t₀) - h) = -(h ^ 2 / 8) := by
      have hsh := intervalIntegral.integral_comp_sub_right (fun y : ℝ ↦ y) (t₀ + h)
        (a := t₀ + h / 2) (b := t₀ + h)
      have heq_fn : (fun s : ℝ ↦ (s - t₀) - h) = fun s : ℝ ↦ s - (t₀ + h) := funext fun s ↦ by ring
      rw [heq_fn, hsh]
      have hsub1 : t₀ + h / 2 - (t₀ + h) = -(h / 2) := by ring
      have hsub2 : t₀ + h - (t₀ + h) = 0 := sub_self _
      rw [hsub1, hsub2, integral_id]; ring
    rw [hi1, hi3, add_neg_cancel, zero_smul]
  have hf_fst : (rotResidualR1 qm ω E hE t₀ h z + rotResidualR3 qm ω E hE t₀ h z).1 = 0 := by
    simp
  have hf_snd : (rotResidualR1 qm ω E hE t₀ h z + rotResidualR3 qm ω E hE t₀ h z).2 =
      (∫ s in t₀..(t₀ + h / 2), (f₁ s - g₁ s)) +
      (∫ s in (t₀ + h / 2)..(t₀ + h), (f₃ s - g₃ s)) := by
    simp only [Prod.snd_add, rotResidualR1_snd, rotResidualR3_snd]
    rw [intervalIntegral.integral_sub (hf₁_cont.intervalIntegrable _ _)
      (hg₁_cont.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hf₃_cont.intervalIntegrable _ _)
      (hg₃_cont.intervalIntegrable _ _)]
    have heq : ((∫ s in t₀..(t₀ + h / 2), f₁ s) - ∫ s in t₀..(t₀ + h / 2), g₁ s) +
        ((∫ s in (t₀ + h / 2)..(t₀ + h), f₃ s) - ∫ s in (t₀ + h / 2)..(t₀ + h), g₃ s) =
        ((∫ s in t₀..(t₀ + h / 2), f₁ s) + ∫ s in (t₀ + h / 2)..(t₀ + h), f₃ s) -
        ((∫ s in t₀..(t₀ + h / 2), g₁ s) + ∫ s in (t₀ + h / 2)..(t₀ + h), g₃ s) := by
      abel
    rw [heq, hcancel, sub_zero]
  rw [Prod.norm_def, hf_fst, norm_zero, max_eq_right (norm_nonneg _), hf_snd]
  have herr_pt : ∀ s ∈ uIcc t₀ (t₀ + h),
      ‖E (X s) - E z.1 - fderiv ℝ E z.1 (Ipos s)‖ ≤
        ((K₂ : ℝ) * B ^ 2 + (KE : ℝ) * C_X) * |h| ^ 2 := fun s hs_mem ↦ by
    have hs_h := abs_sub_le_of_mem_uIcc hs_mem
    have h1 : ‖E (X s) - E z.1 - fderiv ℝ E z.1 (X s - z.1)‖ ≤ (K₂ : ℝ) * B ^ 2 * |h| ^ 2 := by
      have hX_s := (norm_rotVlasovFlow_sub_self_le qm ω E hE t₀ h z hs_mem).1
      have hsq : ‖X s - z.1‖ ^ 2 ≤ (B * |h|) ^ 2 := by
        have hbh : ‖X s - z.1‖ ≤ B * |h| := hX_s.trans (mul_le_mul_of_nonneg_left hs_h hB_nn)
        nlinarith [norm_nonneg (X s - z.1), mul_nonneg hB_nn (abs_nonneg h)]
      calc ‖E (X s) - E z.1 - fderiv ℝ E z.1 (X s - z.1)‖
          ≤ (K₂ : ℝ) * ‖X s - z.1‖ ^ 2 := norm_taylor_remainder_fderiv_le hEdiff hEf z.1 (X s)
        _ ≤ (K₂ : ℝ) * (B * |h|) ^ 2 := mul_le_mul_of_nonneg_left hsq K₂.coe_nonneg
        _ = (K₂ : ℝ) * B ^ 2 * |h| ^ 2 := by ring
    have h2 : ‖fderiv ℝ E z.1 (X s - z.1) - fderiv ℝ E z.1 (Ipos s)‖ ≤
        (KE : ℝ) * C_X * |h| ^ 2 := by
      rw [← map_sub]
      calc ‖fderiv ℝ E z.1 ((X s - z.1) - Ipos s)‖
          ≤ ‖fderiv ℝ E z.1‖ * ‖(X s - z.1) - Ipos s‖ := (fderiv ℝ E z.1).le_opNorm _
        _ ≤ (KE : ℝ) * (C_X * |h| ^ 2) :=
            mul_le_mul hf_norm (norm_rotVlasovFlow_fst_sub_posIntegral_le qm ω E hE t₀ h z hs_mem)
              (norm_nonneg _) KE.coe_nonneg
        _ = (KE : ℝ) * C_X * |h| ^ 2 := by ring
    have htri : E (X s) - E z.1 - fderiv ℝ E z.1 (Ipos s) =
        (E (X s) - E z.1 - fderiv ℝ E z.1 (X s - z.1)) +
        (fderiv ℝ E z.1 (X s - z.1) - fderiv ℝ E z.1 (Ipos s)) := by
      abel
    rw [htri]
    exact (norm_add_le _ _).trans (by nlinarith [add_le_add h1 h2])
  have herr_xbar : ‖E Xbar - E z.1 - fderiv ℝ E z.1 (Ipos (t₀ + h))‖ ≤
      ((K₂ : ℝ) * (‖z.2‖ + |qm| * ‖E z.1‖ * (|h| / 2)) ^ 2 + (KE : ℝ) * C_Xbar) * |h| ^ 2 := by
    have h1 : ‖E Xbar - E z.1 - fderiv ℝ E z.1 (Xbar - z.1)‖ ≤
        (K₂ : ℝ) * (‖z.2‖ + |qm| * ‖E z.1‖ * (|h| / 2)) ^ 2 * |h| ^ 2 := by
      have hsq : ‖Xbar - z.1‖ ^ 2 ≤ ((‖z.2‖ + |qm| * ‖E z.1‖ * (|h| / 2)) * |h|) ^ 2 := by
        nlinarith [norm_nonneg (Xbar - z.1), hXbar_bd]
      calc ‖E Xbar - E z.1 - fderiv ℝ E z.1 (Xbar - z.1)‖
          ≤ (K₂ : ℝ) * ‖Xbar - z.1‖ ^ 2 := norm_taylor_remainder_fderiv_le hEdiff hEf z.1 Xbar
        _ ≤ (K₂ : ℝ) * ((‖z.2‖ + |qm| * ‖E z.1‖ * (|h| / 2)) * |h|) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq K₂.coe_nonneg
        _ = (K₂ : ℝ) * (‖z.2‖ + |qm| * ‖E z.1‖ * (|h| / 2)) ^ 2 * |h| ^ 2 := by ring
    have h2 : ‖fderiv ℝ E z.1 (Xbar - z.1) - fderiv ℝ E z.1 (Ipos (t₀ + h))‖ ≤
        (KE : ℝ) * C_Xbar * |h| ^ 2 := by
      rw [← map_sub]
      calc ‖fderiv ℝ E z.1 ((Xbar - z.1) - Ipos (t₀ + h))‖
          ≤ ‖fderiv ℝ E z.1‖ * ‖(Xbar - z.1) - Ipos (t₀ + h)‖ := (fderiv ℝ E z.1).le_opNorm _
        _ ≤ (KE : ℝ) * (C_Xbar * |h| ^ 2) :=
            mul_le_mul hf_norm (norm_rotStrangMidPos_sub_posIntegral_le qm ω E t₀ h z)
              (norm_nonneg _) KE.coe_nonneg
        _ = (KE : ℝ) * C_Xbar * |h| ^ 2 := by ring
    have htri : E Xbar - E z.1 - fderiv ℝ E z.1 (Ipos (t₀ + h)) =
        (E Xbar - E z.1 - fderiv ℝ E z.1 (Xbar - z.1)) +
        (fderiv ℝ E z.1 (Xbar - z.1) - fderiv ℝ E z.1 (Ipos (t₀ + h))) := by
      abel
    rw [htri]
    exact (norm_add_le _ _).trans (by nlinarith [add_le_add h1 h2])
  have hrot_lin : ∀ s ∈ uIcc t₀ (t₀ + h), ∀ r ∈ uIcc t₀ (t₀ + h),
      ‖cyclotronRotEquiv ω s (qm • fderiv ℝ E z.1 (Ipos r)) -
          cyclotronRotEquiv ω t₀
            (qm • fderiv ℝ E z.1 ((r - t₀) • (cyclotronRotEquiv ω t₀).symm z.2))‖ ≤
        |qm| * (KE : ℝ) * ‖z.2‖ * |ω| * (3 / 2) * |h| ^ 2 := fun s hs r hr ↦ by
    have hs_h := abs_sub_le_of_mem_uIcc hs
    have hr_h := abs_sub_le_of_mem_uIcc hr
    have hA : ‖cyclotronRotEquiv ω s (qm • fderiv ℝ E z.1 (Ipos r)) -
        cyclotronRotEquiv ω s
          (qm • fderiv ℝ E z.1 ((r - t₀) • (cyclotronRotEquiv ω t₀).symm z.2))‖ ≤
        |qm| * (KE : ℝ) * (|ω| * ‖z.2‖ / 2) * |h| ^ 2 := by
      rw [← map_sub, LinearIsometryEquiv.norm_map, ← smul_sub, ← map_sub, norm_smul,
        Real.norm_eq_abs]
      have hsq : |r - t₀| ^ 2 ≤ |h| ^ 2 := by nlinarith [abs_nonneg (r - t₀), abs_nonneg h]
      calc |qm| * ‖fderiv ℝ E z.1 (Ipos r - (r - t₀) • (cyclotronRotEquiv ω t₀).symm z.2)‖
          ≤ |qm| * (‖fderiv ℝ E z.1‖ *
              ‖Ipos r - (r - t₀) • (cyclotronRotEquiv ω t₀).symm z.2‖) :=
            mul_le_mul_of_nonneg_left ((fderiv ℝ E z.1).le_opNorm _) (abs_nonneg qm)
        _ ≤ |qm| * ((KE : ℝ) * ((|ω| * ‖z.2‖ / 2) * |h| ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul hf_norm ?_ (norm_nonneg _) KE.coe_nonneg)
              (abs_nonneg qm)
            exact (hIpos_sub_bd r hr).trans (mul_le_mul_of_nonneg_left hsq (by positivity))
        _ = |qm| * (KE : ℝ) * (|ω| * ‖z.2‖ / 2) * |h| ^ 2 := by ring
    have hB_lip : ‖cyclotronRotEquiv ω s
          (qm • fderiv ℝ E z.1 ((r - t₀) • (cyclotronRotEquiv ω t₀).symm z.2)) -
        cyclotronRotEquiv ω t₀
          (qm • fderiv ℝ E z.1 ((r - t₀) • (cyclotronRotEquiv ω t₀).symm z.2))‖ ≤
        |qm| * (KE : ℝ) * ‖z.2‖ * |ω| * |h| ^ 2 := by
      have hlip := norm_cyclotronRotEquiv_sub_le ω t₀ s
        (qm • fderiv ℝ E z.1 ((r - t₀) • (cyclotronRotEquiv ω t₀).symm z.2))
      have hvn : ‖qm • fderiv ℝ E z.1 ((r - t₀) • (cyclotronRotEquiv ω t₀).symm z.2)‖ ≤
          |qm| * (KE : ℝ) * ‖z.2‖ * |h| := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |qm| * ‖fderiv ℝ E z.1 ((r - t₀) • (cyclotronRotEquiv ω t₀).symm z.2)‖
            ≤ |qm| * (‖fderiv ℝ E z.1‖ * ‖(r - t₀) • (cyclotronRotEquiv ω t₀).symm z.2‖) :=
              mul_le_mul_of_nonneg_left ((fderiv ℝ E z.1).le_opNorm _) (abs_nonneg qm)
          _ ≤ |qm| * ((KE : ℝ) * (|h| * ‖z.2‖)) := by
              rw [norm_smul, Real.norm_eq_abs, LinearIsometryEquiv.norm_map]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul hf_norm (mul_le_mul_of_nonneg_right hr_h (norm_nonneg _))
                  (by positivity) KE.coe_nonneg) (abs_nonneg qm)
          _ = |qm| * (KE : ℝ) * ‖z.2‖ * |h| := by ring
      calc ‖cyclotronRotEquiv ω s _ - cyclotronRotEquiv ω t₀ _‖
          ≤ |ω| * |s - t₀| * _ := hlip
        _ ≤ |ω| * |h| * (|qm| * (KE : ℝ) * ‖z.2‖ * |h|) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hs_h (abs_nonneg ω)) hvn (norm_nonneg _)
              (by positivity)
        _ = |qm| * (KE : ℝ) * ‖z.2‖ * |ω| * |h| ^ 2 := by ring
    calc ‖_ - _‖
        ≤ ‖cyclotronRotEquiv ω s (qm • fderiv ℝ E z.1 (Ipos r)) -
              cyclotronRotEquiv ω s
                (qm • fderiv ℝ E z.1 ((r - t₀) • (cyclotronRotEquiv ω t₀).symm z.2))‖ +
            ‖cyclotronRotEquiv ω s
                (qm • fderiv ℝ E z.1 ((r - t₀) • (cyclotronRotEquiv ω t₀).symm z.2)) -
              cyclotronRotEquiv ω t₀
                (qm • fderiv ℝ E z.1 ((r - t₀) • (cyclotronRotEquiv ω t₀).symm z.2))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ |qm| * (KE : ℝ) * (|ω| * ‖z.2‖ / 2) * |h| ^ 2 +
            |qm| * (KE : ℝ) * ‖z.2‖ * |ω| * |h| ^ 2 := add_le_add hA hB_lip
      _ = |qm| * (KE : ℝ) * ‖z.2‖ * |ω| * (3 / 2) * |h| ^ 2 := by ring
  let M₁ : ℝ := |qm| * ((K₂ : ℝ) * B ^ 2 + (KE : ℝ) * C_X +
      (KE : ℝ) * ‖z.2‖ * |ω| * (3 / 2))
  let M₃ : ℝ := |qm| * ((K₂ : ℝ) * (B ^ 2 + (‖z.2‖ + |qm| * ‖E z.1‖ * (|h| / 2)) ^ 2) +
      (KE : ℝ) * (C_X + C_Xbar) + (KE : ℝ) * ‖z.2‖ * |ω| * 3)
  have hint1 : ‖∫ s in t₀..(t₀ + h / 2), (f₁ s - g₁ s)‖ ≤ M₁ * |h| ^ 2 * (|h| / 2) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t₀ + h / 2)
      (C := M₁ * |h| ^ 2) (f := fun s ↦ f₁ s - g₁ s) fun s hs ↦ by
        have hs_mem := uIcc_half_subset (mem_uIcc_of_mem_uIoc hs)
        have hA : ‖f₁ s - cyclotronRotEquiv ω s (qm • fderiv ℝ E z.1 (Ipos s))‖ ≤
            |qm| * ((K₂ : ℝ) * B ^ 2 + (KE : ℝ) * C_X) * |h| ^ 2 := by
          dsimp only [f₁]
          rw [← map_sub, LinearIsometryEquiv.norm_map, ← smul_sub, norm_smul, Real.norm_eq_abs]
          calc |qm| * ‖E (X s) - E z.1 - fderiv ℝ E z.1 (Ipos s)‖
              ≤ |qm| * (((K₂ : ℝ) * B ^ 2 + (KE : ℝ) * C_X) * |h| ^ 2) :=
                mul_le_mul_of_nonneg_left (herr_pt s hs_mem) (abs_nonneg qm)
            _ = _ := by ring
        have hB := hrot_lin s hs_mem s hs_mem
        calc ‖f₁ s - g₁ s‖
            ≤ ‖f₁ s - cyclotronRotEquiv ω s (qm • fderiv ℝ E z.1 (Ipos s))‖ +
                ‖cyclotronRotEquiv ω s (qm • fderiv ℝ E z.1 (Ipos s)) - g₁ s‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ |qm| * ((K₂ : ℝ) * B ^ 2 + (KE : ℝ) * C_X) * |h| ^ 2 +
                |qm| * (KE : ℝ) * ‖z.2‖ * |ω| * (3 / 2) * |h| ^ 2 := add_le_add hA hB
          _ = M₁ * |h| ^ 2 := by dsimp [M₁]; ring
    simpa [abs_div] using hb
  have hint3 : ‖∫ s in (t₀ + h / 2)..(t₀ + h), (f₃ s - g₃ s)‖ ≤ M₃ * |h| ^ 2 * (|h| / 2) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀ + h / 2) (b := t₀ + h)
      (C := M₃ * |h| ^ 2) (f := fun s ↦ f₃ s - g₃ s) fun s hs ↦ by
        have hs_mem := uIcc_second_half_subset (mem_uIcc_of_mem_uIoc hs)
        have hA : ‖f₃ s - cyclotronRotEquiv ω s
              (qm • fderiv ℝ E z.1 (Ipos s - Ipos (t₀ + h)))‖ ≤
            |qm| * ((K₂ : ℝ) * (B ^ 2 + (‖z.2‖ + |qm| * ‖E z.1‖ * (|h| / 2)) ^ 2) +
              (KE : ℝ) * (C_X + C_Xbar)) * |h| ^ 2 := by
          dsimp only [f₃]
          rw [← map_sub, LinearIsometryEquiv.norm_map, ← smul_sub, norm_smul, Real.norm_eq_abs]
          have heq : E (X s) - E Xbar - fderiv ℝ E z.1 (Ipos s - Ipos (t₀ + h)) =
              (E (X s) - E z.1 - fderiv ℝ E z.1 (Ipos s)) -
              (E Xbar - E z.1 - fderiv ℝ E z.1 (Ipos (t₀ + h))) := by
            rw [map_sub]; abel
          rw [heq]
          calc |qm| * ‖_ - _‖
              ≤ |qm| * (‖E (X s) - E z.1 - fderiv ℝ E z.1 (Ipos s)‖ +
                  ‖E Xbar - E z.1 - fderiv ℝ E z.1 (Ipos (t₀ + h))‖) :=
                mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg qm)
            _ ≤ |qm| * (((K₂ : ℝ) * B ^ 2 + (KE : ℝ) * C_X) * |h| ^ 2 +
                  ((K₂ : ℝ) * (‖z.2‖ + |qm| * ‖E z.1‖ * (|h| / 2)) ^ 2 +
                    (KE : ℝ) * C_Xbar) * |h| ^ 2) :=
                mul_le_mul_of_nonneg_left (add_le_add (herr_pt s hs_mem) herr_xbar) (abs_nonneg qm)
            _ = _ := by ring
        have hB1 := hrot_lin s hs_mem s hs_mem
        have hB2 := hrot_lin s hs_mem (t₀ + h) right_mem_uIcc
        have hB : ‖cyclotronRotEquiv ω s (qm • fderiv ℝ E z.1 (Ipos s - Ipos (t₀ + h))) -
            g₃ s‖ ≤ |qm| * (KE : ℝ) * ‖z.2‖ * |ω| * 3 * |h| ^ 2 := by
          have hg₃_sub : g₃ s = cyclotronRotEquiv ω t₀
                (qm • fderiv ℝ E z.1 ((s - t₀) • (cyclotronRotEquiv ω t₀).symm z.2)) -
              cyclotronRotEquiv ω t₀
                (qm • fderiv ℝ E z.1 ((t₀ + h - t₀) • (cyclotronRotEquiv ω t₀).symm z.2)) := by
            dsimp only [g₃]
            rw [← map_sub, ← smul_sub, ← map_sub, ← sub_smul]
            congr 3; ring_nf
          have hl_eq : cyclotronRotEquiv ω s (qm • fderiv ℝ E z.1 (Ipos s - Ipos (t₀ + h))) =
              cyclotronRotEquiv ω s (qm • fderiv ℝ E z.1 (Ipos s)) -
              cyclotronRotEquiv ω s (qm • fderiv ℝ E z.1 (Ipos (t₀ + h))) := by
            rw [map_sub, smul_sub, map_sub]
          rw [hl_eq, hg₃_sub]
          have hre : (cyclotronRotEquiv ω s (qm • fderiv ℝ E z.1 (Ipos s)) -
                cyclotronRotEquiv ω s (qm • fderiv ℝ E z.1 (Ipos (t₀ + h)))) -
              (cyclotronRotEquiv ω t₀
                  (qm • fderiv ℝ E z.1 ((s - t₀) • (cyclotronRotEquiv ω t₀).symm z.2)) -
                cyclotronRotEquiv ω t₀
                  (qm • fderiv ℝ E z.1 ((t₀ + h - t₀) • (cyclotronRotEquiv ω t₀).symm z.2))) =
              (cyclotronRotEquiv ω s (qm • fderiv ℝ E z.1 (Ipos s)) -
                cyclotronRotEquiv ω t₀
                  (qm • fderiv ℝ E z.1 ((s - t₀) • (cyclotronRotEquiv ω t₀).symm z.2))) -
              (cyclotronRotEquiv ω s (qm • fderiv ℝ E z.1 (Ipos (t₀ + h))) -
                cyclotronRotEquiv ω t₀
                  (qm • fderiv ℝ E z.1 ((t₀ + h - t₀) • (cyclotronRotEquiv ω t₀).symm z.2))) := by
            abel
          rw [hre]
          exact (norm_sub_le _ _).trans (by nlinarith [add_le_add hB1 hB2])
        calc ‖f₃ s - g₃ s‖
            ≤ ‖f₃ s - cyclotronRotEquiv ω s (qm • fderiv ℝ E z.1 (Ipos s - Ipos (t₀ + h)))‖ +
                ‖cyclotronRotEquiv ω s (qm • fderiv ℝ E z.1 (Ipos s - Ipos (t₀ + h))) - g₃ s‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ |qm| * ((K₂ : ℝ) * (B ^ 2 + (‖z.2‖ + |qm| * ‖E z.1‖ * (|h| / 2)) ^ 2) +
                (KE : ℝ) * (C_X + C_Xbar)) * |h| ^ 2 +
                |qm| * (KE : ℝ) * ‖z.2‖ * |ω| * 3 * |h| ^ 2 := add_le_add hA hB
          _ = M₃ * |h| ^ 2 := by dsimp [M₃]; ring
    have hlen : |t₀ + h - (t₀ + h / 2)| = |h| / 2 := by
      have : t₀ + h - (t₀ + h / 2) = h / 2 := by ring
      rw [this, abs_div]; norm_num
    calc ‖∫ s in (t₀ + h / 2)..(t₀ + h), (f₃ s - g₃ s)‖
        ≤ M₃ * |h| ^ 2 * |t₀ + h - (t₀ + h / 2)| := hb
      _ = M₃ * |h| ^ 2 * (|h| / 2) := by rw [hlen]
  refine (norm_add_le _ _).trans ((add_le_add hint1 hint3).trans ?_)
  have hcomb : M₁ * |h| ^ 2 * (|h| / 2) + M₃ * |h| ^ 2 * (|h| / 2) =
      ((M₁ + M₃) / 2) * |h| ^ 3 := by ring
  rw [hcomb]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg h) 3)
  rw [rotResidualR13Const_def]
  dsimp only [M₁, M₃, C_X, C_Xbar, B]
  linarith

/-- Explicit polynomial constant `C₂` bounding `‖R₂(h)‖ ≤ C₂ * |h| ^ 3`. -/
noncomputable def rotResidualR2Const (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (KE : ℝ≥0)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (h : ℝ) : ℝ :=
  let B := rotTrajBound qm E KE z h
  |qm| * ((KE : ℝ) * B / 2 + ‖E z.1‖ * |ω| * (9 / 8))

theorem rotResidualR2Const_def (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (KE : ℝ≥0)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    rotResidualR2Const qm ω E KE z h =
      let B := rotTrajBound qm E KE z h
      |qm| * ((KE : ℝ) * B / 2 + ‖E z.1‖ * |ω| * (9 / 8)) := rfl

/-- Nonnegativity of `rotResidualR2Const`. -/
theorem rotResidualR2Const_nonneg (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (KE : ℝ≥0)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    0 ≤ rotResidualR2Const qm ω E KE z h := by
  rw [rotResidualR2Const_def]
  have hB := rotTrajBound_nonneg qm E KE z h
  positivity

/-- **Local cubic bound for `R₂(h)` (lines 905–923)**: assuming `E` is `KE`-Lipschitz,
`‖rotResidualR2 qm ω E hE t₀ h z‖ ≤ rotResidualR2Const qm ω E KE z h * |h|^3`. -/
theorem norm_rotResidualR2_le (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖rotResidualR2 qm ω E hE t₀ h z‖ ≤ rotResidualR2Const qm ω E KE z h * |h| ^ 3 := by
  let B := rotTrajBound qm E KE z h
  have hB_nn : 0 ≤ B := rotTrajBound_nonneg qm E KE z h
  let V := fun s ↦ (rotVlasovFlow qm ω E hE s t₀ z).2
  let X := fun s ↦ (rotVlasovFlow qm ω E hE s t₀ z).1
  have hV_cont := continuous_rotVlasovFlow_snd qm ω E hE t₀ z
  have hX_cont := continuous_rotVlasovFlow_fst qm ω E hE t₀ z
  let w₀ : EuclideanSpace ℝ (Fin 3) := qm • E z.1
  let wRot : EuclideanSpace ℝ (Fin 3) := cyclotronRotEquiv ω t₀ w₀
  let linRot : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ ((s - t₀) - h / 2) • wRot
  have hlin_int : ∫ s in t₀..(t₀ + h), (cyclotronRotEquiv ω t₀).symm (linRot s) = 0 := by
    have heq : (fun s ↦ (cyclotronRotEquiv ω t₀).symm (linRot s)) =
        fun s ↦ ((s - t₀) - h / 2) • w₀ := by
      funext s; simp only [linRot, wRot, map_smul, LinearIsometryEquiv.symm_apply_apply]
    rw [heq, intervalIntegral.integral_smul_const]
    have hsc : ∫ s in t₀..(t₀ + h), ((s - t₀) - h / 2) = 0 := by
      have hi1 : ∫ s in t₀..(t₀ + h), (s - t₀) = h ^ 2 / 2 := by
        have hsh := intervalIntegral.integral_comp_sub_right (fun y : ℝ ↦ y) t₀
          (a := t₀) (b := t₀ + h)
        simp only [sub_self, add_sub_cancel_left] at hsh
        rw [hsh, integral_id]; ring
      have hsub_int : ∫ s in t₀..(t₀ + h), ((s - t₀) - h / 2) =
          (∫ s in t₀..(t₀ + h), (s - t₀)) - (∫ _ in t₀..(t₀ + h), h / 2) :=
        intervalIntegral.integral_sub ((continuous_id.sub continuous_const).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)
      rw [hsub_int, hi1, intervalIntegral.integral_const]
      simp; ring
    rw [hsc, zero_smul]
  rw [Prod.norm_def, rotResidualR2_snd, norm_zero, max_eq_left (norm_nonneg _), rotResidualR2_fst]
  have hcont_orig : Continuous fun s ↦
      (cyclotronRotEquiv ω s).symm (V s - rotStrangMidVel qm ω E t₀ h z) :=
    continuous_rot_symm_curve ω (hV_cont.sub continuous_const)
  have hcont_lin : Continuous fun s ↦ (cyclotronRotEquiv ω t₀).symm (linRot s) :=
    (cyclotronRotEquiv ω t₀).symm.continuous.comp
      (((continuous_id.sub continuous_const).sub continuous_const).smul continuous_const)
  rw [← sub_zero (∫ s in t₀..(t₀ + h), _), ← hlin_int, ← intervalIntegral.integral_sub
    (hcont_orig.intervalIntegrable _ _) (hcont_lin.intervalIntegrable _ _)]
  have hbd : ‖∫ s in t₀..(t₀ + h),
        ((cyclotronRotEquiv ω s).symm (V s - rotStrangMidVel qm ω E t₀ h z) -
          (cyclotronRotEquiv ω t₀).symm (linRot s))‖ ≤
      rotResidualR2Const qm ω E KE z h * |h| ^ 2 * |(t₀ + h) - t₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t₀ + h)
      (C := rotResidualR2Const qm ω E KE z h * |h| ^ 2)
      (f := fun s ↦ (cyclotronRotEquiv ω s).symm (V s - rotStrangMidVel qm ω E t₀ h z) -
        (cyclotronRotEquiv ω t₀).symm (linRot s)) fun s hs ↦ ?_
    have hs_mem := mem_uIcc_of_mem_uIoc hs
    have hs_h := abs_sub_le_of_mem_uIcc hs_mem
    have hV_diff : V s - rotStrangMidVel qm ω E t₀ h z =
        (∫ s' in t₀..s, cyclotronRotEquiv ω s' (qm • E (X s'))) -
        (∫ s' in t₀..(t₀ + h / 2), cyclotronRotEquiv ω s' w₀) := by
      dsimp only [V]
      rw [rotStrangMidVel_def, rotVlasovFlow_snd_eq_add_integral]; abel
    have h1 : ‖(∫ s' in t₀..s, cyclotronRotEquiv ω s' (qm • E (X s'))) -
        (∫ s' in t₀..s, cyclotronRotEquiv ω s' w₀)‖ ≤
        (|qm| * (KE : ℝ) * B / 2) * |h| ^ 2 := by
      have hEX_cont := continuous_rot_curve ω ((hE.continuous.comp hX_cont).const_smul qm)
      have hc0 := continuous_rot_apply ω w₀
      have hsub : (∫ s' in t₀..s, cyclotronRotEquiv ω s' (qm • E (X s'))) -
          (∫ s' in t₀..s, cyclotronRotEquiv ω s' w₀) =
          ∫ s' in t₀..s,
            (cyclotronRotEquiv ω s' (qm • E (X s')) - cyclotronRotEquiv ω s' w₀) :=
        (intervalIntegral.integral_sub (hEX_cont.intervalIntegrable t₀ s)
          (hc0.intervalIntegrable t₀ s)).symm
      rw [hsub]
      have hlin_bd := norm_integral_le_linear
        (hEX_cont.sub hc0).continuousOn fun r hr ↦ by
        change ‖cyclotronRotEquiv ω r (qm • E (X r)) - cyclotronRotEquiv ω r w₀‖ ≤ _
        rw [← map_sub, LinearIsometryEquiv.norm_map, ← smul_sub, norm_smul, Real.norm_eq_abs]
        have hr_mem := uIcc_sub_subset hs_mem hr
        have hElip : ‖E (X r) - E z.1‖ ≤ (KE : ℝ) * ‖X r - z.1‖ := by
          simpa only [dist_eq_norm] using hE.dist_le_mul (X r) z.1
        calc |qm| * ‖E (X r) - E z.1‖
            ≤ |qm| * ((KE : ℝ) * (B * |r - t₀|)) :=
              mul_le_mul_of_nonneg_left
                (hElip.trans (mul_le_mul_of_nonneg_left
                  (norm_rotVlasovFlow_sub_self_le qm ω E hE t₀ h z hr_mem).1 KE.coe_nonneg))
                (abs_nonneg qm)
          _ = |qm| * ((KE : ℝ) * B) * |r - t₀| := by ring
      have hsq : |s - t₀| ^ 2 ≤ |h| ^ 2 := by nlinarith [abs_nonneg (s - t₀), abs_nonneg h]
      have hcoef : 0 ≤ |qm| * ((KE : ℝ) * B) / 2 := by positivity
      exact hlin_bd.trans ((mul_le_mul_of_nonneg_left hsq hcoef).trans_eq (by ring))
    have h2 : ‖(∫ s' in t₀..s, cyclotronRotEquiv ω s' w₀) - (s - t₀) • wRot‖ ≤
        (|ω| * (|qm| * ‖E z.1‖) / 2) * |h| ^ 2 := by
      have hc0 : (s - t₀) • wRot = ∫ _ in t₀..s, wRot := by rw [intervalIntegral.integral_const]
      have hsub : (∫ s' in t₀..s, cyclotronRotEquiv ω s' w₀) - (s - t₀) • wRot =
          ∫ s' in t₀..s, (cyclotronRotEquiv ω s' w₀ - wRot) := by
        rw [hc0]
        exact (intervalIntegral.integral_sub ((continuous_rot_apply ω w₀).intervalIntegrable t₀ s)
          (continuous_const.intervalIntegrable t₀ s)).symm
      rw [hsub]
      have hlin_bd := norm_integral_le_linear (a := t₀) (b := s) (C := |ω| * ‖w₀‖)
        ((continuous_rot_apply ω w₀).sub continuous_const).continuousOn fun r _ ↦ by
        change ‖cyclotronRotEquiv ω r w₀ - wRot‖ ≤ _
        exact (norm_cyclotronRotEquiv_sub_le ω t₀ r w₀).trans_eq (by ring)
      have hsq : |s - t₀| ^ 2 ≤ |h| ^ 2 := by nlinarith [abs_nonneg (s - t₀), abs_nonneg h]
      have hwn : ‖w₀‖ = |qm| * ‖E z.1‖ := by dsimp only [w₀]; rw [norm_smul, Real.norm_eq_abs]
      rw [hwn] at hlin_bd
      exact hlin_bd.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
    have h3 : ‖(∫ s' in t₀..(t₀ + h / 2), cyclotronRotEquiv ω s' w₀) - (h / 2) • wRot‖ ≤
        (|ω| * (|qm| * ‖E z.1‖) / 8) * |h| ^ 2 := by
      have hc0 : (h / 2) • wRot = ∫ _ in t₀..(t₀ + h / 2), wRot := by
        rw [intervalIntegral.integral_const, add_sub_cancel_left]
      have hsub : (∫ s' in t₀..(t₀ + h / 2), cyclotronRotEquiv ω s' w₀) - (h / 2) • wRot =
          ∫ s' in t₀..(t₀ + h / 2), (cyclotronRotEquiv ω s' w₀ - wRot) := by
        rw [hc0]
        exact (intervalIntegral.integral_sub
          ((continuous_rot_apply ω w₀).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)).symm
      rw [hsub]
      have hlin_bd := norm_integral_le_linear (a := t₀) (b := t₀ + h / 2) (C := |ω| * ‖w₀‖)
        ((continuous_rot_apply ω w₀).sub continuous_const).continuousOn fun r _ ↦ by
        change ‖cyclotronRotEquiv ω r w₀ - wRot‖ ≤ _
        exact (norm_cyclotronRotEquiv_sub_le ω t₀ r w₀).trans_eq (by ring)
      have hwn : ‖w₀‖ = |qm| * ‖E z.1‖ := by dsimp only [w₀]; rw [norm_smul, Real.norm_eq_abs]
      rw [hwn, add_sub_cancel_left, abs_div] at hlin_bd
      exact hlin_bd.trans_eq (by
        norm_num
        have hsq : |h| ^ 2 = h ^ 2 := sq_abs h
        rw [div_pow, hsq]; ring)
    have hA : ‖(cyclotronRotEquiv ω s).symm (V s - rotStrangMidVel qm ω E t₀ h z) -
          (cyclotronRotEquiv ω s).symm (linRot s)‖ ≤
        (|qm| * (KE : ℝ) * B / 2 + |ω| * (|qm| * ‖E z.1‖) * (5 / 8)) * |h| ^ 2 := by
      rw [← map_sub, LinearIsometryEquiv.norm_map, hV_diff]
      let p1 := (∫ s' in t₀..s, cyclotronRotEquiv ω s' (qm • E (X s'))) -
        (∫ s' in t₀..s, cyclotronRotEquiv ω s' w₀)
      let p2 := (∫ s' in t₀..s, cyclotronRotEquiv ω s' w₀) - (s - t₀) • wRot
      let p3 := (∫ s' in t₀..(t₀ + h / 2), cyclotronRotEquiv ω s' w₀) - (h / 2) • wRot
      have htri : (∫ s' in t₀..s, cyclotronRotEquiv ω s' (qm • E (X s'))) -
            (∫ s' in t₀..(t₀ + h / 2), cyclotronRotEquiv ω s' w₀) - linRot s =
          p1 + p2 - p3 := by
        dsimp only [p1, p2, p3, linRot]; rw [sub_smul]; abel
      rw [htri]
      have hna : ‖p1 + p2 - p3‖ ≤ ‖p1‖ + ‖p2‖ + ‖p3‖ := by
        have h12 : ‖p1 + p2‖ ≤ ‖p1‖ + ‖p2‖ := norm_add_le p1 p2
        have h123 : ‖p1 + p2 - p3‖ ≤ ‖p1 + p2‖ + ‖p3‖ := norm_sub_le (p1 + p2) p3
        linarith
      exact hna.trans (by nlinarith [add_le_add (add_le_add h1 h2) h3])
    have hB : ‖(cyclotronRotEquiv ω s).symm (linRot s) -
          (cyclotronRotEquiv ω t₀).symm (linRot s)‖ ≤
        (|ω| * (|qm| * ‖E z.1‖) / 2) * |h| ^ 2 := by
      have hlip := norm_cyclotronRotEquiv_symm_sub_le ω t₀ s (linRot s)
      have hmid : |(s - t₀) - h / 2| ≤ |h| / 2 := by
        rcases le_total t₀ (t₀ + h) with hle | hge
        · rw [uIcc_of_le hle] at hs_mem
          rw [abs_of_nonneg (by linarith : 0 ≤ h), abs_le]
          constructor <;> linarith [hs_mem.1, hs_mem.2]
        · rw [uIcc_of_ge hge] at hs_mem
          rw [abs_of_nonpos (by linarith : h ≤ 0), abs_le]
          constructor <;> linarith [hs_mem.1, hs_mem.2]
      have hln : ‖linRot s‖ ≤ (|h| / 2) * (|qm| * ‖E z.1‖) := by
        dsimp only [linRot, wRot, w₀]
        rw [norm_smul, Real.norm_eq_abs, LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hmid (by positivity)
      calc ‖(cyclotronRotEquiv ω s).symm (linRot s) - (cyclotronRotEquiv ω t₀).symm (linRot s)‖
          ≤ |ω| * |s - t₀| * ‖linRot s‖ := hlip
        _ ≤ |ω| * |h| * ((|h| / 2) * (|qm| * ‖E z.1‖)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hs_h (abs_nonneg ω)) hln (norm_nonneg _)
              (by positivity)
        _ = (|ω| * (|qm| * ‖E z.1‖) / 2) * |h| ^ 2 := by ring
    calc ‖(cyclotronRotEquiv ω s).symm (V s - rotStrangMidVel qm ω E t₀ h z) -
          (cyclotronRotEquiv ω t₀).symm (linRot s)‖
        ≤ ‖(cyclotronRotEquiv ω s).symm (V s - rotStrangMidVel qm ω E t₀ h z) -
            (cyclotronRotEquiv ω s).symm (linRot s)‖ +
          ‖(cyclotronRotEquiv ω s).symm (linRot s) -
            (cyclotronRotEquiv ω t₀).symm (linRot s)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (|qm| * (KE : ℝ) * B / 2 + |ω| * (|qm| * ‖E z.1‖) * (5 / 8)) * |h| ^ 2 +
            (|ω| * (|qm| * ‖E z.1‖) / 2) * |h| ^ 2 := add_le_add hA hB
      _ = rotResidualR2Const qm ω E KE z h * |h| ^ 2 := by
            rw [rotResidualR2Const_def]; dsimp [B]; ring
  calc ‖∫ s in t₀..(t₀ + h),
        ((cyclotronRotEquiv ω s).symm (V s - rotStrangMidVel qm ω E t₀ h z) -
          (cyclotronRotEquiv ω t₀).symm (linRot s))‖
      ≤ rotResidualR2Const qm ω E KE z h * |h| ^ 2 * |(t₀ + h) - t₀| := hbd
    _ = rotResidualR2Const qm ω E KE z h * |h| ^ 3 := by rw [add_sub_cancel_left]; ring

/-- Combined single-step residual constant `C_loc = max C₁₃ C₂`. -/
noncomputable def rotResidualConst (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (KE K₂ : ℝ≥0)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (h : ℝ) : ℝ :=
  max (rotResidualR13Const qm ω E KE K₂ z h) (rotResidualR2Const qm ω E KE z h)

theorem rotResidualConst_def (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (KE K₂ : ℝ≥0)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    rotResidualConst qm ω E KE K₂ z h =
      max (rotResidualR13Const qm ω E KE K₂ z h) (rotResidualR2Const qm ω E KE z h) := rfl

/-- Nonnegativity of `rotResidualConst`. -/
theorem rotResidualConst_nonneg (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (KE K₂ : ℝ≥0)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    0 ≤ rotResidualConst qm ω E KE K₂ z h :=
  le_trans (rotResidualR2Const_nonneg qm ω E KE z h) (le_max_right _ _)

/-- **Combined local cubic residual bound**: `‖rotResidual qm ω E hE t₀ h z‖ ≤ C_loc * |h|^3`. -/
theorem norm_rotResidual_le (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE K₂ : ℝ≥0}
    (hEdiff : Differentiable ℝ E) (hE : LipschitzWith KE E)
    (hEf : LipschitzWith K₂ (fderiv ℝ E)) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖rotResidual qm ω E hE t₀ h z‖ ≤ rotResidualConst qm ω E KE K₂ z h * |h| ^ 3 := by
  have hfst : (rotResidual qm ω E hE t₀ h z).1 = (rotResidualR2 qm ω E hE t₀ h z).1 := by simp
  have hsnd : (rotResidual qm ω E hE t₀ h z).2 =
      (rotResidualR1 qm ω E hE t₀ h z + rotResidualR3 qm ω E hE t₀ h z).2 := by
    simp
  rw [Prod.norm_def, hfst, hsnd]
  have h2 : ‖(rotResidualR2 qm ω E hE t₀ h z).1‖ ≤
      rotResidualConst qm ω E KE K₂ z h * |h| ^ 3 := by
    have hr := norm_rotResidualR2_le qm ω E hE t₀ h z
    rw [Prod.norm_def, rotResidualR2_snd, norm_zero, max_eq_left (norm_nonneg _)] at hr
    exact hr.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (abs_nonneg h) 3))
  have h13 : ‖(rotResidualR1 qm ω E hE t₀ h z + rotResidualR3 qm ω E hE t₀ h z).2‖ ≤
      rotResidualConst qm ω E KE K₂ z h * |h| ^ 3 := by
    have hr := norm_rotResidualR1_add_R3_le qm ω E hEdiff hE hEf t₀ h z
    rw [Prod.norm_def, Prod.fst_add, rotResidualR1_fst, rotResidualR3_fst, add_zero, norm_zero,
      max_eq_right (norm_nonneg _)] at hr
    exact hr.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (abs_nonneg h) 3))
  exact max_le h2 h13

/-- **Single-step $O(|h|^3)$ Strang splitting local error**:
`‖rotStrangFlow qm ω E t₀ h z - rotVlasovFlow qm ω E hE (t₀ + h) t₀ z‖ ≤ C_loc * |h|^3`. -/
theorem norm_rotStrangFlow_sub_rotVlasovFlow_le (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE K₂ : ℝ≥0}
    (hEdiff : Differentiable ℝ E) (hE : LipschitzWith KE E)
    (hEf : LipschitzWith K₂ (fderiv ℝ E)) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖rotStrangFlow qm ω E t₀ h z - rotVlasovFlow qm ω E hE (t₀ + h) t₀ z‖ ≤
      rotResidualConst qm ω E KE K₂ z h * |h| ^ 3 := by
  have hdiff : rotStrangFlow qm ω E t₀ h z - rotVlasovFlow qm ω E hE (t₀ + h) t₀ z =
      -rotResidual qm ω E hE t₀ h z := by
    rw [rotVlasovFlow_eq_rotStrangFlow_add_rotResidual]; abel
  rw [hdiff, norm_neg]
  exact norm_rotResidual_le qm ω E hEdiff hE hEf t₀ h z

end Papers.arxiv_2406_09941
