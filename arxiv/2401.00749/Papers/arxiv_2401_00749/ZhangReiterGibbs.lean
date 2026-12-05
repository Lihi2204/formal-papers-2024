module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Peña, Michael Jauch, "Properties of
   the generalized inverse Gaussian with applications to Monte Carlo simulation and distribution
   function evaluation", arXiv:2401.00749 (v1), https://arxiv.org/abs/2401.00749. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00749.Basic
public import Papers.arxiv_2401_00749.TruncatedDistributions
public import TauCeti.Probability.Kernel.Disintegration.SigmaFinite

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density

/-!
# Zhang--Reiter Truncated Gibbs Sampler and Parameter-Order Analysis

This module formalizes Appendix B.3 (Section 4 in the authors' appendix roadmap) of Peña and Jauch
(`arXiv:2401.00749v1`), establishing the
bivariate joint distribution, full conditional kernels, marginal invariance, $p > 0$ inversion
extension, and support-change properties of the Zhang and Reiter (2022) Gibbs sampler for
$\mathrm{GIG}(p, a, b)$, plus the marginal of the printed swapped-parameter formula, under
standard Lean axioms.

## Main declarations

* `zrJointPDFReal`, `zrJointMeasure`, `zrYMargPDFReal`, `zrYMargMeasure`: joint density and
  measure on $0 < x < y$ aligned with $\mathrm{GIG}(p, a, b)$ and auxiliary $Y$-marginal.
* `zrCondYKernel`, `zrCondXKernel`, `zrJointMeasure_eq_compProd_tExp`,
  `zrJointMeasure_marginal_fst`, `zrCondY_ae_eq`, `zrJointMeasure_swap_eq_compProd_tInvGamma`,
  `zrJointMeasure_marginal_snd`, `zrCondX_ae_eq`: disintegrations, marginals, and uniqueness of
  $Y \mid X = x \sim \mathrm{TExp}(a / 2, x, \infty)$ and
  $X \mid Y = y \sim \mathrm{TInvGamma}(-p, b / 2, 0, y)$.
* `zrCondXKernel_eq_cond_inverseGamma`, `zrJointMeasure_pos_inv_marginal`,
  `hasLaw_inv_fst_zrJointMeasure`, `zrCondXKernel_Ioi_eq_zero`, `zrCondXKernel_Ioo_pos`:
  $p < 0$ conditioning equivalence, $p > 0$ inversion extension, and changing support remark.
* `zrPaperJointUnnorm`, `integral_Ioi_zrPaperJointUnnorm`, `zrPaperJointPDFReal`,
  `zrPaperJointMeasure`, `zrPaperJointMeasure_marginal_fst`: printed Appendix B.3 (roadmap
  Section 4) formula and its $\mathrm{GIG}(p, b, a)$ first marginal.

## Source correspondence

* `output.tex` (`arXiv:2401.00749v1`), Appendix B.3 (Section 4 in the authors' appendix roadmap,
  lines 826--880).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2401_00749

/-! ### Appendix B.3 (roadmap Section 4): Repaired Zhang--Reiter (2022) joint law and full
conditionals -/

/-- Repaired Zhang--Reiter joint density on `0 < x < y` with `(a, b)` aligned to `GIG(p, a, b)`:
`(a / (2 * gigNormConst p a b)) * exp (-a * y / 2) * x ^ (p - 1) * exp (-b / (2 * x))`. -/
def zrJointPDFReal (p a b x y : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b ∧ 0 < x ∧ x < y then
    (a / (2 * gigNormConst p a b)) * Real.exp (-a * y / 2) *
      x ^ (p - 1) * Real.exp (-b / (2 * x))
  else 0

/-- Unfolds `zrJointPDFReal`. -/
theorem zrJointPDFReal_def (p a b x y : ℝ) :
    zrJointPDFReal p a b x y =
      if 0 < a ∧ 0 < b ∧ 0 < x ∧ x < y then
        (a / (2 * gigNormConst p a b)) * Real.exp (-a * y / 2) *
          x ^ (p - 1) * Real.exp (-b / (2 * x))
      else 0 := by rfl

/-- Measurability of `zrJointPDFReal p a b`. -/
@[fun_prop]
theorem measurable_zrJointPDFReal (p a b : ℝ) :
    Measurable (fun q : ℝ × ℝ ↦ zrJointPDFReal p a b q.1 q.2) := by
  simp_rw [funext fun q : ℝ × ℝ ↦ zrJointPDFReal_def p a b q.1 q.2]
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  by_cases h : 0 < a ∧ 0 < b
  · exact ((measurableSet_Ioi (a := (0 : ℝ))).preimage measurable_fst |>.inter
      (measurableSet_lt measurable_fst measurable_snd)).congr (by ext q; simp [h])
  · convert MeasurableSet.empty using 1
    ext q; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hq ↦ h ⟨hq.1, hq.2.1⟩

/-- Repaired Zhang--Reiter joint measure on `ℝ × ℝ` whose first marginal is `gigMeasure p a b`.
-/
def zrJointMeasure (p a b : ℝ) : Measure (ℝ × ℝ) :=
  (volume : Measure (ℝ × ℝ)).withDensity (fun q ↦ ENNReal.ofReal (zrJointPDFReal p a b q.1 q.2))

/-- Unfolds `zrJointMeasure`. -/
theorem zrJointMeasure_eq_withDensity (p a b : ℝ) :
    zrJointMeasure p a b =
      (volume : Measure (ℝ × ℝ)).withDensity
        (fun q ↦ ENNReal.ofReal (zrJointPDFReal p a b q.1 q.2)) := by rfl

/-- Induced marginal density `f_Y(y)` of the auxiliary variable `Y` in the repaired Zhang--Reiter
joint model. -/
def zrYMargPDFReal (p a b y : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b ∧ 0 < y then
    (a / (2 * gigNormConst p a b)) * Real.exp (-a * y / 2) * tInvGammaNormConst (-p) (b / 2) 0 y
  else 0

/-- Unfolds `zrYMargPDFReal`. -/
theorem zrYMargPDFReal_def (p a b y : ℝ) :
    zrYMargPDFReal p a b y =
      if 0 < a ∧ 0 < b ∧ 0 < y then
        (a / (2 * gigNormConst p a b)) * Real.exp (-a * y / 2) *
          tInvGammaNormConst (-p) (b / 2) 0 y
      else 0 := by rfl

private lemma zrYMargPDFReal_nonneg (p a b y : ℝ) : 0 ≤ zrYMargPDFReal p a b y := by
  rw [zrYMargPDFReal_def]; split_ifs with h
  · exact mul_nonneg (mul_nonneg (div_nonneg h.1.le
      (mul_pos two_pos (gigNormConst_pos p h.1 h.2.1)).le) (Real.exp_pos _).le)
      (tInvGammaNormConst_pos (-p) (half_pos h.2.1) le_rfl h.2.2).le
  · exact le_rfl

private lemma measurable_tInvGammaNormConst_zero_right (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    Measurable (fun y : ℝ ↦ tInvGammaNormConst α β 0 y) := by
  have hfun : (fun y : ℝ ↦ tInvGammaNormConst α β 0 y) =
      (Ioi (0 : ℝ)).piecewise (fun y ↦ β ^ (-α) * Real.upperIncompleteGamma α (β / y))
        (fun _ ↦ 0) := by
    ext y; rw [Set.piecewise]; rcases le_or_gt y 0 with hy | hy
    · rw [ite_eq_right (show y ∉ Ioi 0 from not_lt.mpr hy), tInvGammaNormConst_def,
        Ioo_eq_empty (not_lt.mpr hy), Measure.restrict_empty, integral_zero_measure]
    · rw [ite_eq_left (show y ∈ Ioi 0 from hy), tInvGammaNormConst_zero_eq α hβ hy]
  rw [hfun]
  have hcont : ContinuousOn (fun y : ℝ ↦ β ^ (-α) * Real.upperIncompleteGamma α (β / y)) (Ioi 0) :=
    continuousOn_const.mul ((Real.continuousOn_upperIncompleteGamma_Ioi α).comp
      (fun y (hy : 0 < y) ↦ (continuousAt_const.div continuousAt_id hy.ne').continuousWithinAt)
      fun y hy ↦ div_pos hβ hy)
  exact hcont.measurable_piecewise continuousOn_const measurableSet_Ioi

/-- Measurability of `zrYMargPDFReal p a b`. -/
@[fun_prop]
theorem measurable_zrYMargPDFReal (p a b : ℝ) : Measurable (zrYMargPDFReal p a b) := by
  by_cases h : 0 < a ∧ 0 < b
  · have hfun : zrYMargPDFReal p a b = fun y ↦ if 0 < y then
        (a / (2 * gigNormConst p a b)) * Real.exp (-a * y / 2) *
          tInvGammaNormConst (-p) (b / 2) 0 y else 0 := by
      ext y; rw [zrYMargPDFReal_def]; split_ifs <;> simp_all
    rw [hfun]
    exact Measurable.ite measurableSet_Ioi
      ((measurable_const.mul (by fun_prop)).mul
        (measurable_tInvGammaNormConst_zero_right (-p) (half_pos h.2)))
      measurable_const
  · have h0 : zrYMargPDFReal p a b = fun _ ↦ 0 := funext fun y ↦ by
      rw [zrYMargPDFReal_def, ite_eq_right fun hy ↦ h ⟨hy.1, hy.2.1⟩]
    rw [h0]; exact measurable_const

/-- Marginal probability measure of `Y` in the repaired Zhang--Reiter joint model. -/
def zrYMargMeasure (p a b : ℝ) : Measure ℝ :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (zrYMargPDFReal p a b y))

/-- Unfolds `zrYMargMeasure`. -/
theorem zrYMargMeasure_eq_withDensity (p a b : ℝ) :
    zrYMargMeasure p a b =
      volume.withDensity (fun y ↦ ENNReal.ofReal (zrYMargPDFReal p a b y)) := by rfl

private lemma measurable_uncurry_tExp (r : ℝ) :
    Measurable (Function.uncurry fun x y : ℝ ↦ tExpPDF r x y) := by
  have hfun : (Function.uncurry fun x y : ℝ ↦ tExpPDF r x y) = fun q : ℝ × ℝ ↦
      ENNReal.ofReal (if 0 < r ∧ q.1 < q.2 then r * Real.exp (-(r * (q.2 - q.1))) else 0) :=
    funext fun q ↦ by
      dsimp only [Function.uncurry_def]; rw [tExpPDF_eq_ofReal, tExpPDFReal_def]
  rw [hfun]
  refine Measurable.ennreal_ofReal (Measurable.ite ?_ (by fun_prop) measurable_const)
  by_cases h : 0 < r
  · exact (measurableSet_lt measurable_fst measurable_snd).congr (by ext q; simp [h])
  · convert MeasurableSet.empty using 1
    ext q; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact fun hq ↦ h hq.1

private lemma measurable_uncurry_tInvGamma (α β : ℝ) :
    Measurable (Function.uncurry fun y x : ℝ ↦ tInvGammaPDF α β 0 y x) := by
  have hfun : (Function.uncurry fun y x : ℝ ↦ tInvGammaPDF α β 0 y x) = fun q : ℝ × ℝ ↦
      ENNReal.ofReal (if 0 ≤ (0 : ℝ) ∧ 0 < q.1 ∧ 0 < β ∧ q.2 ∈ Ioo 0 q.1 then
        tInvGammaKernel α β q.2 / tInvGammaNormConst α β 0 q.1 else 0) :=
    funext fun q ↦ by
      dsimp only [Function.uncurry_def]; rw [tInvGammaPDF_eq_ofReal, tInvGammaPDFReal_def]
  rw [hfun]
  by_cases hβ : 0 < β
  · refine Measurable.ennreal_ofReal (Measurable.ite ?_ ?_ measurable_const)
    · refine (((measurableSet_Ioi (a := (0 : ℝ))).preimage measurable_fst).inter
        (((measurableSet_Ioi (a := (0 : ℝ))).preimage measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst))).congr ?_
      ext q; rcases q with ⟨y, x⟩
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioo, le_refl, hβ, true_and]
      exact ⟨fun ⟨hy, hx, hxy⟩ ↦ ⟨hy, hx, hxy⟩, fun ⟨hy, hx, hxy⟩ ↦ ⟨hy, hx, hxy⟩⟩
    · exact ((measurable_tInvGammaKernel α β).comp measurable_snd).div
        ((measurable_tInvGammaNormConst_zero_right α hβ).comp measurable_fst)
  · have h0 : (fun q : ℝ × ℝ ↦ ENNReal.ofReal
        (if 0 ≤ (0 : ℝ) ∧ 0 < q.1 ∧ 0 < β ∧ q.2 ∈ Ioo 0 q.1 then
          tInvGammaKernel α β q.2 / tInvGammaNormConst α β 0 q.1 else 0)) = fun _ ↦ 0 := by
      ext q; rw [ite_eq_right fun hq ↦ hβ hq.2.2.1, ENNReal.ofReal_zero]
    rw [h0]; exact measurable_const

/-- Full conditional kernel `X ⇝ Y` (`Y | X = x ~ TExp(a / 2, x, ∞)`) in the repaired
Zhang--Reiter model. -/
def zrCondYKernel (a : ℝ) : Kernel ℝ ℝ :=
  Kernel.withDensity (Kernel.const ℝ volume) (fun x y ↦ tExpPDF (a / 2) x y)

/-- Evaluation of `zrCondYKernel` at `x : ℝ`. -/
@[simp]
theorem zrCondYKernel_apply (a x : ℝ) : zrCondYKernel a x = tExpMeasure (a / 2) x := by
  rw [zrCondYKernel, Kernel.withDensity_apply _ (measurable_uncurry_tExp (a / 2)),
    Kernel.const_apply, tExpMeasure_eq_withDensity]

/-- Full conditional kernel `Y ⇝ X` (`X | Y = y ~ TInvGamma(-p, b / 2, 0, y)`) in the repaired
Zhang--Reiter model. -/
def zrCondXKernel (p b : ℝ) : Kernel ℝ ℝ :=
  Kernel.withDensity (Kernel.const ℝ volume) (fun y x ↦ tInvGammaPDF (-p) (b / 2) 0 y x)

/-- Evaluation of `zrCondXKernel` at `y : ℝ`. -/
@[simp]
theorem zrCondXKernel_apply (p b y : ℝ) :
    zrCondXKernel p b y = tInvGammaMeasure (-p) (b / 2) 0 y := by
  rw [zrCondXKernel, Kernel.withDensity_apply _ (measurable_uncurry_tInvGamma (-p) (b / 2)),
    Kernel.const_apply, tInvGammaMeasure_eq_withDensity]

private lemma tExpMeasure_univ_le_one (r L : ℝ) : tExpMeasure r L univ ≤ 1 := by
  by_cases hr : 0 < r
  · have _ := isProbabilityMeasure_tExpMeasure hr L; simp
  · rw [tExpMeasure_eq_withDensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h0 : tExpPDF r L = fun _ ↦ 0 := funext fun x ↦ by
      rw [tExpPDF_eq_ofReal, tExpPDFReal_def, ite_eq_right fun h ↦ hr h.1, ENNReal.ofReal_zero]
    rw [h0, lintegral_zero]; exact zero_le_one

private lemma tInvGammaMeasure_univ_le_one (α β U : ℝ) : tInvGammaMeasure α β 0 U univ ≤ 1 := by
  by_cases h : 0 < β ∧ 0 < U
  · have _ := isProbabilityMeasure_tInvGammaMeasure α h.1 le_rfl h.2; simp
  · rw [tInvGammaMeasure_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    have h0 : tInvGammaPDF α β 0 U = fun _ ↦ 0 := funext fun x ↦ by
      rw [tInvGammaPDF_eq_ofReal, tInvGammaPDFReal_def,
        ite_eq_right fun hx ↦ h ⟨hx.2.2.1, hx.2.1⟩, ENNReal.ofReal_zero]
    rw [h0, lintegral_zero]; exact zero_le_one

/-- `zrCondYKernel a` is a finite kernel for all `a : ℝ`. -/
instance (a : ℝ) : IsFiniteKernel (zrCondYKernel a) :=
  ⟨⟨1, ENNReal.one_lt_top, fun x ↦ by
    rw [zrCondYKernel_apply]; exact tExpMeasure_univ_le_one (a / 2) x⟩⟩

/-- `zrCondXKernel p b` is a finite kernel for all `p b : ℝ`. -/
instance (p b : ℝ) : IsFiniteKernel (zrCondXKernel p b) :=
  ⟨⟨1, ENNReal.one_lt_top, fun y ↦ by
    rw [zrCondXKernel_apply]; exact tInvGammaMeasure_univ_le_one (-p) (b / 2) y⟩⟩

/-- Pointwise factorization
`zrJointPDFReal p a b x y = gigPDFReal p a b x * tExpPDFReal (a / 2) x y` for `0 < a` and `0 < b`.
-/
theorem zrJointPDFReal_eq_gig_mul_tExp (p : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    zrJointPDFReal p a b x y = gigPDFReal p a b x * tExpPDFReal (a / 2) x y := by
  rcases le_or_gt x 0 with hx | hx
  · rw [zrJointPDFReal_def, ite_eq_right fun h ↦ (not_lt.mpr hx) h.2.2.1,
      gigPDFReal_of_nonpos p a b hx, zero_mul]
  · rcases le_or_gt y x with hxy | hxy
    · rw [zrJointPDFReal_def, ite_eq_right fun h ↦ (not_lt.mpr hxy) h.2.2.2,
        tExpPDFReal_of_le (a / 2) hxy, mul_zero]
    · rw [zrJointPDFReal_def, ite_eq_left ⟨ha, hb, hx, hxy⟩, gigPDFReal_of_pos p ha hb hx,
        tExpPDFReal_of_pos (half_pos ha) hxy]
      have hexp : Real.exp (-(a * x + b / x) / 2) * Real.exp (-(a / 2 * (y - x))) =
          Real.exp (-a * y / 2) * Real.exp (-b / (2 * x)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc
        a / (2 * gigNormConst p a b) * Real.exp (-a * y / 2) * x ^ (p - 1) *
            Real.exp (-b / (2 * x))
          = (x ^ (p - 1) / gigNormConst p a b * (a / 2)) *
              (Real.exp (-a * y / 2) * Real.exp (-b / (2 * x))) := by ring
        _ = (x ^ (p - 1) / gigNormConst p a b * (a / 2)) *
              (Real.exp (-(a * x + b / x) / 2) * Real.exp (-(a / 2 * (y - x)))) := by rw [hexp]
        _ = x ^ (p - 1) * Real.exp (-(a * x + b / x) / 2) / gigNormConst p a b *
              (a / 2 * Real.exp (-(a / 2 * (y - x)))) := by ring

/-- Pointwise factorization
`zrJointPDFReal p a b x y = zrYMargPDFReal p a b y * tInvGammaPDFReal (-p) (b / 2) 0 y x` for
`0 < a` and `0 < b`. -/
theorem zrJointPDFReal_eq_zrYMarg_mul_tInvGamma (p : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    zrJointPDFReal p a b x y =
      zrYMargPDFReal p a b y * tInvGammaPDFReal (-p) (b / 2) 0 y x := by
  rcases le_or_gt y 0 with hy | hy
  · rw [zrJointPDFReal_def, ite_eq_right fun h ↦ (not_lt.mpr hy) (h.2.2.1.trans h.2.2.2),
      zrYMargPDFReal_def, ite_eq_right fun h ↦ (not_lt.mpr hy) h.2.2, zero_mul]
  · by_cases hx : 0 < x ∧ x < y
    · have hZ := (tInvGammaNormConst_pos (-p) (half_pos hb) le_rfl hy).ne'
      rw [zrJointPDFReal_def, ite_eq_left ⟨ha, hb, hx.1, hx.2⟩,
        zrYMargPDFReal_def, ite_eq_left ⟨ha, hb, hy⟩,
        tInvGammaPDFReal_of_mem le_rfl hy (half_pos hb) hx,
        tInvGammaKernel_of_pos (-p) (b / 2) hx.1,
        show - -p - 1 = p - 1 by ring, show -(b / 2) / x = -b / (2 * x) by ring]
      field_simp [hZ]
    · rw [zrJointPDFReal_def, ite_eq_right fun h ↦ hx ⟨h.2.2.1, h.2.2.2⟩,
        tInvGammaPDFReal_of_notMem (-p) (b / 2) 0 y hx, mul_zero]

/-- Disintegration of `zrJointMeasure p a b` as `(gigMeasure p a b) ⊗ₘ (zrCondYKernel a)`. -/
theorem zrJointMeasure_eq_compProd_tExp (p : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    zrJointMeasure p a b = (gigMeasure p a b) ⊗ₘ (zrCondYKernel a) := by
  have _ := Kernel.IsSFiniteKernel.withDensity (Kernel.const ℝ volume)
    (f := fun x y ↦ tExpPDF (a / 2) x y)
    (fun _ _ ↦ by rw [tExpPDF_eq_ofReal]; exact ENNReal.ofReal_ne_top)
  rw [zrJointMeasure_eq_withDensity, gigMeasure_eq_withDensity, zrCondYKernel,
    Measure.withDensity_compProd_withDensity (measurable_gigPDF p a b)
      (measurable_uncurry_tExp (a / 2)),
    Measure.compProd_const, ← Measure.volume_eq_prod]
  refine withDensity_congr_ae (ae_of_all _ fun q ↦ ?_)
  change ENNReal.ofReal (zrJointPDFReal p a b q.1 q.2) = gigPDF p a b q.1 * tExpPDF (a / 2) q.1 q.2
  rw [gigPDF_eq_ofReal, tExpPDF_eq_ofReal, ← ENNReal.ofReal_mul (gigPDFReal_nonneg p a b q.1),
    zrJointPDFReal_eq_gig_mul_tExp p ha hb q.1 q.2]

/-- For all `p : ℝ`, `0 < a`, and `0 < b`, `zrJointMeasure p a b` is a probability measure. -/
theorem isProbabilityMeasure_zrJointMeasure (p : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (zrJointMeasure p a b) := by
  have _ := isProbabilityMeasure_gigMeasure p ha hb
  have _ : IsMarkovKernel (zrCondYKernel a) := ⟨fun x ↦ by
    rw [zrCondYKernel_apply]; exact isProbabilityMeasure_tExpMeasure (half_pos ha) x⟩
  rw [zrJointMeasure_eq_compProd_tExp p ha hb]; infer_instance

/-- `zrJointMeasure p a b` is a finite measure for all parameters. -/
instance (p a b : ℝ) : IsFiniteMeasure (zrJointMeasure p a b) := by
  by_cases h : 0 < a ∧ 0 < b
  · have _ := isProbabilityMeasure_zrJointMeasure p h.1 h.2; infer_instance
  · have h0 : (fun q : ℝ × ℝ ↦ ENNReal.ofReal (zrJointPDFReal p a b q.1 q.2)) = 0 :=
      funext fun q ↦ by
        rw [zrJointPDFReal_def, ite_eq_right fun hq ↦ h ⟨hq.1, hq.2.1⟩, ENNReal.ofReal_zero]; rfl
    rw [zrJointMeasure_eq_withDensity, h0, withDensity_zero]; infer_instance

/-- First marginal of `zrJointMeasure p a b` is `gigMeasure p a b`. -/
theorem zrJointMeasure_marginal_fst (p : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (zrJointMeasure p a b).fst = gigMeasure p a b := by
  have _ := isProbabilityMeasure_gigMeasure p ha hb
  have _ : IsMarkovKernel (zrCondYKernel a) := ⟨fun x ↦ by
    rw [zrCondYKernel_apply]; exact isProbabilityMeasure_tExpMeasure (half_pos ha) x⟩
  rw [zrJointMeasure_eq_compProd_tExp p ha hb, Measure.fst_compProd]

/-- Full conditional of `Y` given `X = x` under `zrJointMeasure p a b`:
`Y | X = x ~ TExp(a / 2, x, ∞)`. -/
theorem zrCondY_ae_eq (p : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (zrJointMeasure p a b).condKernel =ᵐ[gigMeasure p a b] zrCondYKernel a := by
  have _ := isProbabilityMeasure_gigMeasure p ha hb
  have _ : IsMarkovKernel (zrCondYKernel a) := ⟨fun x ↦ by
    rw [zrCondYKernel_apply]; exact isProbabilityMeasure_tExpMeasure (half_pos ha) x⟩
  have hfst : (zrJointMeasure p a b).fst = gigMeasure p a b :=
    zrJointMeasure_marginal_fst p ha hb
  have huniq : zrCondYKernel a =ᵐ[(zrJointMeasure p a b).fst] (zrJointMeasure p a b).condKernel :=
    ProbabilityTheory.eq_condKernel_of_measure_eq_compProd (zrCondYKernel a)
      (by rw [hfst]; exact zrJointMeasure_eq_compProd_tExp p ha hb)
  rw [hfst] at huniq
  exact Filter.EventuallyEq.symm huniq

/-- Total `lintegral` of `zrYMargPDFReal p a b` equals `1` for `0 < a` and `0 < b`. -/
@[simp]
theorem lintegral_zrYMargPDF_eq_one (p : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ y, ENNReal.ofReal (zrYMargPDFReal p a b y) = 1 := by
  have hmeas : Measurable fun q : ℝ × ℝ ↦ ENNReal.ofReal (zrJointPDFReal p a b q.1 q.2) :=
    (measurable_zrJointPDFReal p a b).ennreal_ofReal
  have hton := (lintegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun q : ℝ × ℝ ↦ ENNReal.ofReal (zrJointPDFReal p a b q.1 q.2)) hmeas.aemeasurable).symm.trans
    (lintegral_prod_symm (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun q : ℝ × ℝ ↦ ENNReal.ofReal (zrJointPDFReal p a b q.1 q.2)) hmeas.aemeasurable)
  have h1 : (∫⁻ x, ∫⁻ y, ENNReal.ofReal (zrJointPDFReal p a b x y)) = 1 := by
    have hrow (x : ℝ) :
        (∫⁻ y, ENNReal.ofReal (zrJointPDFReal p a b x y)) = gigPDF p a b x := by
      simp_rw [zrJointPDFReal_eq_gig_mul_tExp p ha hb,
        ENNReal.ofReal_mul (gigPDFReal_nonneg p a b x), ← gigPDF_eq_ofReal, ← tExpPDF_eq_ofReal]
      rw [lintegral_const_mul _ (measurable_tExpPDF (a / 2) x),
        lintegral_tExpPDF_eq_one (half_pos ha) x, mul_one]
    simp_rw [hrow, lintegral_gigPDF_eq_one p ha hb]
  have h2 : (∫⁻ y, ∫⁻ x, ENNReal.ofReal (zrJointPDFReal p a b x y)) =
      ∫⁻ y, ENNReal.ofReal (zrYMargPDFReal p a b y) := by
    refine lintegral_congr fun y ↦ ?_
    rcases le_or_gt y 0 with hy | hy
    · have h0 : ∀ x, ENNReal.ofReal (zrJointPDFReal p a b x y) = 0 := fun x ↦ by
        rw [zrJointPDFReal_eq_zrYMarg_mul_tInvGamma p ha hb, zrYMargPDFReal_def,
          ite_eq_right (fun h : 0 < a ∧ 0 < b ∧ 0 < y ↦ (not_lt.mpr hy) h.2.2),
          zero_mul, ENNReal.ofReal_zero]
      simp_rw [h0, lintegral_zero]
      rw [zrYMargPDFReal_def,
        ite_eq_right (fun h : 0 < a ∧ 0 < b ∧ 0 < y ↦ (not_lt.mpr hy) h.2.2), ENNReal.ofReal_zero]
    · simp_rw [zrJointPDFReal_eq_zrYMarg_mul_tInvGamma p ha hb,
        ENNReal.ofReal_mul (zrYMargPDFReal_nonneg p a b y), ← tInvGammaPDF_eq_ofReal]
      rw [lintegral_const_mul _ (measurable_tInvGammaPDF (-p) (b / 2) 0 y),
        lintegral_tInvGammaPDF_eq_one (-p) (half_pos hb) le_rfl hy, mul_one]
  rw [← h2, ← hton, h1]

/-- For all `p : ℝ`, `0 < a`, and `0 < b`, `zrYMargMeasure p a b` is a probability measure. -/
theorem isProbabilityMeasure_zrYMargMeasure (p : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (zrYMargMeasure p a b) :=
  ⟨by rw [zrYMargMeasure_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_zrYMargPDF_eq_one p ha hb]⟩

/-- `zrYMargMeasure p a b` is a finite measure for all parameters. -/
instance (p a b : ℝ) : IsFiniteMeasure (zrYMargMeasure p a b) := by
  by_cases h : 0 < a ∧ 0 < b
  · have _ := isProbabilityMeasure_zrYMargMeasure p h.1 h.2; infer_instance
  · have h0 : (fun y : ℝ ↦ ENNReal.ofReal (zrYMargPDFReal p a b y)) = 0 := funext fun y ↦ by
      rw [zrYMargPDFReal_def, ite_eq_right fun hy ↦ h ⟨hy.1, hy.2.1⟩, ENNReal.ofReal_zero]; rfl
    rw [zrYMargMeasure_eq_withDensity, h0, withDensity_zero]; infer_instance

private lemma ae_pos_zrYMargMeasure (p a b : ℝ) : ∀ᵐ y ∂zrYMargMeasure p a b, 0 < y := by
  rw [ae_iff, zrYMargMeasure_eq_withDensity, withDensity_apply _ (by measurability),
    show {y : ℝ | ¬ 0 < y} = Iic 0 from by ext; simp,
    setLIntegral_congr_fun measurableSet_Iic fun y (hy : y ≤ 0) ↦ by
      rw [zrYMargPDFReal_def,
        ite_eq_right (fun h : 0 < a ∧ 0 < b ∧ 0 < y ↦ (not_lt.mpr hy) h.2.2), ENNReal.ofReal_zero],
    lintegral_zero]

/-- Reversed disintegration of `zrJointMeasure p a b` as
`(zrYMargMeasure p a b) ⊗ₘ (zrCondXKernel p b)`. -/
theorem zrJointMeasure_swap_eq_compProd_tInvGamma (p : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (zrJointMeasure p a b).map Prod.swap = (zrYMargMeasure p a b) ⊗ₘ (zrCondXKernel p b) := by
  have _ := Kernel.IsSFiniteKernel.withDensity (Kernel.const ℝ volume)
    (f := fun y x ↦ tInvGammaPDF (-p) (b / 2) 0 y x)
    (fun _ _ ↦ by rw [tInvGammaPDF_eq_ofReal]; exact ENNReal.ofReal_ne_top)
  rw [zrJointMeasure_eq_withDensity, zrYMargMeasure_eq_withDensity, zrCondXKernel,
    Measure.withDensity_compProd_withDensity ((measurable_zrYMargPDFReal p a b).ennreal_ofReal)
      (measurable_uncurry_tInvGamma (-p) (b / 2)),
    Measure.compProd_const, Measure.volume_eq_prod]
  change ((volume.prod volume).withDensity fun q ↦
      ENNReal.ofReal (zrJointPDFReal p a b q.1 q.2)).map
      (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ) = _
  rw [MeasurableEquiv.map_withDensity,
    show (volume.prod volume).map (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ) =
      volume.prod volume from Measure.prod_swap]
  refine withDensity_congr_ae (ae_of_all _ fun q ↦ ?_)
  change ENNReal.ofReal (zrJointPDFReal p a b q.2 q.1) =
    ENNReal.ofReal (zrYMargPDFReal p a b q.1) * tInvGammaPDF (-p) (b / 2) 0 q.1 q.2
  rw [tInvGammaPDF_eq_ofReal, ← ENNReal.ofReal_mul (zrYMargPDFReal_nonneg p a b q.1),
    zrJointPDFReal_eq_zrYMarg_mul_tInvGamma p ha hb q.2 q.1]

/-- Second marginal of `zrJointMeasure p a b` is `zrYMargMeasure p a b`. -/
theorem zrJointMeasure_marginal_snd (p : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (zrJointMeasure p a b).snd = zrYMargMeasure p a b := by
  let κ_mk : Kernel ℝ ℝ := Kernel.piecewise (measurableSet_Ioi (a := (0 : ℝ)))
    (zrCondXKernel p b) (Kernel.const ℝ (tInvGammaMeasure (-p) (b / 2) 0 1))
  have _ : IsMarkovKernel κ_mk := ⟨fun y ↦ by
    rw [Kernel.piecewise_apply]; split_ifs with hy
    · rw [zrCondXKernel_apply]
      exact isProbabilityMeasure_tInvGammaMeasure (-p) (half_pos hb) le_rfl hy
    · rw [Kernel.const_apply]
      exact isProbabilityMeasure_tInvGammaMeasure (-p) (half_pos hb) le_rfl one_pos⟩
  have hae : κ_mk =ᵐ[zrYMargMeasure p a b] zrCondXKernel p b := by
    filter_upwards [ae_pos_zrYMargMeasure p a b] with y hy
    rw [Kernel.piecewise_apply, ite_eq_left (mem_Ioi.mpr hy)]
  have hswap := (zrJointMeasure_swap_eq_compProd_tInvGamma p ha hb).trans
    (Measure.compProd_congr hae.symm)
  rw [← Measure.fst_map_swap, hswap, Measure.fst_compProd]

/-- Full conditional of `X` given `Y = y` under `zrJointMeasure p a b`:
`X | Y = y ~ TInvGamma(-p, b / 2, 0, y)` (for `p ≤ 0`, matching nonnegative shape `-p ≥ 0`,
and valid for all `p : ℝ`). -/
theorem zrCondX_ae_eq (p : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((zrJointMeasure p a b).map Prod.swap).condKernel =ᵐ[zrYMargMeasure p a b]
      zrCondXKernel p b := by
  have _ := isProbabilityMeasure_zrYMargMeasure p ha hb
  have _ := isProbabilityMeasure_tInvGammaMeasure (-p) (half_pos hb) le_rfl one_pos
  let κ_mk : Kernel ℝ ℝ := Kernel.piecewise (measurableSet_Ioi (a := (0 : ℝ)))
    (zrCondXKernel p b) (Kernel.const ℝ (tInvGammaMeasure (-p) (b / 2) 0 1))
  have _ : IsMarkovKernel κ_mk := ⟨fun y ↦ by
    rw [Kernel.piecewise_apply]; split_ifs with hy
    · rw [zrCondXKernel_apply]
      exact isProbabilityMeasure_tInvGammaMeasure (-p) (half_pos hb) le_rfl hy
    · rw [Kernel.const_apply]; infer_instance⟩
  have hae : κ_mk =ᵐ[zrYMargMeasure p a b] zrCondXKernel p b := by
    filter_upwards [ae_pos_zrYMargMeasure p a b] with y hy
    rw [Kernel.piecewise_apply, ite_eq_left (mem_Ioi.mpr hy)]
  have hswap : (zrJointMeasure p a b).map Prod.swap = (zrYMargMeasure p a b) ⊗ₘ κ_mk :=
    (zrJointMeasure_swap_eq_compProd_tInvGamma p ha hb).trans (Measure.compProd_congr hae.symm)
  have hfst : ((zrJointMeasure p a b).map Prod.swap).fst = zrYMargMeasure p a b := by
    rw [hswap, Measure.fst_compProd]
  have huniq : κ_mk =ᵐ[((zrJointMeasure p a b).map Prod.swap).fst]
      ((zrJointMeasure p a b).map Prod.swap).condKernel :=
    ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ_mk (by rwa [hfst])
  rw [hfst] at huniq
  filter_upwards [Filter.EventuallyEq.symm huniq, hae] with y hy1 hy2
  exact hy1.trans hy2

/-- When `p < 0`, `zrCondXKernel p b y` agrees with conditioning `inverseGammaMeasure (-p) (b / 2)`
on `(0, y)`. -/
theorem zrCondXKernel_eq_cond_inverseGamma {p b y : ℝ} (hp : p < 0) (hb : 0 < b) (hy : 0 < y) :
    zrCondXKernel p b y = (inverseGammaMeasure (-p) (b / 2))[| Ioo 0 y] := by
  rw [zrCondXKernel_apply,
    tInvGammaMeasure_eq_cond_inverseGammaMeasure (neg_pos.mpr hp) (half_pos hb) le_rfl hy]

/-- Extension to `0 < p`: inverting the first coordinate of `zrJointMeasure (-p) b a` recovers
`gigMeasure p a b`. -/
theorem zrJointMeasure_pos_inv_marginal (p : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((zrJointMeasure (-p) b a).fst).map Inv.inv = gigMeasure p a b := by
  rw [zrJointMeasure_marginal_fst (-p) hb ha, ProbabilityTheory.map_inv_gigMeasure, neg_neg]

/-- Random-variable form of the `p > 0` extension: if `(Z, Y) ~ zrJointMeasure (-p) b a`, then
`1 / Z ~ GIG(p, a, b)`. -/
theorem hasLaw_inv_fst_zrJointMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ZY : Ω → ℝ × ℝ} {p a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hZY : ProbabilityTheory.HasLaw ZY (zrJointMeasure (-p) b a) P) :
    ProbabilityTheory.HasLaw (fun ω ↦ (ZY ω).1⁻¹) (gigMeasure p a b) P := by
  have hZ : ProbabilityTheory.HasLaw (fun ω ↦ (ZY ω).1) ((zrJointMeasure (-p) b a).fst) P :=
    (ProbabilityTheory.HasLaw.mk measurable_fst.aemeasurable rfl).comp hZY
  exact (ProbabilityTheory.HasLaw.mk measurable_inv.aemeasurable
    (zrJointMeasure_pos_inv_marginal p ha hb)).comp hZ

/-- Support-change property (`Appendix B.3.5` / roadmap Section 4.5): `zrCondXKernel p b y` assigns
zero mass to `(y, ∞)`. -/
theorem zrCondXKernel_Ioi_eq_zero (p b y : ℝ) : zrCondXKernel p b y (Ioi y) = 0 := by
  rw [zrCondXKernel_apply, tInvGammaMeasure_eq_withDensity, withDensity_apply _ measurableSet_Ioi,
    setLIntegral_congr_fun measurableSet_Ioi fun x (hx : y < x) ↦ by
      rw [tInvGammaPDF_eq_ofReal,
        tInvGammaPDFReal_of_notMem (-p) (b / 2) 0 y fun hmem ↦ (not_lt.mpr hmem.2.le) hx,
        ENNReal.ofReal_zero],
    lintegral_zero]

/-- Support-change positivity (`Appendix B.3.5` / roadmap Section 4.5): for `0 < b` and
`0 < y₁ < y₂`, `(y₁, y₂)` has positive mass under `zrCondXKernel p b y₂`, whereas
`zrCondXKernel p b y₁ (Ioo y₁ y₂) = 0`. -/
theorem zrCondXKernel_Ioo_pos (p : ℝ) {b y₁ y₂ : ℝ} (hb : 0 < b) (hy₁ : 0 < y₁) (hy : y₁ < y₂) :
    0 < zrCondXKernel p b y₂ (Ioo y₁ y₂) ∧ zrCondXKernel p b y₁ (Ioo y₁ y₂) = 0 := by
  constructor
  · have hpos : ∀ x ∈ Ioo y₁ y₂, 0 < tInvGammaPDF (-p) (b / 2) 0 y₂ x := fun x hx ↦ by
      rw [tInvGammaPDF_eq_ofReal, tInvGammaPDFReal_of_mem le_rfl (hy₁.trans hy) (half_pos hb)
        ⟨hy₁.trans hx.1, hx.2⟩, ENNReal.ofReal_pos]
      exact div_pos (by
        rw [tInvGammaKernel_of_pos _ _ (hy₁.trans hx.1)]
        exact mul_pos (Real.rpow_pos_of_pos (hy₁.trans hx.1) _) (Real.exp_pos _))
        (tInvGammaNormConst_pos (-p) (half_pos hb) le_rfl (hy₁.trans hy))
    rw [zrCondXKernel_apply, tInvGammaMeasure_eq_withDensity, withDensity_apply _ measurableSet_Ioo]
    by_contra hle
    have h0 : ∫⁻ x in Ioo y₁ y₂, tInvGammaPDF (-p) (b / 2) 0 y₂ x = 0 :=
      le_antisymm (not_lt.mp hle) bot_le
    rw [lintegral_eq_zero_iff' ((measurable_tInvGammaPDF (-p) (b / 2) 0 y₂).aemeasurable.restrict)]
      at h0
    have hfalse : ∀ᵐ x ∂volume.restrict (Ioo y₁ y₂), False := by
      filter_upwards [h0, ae_restrict_mem measurableSet_Ioo] with x hx0 hxmem
      exact (hpos x hxmem).ne' hx0
    rw [ae_iff] at hfalse
    have hvol : volume.restrict (Ioo y₁ y₂) univ = 0 := by simpa using hfalse
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo] at hvol
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hy)).ne' hvol
  · rw [zrCondXKernel_apply, tInvGammaMeasure_eq_withDensity, withDensity_apply _ measurableSet_Ioo,
      setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        rw [tInvGammaPDF_eq_ofReal,
          tInvGammaPDFReal_of_notMem (-p) (b / 2) 0 y₁ fun hmem ↦ (not_lt.mpr hx.1.le) hmem.2,
          ENNReal.ofReal_zero],
      lintegral_zero]

/-- Unnormalized bivariate kernel printed in `output.tex` (line 843) for Appendix B.3 (roadmap
Section 4): `exp (-b * y / 2) * x ^ (p - 1) * exp (-a / (2 * x))` on `0 < x < y`. -/
def zrPaperJointUnnorm (p a b x y : ℝ) : ℝ :=
  if 0 < x ∧ x < y then Real.exp (-b * y / 2) * x ^ (p - 1) * Real.exp (-a / (2 * x)) else 0

/-- Unfolds `zrPaperJointUnnorm`. -/
theorem zrPaperJointUnnorm_def (p a b x y : ℝ) :
    zrPaperJointUnnorm p a b x y =
      if 0 < x ∧ x < y then Real.exp (-b * y / 2) * x ^ (p - 1) * Real.exp (-a / (2 * x))
      else 0 := by rfl

/-- Integrating out `y > x` from the printed formula `zrPaperJointUnnorm p a b x y` yields
`(2 / b) * gigKernel p b a x` (with `a` and `b` swapped relative to `GIG(p, a, b)`). -/
theorem integral_Ioi_zrPaperJointUnnorm (p a : ℝ) {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    ∫ y in Ioi x, zrPaperJointUnnorm p a b x y =
      (2 / b) * ProbabilityTheory.gigKernel p b a x := by
  have heq : EqOn (fun y ↦ zrPaperJointUnnorm p a b x y)
      (fun y ↦ (x ^ (p - 1) * Real.exp (-a / (2 * x))) *
        (y ^ (1 - 1 : ℝ) * Real.exp (-((b / 2) * y)))) (Ioi x) := by
    intro y (hy : x < y); dsimp only
    rw [zrPaperJointUnnorm_def, ite_eq_left ⟨hx, hy⟩, sub_self, Real.rpow_zero, one_mul,
      show -(b / 2 * y) = -b * y / 2 by ring]
    ring
  have hint := Real.integral_Ioi_rpow_mul_exp_neg_mul 1 (half_pos hb) hx.le
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, hint, Real.rpow_neg_one,
    Real.upperIncompleteGamma_one_left (mul_nonneg (half_pos hb).le hx.le),
    ProbabilityTheory.gigKernel_of_pos p b a hx, show -(b / 2 * x) = -b * x / 2 by ring,
    show -(b * x + a / x) / 2 = -b * x / 2 + -a / (2 * x) by ring, Real.exp_add]
  ring

/-- Normalized joint density corresponding to the printed Appendix B.3 (roadmap Section 4) formula
(`zrPaperJointUnnorm`), which normalizes to `GIG(p, b, a)` rather than `GIG(p, a, b)`. -/
def zrPaperJointPDFReal (p a b x y : ℝ) : ℝ := zrJointPDFReal p b a x y

/-- Normalized probability measure of the printed Appendix B.3 (roadmap Section 4) joint model. -/
def zrPaperJointMeasure (p a b : ℝ) : Measure (ℝ × ℝ) :=
  (volume : Measure (ℝ × ℝ)).withDensity
    (fun q ↦ ENNReal.ofReal (zrPaperJointPDFReal p a b q.1 q.2))

/-- For `0 < a` and `0 < b`, `zrPaperJointMeasure p a b` is a probability measure. -/
theorem isProbabilityMeasure_zrPaperJointMeasure (p : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (zrPaperJointMeasure p a b) := by
  have hfun : zrPaperJointMeasure p a b = zrJointMeasure p b a := rfl
  rw [hfun]; exact isProbabilityMeasure_zrJointMeasure p hb ha

/-- The first marginal of `zrPaperJointMeasure p a b` is `gigMeasure p b a` (swapped `a` and `b`),
not `gigMeasure p a b` when `a ≠ b`. -/
theorem zrPaperJointMeasure_marginal_fst (p : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (zrPaperJointMeasure p a b).fst = gigMeasure p b a := by
  have hfun : zrPaperJointMeasure p a b = zrJointMeasure p b a := rfl
  rw [hfun]; exact zrJointMeasure_marginal_fst p hb ha

end Papers.arxiv_2401_00749

end
