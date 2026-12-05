module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Wang, Jizheng Huang, Yu Liu,
   "Boundedness of fractional integrals and fractional derivatives on Laguerre Lipschitz
   spaces", arXiv:2408.09165, https://arxiv.org/abs/2408.09165. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_09165/README.md.
-/

public import Papers.arxiv_2408_09165.HeatSemigroup

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Jacobian.OneDim
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Poisson–Laguerre Kernel and Poisson–Laguerre Semigroup

Formalizes the Poisson–Laguerre kernel `p_t^α(x, y)`, the subordinated
Poisson–Laguerre semigroup `P_t^α`, its semigroup and `L^2`
approximation properties, smooth time derivatives, and Lemma 2.1 under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_09165.poissonLaguerreKernel`,
  `Papers.arxiv_2408_09165.poissonLaguerreKernel_eq_Ioo`,
  `Papers.arxiv_2408_09165.integral_poissonLaguerreKernel_eq_one`.
* `Papers.arxiv_2408_09165.poissonLaguerreSemigroup`,
  `Papers.arxiv_2408_09165.poissonLaguerreSemigroup_eq_change_var`,
  `Papers.arxiv_2408_09165.poissonLaguerreSemigroup_eq_setIntegral_kernel`,
  `Papers.arxiv_2408_09165.poissonLaguerreSemigroup_laguerrePolyMulti`,
  `Papers.arxiv_2408_09165.poissonLaguerreSemigroup_add`,
  `Papers.arxiv_2408_09165.tendsto_eLpNorm_two_poissonLaguerreSemigroup_sub`,
  `Papers.arxiv_2408_09165.exists_seq_tendsto_ae_poissonLaguerreSemigroup`.
* `Papers.arxiv_2408_09165.contDiffOn_poissonLaguerreSemigroup_left`,
  `Papers.arxiv_2408_09165.poissonLaguerreSemigroup_iteratedDeriv`,
  `Papers.arxiv_2408_09165.integral_abs_iteratedDeriv_poissonLaguerreKernel_le`,
  `Papers.arxiv_2408_09165.eLpNorm_top_iteratedDeriv_poissonLaguerreSemigroup_le`.

## Source correspondence

* Section 2 (`main.tex:219-512`): `\label{eq5.1}`, Lemma 2.1.
* Section 3 (`main.tex:534-547`): Remark 3.2.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2408_09165

/-! ### 1. Poisson–Laguerre Kernel -/

/-- The Poisson–Laguerre kernel `p_t^α(x, y)` (`\label{eq9-1}`, `main.tex:257-260`) on
`(0, ∞)^d × (0, ∞)^d`, defined via subordination of the Lebesgue heat kernel. -/
def poissonLaguerreKernel {d : ℕ} (α : Fin d → ℝ) (t : ℝ) (x y : Fin d → ℝ) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ), subordinatorDensity t s * laguerreLebesgueHeatKernel α s x y

/-- Definitional unfolding of `poissonLaguerreKernel`. -/
theorem poissonLaguerreKernel_def {d : ℕ} (α : Fin d → ℝ) (t : ℝ) (x y : Fin d → ℝ) :
    poissonLaguerreKernel α t x y =
      ∫ s in Set.Ioi (0 : ℝ), subordinatorDensity t s * laguerreLebesgueHeatKernel α s x y := by
  rfl

/-- Nonnegativity of `poissonLaguerreKernel α t x y` on `(0, ∞)^d × (0, ∞)^d`. -/
theorem poissonLaguerreKernel_nonneg {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i) (t : ℝ)
    {x y : Fin d → ℝ} (hx : x ∈ posOrthant d) (hy : y ∈ posOrthant d) :
    0 ≤ poissonLaguerreKernel α t x y := by
  rw [poissonLaguerreKernel_def]
  exact setIntegral_nonneg measurableSet_Ioi fun s hs ↦
    mul_nonneg (subordinatorDensity_nonneg t s) (laguerreLebesgueHeatKernel_nonneg hα hs hx hy)

private lemma integrableOn_subordinatorDensity {t : ℝ} (ht : 0 < t) :
    IntegrableOn (subordinatorDensity t) (Set.Ioi 0) := by
  have _ := isProbabilityMeasure_subordinatorMeasure ht
  simpa [smul_eq_mul, mul_one] using
    (integrable_subordinatorMeasure_iff t (f := fun _ ↦ (1 : ℝ))).mp (integrable_const 1)

private lemma integrableOn_rpow_exp_mul_one_add_inv_pow {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (N : ℕ) :
    IntegrableOn (fun s : ℝ ↦ s ^ (-(a + 1)) * Real.exp (-(r / s)) * (1 + s⁻¹ ^ N))
      (Set.Ioi 0) := by
  have h1 := TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi ha hr
  have h2 := TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi (by linarith : 0 < a + (N : ℝ)) hr
  refine IntegrableOn.congr_fun (h1.add h2) (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
  have hpow : s ^ (-((a + (N : ℝ)) + 1)) = s ^ (-(a + 1)) * s⁻¹ ^ N := by
    rw [show -((a + (N : ℝ)) + 1) = -(a + 1) + -((N : ℝ)) by ring, Real.rpow_add hs,
      Real.rpow_neg hs.le (N : ℝ), Real.rpow_natCast, inv_pow]
  dsimp only [Pi.add_apply]; rw [hpow]; ring

private lemma integrableOn_subordinatorDensity_mul_laguerreLebesgueHeatKernel {d : ℕ}
    {α : Fin d → ℝ} (hα : ∀ i, -1 < α i) {t : ℝ} (ht : 0 < t) {x y : Fin d → ℝ}
    (hx : x ∈ posOrthant d) (hy : y ∈ posOrthant d) :
    IntegrableOn (fun s ↦ subordinatorDensity t s * laguerreLebesgueHeatKernel α s x y)
      (Set.Ioi 0) := by
  obtain ⟨C, _, N, hC⟩ := exists_bound_laguerreLebesgueHeatKernel hα hx hy
  have hmeas : Measurable fun s : ℝ ↦
      subordinatorDensity t s * laguerreLebesgueHeatKernel α s x y :=
    (measurable_subordinatorDensity t).mul ((measurable_laguerreLebesgueHeatKernel_prod α).comp
      (measurable_id.prodMk (measurable_const : Measurable fun _ : ℝ ↦ (x, y))))
  have hdom0 :
      IntegrableOn (fun s : ℝ ↦ subordinatorDensity t s * (1 + s⁻¹ ^ N)) (Set.Ioi 0) := by
    have h0 := (integrableOn_rpow_exp_mul_one_add_inv_pow (a := 1 / 2) (r := t ^ 2 / 4)
      (by norm_num) (by positivity) N).const_mul (t / (2 * Real.sqrt Real.pi))
    refine IntegrableOn.congr_fun h0 (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
    rw [subordinatorDensity_eq_of_pos ht hs, show -t ^ 2 / (4 * s) = -(t ^ 2 / 4 / s) by ring,
      show -(1 / 2 + 1 : ℝ) = -(3 / 2 : ℝ) by norm_num]; ring
  refine (hdom0.const_mul C).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  rw [Real.norm_of_nonneg (mul_nonneg (subordinatorDensity_nonneg t s)
    (laguerreLebesgueHeatKernel_nonneg hα hs hx hy))]
  exact (mul_le_mul_of_nonneg_left (hC s hs) (subordinatorDensity_nonneg t s)).trans_eq (by ring)

/-- Strict positivity of `poissonLaguerreKernel α t x y` on `(0, ∞)^d × (0, ∞)^d` for `0 < t`. -/
theorem poissonLaguerreKernel_pos {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i) {t : ℝ}
    (ht : 0 < t) {x y : Fin d → ℝ} (hx : x ∈ posOrthant d) (hy : y ∈ posOrthant d) :
    0 < poissonLaguerreKernel α t x y := by
  rw [poissonLaguerreKernel_def]
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 0 < s) ↦
      mul_nonneg (subordinatorDensity_nonneg t s) (laguerreLebesgueHeatKernel_nonneg hα hs hx hy))
    (integrableOn_subordinatorDensity_mul_laguerreLebesgueHeatKernel hα ht hx hy)).mpr ?_
  exact lt_of_lt_of_le (isOpen_Ioi.measure_pos volume ⟨1, zero_lt_one⟩)
    (measure_mono fun s (hs : 0 < s) ↦ ⟨(mul_pos (subordinatorDensity_pos ht hs)
      (laguerreLebesgueHeatKernel_pos hα hs hx hy)).ne', hs⟩)

/-- Joint measurability of `poissonLaguerreKernel α t` in `(x, y)`. -/
theorem measurable_poissonLaguerreKernel_pair {d : ℕ} (α : Fin d → ℝ) (t : ℝ) :
    Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ poissonLaguerreKernel α t p.1 p.2 := by
  have hm : Measurable fun q : ℝ × (Fin d → ℝ) × (Fin d → ℝ) ↦
      subordinatorDensity t q.1 * laguerreLebesgueHeatKernel α q.1 q.2.1 q.2.2 :=
    ((measurable_subordinatorDensity t).comp measurable_fst).mul
      (measurable_laguerreLebesgueHeatKernel_prod α)
  exact hm.stronglyMeasurable.integral_prod_left'.measurable

/-- Measurability of `y ↦ poissonLaguerreKernel α t x y`. -/
@[fun_prop]
theorem measurable_poissonLaguerreKernel {d : ℕ} (α : Fin d → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    Measurable (poissonLaguerreKernel α t x) :=
  (measurable_poissonLaguerreKernel_pair α t).comp (measurable_const.prodMk measurable_id)

/-- Explicit `(0, 1)` change-of-variables representation of `poissonLaguerreKernel`
(`\label{eq9-1}`, `main.tex:257-260`). -/
theorem poissonLaguerreKernel_eq_Ioo {d : ℕ} {α : Fin d → ℝ} (_hα : ∀ i, -1 < α i) {t : ℝ}
    (ht : 0 < t) {x y : Fin d → ℝ} (_hx : x ∈ posOrthant d) (_hy : y ∈ posOrthant d) :
    poissonLaguerreKernel α t x y =
      (2 * Real.sqrt Real.pi)⁻¹ *
        ∫ r in Set.Ioo (0 : ℝ) 1,
          t * Real.exp (t ^ 2 / (4 * Real.log r)) /
              ((1 - r) ^ d * (-Real.log r) ^ (3 / 2 : ℝ)) *
            (∏ j : Fin d,
              (y j / x j) ^ (α j / 2) *
                Real.exp (-(r * x j + y j) / (1 - r) - α j * Real.log r / 2) *
                Real.besselI (α j) (2 * Real.sqrt (r * x j * y j) / (1 - r))) * r⁻¹ := by
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (-s)
  have himg : ψ '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext r; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo, ψ]
    exact ⟨fun ⟨s, hs, h⟩ ↦ h ▸ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)⟩,
      fun ⟨hr0, hr1⟩ ↦ ⟨-Real.log r, neg_pos.mpr (Real.log_neg hr0 hr1),
        by rw [neg_neg, Real.exp_log hr0]⟩⟩
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt ψ (-Real.exp (-s)) (Set.Ioi 0) s :=
    fun s _ ↦ ((hasDerivAt_neg s).exp.congr_deriv (by simp)).hasDerivWithinAt
  rw [← himg, integral_image_eq_integral_abs_deriv_smul_of_ne_zero (convex_Ioi 0) hderiv
      (fun s _ ↦ neg_ne_zero.mpr (Real.exp_pos (-s)).ne'),
    ← integral_const_mul, poissonLaguerreKernel_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  have hr_pos : 0 < Real.exp (-s) := Real.exp_pos (-s)
  have h1r : 1 - Real.exp (-s) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))).ne'
  simp only [ψ, smul_eq_mul, abs_neg, abs_of_pos hr_pos, Real.log_exp, neg_neg]
  rw [subordinatorDensity_eq_of_pos ht hs, laguerreLebesgueHeatKernel_def,
    Real.rpow_neg hs.le (3 / 2),
    show Real.exp (-t ^ 2 / (4 * s)) = Real.exp (t ^ 2 / (4 * -s)) by congr 1; ring]
  have hprod : ∀ j : Fin d,
      Real.exp (-(Real.exp (-s) * x j + y j) / (1 - Real.exp (-s)) - α j * (-s) / 2) =
        Real.exp (-(Real.exp (-s) * x j + y j) / (1 - Real.exp (-s)) + α j * s / 2) :=
    fun j ↦ by congr 1; ring
  simp_rw [hprod]
  field_simp [hr_pos.ne', h1r, (Real.rpow_pos_of_pos hs _).ne']
  rw [mul_right_comm _ _ ((1 - Real.exp (-s)) ^ d), ← mul_pow,
    one_div_mul_cancel h1r, one_pow, one_mul]

private lemma integrable_mul_laguerreLebesgueHeatKernel_prod {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {w : ℝ → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Set.Ioi 0)))
    (hw_int : IntegrableOn w (Set.Ioi 0)) {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    Integrable (fun p : ℝ × (Fin d → ℝ) ↦ w p.1 * laguerreLebesgueHeatKernel α p.1 x p.2)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (posOrthant d))) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × (Fin d → ℝ) ↦
      w p.1 * laguerreLebesgueHeatKernel α p.1 x p.2)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (posOrthant d))) :=
    hw_meas.comp_fst.mul ((measurable_laguerreLebesgueHeatKernel_prod α).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aestronglyMeasurable
  refine (integrable_prod_iff hm).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    exact (integrableOn_laguerreLebesgueHeatKernel hα hs hx).const_mul (w s)
  · refine hw_int.norm.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have heq : Set.EqOn (fun y ↦ ‖w s * laguerreLebesgueHeatKernel α s x y‖)
        (fun y ↦ |w s| * laguerreLebesgueHeatKernel α s x y) (posOrthant d) := fun y hy ↦ by
      dsimp only
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (laguerreLebesgueHeatKernel_nonneg hα hs hx hy)]
    rw [setIntegral_congr_fun (measurableSet_posOrthant d) heq, integral_const_mul,
      integral_laguerreLebesgueHeatKernel_eq_one hα hs hx, mul_one, Real.norm_eq_abs]

/-- Integrability of `y ↦ poissonLaguerreKernel α t x y` on `(0, ∞)^d`. -/
theorem integrableOn_poissonLaguerreKernel {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t : ℝ} (ht : 0 < t) {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    IntegrableOn (poissonLaguerreKernel α t x) (posOrthant d) := by
  have hprod := integrable_mul_laguerreLebesgueHeatKernel_prod hα
    (measurable_subordinatorDensity t).aestronglyMeasurable
    (integrableOn_subordinatorDensity ht) hx
  exact IntegrableOn.congr_fun hprod.integral_prod_right
    (fun y _ ↦ (poissonLaguerreKernel_def α t x y).symm) (measurableSet_posOrthant d)

/-- Unit mass of the Poisson–Laguerre kernel on `(0, ∞)^d`:
`∫ y in posOrthant d, poissonLaguerreKernel α t x y = 1` for `0 < t`. -/
theorem integral_poissonLaguerreKernel_eq_one {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t : ℝ} (ht : 0 < t) {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    ∫ y in posOrthant d, poissonLaguerreKernel α t x y = 1 := by
  have hint := integrable_mul_laguerreLebesgueHeatKernel_prod hα
    (measurable_subordinatorDensity t).aestronglyMeasurable
    (integrableOn_subordinatorDensity ht) hx
  calc ∫ y in posOrthant d, poissonLaguerreKernel α t x y
      = ∫ y in posOrthant d, ∫ s in Set.Ioi (0 : ℝ),
          subordinatorDensity t s * laguerreLebesgueHeatKernel α s x y := by
        simp_rw [poissonLaguerreKernel_def]
    _ = ∫ s in Set.Ioi (0 : ℝ), ∫ y in posOrthant d,
          subordinatorDensity t s * laguerreLebesgueHeatKernel α s x y :=
        (integral_integral_swap hint).symm
    _ = ∫ s in Set.Ioi (0 : ℝ), subordinatorDensity t s := by
        refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
        rw [integral_const_mul, integral_laguerreLebesgueHeatKernel_eq_one hα hs hx, mul_one]
    _ = 1 := integral_subordinatorDensity_eq_one ht

/-! ### 2. Poisson–Laguerre Semigroup -/

/-- The Poisson–Laguerre semigroup `P_t^α f(x)` (`\label{eq7.1}`, `main.tex:225`) obtained by
subordinating `laguerreHeatSemigroup` against `subordinatorDensity t`, extended by `f x` for
`t ≤ 0`. -/
def poissonLaguerreSemigroup {d : ℕ} (α : Fin d → ℝ) (t : ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  if t ≤ 0 then f x else
    ∫ s in Set.Ioi (0 : ℝ), subordinatorDensity t s * laguerreHeatSemigroup α s f x

/-- Definitional unfolding of `poissonLaguerreSemigroup`. -/
theorem poissonLaguerreSemigroup_def {d : ℕ} (α : Fin d → ℝ) (t : ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    poissonLaguerreSemigroup α t f x =
      if t ≤ 0 then f x else
        ∫ s in Set.Ioi (0 : ℝ), subordinatorDensity t s * laguerreHeatSemigroup α s f x := by
  rfl

/-- Evaluation of `poissonLaguerreSemigroup` for nonpositive times `t ≤ 0`. -/
theorem poissonLaguerreSemigroup_of_nonpos {d : ℕ} (α : Fin d → ℝ) {t : ℝ} (ht : t ≤ 0)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    poissonLaguerreSemigroup α t f x = f x := by
  rw [poissonLaguerreSemigroup_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht))]

private lemma poissonLaguerreSemigroup_of_pos {d : ℕ} (α : Fin d → ℝ) {t : ℝ} (ht : 0 < t)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    poissonLaguerreSemigroup α t f x =
      ∫ s in Set.Ioi (0 : ℝ), subordinatorDensity t s * laguerreHeatSemigroup α s f x := by
  rw [poissonLaguerreSemigroup_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (ht.not_ge h))]

private lemma laguerreHeatSemigroup_of_pos {d : ℕ} (α : Fin d → ℝ) {t : ℝ} (ht : 0 < t)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    laguerreHeatSemigroup α t f x =
      ∫ y, laguerreHeatKernel α t x y * f y ∂laguerreMeasureMulti α := by
  rw [laguerreHeatSemigroup_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (ht.not_ge h))]

/-- `P_0^α f = f`. -/
@[simp]
theorem poissonLaguerreSemigroup_zero {d : ℕ} (α : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    poissonLaguerreSemigroup α 0 f x = f x :=
  poissonLaguerreSemigroup_of_nonpos α le_rfl f x

/-- Scalar linearity of `poissonLaguerreSemigroup`. -/
theorem poissonLaguerreSemigroup_const_mul {d : ℕ} (α : Fin d → ℝ) (t c : ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    poissonLaguerreSemigroup α t (fun y ↦ c * f y) x =
      c * poissonLaguerreSemigroup α t f x := by
  rw [poissonLaguerreSemigroup_def, poissonLaguerreSemigroup_def]
  split_ifs
  · rfl
  · simp_rw [laguerreHeatSemigroup_const_mul, ← mul_assoc, mul_comm _ c, mul_assoc]
    exact integral_const_mul c _

private lemma aestronglyMeasurable_laguerreHeatSemigroup_comp {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ft : Ω → ℝ} {fx : Ω → Fin d → ℝ} (hft : Measurable ft) (hfx : Measurable fx)
    (hpos : ∀ᵐ ω ∂μ, 0 < ft ω) {f : (Fin d → ℝ) → ℝ}
    (hf : AEStronglyMeasurable f (laguerreMeasureMulti α)) :
    AEStronglyMeasurable (fun ω ↦ laguerreHeatSemigroup α (ft ω) f (fx ω)) μ := by
  have _ := isProbabilityMeasure_laguerreMeasureMulti hα
  have hm : AEStronglyMeasurable
      (fun q : Ω × (Fin d → ℝ) ↦ laguerreHeatKernel α (ft q.1) (fx q.1) q.2 * f q.2)
      (μ.prod (laguerreMeasureMulti α)) :=
    ((measurable_laguerreHeatKernel_prod α).comp
      ((hft.comp measurable_fst).prodMk
        ((hfx.comp measurable_fst).prodMk measurable_snd))).aestronglyMeasurable.mul hf.comp_snd
  refine hm.integral_prod_right'.congr ?_
  filter_upwards [hpos] with ω (hω : 0 < ft ω)
  rw [laguerreHeatSemigroup_of_pos α hω]

private lemma aestronglyMeasurable_laguerreHeatSemigroup_Ioi {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {f : (Fin d → ℝ) → ℝ}
    (hf : AEStronglyMeasurable f (laguerreMeasureMulti α)) (x : Fin d → ℝ) :
    AEStronglyMeasurable (fun s ↦ laguerreHeatSemigroup α s f x)
      (volume.restrict (Set.Ioi 0)) :=
  aestronglyMeasurable_laguerreHeatSemigroup_comp hα measurable_id measurable_const
    (ae_restrict_mem measurableSet_Ioi) hf

private lemma integrableOn_mul_laguerreHeatSemigroup {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {w : ℝ → ℝ} (hw_meas : AEStronglyMeasurable w (volume.restrict (Set.Ioi 0)))
    (hw_int : IntegrableOn w (Set.Ioi 0)) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f ⊤ (laguerreMeasureMulti α)) {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    IntegrableOn (fun s ↦ w s * laguerreHeatSemigroup α s f x) (Set.Ioi 0) := by
  have hm : AEStronglyMeasurable (fun s ↦ w s * laguerreHeatSemigroup α s f x)
      (volume.restrict (Set.Ioi 0)) :=
    hw_meas.mul (aestronglyMeasurable_laguerreHeatSemigroup_Ioi hα hf.aestronglyMeasurable x)
  refine (hw_int.norm.mul_const (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_laguerreHeatSemigroup_le_essSup hα hs hf hx) (abs_nonneg _)

/-- Additivity of `poissonLaguerreSemigroup` in `f` for `MemLp f ⊤`, `MemLp g ⊤`. -/
theorem poissonLaguerreSemigroup_add_fun {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i) (t : ℝ)
    {f g : (Fin d → ℝ) → ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α))
    (hg : MemLp g ⊤ (laguerreMeasureMulti α)) {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    poissonLaguerreSemigroup α t (fun y ↦ f y + g y) x =
      poissonLaguerreSemigroup α t f x + poissonLaguerreSemigroup α t g x := by
  rcases le_or_gt t 0 with ht | ht
  · rw [poissonLaguerreSemigroup_of_nonpos α ht, poissonLaguerreSemigroup_of_nonpos α ht,
      poissonLaguerreSemigroup_of_nonpos α ht]
  · have _ := isProbabilityMeasure_laguerreMeasureMulti hα
    rw [poissonLaguerreSemigroup_of_pos α ht, poissonLaguerreSemigroup_of_pos α ht,
      poissonLaguerreSemigroup_of_pos α ht]
    have heq : Set.EqOn
        (fun s ↦ subordinatorDensity t s * laguerreHeatSemigroup α s (fun y ↦ f y + g y) x)
        (fun s ↦ subordinatorDensity t s * laguerreHeatSemigroup α s f x +
          subordinatorDensity t s * laguerreHeatSemigroup α s g x) (Set.Ioi 0) :=
      fun s (hs : 0 < s) ↦ by
        simp only [laguerreHeatSemigroup_of_pos α hs, mul_add]
        rw [integral_add (integrable_laguerreHeatKernel_mul hα hs hx (hf.integrable le_top))
          (integrable_laguerreHeatKernel_mul hα hs hx (hg.integrable le_top)), mul_add]
    have hm : AEStronglyMeasurable (subordinatorDensity t) (volume.restrict (Set.Ioi 0)) :=
      (measurable_subordinatorDensity t).aestronglyMeasurable
    have hi := integrableOn_subordinatorDensity ht
    rw [setIntegral_congr_fun measurableSet_Ioi heq,
      integral_add (integrableOn_mul_laguerreHeatSemigroup hα hm hi hf hx)
        (integrableOn_mul_laguerreHeatSemigroup hα hm hi hg hx)]

/-- Representation of `P_t^α f x` as an integral against `subordinatorMeasure t`. -/
theorem poissonLaguerreSemigroup_eq_integral_subordinatorMeasure {d : ℕ} (α : Fin d → ℝ)
    {t : ℝ} (ht : 0 < t) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    poissonLaguerreSemigroup α t f x =
      ∫ s, laguerreHeatSemigroup α s f x ∂(subordinatorMeasure t) := by
  rw [poissonLaguerreSemigroup_of_pos α ht, integral_subordinatorMeasure_eq_setIntegral]
  simp only [smul_eq_mul]

/-- Subordination change-of-variables representation (`\label{eq5.1}`, `main.tex:221`):
`P_t^α f x = (√π)⁻¹ ∫_0^∞ (exp (-u) / √u) T_{t^2/(4u)}^α f x du` for `0 < t`. -/
theorem poissonLaguerreSemigroup_eq_change_var {d : ℕ} (α : Fin d → ℝ) {t : ℝ} (ht : 0 < t)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    poissonLaguerreSemigroup α t f x =
      (Real.sqrt Real.pi)⁻¹ *
        ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-u) / Real.sqrt u * laguerreHeatSemigroup α (t ^ 2 / (4 * u)) f x := by
  let ψ : ℝ → ℝ := fun s ↦ t ^ 2 / (4 * s)
  have himg : ψ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi, ψ]
    exact ⟨fun ⟨s, hs, h⟩ ↦ h ▸ by positivity,
      fun hu ↦ ⟨t ^ 2 / (4 * u), by positivity, by field_simp [hu.ne']⟩⟩
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt ψ (-(t ^ 2 / (4 * s ^ 2))) (Set.Ioi 0) s := fun s (hs : 0 < s) ↦
    (((hasDerivAt_inv hs.ne').const_mul (t ^ 2 / 4)).congr_of_eventuallyEq
      (.of_forall fun r ↦ by dsimp [ψ]; ring) |>.congr_deriv (by ring)).hasDerivWithinAt
  rw [← himg, integral_image_eq_integral_abs_deriv_smul_of_ne_zero (convex_Ioi 0) hderiv
      (fun s (hs : 0 < s) ↦ neg_ne_zero.mpr (by positivity)),
    ← integral_const_mul, poissonLaguerreSemigroup_of_pos α ht]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  have hψ : t ^ 2 / (4 * ψ s) = s := by dsimp [ψ]; field_simp [hs.ne', ht.ne']
  have hsqrt : Real.sqrt (ψ s) = t / (2 * Real.sqrt s) := by
    dsimp [ψ]; rw [Real.sqrt_div (sq_nonneg t), Real.sqrt_sq ht.le, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hs32 : s ^ (-(3 / 2 : ℝ)) = s⁻¹ * (Real.sqrt s)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_neg hs.le, ← Real.rpow_add hs]
    congr 1; norm_num
  simp only [smul_eq_mul, abs_neg, abs_of_pos (by positivity : 0 < t ^ 2 / (4 * s ^ 2))]
  rw [hψ, hsqrt, subordinatorDensity_eq_of_pos ht hs, hs32,
    show -ψ s = -t ^ 2 / (4 * s) by dsimp [ψ]; ring]
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  field_simp [ht.ne', hs.ne', (Real.sqrt_pos.mpr hs).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [hsq]; ring

private lemma ae_abs_le_eLpNorm_posOrthant {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α)) :
    ∀ᵐ y ∂(volume.restrict (posOrthant d)),
      |f y| ≤ (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal := by
  filter_upwards [(ae_laguerreMeasureMulti_iff_ae_posOrthant hα).mp
    (ae_le_eLpNormEssSup (f := f) (μ := laguerreMeasureMulti α))] with y hy
  rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hy
  simpa [Real.norm_eq_abs] using ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hy

private lemma integral_subordinator_mul_heatSemigroup_eq_setIntegral {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {w : ℝ → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Set.Ioi 0)))
    (hw_int : IntegrableOn w (Set.Ioi 0)) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f ⊤ (laguerreMeasureMulti α)) {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    ∫ s in Set.Ioi (0 : ℝ), w s * laguerreHeatSemigroup α s f x =
      ∫ y in posOrthant d,
        (∫ s in Set.Ioi (0 : ℝ), w s * laguerreLebesgueHeatKernel α s x y) * f y := by
  let μI := volume.restrict (Set.Ioi (0 : ℝ))
  let μP := volume.restrict (posOrthant d)
  let M : ℝ := (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal
  have hf_meas : AEStronglyMeasurable f μP :=
    hf.aestronglyMeasurable.mono_ac (volume_posOrthant_absolutelyContinuous hα)
  have hm_prod : AEStronglyMeasurable (fun p : ℝ × (Fin d → ℝ) ↦
      (w p.1 * laguerreLebesgueHeatKernel α p.1 x p.2) * f p.2) (μI.prod μP) :=
    (hw_meas.comp_fst.mul ((measurable_laguerreLebesgueHeatKernel_prod α).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aestronglyMeasurable).mul
      hf_meas.comp_snd
  have hint_prod : Integrable (fun p : ℝ × (Fin d → ℝ) ↦
      (w p.1 * laguerreLebesgueHeatKernel α p.1 x p.2) * f p.2) (μI.prod μP) := by
    refine ((integrable_mul_laguerreLebesgueHeatKernel_prod hα hw_meas hw_int hx).norm.mul_const
      M).mono' hm_prod ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_abs_le_eLpNorm_posOrthant hα hf)]
      with p hfbd
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left hfbd (abs_nonneg _)
  calc ∫ s in Set.Ioi (0 : ℝ), w s * laguerreHeatSemigroup α s f x
      = ∫ s in Set.Ioi (0 : ℝ),
          ∫ y in posOrthant d, (w s * laguerreLebesgueHeatKernel α s x y) * f y := by
        refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
        rw [laguerreHeatSemigroup_eq_setIntegral_posOrthant hα hs f hx, ← integral_const_mul]
        exact setIntegral_congr_fun (measurableSet_posOrthant d) fun y _ ↦ by ring
    _ = ∫ y in posOrthant d,
          ∫ s in Set.Ioi (0 : ℝ), (w s * laguerreLebesgueHeatKernel α s x y) * f y :=
        integral_integral_swap hint_prod
    _ = ∫ y in posOrthant d,
          (∫ s in Set.Ioi (0 : ℝ), w s * laguerreLebesgueHeatKernel α s x y) * f y := by
        refine setIntegral_congr_fun (measurableSet_posOrthant d) fun y _ ↦ ?_
        rw [integral_mul_const]

/-- Lebesgue-measure kernel representation of `P_t^α f x` on `(0, ∞)^d` (`main.tex:253`). -/
theorem poissonLaguerreSemigroup_eq_setIntegral_kernel {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {t : ℝ} (ht : 0 < t) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f ⊤ (laguerreMeasureMulti α)) {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    poissonLaguerreSemigroup α t f x =
      ∫ y in posOrthant d, poissonLaguerreKernel α t x y * f y := by
  rw [poissonLaguerreSemigroup_of_pos α ht,
    integral_subordinator_mul_heatSemigroup_eq_setIntegral hα
      (measurable_subordinatorDensity t).aestronglyMeasurable
      (integrableOn_subordinatorDensity ht) hf hx]
  simp_rw [poissonLaguerreKernel_def]

/-- `P_t^α 1 = 1` on `(0, ∞)^d` for `0 ≤ t` (`main.tex:263`). -/
theorem poissonLaguerreSemigroup_one {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t : ℝ} (ht : 0 ≤ t) {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    poissonLaguerreSemigroup α t (fun _ ↦ 1) x = 1 := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · exact poissonLaguerreSemigroup_zero α _ x
  · rw [poissonLaguerreSemigroup_of_pos α hpos]
    calc ∫ s in Set.Ioi (0 : ℝ),
            subordinatorDensity t s * laguerreHeatSemigroup α s (fun _ ↦ 1) x
        = ∫ s in Set.Ioi (0 : ℝ), subordinatorDensity t s :=
          setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by
            rw [laguerreHeatSemigroup_one hα hs.le hx, mul_one]
      _ = 1 := integral_subordinatorDensity_eq_one hpos

/-- Pointwise `L^∞` contractivity on `(0, ∞)^d`: `|P_t^α f x| ≤ essSup f` for `0 < t`. -/
theorem abs_poissonLaguerreSemigroup_le_essSup {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t : ℝ} (ht : 0 < t) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α))
    {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    |poissonLaguerreSemigroup α t f x| ≤ (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal := by
  rw [poissonLaguerreSemigroup_of_pos α ht]
  have hint := integrableOn_mul_laguerreHeatSemigroup hα
    (measurable_subordinatorDensity t).aestronglyMeasurable
    (integrableOn_subordinatorDensity ht) hf hx
  calc |∫ s in Set.Ioi (0 : ℝ), subordinatorDensity t s * laguerreHeatSemigroup α s f x|
      ≤ ∫ s in Set.Ioi (0 : ℝ), |subordinatorDensity t s * laguerreHeatSemigroup α s f x| := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun s ↦
            subordinatorDensity t s * laguerreHeatSemigroup α s f x)
    _ ≤ ∫ s in Set.Ioi (0 : ℝ),
          subordinatorDensity t s * (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal := by
        refine setIntegral_mono_on hint.abs ((integrableOn_subordinatorDensity ht).mul_const _)
          measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
        rw [abs_mul, abs_of_nonneg (subordinatorDensity_nonneg t s)]
        exact mul_le_mul_of_nonneg_left (abs_laguerreHeatSemigroup_le_essSup hα hs hf hx)
          (subordinatorDensity_nonneg t s)
    _ = (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal := by
        rw [integral_mul_const, integral_subordinatorDensity_eq_one ht, one_mul]

private lemma continuousOn_integral_subordinator_mul_heatSemigroup {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {w : ℝ → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Set.Ioi 0)))
    (hw_int : IntegrableOn w (Set.Ioi 0)) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f ⊤ (laguerreMeasureMulti α)) :
    ContinuousOn (fun x ↦ ∫ s in Set.Ioi (0 : ℝ), w s * laguerreHeatSemigroup α s f x)
      (posOrthant d) := by
  intro x hx
  have hmeas : ∀ᶠ x' in 𝓝 x, AEStronglyMeasurable
      (fun s ↦ w s * laguerreHeatSemigroup α s f x') (volume.restrict (Set.Ioi 0)) := by
    filter_upwards with x'
    exact hw_meas.mul
      (aestronglyMeasurable_laguerreHeatSemigroup_Ioi hα hf.aestronglyMeasurable x')
  have hbound : ∀ᶠ x' in 𝓝 x, ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)),
      ‖w s * laguerreHeatSemigroup α s f x'‖ ≤
        |w s| * (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal := by
    filter_upwards [(isOpen_posOrthant d).mem_nhds hx] with x' hx'
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_laguerreHeatSemigroup_le_essSup hα hs hf hx')
      (abs_nonneg _)
  have hcont : ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)),
      ContinuousAt (fun x' ↦ w s * laguerreHeatSemigroup α s f x') x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    exact continuousAt_const.mul
      ((continuousOn_laguerreHeatSemigroup hα hs hf x hx).continuousAt
        ((isOpen_posOrthant d).mem_nhds hx))
  exact (continuousAt_of_dominated hmeas hbound (hw_int.abs.mul_const _) hcont).continuousWithinAt

/-- Spatial continuity of `P_t^α f` on `(0, ∞)^d` for `0 < t` and `MemLp f ⊤`. -/
theorem continuousOn_poissonLaguerreSemigroup {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t : ℝ} (ht : 0 < t) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α)) :
    ContinuousOn (poissonLaguerreSemigroup α t f) (posOrthant d) := by
  refine (continuousOn_integral_subordinator_mul_heatSemigroup hα
    (measurable_subordinatorDensity t).aestronglyMeasurable
    (integrableOn_subordinatorDensity ht) hf).congr fun x _ ↦ ?_
  rw [poissonLaguerreSemigroup_of_pos α ht]

private lemma aestronglyMeasurable_poissonLaguerreSemigroup {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {t : ℝ} (ht : 0 < t) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f ⊤ (laguerreMeasureMulti α)) :
    AEStronglyMeasurable (poissonLaguerreSemigroup α t f) (laguerreMeasureMulti α) :=
  ((continuousOn_poissonLaguerreSemigroup hα ht hf).aestronglyMeasurable
    (measurableSet_posOrthant d)).mono_ac (laguerreMeasureMulti_absolutelyContinuous hα)

/-- `L^∞` contractivity of `poissonLaguerreSemigroup`:
`eLpNorm (P_t^α f) ⊤ μ_α ≤ eLpNorm f ⊤ μ_α` for `0 ≤ t`. -/
theorem eLpNorm_top_poissonLaguerreSemigroup_le {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t : ℝ} (ht : 0 ≤ t) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α)) :
    eLpNorm (poissonLaguerreSemigroup α t f) ⊤ (laguerreMeasureMulti α) ≤
      eLpNorm f ⊤ (laguerreMeasureMulti α) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [show poissonLaguerreSemigroup α 0 f = f from
      funext (poissonLaguerreSemigroup_zero α f)]
  · have hle := eLpNorm_le_of_ae_bound (p := (⊤ : ℝ≥0∞))
      (aestronglyMeasurable_poissonLaguerreSemigroup hα hpos hf)
      (by filter_upwards [ae_mem_posOrthant_laguerreMeasureMulti α] with x hx
          rw [Real.norm_eq_abs]; exact abs_poissonLaguerreSemigroup_le_essSup hα hpos hf hx)
    simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] at hle
    rwa [ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne] at hle

/-- `poissonLaguerreSemigroup α t` preserves `L^∞(μ_α)` for `0 ≤ t`. -/
theorem memLp_top_poissonLaguerreSemigroup {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t : ℝ} (ht : 0 ≤ t) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α)) :
    MemLp (poissonLaguerreSemigroup α t f) ⊤ (laguerreMeasureMulti α) :=
  lt_of_le_of_lt (eLpNorm_top_poissonLaguerreSemigroup_le hα ht hf) hf.eLpNorm_lt_top

/-- Eigenfunction identity for `poissonLaguerreSemigroup` on orthonormal Laguerre polynomials:
`P_t^α Q_k^α(x) = exp (-t √|k|) Q_k^α(x)` for `0 ≤ t` and `x ∈ (0, ∞)^d`. -/
theorem poissonLaguerreSemigroup_orthoLaguerrePolyMulti {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {t : ℝ} (ht : 0 ≤ t) (k : Fin d → ℕ) {x : Fin d → ℝ}
    (hx : x ∈ posOrthant d) :
    poissonLaguerreSemigroup α t (orthoLaguerrePolyMulti α k) x =
      Real.exp (-t * Real.sqrt ((∑ i : Fin d, k i : ℕ) : ℝ)) *
        orthoLaguerrePolyMulti α k x := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · rw [poissonLaguerreSemigroup_of_pos α hpos]
    have heq : Set.EqOn
        (fun s ↦ subordinatorDensity t s *
          laguerreHeatSemigroup α s (orthoLaguerrePolyMulti α k) x)
        (fun s ↦ (subordinatorDensity t s *
          Real.exp (-((∑ i : Fin d, k i : ℕ) : ℝ) * s)) * orthoLaguerrePolyMulti α k x)
        (Set.Ioi 0) := fun s (hs : 0 < s) ↦ by
      dsimp only
      rw [laguerreHeatSemigroup_orthoLaguerrePolyMulti hα hs.le k hx,
        neg_mul, mul_comm s, ← neg_mul]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_mul_const,
      integral_subordinatorDensity_mul_exp hpos (Nat.cast_nonneg _)]

/-- Eigenfunction identity for `poissonLaguerreSemigroup` on multivariate Laguerre polynomials
(`main.tex:271`): `P_t^α L_k^α(x) = exp (-t √|k|) L_k^α(x)`. -/
theorem poissonLaguerreSemigroup_laguerrePolyMulti {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {t : ℝ} (ht : 0 ≤ t) (k : Fin d → ℕ) {x : Fin d → ℝ}
    (hx : x ∈ posOrthant d) :
    poissonLaguerreSemigroup α t (laguerrePolyMulti α k) x =
      Real.exp (-t * Real.sqrt ((∑ i : Fin d, k i : ℕ) : ℝ)) * laguerrePolyMulti α k x := by
  let c : ℝ := ∏ i : Fin d, (-1 : ℝ) ^ k i /
    Real.sqrt (Ring.choose ((k i : ℝ) + (α i + 1) - 1) (k i))
  have hc : c ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ div_ne_zero (pow_ne_zero _ (by norm_num))
      (Real.sqrt_pos.mpr (Polynomial.ring_choose_add_sub_one_pos (by linarith [hα i]) (k i))).ne'
  have h1 := poissonLaguerreSemigroup_orthoLaguerrePolyMulti hα ht k hx
  rw [show orthoLaguerrePolyMulti α k = fun y ↦ c * laguerrePolyMulti α k y from
    funext (orthoLaguerrePolyMulti_eq_smul_laguerrePolyMulti α k),
    poissonLaguerreSemigroup_const_mul] at h1
  exact mul_left_cancel₀ hc (by linarith [h1])

/-- Pointwise semigroup law `P_s^α (P_t^α f) x = P_{s + t}^α f x` on `(0, ∞)^d` for
`0 ≤ s`, `0 ≤ t`, and `MemLp f ⊤ (laguerreMeasureMulti α)`. -/
theorem poissonLaguerreSemigroup_add {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f ⊤ (laguerreMeasureMulti α)) {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    poissonLaguerreSemigroup α s (poissonLaguerreSemigroup α t f) x =
      poissonLaguerreSemigroup α (s + t) f x := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [show poissonLaguerreSemigroup α 0 f = f from
        funext (poissonLaguerreSemigroup_zero α f), add_zero]
    · let μ := laguerreMeasureMulti α
      let νs := subordinatorMeasure s
      let νt := subordinatorMeasure t
      have _ := isProbabilityMeasure_laguerreMeasureMulti hα
      have _ := isProbabilityMeasure_subordinatorMeasure hs_pos
      have _ := isProbabilityMeasure_subordinatorMeasure ht_pos
      have _ := isProbabilityMeasure_subordinatorMeasure (add_pos hs_pos ht_pos)
      have hP_int (u : ℝ) (hu : 0 < u) :
          laguerreHeatSemigroup α u (poissonLaguerreSemigroup α t f) x =
            ∫ v, laguerreHeatSemigroup α (u + v) f x ∂νt := by
        rw [laguerreHeatSemigroup_of_pos α hu]
        have hT_meas : AEStronglyMeasurable (fun p : (Fin d → ℝ) × ℝ ↦
            laguerreHeatKernel α u x p.1 * laguerreHeatSemigroup α p.2 f p.1) (μ.prod νt) :=
          ((measurable_laguerreHeatKernel α u x).aestronglyMeasurable.comp_fst).mul
            (aestronglyMeasurable_laguerreHeatSemigroup_comp hα measurable_snd measurable_fst
              (Measure.quasiMeasurePreserving_snd.ae (ae_pos_subordinatorMeasure t))
              hf.aestronglyMeasurable)
        have hprod_int : Integrable (fun p : (Fin d → ℝ) × ℝ ↦
            laguerreHeatKernel α u x p.1 * laguerreHeatSemigroup α p.2 f p.1) (μ.prod νt) := by
          let M := (eLpNorm f ⊤ μ).toReal
          have hdom : Integrable (fun p : (Fin d → ℝ) × ℝ ↦
              laguerreHeatKernel α u x p.1 * M) (μ.prod νt) :=
            (integrable_prod_iff (((measurable_laguerreHeatKernel α u x).mul_const
              M).aestronglyMeasurable.comp_fst)).mpr
              ⟨.of_forall fun _ ↦ by dsimp only; exact integrable_const _,
                ((integrable_laguerreHeatKernel hα hu hx).mul_const M).congr
                  (.of_forall fun y ↦ by
                    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
                      one_smul, Real.norm_eq_abs, abs_mul,
                      abs_of_nonneg (laguerreHeatKernel_nonneg hα hu x y)]
                    rw [abs_of_nonneg ENNReal.toReal_nonneg])⟩
          refine hdom.mono' hT_meas ?_
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae
              (ae_mem_posOrthant_laguerreMeasureMulti α),
            Measure.quasiMeasurePreserving_snd.ae (ae_pos_subordinatorMeasure t)]
            with p hp1 (hp2 : 0 < p.2)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (laguerreHeatKernel_nonneg hα hu x p.1)]
          exact mul_le_mul_of_nonneg_left (abs_laguerreHeatSemigroup_le_essSup hα hp2 hf hp1)
            (laguerreHeatKernel_nonneg hα hu x p.1)
        calc ∫ y, laguerreHeatKernel α u x y * poissonLaguerreSemigroup α t f y ∂μ
            = ∫ y, ∫ v, laguerreHeatKernel α u x y * laguerreHeatSemigroup α v f y ∂νt ∂μ :=
              integral_congr_ae (.of_forall fun y ↦ by
                dsimp only
                rw [poissonLaguerreSemigroup_eq_integral_subordinatorMeasure α ht_pos,
                  ← integral_const_mul])
          _ = ∫ v, ∫ y, laguerreHeatKernel α u x y * laguerreHeatSemigroup α v f y ∂μ ∂νt :=
              integral_integral_swap hprod_int
          _ = ∫ v, laguerreHeatSemigroup α (u + v) f x ∂νt := by
              refine integral_congr_ae ?_
              filter_upwards [ae_pos_subordinatorMeasure t] with v (hv : 0 < v)
              rw [← laguerreHeatSemigroup_of_pos α hu,
                laguerreHeatSemigroup_add hα hu.le hv.le hf hx]
      rw [poissonLaguerreSemigroup_eq_integral_subordinatorMeasure α hs_pos,
        poissonLaguerreSemigroup_eq_integral_subordinatorMeasure α (add_pos hs_pos ht_pos),
        integral_congr_ae ((ae_pos_subordinatorMeasure s).mono fun u hu ↦ hP_int u hu),
        ← subordinatorMeasure_conv hs_pos ht_pos]
      have hm_sum : AEStronglyMeasurable (fun z ↦ laguerreHeatSemigroup α z f x) (νs ∗ νt) :=
        aestronglyMeasurable_laguerreHeatSemigroup_comp hα measurable_id measurable_const
          (by rw [subordinatorMeasure_conv hs_pos ht_pos]
              exact ae_pos_subordinatorMeasure (s + t))
          hf.aestronglyMeasurable
      have hint_conv : Integrable (fun p : ℝ × ℝ ↦
          laguerreHeatSemigroup α (p.1 + p.2) f x) (νs.prod νt) := by
        refine (integrable_const (eLpNorm f ⊤ μ).toReal).mono'
          (hm_sum.comp_measurable (measurable_fst.add measurable_snd)) ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_pos_subordinatorMeasure s),
          Measure.quasiMeasurePreserving_snd.ae (ae_pos_subordinatorMeasure t)]
          with p (hp1 : 0 < p.1) (hp2 : 0 < p.2)
        rw [Real.norm_eq_abs]
        exact abs_laguerreHeatSemigroup_le_essSup hα (add_pos hp1 hp2) hf hx
      change _ = ∫ z, laguerreHeatSemigroup α z f x
        ∂(Measure.map (Prod.fst + Prod.snd) (νs.prod νt))
      rw [integral_map (measurable_fst.add measurable_snd).aemeasurable hm_sum]
      simp only [Pi.add_apply]
      exact (integral_prod _ hint_conv).symm

private lemma aestronglyMeasurable_laguerreHeatSemigroup_prod_subordinator {d : ℕ}
    {α : Fin d → ℝ} (hα : ∀ i, -1 < α i) (t : ℝ) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f 2 (laguerreMeasureMulti α)) :
    AEStronglyMeasurable (fun p : (Fin d → ℝ) × ℝ ↦ laguerreHeatSemigroup α p.2 f p.1)
      ((laguerreMeasureMulti α).prod (subordinatorMeasure t)) :=
  aestronglyMeasurable_laguerreHeatSemigroup_comp hα measurable_snd measurable_fst
    (Measure.quasiMeasurePreserving_snd.ae (ae_pos_subordinatorMeasure t)) hf.aestronglyMeasurable

private lemma eLpNorm_two_sq_eq_ofReal_integral {d : ℕ} {α : Fin d → ℝ}
    {g : (Fin d → ℝ) → ℝ} (hg_meas : AEStronglyMeasurable g (laguerreMeasureMulti α))
    (hg_int : Integrable (fun x ↦ g x ^ 2) (laguerreMeasureMulti α)) :
    eLpNorm g 2 (laguerreMeasureMulti α) ^ (2 : ℝ) =
      ENNReal.ofReal (∫ x, g x ^ 2 ∂laguerreMeasureMulti α) := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hg_meas
  norm_cast at h
  rw [h, ofReal_integral_eq_lintegral_ofReal hg_int (.of_forall fun _ ↦ sq_nonneg _)]
  exact lintegral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs])

private lemma integral_laguerreHeatSemigroup_sq_le {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {s : ℝ} (hs : 0 ≤ s) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 (laguerreMeasureMulti α)) :
    ∫ x, laguerreHeatSemigroup α s f x ^ 2 ∂laguerreMeasureMulti α ≤
      ∫ x, f x ^ 2 ∂laguerreMeasureMulti α := by
  have hTs := laguerreHeatSemigroup_memLp_two hα hs hf
  have hpow := ENNReal.rpow_le_rpow (eLpNorm_two_laguerreHeatSemigroup_le hα hs hf)
    (by norm_num : (0 : ℝ) ≤ 2)
  rw [eLpNorm_two_sq_eq_ofReal_integral hTs.aestronglyMeasurable hTs.integrable_sq,
    eLpNorm_two_sq_eq_ofReal_integral hf.aestronglyMeasurable hf.integrable_sq] at hpow
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp hpow

private lemma integrable_prod_laguerreHeatSemigroup_sq {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {t : ℝ} (ht : 0 < t) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f 2 (laguerreMeasureMulti α)) :
    Integrable (fun p : (Fin d → ℝ) × ℝ ↦ laguerreHeatSemigroup α p.2 f p.1 ^ 2)
      ((laguerreMeasureMulti α).prod (subordinatorMeasure t)) := by
  let μ := laguerreMeasureMulti α
  let ν := subordinatorMeasure t
  have _ := isProbabilityMeasure_laguerreMeasureMulti hα
  have _ := isProbabilityMeasure_subordinatorMeasure ht
  have hm := (aestronglyMeasurable_laguerreHeatSemigroup_prod_subordinator hα t hf).pow 2
  refine (integrable_prod_iff' hm).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_pos_subordinatorMeasure t] with s (hs : 0 < s)
    exact (laguerreHeatSemigroup_memLp_two hα hs.le hf).integrable_sq
  · have hm_swap : AEStronglyMeasurable (fun q : ℝ × (Fin d → ℝ) ↦
        ‖laguerreHeatSemigroup α q.1 f q.2 ^ 2‖) (ν.prod μ) :=
      hm.norm.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
    refine (integrable_const (∫ x, f x ^ 2 ∂μ)).mono' hm_swap.integral_prod_right' ?_
    filter_upwards [ae_pos_subordinatorMeasure t] with s (hs : 0 < s)
    have heq : ∫ x, ‖laguerreHeatSemigroup α s f x ^ 2‖ ∂μ =
        ∫ x, laguerreHeatSemigroup α s f x ^ 2 ∂μ :=
      integral_congr_ae (.of_forall fun x ↦ Real.norm_of_nonneg (sq_nonneg _))
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    dsimp only [Pi.pow_apply]; rw [heq]
    exact integral_laguerreHeatSemigroup_sq_le hα hs.le hf

/-- `L^2(μ_α)` contractivity of `poissonLaguerreSemigroup`:
`eLpNorm (P_t^α f) 2 μ_α ≤ eLpNorm f 2 μ_α` for `0 ≤ t` and `MemLp f 2 μ_α`. -/
theorem eLpNorm_two_poissonLaguerreSemigroup_le {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t : ℝ} (ht : 0 ≤ t) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 (laguerreMeasureMulti α)) :
    eLpNorm (poissonLaguerreSemigroup α t f) 2 (laguerreMeasureMulti α) ≤
      eLpNorm f 2 (laguerreMeasureMulti α) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [show poissonLaguerreSemigroup α 0 f = f from
      funext (poissonLaguerreSemigroup_zero α f)]
  · let μ := laguerreMeasureMulti α
    let ν := subordinatorMeasure t
    have _ := isProbabilityMeasure_laguerreMeasureMulti hα
    have _ := isProbabilityMeasure_subordinatorMeasure hpos
    have hsq_int := integrable_prod_laguerreHeatSemigroup_sq hα hpos hf
    have hprod_int : Integrable (fun p : (Fin d → ℝ) × ℝ ↦ laguerreHeatSemigroup α p.2 f p.1)
        (μ.prod ν) :=
      ((integrable_const (1 : ℝ)).add hsq_int |>.div_const 2).mono'
        (aestronglyMeasurable_laguerreHeatSemigroup_prod_subordinator hα t hf)
        (.of_forall fun p ↦ by
          have h1 := sq_nonneg (|laguerreHeatSemigroup α p.2 f p.1| - 1)
          rw [sub_sq, sq_abs, one_pow, mul_one] at h1
          simp only [Real.norm_eq_abs, Pi.add_apply]; linarith)
    have hP_int : Integrable (poissonLaguerreSemigroup α t f) μ :=
      hprod_int.integral_prod_left.congr (.of_forall fun x ↦
        (poissonLaguerreSemigroup_eq_integral_subordinatorMeasure α hpos f x).symm)
    have hP2_int := hsq_int.integral_prod_left
    have hjensen : ∀ᵐ x ∂μ,
        poissonLaguerreSemigroup α t f x ^ 2 ≤ ∫ s, laguerreHeatSemigroup α s f x ^ 2 ∂ν := by
      filter_upwards [hsq_int.prod_right_ae, hprod_int.prod_right_ae] with x hxs hx1
      set c := poissonLaguerreSemigroup α t f x
      have h0 : 0 ≤ ∫ s, (laguerreHeatSemigroup α s f x - c) ^ 2 ∂ν :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hsub_int : Integrable (fun s ↦
          laguerreHeatSemigroup α s f x ^ 2 - 2 * c * laguerreHeatSemigroup α s f x) ν :=
        hxs.sub (hx1.const_mul (2 * c))
      rw [show (fun s ↦ (laguerreHeatSemigroup α s f x - c) ^ 2) = fun s ↦
            (laguerreHeatSemigroup α s f x ^ 2 - 2 * c * laguerreHeatSemigroup α s f x) + c ^ 2
          from funext fun s ↦ by ring,
        integral_add hsub_int (integrable_const (c ^ 2)),
        integral_sub hxs (hx1.const_mul (2 * c)), integral_const_mul,
        ← poissonLaguerreSemigroup_eq_integral_subordinatorMeasure α hpos f x,
        integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at h0
      linarith
    have hPsq_int : Integrable (fun x ↦ poissonLaguerreSemigroup α t f x ^ 2) μ := by
      refine hP2_int.mono' (hP_int.aestronglyMeasurable.pow 2) ?_
      filter_upwards [hjensen] with x hx; rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx
    have hint_le : ∫ x, poissonLaguerreSemigroup α t f x ^ 2 ∂μ ≤ ∫ x, f x ^ 2 ∂μ := by
      refine (integral_mono_ae hPsq_int hP2_int hjensen).trans ?_
      rw [integral_integral_swap hsq_int]
      calc ∫ s, ∫ x, laguerreHeatSemigroup α s f x ^ 2 ∂μ ∂ν
          ≤ ∫ _s, ∫ x, f x ^ 2 ∂μ ∂ν :=
            integral_mono_ae hsq_int.integral_prod_right (integrable_const _)
              ((ae_pos_subordinatorMeasure t).mono fun s (hs : 0 < s) ↦
                integral_laguerreHeatSemigroup_sq_le hα hs.le hf)
        _ = ∫ x, f x ^ 2 ∂μ := by simp [measureReal_def]
    refine (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp ?_
    rw [eLpNorm_two_sq_eq_ofReal_integral hP_int.aestronglyMeasurable hPsq_int,
      eLpNorm_two_sq_eq_ofReal_integral hf.aestronglyMeasurable hf.integrable_sq]
    exact ENNReal.ofReal_le_ofReal hint_le

/-- `poissonLaguerreSemigroup α t` maps `L^2(μ_α)` into `L^2(μ_α)` for `0 ≤ t`. -/
theorem poissonLaguerreSemigroup_memLp_two {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t : ℝ} (ht : 0 ≤ t) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 (laguerreMeasureMulti α)) :
    MemLp (poissonLaguerreSemigroup α t f) 2 (laguerreMeasureMulti α) :=
  lt_of_le_of_lt (eLpNorm_two_poissonLaguerreSemigroup_le hα ht hf) hf.eLpNorm_lt_top

/-- Hilbert-basis spectral multiplier formula for `P_t^α` on `L^2(μ_α)`. -/
theorem repr_poissonLaguerreSemigroup_eq {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t : ℝ} (ht : 0 ≤ t) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 (laguerreMeasureMulti α))
    (k : Fin d → ℕ) :
    (orthoLaguerreHilbertBasisMulti α hα).repr
        ((poissonLaguerreSemigroup_memLp_two hα ht hf).toLp (poissonLaguerreSemigroup α t f)) k =
      Real.exp (-t * Real.sqrt ((∑ i : Fin d, k i : ℕ) : ℝ)) *
        (orthoLaguerreHilbertBasisMulti α hα).repr (hf.toLp f) k := by
  have hP := poissonLaguerreSemigroup_memLp_two hα ht hf
  let μ := laguerreMeasureMulti α
  let Q := orthoLaguerrePolyMulti α k
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    inner_orthoLaguerreHilbertBasisMulti_eq_integral hα,
    inner_orthoLaguerreHilbertBasisMulti_eq_integral hα]
  have hae1 : (fun x ↦ Q x * hP.toLp (poissonLaguerreSemigroup α t f) x) =ᵐ[μ]
      fun x ↦ Q x * poissonLaguerreSemigroup α t f x :=
    hP.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]
  have hae2 : (fun x ↦ Q x * hf.toLp f x) =ᵐ[μ] fun x ↦ Q x * f x :=
    hf.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]
  rw [integral_congr_ae hae1, integral_congr_ae hae2]
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · let ν := subordinatorMeasure t
    have _ := isProbabilityMeasure_laguerreMeasureMulti hα
    have _ := isProbabilityMeasure_subordinatorMeasure hpos
    have hQ_sq : Integrable (fun p : (Fin d → ℝ) × ℝ ↦ Q p.1 ^ 2) (μ.prod ν) :=
      (integrable_prod_iff
        ((continuous_orthoLaguerrePolyMulti α k).pow 2).aestronglyMeasurable.comp_fst).mpr
        ⟨.of_forall fun _ ↦ by dsimp only; exact integrable_const _,
          (memLp_orthoLaguerrePolyMulti hα k).integrable_sq.congr
            (.of_forall fun x ↦ by simp [measureReal_def, Real.norm_of_nonneg (sq_nonneg _)])⟩
    have hQT_int : Integrable (fun p : (Fin d → ℝ) × ℝ ↦
        Q p.1 * laguerreHeatSemigroup α p.2 f p.1) (μ.prod ν) := by
      refine ((hQ_sq.add (integrable_prod_laguerreHeatSemigroup_sq hα hpos hf)).div_const 2).mono'
        ((continuous_orthoLaguerrePolyMulti α k).aestronglyMeasurable.comp_fst.mul
          (aestronglyMeasurable_laguerreHeatSemigroup_prod_subordinator hα t hf))
        (.of_forall fun p ↦ ?_)
      have hamgm := sq_nonneg (|Q p.1| - |laguerreHeatSemigroup α p.2 f p.1|)
      rw [sub_sq, sq_abs, sq_abs, mul_assoc 2, ← abs_mul] at hamgm
      simp only [Real.norm_eq_abs, Pi.add_apply]; linarith
    have hlap : ∫ s, Real.exp (-s * ((∑ i : Fin d, k i : ℕ) : ℝ)) ∂ν =
        Real.exp (-t * Real.sqrt ((∑ i : Fin d, k i : ℕ) : ℝ)) := by
      rw [integral_subordinatorMeasure_eq_setIntegral]; simp only [smul_eq_mul]
      simpa only [show ∀ s : ℝ, -s * ((∑ i : Fin d, k i : ℕ) : ℝ) =
          -((∑ i : Fin d, k i : ℕ) : ℝ) * s from fun s ↦ by ring] using
        integral_subordinatorDensity_mul_exp hpos (Nat.cast_nonneg _)
    calc ∫ x, Q x * poissonLaguerreSemigroup α t f x ∂μ
        = ∫ x, ∫ s, Q x * laguerreHeatSemigroup α s f x ∂ν ∂μ :=
          integral_congr_ae (.of_forall fun x ↦ by
            dsimp only
            rw [poissonLaguerreSemigroup_eq_integral_subordinatorMeasure α hpos,
              ← integral_const_mul])
      _ = ∫ s, ∫ x, Q x * laguerreHeatSemigroup α s f x ∂μ ∂ν := integral_integral_swap hQT_int
      _ = ∫ s, Real.exp (-s * ((∑ i : Fin d, k i : ℕ) : ℝ)) * (∫ x, Q x * f x ∂μ) ∂ν :=
          integral_congr_ae ((ae_pos_subordinatorMeasure t).mono fun s (hs : 0 < s) ↦
            inner_laguerreHeatSemigroup_orthoLaguerrePolyMulti hα hs.le hf k)
      _ = (∫ s, Real.exp (-s * ((∑ i : Fin d, k i : ℕ) : ℝ)) ∂ν) * (∫ x, Q x * f x ∂μ) :=
          integral_mul_const _ _
      _ = Real.exp (-t * Real.sqrt ((∑ i : Fin d, k i : ℕ) : ℝ)) * (∫ x, Q x * f x ∂μ) := by
          rw [hlap]

/-- `L^2(μ_α)` convergence `eLpNorm (P_t^α f - f) 2 μ_α → 0` as `t → 0+`. -/
theorem tendsto_eLpNorm_two_poissonLaguerreSemigroup_sub {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 (laguerreMeasureMulti α)) :
    Tendsto (fun t ↦ eLpNorm (fun x ↦ poissonLaguerreSemigroup α t f x - f x) 2
      (laguerreMeasureMulti α)) (𝓝[>] 0) (𝓝 0) := by
  let μ := laguerreMeasureMulti α
  let b := orthoLaguerreHilbertBasisMulti α hα
  let u : Lp ℝ 2 μ := hf.toLp f
  have hu_sum : Summable fun k : Fin d → ℕ ↦ (b.repr u k) ^ 2 := by
    simpa [HilbertBasis.repr_apply_apply, real_inner_comm, sq] using
      b.summable_inner_mul_inner u u
  have hnorm_sq (t : ℝ) (ht : 0 ≤ t) :
      (eLpNorm (fun x ↦ poissonLaguerreSemigroup α t f x - f x) 2 μ).toReal ^ 2 =
        ∑' k : Fin d → ℕ,
          (Real.exp (-t * Real.sqrt ((∑ i : Fin d, k i : ℕ) : ℝ)) - 1) ^ 2 *
            (b.repr u k) ^ 2 := by
    let hP := poissonLaguerreSemigroup_memLp_two hα ht hf
    let v : Lp ℝ 2 μ := hP.toLp (poissonLaguerreSemigroup α t f)
    have hvu : ((v - u : Lp ℝ 2 μ) : (Fin d → ℝ) → ℝ) =ᵐ[μ]
        fun x ↦ poissonLaguerreSemigroup α t f x - f x := by
      filter_upwards [Lp.coeFn_sub v u, hP.coeFn_toLp, hf.coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    rw [← eLpNorm_congr_ae hvu, ← Lp.norm_def, ← real_inner_self_eq_norm_sq,
      ← b.tsum_inner_mul_inner (v - u) (v - u)]
    refine tsum_congr fun k ↦ ?_
    have hrep : b.repr (v - u) k =
        (Real.exp (-t * Real.sqrt ((∑ i : Fin d, k i : ℕ) : ℝ)) - 1) * b.repr u k := by
      rw [b.repr_apply_apply, inner_sub_right, ← b.repr_apply_apply, ← b.repr_apply_apply,
        repr_poissonLaguerreSemigroup_eq hα ht hf k]; ring
    rw [(real_inner_comm _ _).trans (b.repr_apply_apply _ _).symm,
      (b.repr_apply_apply _ _).symm, hrep]; ring
  have htsum_tend : Tendsto (fun t : ℝ ↦ ∑' k : Fin d → ℕ,
      (Real.exp (-t * Real.sqrt ((∑ i : Fin d, k i : ℕ) : ℝ)) - 1) ^ 2 * (b.repr u k) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    convert tendsto_tsum_of_dominated_convergence (g := fun _ ↦ (0 : ℝ)) hu_sum (fun k ↦ ?_) ?_
    · exact tsum_zero.symm
    · have hcont : ContinuousAt (fun t : ℝ ↦
          (Real.exp (-t * Real.sqrt ((∑ i : Fin d, k i : ℕ) : ℝ)) - 1) ^ 2 *
            (b.repr u k) ^ 2) 0 := by fun_prop
      exact (by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) k
      have hle1 : Real.exp (-t * Real.sqrt ((∑ i : Fin d, k i : ℕ) : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le)
          (Real.sqrt_nonneg _))
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (by nlinarith [(Real.exp_pos (-t * Real.sqrt ((∑ i : Fin d, k i : ℕ) : ℝ))).le])
  have hsqrt_tend : Tendsto (fun t : ℝ ↦
      (eLpNorm (fun x ↦ poissonLaguerreSemigroup α t f x - f x) 2 μ).toReal)
      (𝓝[>] 0) (𝓝 0) :=
    (Real.sqrt_zero ▸ (htsum_tend.congr' (Filter.Eventually.mono self_mem_nhdsWithin
      fun t (ht : 0 < t) ↦ (hnorm_sq t ht.le).symm)).sqrt).congr
      fun t ↦ Real.sqrt_sq ENNReal.toReal_nonneg
  refine (ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    hsqrt_tend).congr' (Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
  exact ENNReal.ofReal_toReal
    ((poissonLaguerreSemigroup_memLp_two hα ht.le hf).sub hf).eLpNorm_lt_top.ne

/-- Existence of a sequence `ε m → 0+` along which `P_{ε m}^α f x → f x` `μ_α`-almost
everywhere, for any `MemLp f ⊤ (laguerreMeasureMulti α)`. -/
theorem exists_seq_tendsto_ae_poissonLaguerreSemigroup {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α)) :
    ∃ ε : ℕ → ℝ, (∀ m, 0 < ε m) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᵐ x ∂laguerreMeasureMulti α,
        Tendsto (fun m ↦ poissonLaguerreSemigroup α (ε m) f x) atTop (𝓝 (f x)) := by
  let μ := laguerreMeasureMulti α
  have _ := isProbabilityMeasure_laguerreMeasureMulti hα
  let t : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
  have ht_pos (n : ℕ) : 0 < t n := by positivity
  have ht_tend : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t
      tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall ht_pos)
  have him : TendstoInMeasure μ (fun n x ↦ poissonLaguerreSemigroup α (t n) f x) atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := (2 : ℝ≥0∞)) (by norm_num)
      ((tendsto_eLpNorm_two_poissonLaguerreSemigroup_sub hα
        (hf.mono_exponent le_top)).comp ht_tend)
  obtain ⟨ns, hns_mono, hae⟩ := him.exists_seq_tendsto_ae
  exact ⟨fun m ↦ t (ns m), fun m ↦ ht_pos (ns m),
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hns_mono.tendsto_atTop, hae⟩

/-! ### 3. Time Derivatives and Lemma 2.1 -/

private lemma hasDerivAt_iteratedDeriv_of_contDiffOn_Ioi {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi 0)) (k : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g u) u := by
  have hk : (k : WithTop ℕ∞) < ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k)
  have hda : DifferentiableAt ℝ (iteratedDerivWithin k g (Set.Ioi 0)) u :=
    (hg.differentiableOn_iteratedDerivWithin hk isOpen_Ioi.uniqueDiffOn u
      hu).differentiableAt (isOpen_Ioi.mem_nhds hu)
  have heq : iteratedDerivWithin k g (Set.Ioi 0) =ᶠ[𝓝 u] iteratedDeriv k g :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds hu) fun _ hv ↦
      iteratedDerivWithin_of_isOpen isOpen_Ioi hv
  rw [iteratedDeriv_succ]
  exact (hda.congr_of_eventuallyEq heq.symm).hasDerivAt

private lemma eqOn_iteratedDeriv_Ioi_of_hasDerivAt {F : ℕ → ℝ → ℝ}
    (hF : ∀ k : ℕ, ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (F k) (F (k + 1) t) t) (k : ℕ) :
    Set.EqOn (iteratedDeriv k (F 0)) (F k) (Set.Ioi 0) := by
  induction k with
  | zero => intro _ _; simp
  | succ k ih =>
    intro t ht
    have heq : iteratedDeriv k (F 0) =ᶠ[𝓝 t] F k :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht) fun _ hu ↦ ih hu
    rw [iteratedDeriv_succ, heq.deriv_eq, (hF k t ht).deriv]

private lemma contDiffOn_Ioi_of_hasDerivAt {F : ℕ → ℝ → ℝ}
    (hF : ∀ k : ℕ, ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (F k) (F (k + 1) t) t) :
    ContDiffOn ℝ (⊤ : ℕ∞) (F 0) (Set.Ioi 0) := by
  refine contDiffOn_of_differentiableOn_deriv (𝕜 := ℝ) (n := (⊤ : ℕ∞)) fun m _ t ht ↦ ?_
  have heq : iteratedDerivWithin m (F 0) (Set.Ioi 0) =ᶠ[𝓝 t] F m := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    rw [iteratedDerivWithin_of_isOpen isOpen_Ioi hu, eqOn_iteratedDeriv_Ioi_of_hasDerivAt hF m hu]
  exact (hF m t ht).differentiableAt.differentiableWithinAt.congr_of_eventuallyEq
    (Filter.EventuallyEq.filter_mono heq nhdsWithin_le_nhds) (Filter.EventuallyEq.eq_of_nhds heq)

private lemma aestronglyMeasurable_iteratedDeriv_subordinatorDensity_Ioi (k : ℕ) (u : ℝ)
    (hu : 0 < u) :
    AEStronglyMeasurable (fun s : ℝ ↦ iteratedDeriv k (fun v ↦ subordinatorDensity v s) u)
      (volume.restrict (Set.Ioi 0)) := by
  obtain ⟨P, hP⟩ := exists_poly_iteratedDeriv_subordinatorDensity k
  have hcont : ContinuousOn
      (fun s : ℝ ↦ (2 * Real.sqrt Real.pi)⁻¹ * s ^ (-((k : ℝ) / 2 + 1)) *
        P.eval (u / Real.sqrt s) * Real.exp (-u ^ 2 / (4 * s))) (Set.Ioi 0) := by
    intro s hs
    have hs0 : s ≠ 0 := (Set.mem_Ioi.mp hs).ne'
    have hsq : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    refine (((ContinuousAt.mul (ContinuousAt.mul continuousAt_const
      (ContinuousAt.rpow_const continuousAt_id (Or.inl hs0)))
      (P.continuous.continuousAt.comp (continuousAt_const.div continuousAt_id.sqrt hsq))).mul
      (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
          (mul_ne_zero (by norm_num) hs0))))).continuousWithinAt
  exact (hcont.aestronglyMeasurable measurableSet_Ioi).congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ (hP hu hs).symm)

private lemma integrableOn_abs_iteratedDeriv_subordinatorDensity (k : ℕ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s ↦ iteratedDeriv k (fun u ↦ subordinatorDensity u s) t) (Set.Ioi 0) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using integrableOn_subordinatorDensity ht
  · obtain ⟨_, _, hbd⟩ := exists_bound_integral_abs_iteratedDeriv_subordinatorDensity hk
    exact (hbd ht).1

private lemma integrableOn_iteratedDeriv_subordinator_mul {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    {C : ℝ} {N : ℕ} (hg_bd : ∀ s > 0, |g s| ≤ C * (1 + s⁻¹ ^ N)) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s ↦ iteratedDeriv k (fun u ↦ subordinatorDensity u s) t * g s)
      (Set.Ioi 0) := by
  have hm := (aestronglyMeasurable_iteratedDeriv_subordinatorDensity_Ioi k t ht).mul hg_meas
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ((integrableOn_rpow_exp_mul_one_add_inv_pow (a := 1 / 2) (r := t ^ 2 / 4)
      (by norm_num) (by positivity) N).const_mul (t / (2 * Real.sqrt Real.pi) * C)).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [iteratedDeriv_zero, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (subordinatorDensity_nonneg t s), subordinatorDensity_eq_of_pos ht hs,
      show -t ^ 2 / (4 * s) = -(t ^ 2 / 4 / s) by ring,
      show -(3 / 2 : ℝ) = -(1 / 2 + 1 : ℝ) by norm_num]
    exact (mul_le_mul_of_nonneg_left (hg_bd s hs) (by positivity)).trans_eq (by ring)
  · obtain ⟨C1, _, hbd1⟩ := exists_bound_iteratedDeriv_subordinatorDensity k
    refine ((integrableOn_rpow_exp_mul_one_add_inv_pow (a := (k : ℝ) / 2)
      (r := t ^ 2 / 8) (by positivity) (by positivity) N).const_mul (C1 * C)).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := hbd1 ht hs
    rw [show -t ^ 2 / (8 * s) = -(t ^ 2 / 8 / s) by ring] at h1
    exact (mul_le_mul h1 (hg_bd s hs) (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma hasDerivAt_integral_subordinator_mul {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    {C : ℝ} {N : ℕ} (hg_bd : ∀ s > 0, |g s| ≤ C * (1 + s⁻¹ ^ N)) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun u ↦ ∫ s in Set.Ioi (0 : ℝ),
        iteratedDeriv k (fun v ↦ subordinatorDensity v s) u * g s)
      (∫ s in Set.Ioi (0 : ℝ),
        iteratedDeriv (k + 1) (fun v ↦ subordinatorDensity v s) t * g s) t := by
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  obtain ⟨C1, _, hbd1⟩ := exists_bound_iteratedDeriv_subordinatorDensity (k + 1)
  let bound (s : ℝ) := C1 * C *
    (s ^ (-(((k + 1 : ℕ) : ℝ) / 2 + 1)) * Real.exp (-(t ^ 2 / 32 / s)) * (1 + s⁻¹ ^ N))
  have h_bound : ∀ᵐ s ∂μ, ∀ u ∈ Set.Ioo (t / 2) (2 * t),
      ‖iteratedDeriv (k + 1) (fun v ↦ subordinatorDensity v s) u * g s‖ ≤ bound s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s) u hu
    rw [Real.norm_eq_abs, abs_mul]
    have hexp : Real.exp (-u ^ 2 / (8 * s)) ≤ Real.exp (-(t ^ 2 / 32 / s)) := by
      refine Real.exp_le_exp.mpr (by rw [neg_div, neg_le_neg_iff]; calc
        t ^ 2 / 32 / s = (t / 2) ^ 2 / (8 * s) := by ring
        _ ≤ u ^ 2 / (8 * s) := div_le_div_of_nonneg_right (by nlinarith [hu.1]) (by positivity))
    have h1 := (hbd1 (by linarith [hu.1]) hs).trans
      (mul_le_mul_of_nonneg_left hexp (by positivity))
    exact (mul_le_mul h1 (hg_bd s hs) (abs_nonneg _) (by positivity)).trans_eq
      (by dsimp [bound]; ring)
  have h_diff : ∀ᵐ s ∂μ, ∀ u ∈ Set.Ioo (t / 2) (2 * t), HasDerivAt
      (fun v ↦ iteratedDeriv k (fun w ↦ subordinatorDensity w s) v * g s)
      (iteratedDeriv (k + 1) (fun w ↦ subordinatorDensity w s) u * g s) u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s) u hu
    exact (hasDerivAt_iteratedDeriv_of_contDiffOn_Ioi
      ((contDiffOn_subordinatorDensity_left hs).of_le le_top) k
      (by linarith [hu.1])).mul_const _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    (Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht) fun u hu ↦
      (aestronglyMeasurable_iteratedDeriv_subordinatorDensity_Ioi k u hu).mul hg_meas)
    (integrableOn_iteratedDeriv_subordinator_mul hg_meas hg_bd k ht)
    ((aestronglyMeasurable_iteratedDeriv_subordinatorDensity_Ioi (k + 1) t ht).mul hg_meas)
    h_bound
    ((integrableOn_rpow_exp_mul_one_add_inv_pow (a := ((k + 1 : ℕ) : ℝ) / 2)
      (r := t ^ 2 / 32) (by positivity) (by positivity) N).const_mul (C1 * C))
    h_diff).2

private lemma contDiffOn_integral_subordinator_mul {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    {C : ℝ} {N : ℕ} (hg_bd : ∀ s > 0, |g s| ≤ C * (1 + s⁻¹ ^ N)) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u ↦ ∫ s in Set.Ioi (0 : ℝ), subordinatorDensity u s * g s) (Set.Ioi 0) := by
  simpa only [iteratedDeriv_zero] using contDiffOn_Ioi_of_hasDerivAt
    (F := fun k u ↦ ∫ s in Set.Ioi (0 : ℝ),
      iteratedDeriv k (fun v ↦ subordinatorDensity v s) u * g s)
    fun k t ht ↦ hasDerivAt_integral_subordinator_mul hg_meas hg_bd k ht

private lemma iteratedDeriv_integral_subordinator_mul {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    {C : ℝ} {N : ℕ} (hg_bd : ∀ s > 0, |g s| ≤ C * (1 + s⁻¹ ^ N))
    (k : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv k (fun u ↦ ∫ s in Set.Ioi (0 : ℝ), subordinatorDensity u s * g s) t =
      ∫ s in Set.Ioi (0 : ℝ), iteratedDeriv k (fun u ↦ subordinatorDensity u s) t * g s := by
  simpa only [iteratedDeriv_zero] using eqOn_iteratedDeriv_Ioi_of_hasDerivAt
    (F := fun j u ↦ ∫ s in Set.Ioi (0 : ℝ),
      iteratedDeriv j (fun v ↦ subordinatorDensity v s) u * g s)
    (fun j u hu ↦ hasDerivAt_integral_subordinator_mul hg_meas hg_bd j hu) k ht

private lemma aestronglyMeasurable_lebesgueHeatKernel_Ioi {d : ℕ} (α : Fin d → ℝ)
    (x y : Fin d → ℝ) :
    AEStronglyMeasurable (fun s ↦ laguerreLebesgueHeatKernel α s x y)
      (volume.restrict (Set.Ioi 0)) :=
  ((measurable_laguerreLebesgueHeatKernel_prod α).comp (measurable_id.prodMk
    (measurable_const : Measurable fun _ : ℝ ↦ (x, y)))).aestronglyMeasurable

/-- Smoothness of `t ↦ poissonLaguerreKernel α t x y` on `(0, ∞)` for `x, y ∈ (0, ∞)^d`. -/
theorem contDiffOn_poissonLaguerreKernel_left {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {x y : Fin d → ℝ} (hx : x ∈ posOrthant d) (hy : y ∈ posOrthant d) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u ↦ poissonLaguerreKernel α u x y) (Set.Ioi 0) := by
  obtain ⟨C, _, N, hbd⟩ := exists_bound_laguerreLebesgueHeatKernel hα hx hy
  simpa only [poissonLaguerreKernel_def] using contDiffOn_integral_subordinator_mul
    (aestronglyMeasurable_lebesgueHeatKernel_Ioi α x y) fun s hs ↦ by
      rw [abs_of_nonneg (laguerreLebesgueHeatKernel_nonneg hα hs hx hy)]; exact hbd s hs

/-- Time differentiation under the integral for `poissonLaguerreKernel`:
`∂_t^k p_t^α(x, y) = ∫_0^∞ ∂_t^k g(t, s) * G_s^{Leb}(x, y) ds` for `0 < t`. -/
theorem iteratedDeriv_poissonLaguerreKernel {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {x y : Fin d → ℝ} (hx : x ∈ posOrthant d) (hy : y ∈ posOrthant d) (k : ℕ) {t : ℝ}
    (ht : 0 < t) :
    iteratedDeriv k (fun u ↦ poissonLaguerreKernel α u x y) t =
      ∫ s in Set.Ioi (0 : ℝ),
        iteratedDeriv k (fun u ↦ subordinatorDensity u s) t *
          laguerreLebesgueHeatKernel α s x y := by
  obtain ⟨C, _, N, hbd⟩ := exists_bound_laguerreLebesgueHeatKernel hα hx hy
  simpa only [poissonLaguerreKernel_def] using iteratedDeriv_integral_subordinator_mul
    (aestronglyMeasurable_lebesgueHeatKernel_Ioi α x y) (fun s hs ↦ by
      rw [abs_of_nonneg (laguerreLebesgueHeatKernel_nonneg hα hs hx hy)]; exact hbd s hs) k ht

private lemma abs_laguerreHeatSemigroup_le_essSup_poly {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α))
    {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    ∀ s > 0, |laguerreHeatSemigroup α s f x| ≤
      (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal * (1 + s⁻¹ ^ 0) := fun s hs ↦ by
  have h1 := abs_laguerreHeatSemigroup_le_essSup hα hs hf hx
  have hM : 0 ≤ (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal := ENNReal.toReal_nonneg
  nlinarith [show (1 + s⁻¹ ^ 0 : ℝ) = 2 by norm_num]

/-- Smoothness of `t ↦ P_t^α f x` on `(0, ∞)` for `MemLp f ⊤ (laguerreMeasureMulti α)` and
`x ∈ (0, ∞)^d`. -/
theorem contDiffOn_poissonLaguerreSemigroup_left {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α)) {x : Fin d → ℝ}
    (hx : x ∈ posOrthant d) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u ↦ poissonLaguerreSemigroup α u f x) (Set.Ioi 0) :=
  (contDiffOn_integral_subordinator_mul
    (aestronglyMeasurable_laguerreHeatSemigroup_Ioi hα hf.aestronglyMeasurable x)
    (abs_laguerreHeatSemigroup_le_essSup_poly hα hf hx)).congr fun u (hu : 0 < u) ↦
    poissonLaguerreSemigroup_of_pos α hu f x

/-- Subordinated integral representation of `∂_t^k P_t^α f x` for `0 < t`. -/
theorem iteratedDeriv_poissonLaguerreSemigroup_eq_integral {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) (k : ℕ) {t : ℝ} (ht : 0 < t) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f ⊤ (laguerreMeasureMulti α)) {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    iteratedDeriv k (fun u ↦ poissonLaguerreSemigroup α u f x) t =
      ∫ s in Set.Ioi (0 : ℝ),
        iteratedDeriv k (fun u ↦ subordinatorDensity u s) t * laguerreHeatSemigroup α s f x := by
  have heq := iteratedDeriv_integral_subordinator_mul
    (aestronglyMeasurable_laguerreHeatSemigroup_Ioi hα hf.aestronglyMeasurable x)
    (abs_laguerreHeatSemigroup_le_essSup_poly hα hf hx) k ht
  have heq_0 : (fun u ↦ poissonLaguerreSemigroup α u f x) =ᶠ[𝓝 t]
      fun u ↦ ∫ s in Set.Ioi (0 : ℝ),
        subordinatorDensity u s * laguerreHeatSemigroup α s f x :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht) fun u (hu : 0 < u) ↦
      poissonLaguerreSemigroup_of_pos α hu f x
  rw [heq_0.iteratedDeriv_eq]; exact heq

/-- Kernel integral representation of `∂_t^k P_t^α f x` for `0 < t` and `MemLp f ⊤`. -/
theorem iteratedDeriv_poissonLaguerreSemigroup_eq_setIntegral_kernel {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) (k : ℕ) {t : ℝ} (ht : 0 < t) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f ⊤ (laguerreMeasureMulti α)) {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    iteratedDeriv k (fun u ↦ poissonLaguerreSemigroup α u f x) t =
      ∫ y in posOrthant d,
        iteratedDeriv k (fun u ↦ poissonLaguerreKernel α u x y) t * f y := by
  rw [iteratedDeriv_poissonLaguerreSemigroup_eq_integral hα k ht hf hx,
    integral_subordinator_mul_heatSemigroup_eq_setIntegral hα
      (aestronglyMeasurable_iteratedDeriv_subordinatorDensity_Ioi k t ht)
      (integrableOn_abs_iteratedDeriv_subordinatorDensity k ht) hf hx]
  exact setIntegral_congr_fun (measurableSet_posOrthant d) fun y hy ↦ by
    rw [iteratedDeriv_poissonLaguerreKernel hα hx hy k ht]

/-- Spatial continuity of `x ↦ ∂_t^k P_t^α f x` on `(0, ∞)^d` for `0 < t` and `MemLp f ⊤`. -/
theorem continuousOn_iteratedDeriv_poissonLaguerreSemigroup {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) (k : ℕ) {t : ℝ} (ht : 0 < t) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f ⊤ (laguerreMeasureMulti α)) :
    ContinuousOn (fun x ↦ iteratedDeriv k (fun u ↦ poissonLaguerreSemigroup α u f x) t)
      (posOrthant d) :=
  (continuousOn_integral_subordinator_mul_heatSemigroup hα
    (aestronglyMeasurable_iteratedDeriv_subordinatorDensity_Ioi k t ht)
    (integrableOn_abs_iteratedDeriv_subordinatorDensity k ht) hf).congr fun _ hx ↦
    iteratedDeriv_poissonLaguerreSemigroup_eq_integral hα k ht hf hx

/-- **Lemma 2.1 (general order, full orthant, `main.tex:311-313`)**:
for any `k ≥ 1` and `∀ i, -1 < α i`, `y ↦ ∂_t^k p_t^α(x, y)` is integrable on `(0, ∞)^d` and
satisfies `∫_{(0, ∞)^d} |∂_t^k p_t^α(x, y)| dy ≤ C / t^k` uniformly in `x ∈ (0, ∞)^d`, `t > 0`. -/
theorem integral_abs_iteratedDeriv_poissonLaguerreKernel_le {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → ∀ {x : Fin d → ℝ}, x ∈ posOrthant d →
      IntegrableOn (fun y ↦ iteratedDeriv k (fun u ↦ poissonLaguerreKernel α u x y) t)
        (posOrthant d) ∧
      ∫ y in posOrthant d, |iteratedDeriv k (fun u ↦ poissonLaguerreKernel α u x y) t| ≤
        C / t ^ k := by
  obtain ⟨C, hC, hsub⟩ := exists_bound_integral_abs_iteratedDeriv_subordinatorDensity hk
  refine ⟨C, hC, fun {t} ht {x} hx ↦ ?_⟩
  have hint_prod := integrable_mul_laguerreLebesgueHeatKernel_prod hα
    (aestronglyMeasurable_iteratedDeriv_subordinatorDensity_Ioi k t ht)
    (integrableOn_abs_iteratedDeriv_subordinatorDensity k ht) hx
  have hint_y : IntegrableOn
      (fun y ↦ iteratedDeriv k (fun u ↦ poissonLaguerreKernel α u x y) t) (posOrthant d) :=
    IntegrableOn.congr_fun hint_prod.integral_prod_right
      (fun y hy ↦ (iteratedDeriv_poissonLaguerreKernel hα hx hy k ht).symm)
      (measurableSet_posOrthant d)
  refine ⟨hint_y, ?_⟩
  have hint_abs_prod : Integrable (fun p : ℝ × (Fin d → ℝ) ↦
      |iteratedDeriv k (fun u ↦ subordinatorDensity u p.1) t| *
        laguerreLebesgueHeatKernel α p.1 x p.2)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (posOrthant d))) := by
    refine hint_prod.norm.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (measurableSet_posOrthant d))]
      with p hs hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (laguerreLebesgueHeatKernel_nonneg hα hs hx hy)]
  have hmono : ∫ y in posOrthant d, |iteratedDeriv k (fun u ↦ poissonLaguerreKernel α u x y) t| ≤
      ∫ y in posOrthant d, ∫ s in Set.Ioi (0 : ℝ),
        |iteratedDeriv k (fun u ↦ subordinatorDensity u s) t| *
          laguerreLebesgueHeatKernel α s x y := by
    refine integral_mono_ae hint_y.abs hint_abs_prod.integral_prod_right ?_
    filter_upwards [ae_restrict_mem (measurableSet_posOrthant d)] with y hy
    rw [iteratedDeriv_poissonLaguerreKernel hα hx hy k ht]
    have hbd_int :
        |∫ s in Set.Ioi (0 : ℝ), iteratedDeriv k (fun u ↦ subordinatorDensity u s) t *
            laguerreLebesgueHeatKernel α s x y| ≤
          ∫ s in Set.Ioi (0 : ℝ),
            |iteratedDeriv k (fun u ↦ subordinatorDensity u s) t *
              laguerreLebesgueHeatKernel α s x y| := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun s ↦ iteratedDeriv k (fun u ↦ subordinatorDensity u s) t *
          laguerreLebesgueHeatKernel α s x y)
    refine hbd_int.trans_eq (setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_)
    rw [abs_mul, abs_of_nonneg (laguerreLebesgueHeatKernel_nonneg hα hs hx hy)]
  have heq_s : Set.EqOn (fun s ↦ ∫ y in posOrthant d,
        |iteratedDeriv k (fun u ↦ subordinatorDensity u s) t| *
          laguerreLebesgueHeatKernel α s x y)
      (fun s ↦ |iteratedDeriv k (fun u ↦ subordinatorDensity u s) t|) (Set.Ioi 0) :=
    fun s (hs : 0 < s) ↦ by
      dsimp only
      rw [integral_const_mul, integral_laguerreLebesgueHeatKernel_eq_one hα hs hx, mul_one]
  refine hmono.trans ?_
  rw [← integral_integral_swap hint_abs_prod, setIntegral_congr_fun measurableSet_Ioi heq_s]
  exact (hsub ht).2

/-- **Lemma 2.1 (first-order full orthant bound, `main.tex:296`)**:
`∫_{(0, ∞)^d} |∂_t p_t^α(x, y)| dy ≤ C / t`. -/
theorem integral_abs_deriv_poissonLaguerreKernel_le {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → ∀ {x : Fin d → ℝ}, x ∈ posOrthant d →
      IntegrableOn (fun y ↦ deriv (fun u ↦ poissonLaguerreKernel α u x y) t) (posOrthant d) ∧
      ∫ y in posOrthant d, |deriv (fun u ↦ poissonLaguerreKernel α u x y) t| ≤ C / t := by
  obtain ⟨C, hC, hbd⟩ := integral_abs_iteratedDeriv_poissonLaguerreKernel_le hα (k := 1) le_rfl
  exact ⟨C, hC, fun {t} ht {x} hx ↦ by simpa [iteratedDeriv_one, pow_one] using hbd ht hx⟩

private lemma integral_abs_deriv_poissonLaguerreKernel_le_subset {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) (S : ℝ → (Fin d → ℝ) → Set (Fin d → ℝ))
    (hS : ∀ t x, S t x ⊆ posOrthant d) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → ∀ {x : Fin d → ℝ}, x ∈ posOrthant d →
      IntegrableOn (fun y ↦ deriv (fun u ↦ poissonLaguerreKernel α u x y) t) (S t x) ∧
      ∫ y in S t x, |deriv (fun u ↦ poissonLaguerreKernel α u x y) t| ≤ C / t := by
  obtain ⟨C, hC, hbd⟩ := integral_abs_deriv_poissonLaguerreKernel_le hα
  refine ⟨C, hC, fun {t} ht {x} hx ↦ ?_⟩
  obtain ⟨hint, hle⟩ := hbd ht hx
  exact ⟨hint.mono_set (hS t x),
    (setIntegral_mono_set hint.abs (.of_forall fun _ ↦ abs_nonneg _)
      (.of_forall (hS t x))).trans hle⟩

/-- **Lemma 2.1(i)** (`main.tex:294-298`): first-order `L^1` kernel bound on the region where
`√(e^{-t} x_j y_j) / (1 - e^{-t}) ≤ 1` for all `j`. -/
theorem integral_abs_deriv_poissonLaguerreKernel_le_of_le_one {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → ∀ {x : Fin d → ℝ}, x ∈ posOrthant d →
      let S := {y ∈ posOrthant d |
        ∀ j : Fin d, Real.sqrt (Real.exp (-t) * x j * y j) / (1 - Real.exp (-t)) ≤ 1}
      IntegrableOn (fun y ↦ deriv (fun u ↦ poissonLaguerreKernel α u x y) t) S ∧
      ∫ y in S, |deriv (fun u ↦ poissonLaguerreKernel α u x y) t| ≤ C / t :=
  integral_abs_deriv_poissonLaguerreKernel_le_subset hα _ fun _ _ _ hy ↦ hy.1

/-- **Lemma 2.1(ii)** (`main.tex:299-303`): first-order `L^1` kernel bound for
`α ∈ (-1/2, ∞)^d` on the region where `√(e^{-t} x_j y_j) / (1 - e^{-t}) > 1` for all `j`. -/
theorem integral_abs_deriv_poissonLaguerreKernel_le_of_one_lt {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -(1 / 2 : ℝ) < α i) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → ∀ {x : Fin d → ℝ}, x ∈ posOrthant d →
      let S := {y ∈ posOrthant d |
        ∀ j : Fin d, 1 < Real.sqrt (Real.exp (-t) * x j * y j) / (1 - Real.exp (-t))}
      IntegrableOn (fun y ↦ deriv (fun u ↦ poissonLaguerreKernel α u x y) t) S ∧
      ∫ y in S, |deriv (fun u ↦ poissonLaguerreKernel α u x y) t| ≤ C / t :=
  integral_abs_deriv_poissonLaguerreKernel_le_subset (fun i ↦ by linarith [hα i]) _
    fun _ _ _ hy ↦ hy.1

/-- **Lemma 2.1(iii)** (`main.tex:304-308`): first-order `L^1` kernel bound on the mixed region
with `≤ 1` for `j < k` and `> 1`, `α_j > -1/2` for `k ≤ j`. -/
theorem integral_abs_deriv_poissonLaguerreKernel_le_of_mixed {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) (k : ℕ)
    (_hα_tail : ∀ j : Fin d, k ≤ (j : ℕ) → -(1 / 2 : ℝ) < α j) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → ∀ {x : Fin d → ℝ}, x ∈ posOrthant d →
      let S := {y ∈ posOrthant d |
        (∀ j : Fin d, (j : ℕ) < k →
          Real.sqrt (Real.exp (-t) * x j * y j) / (1 - Real.exp (-t)) ≤ 1) ∧
        (∀ j : Fin d, k ≤ (j : ℕ) →
          1 < Real.sqrt (Real.exp (-t) * x j * y j) / (1 - Real.exp (-t)))}
      IntegrableOn (fun y ↦ deriv (fun u ↦ poissonLaguerreKernel α u x y) t) S ∧
      ∫ y in S, |deriv (fun u ↦ poissonLaguerreKernel α u x y) t| ≤ C / t :=
  integral_abs_deriv_poissonLaguerreKernel_le_subset hα _ fun _ _ _ hy ↦ hy.1

/-- Pointwise `L^∞` decay bound for `∂_t^k P_t^α f x` (`\label{eq16}`, `main.tex:540-546`). -/
theorem abs_iteratedDeriv_poissonLaguerreSemigroup_le {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) (k : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → ∀ {f : (Fin d → ℝ) → ℝ},
      MemLp f ⊤ (laguerreMeasureMulti α) → ∀ {x : Fin d → ℝ}, x ∈ posOrthant d →
      |iteratedDeriv k (fun u ↦ poissonLaguerreSemigroup α u f x) t| ≤
        C / t ^ k * (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, one_pos, fun {t} ht {f} hf {x} hx ↦ by
      simpa using abs_poissonLaguerreSemigroup_le_essSup hα ht hf hx⟩
  · obtain ⟨C, hC, hker⟩ := integral_abs_iteratedDeriv_poissonLaguerreKernel_le hα hk
    refine ⟨C, hC, fun {t} ht {f} hf {x} hx ↦ ?_⟩
    obtain ⟨hint_k, hle_k⟩ := hker ht hx
    let M := (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal
    have hf_meas : AEStronglyMeasurable f (volume.restrict (posOrthant d)) :=
      hf.aestronglyMeasurable.mono_ac (volume_posOrthant_absolutelyContinuous hα)
    have hae_bd := ae_abs_le_eLpNorm_posOrthant hα hf
    have hint_prod : IntegrableOn
        (fun y ↦ iteratedDeriv k (fun u ↦ poissonLaguerreKernel α u x y) t * f y)
        (posOrthant d) :=
      (hint_k.abs.mul_const M).mono' (hint_k.aestronglyMeasurable.mul hf_meas)
        (hae_bd.mono fun y hy ↦ by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    rw [iteratedDeriv_poissonLaguerreSemigroup_eq_setIntegral_kernel hα k ht hf hx]
    calc |∫ y in posOrthant d,
            iteratedDeriv k (fun u ↦ poissonLaguerreKernel α u x y) t * f y|
        ≤ ∫ y in posOrthant d,
            |iteratedDeriv k (fun u ↦ poissonLaguerreKernel α u x y) t * f y| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun y ↦ iteratedDeriv k (fun u ↦ poissonLaguerreKernel α u x y) t * f y)
      _ ≤ ∫ y in posOrthant d,
            |iteratedDeriv k (fun u ↦ poissonLaguerreKernel α u x y) t| * M :=
          integral_mono_ae hint_prod.abs (hint_k.abs.mul_const M)
            (hae_bd.mono fun y hy ↦ by
              dsimp only; rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      _ ≤ (C / t ^ k) * M := by
          rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right hle_k ENNReal.toReal_nonneg

/-- `L^∞(μ_α)` decay bound for `∂_t^k P_t^α f` (`\label{remk3.2}`,
`main.tex:537-546`). -/
theorem eLpNorm_top_iteratedDeriv_poissonLaguerreSemigroup_le {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) (k : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → ∀ {f : (Fin d → ℝ) → ℝ},
      MemLp f ⊤ (laguerreMeasureMulti α) →
      eLpNorm (fun x ↦ iteratedDeriv k (fun u ↦ poissonLaguerreSemigroup α u f x) t) ⊤
        (laguerreMeasureMulti α) ≤
        ENNReal.ofReal (C / t ^ k) * eLpNorm f ⊤ (laguerreMeasureMulti α) := by
  obtain ⟨C, hC, hbd⟩ := abs_iteratedDeriv_poissonLaguerreSemigroup_le hα k
  refine ⟨C, hC, fun {t} ht {f} hf ↦ ?_⟩
  have hm : AEStronglyMeasurable
      (fun x ↦ iteratedDeriv k (fun u ↦ poissonLaguerreSemigroup α u f x) t)
      (laguerreMeasureMulti α) :=
    ((continuousOn_iteratedDeriv_poissonLaguerreSemigroup hα k ht hf).aestronglyMeasurable
      (measurableSet_posOrthant d)).mono_ac (laguerreMeasureMulti_absolutelyContinuous hα)
  have hle := eLpNorm_le_of_ae_bound (p := (⊤ : ℝ≥0∞)) hm
    ((ae_mem_posOrthant_laguerreMeasureMulti α).mono fun x hx ↦ by
      rw [Real.norm_eq_abs]; exact hbd ht hf hx)
  simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] at hle
  refine hle.trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne]

/-- **Semigroup differentiation identity** (`main.tex:576-578`):
`P_t^α (∂_s^k P_s^α f) x = ∂_t^k P_{t+s}^α f x` for `0 ≤ t`, `0 < s`, `MemLp f ⊤`,
and `x ∈ (0, ∞)^d`. -/
theorem poissonLaguerreSemigroup_iteratedDeriv {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f ⊤ (laguerreMeasureMulti α)) {x : Fin d → ℝ} (hx : x ∈ posOrthant d)
    (k : ℕ) :
    poissonLaguerreSemigroup α t
        (fun y ↦ iteratedDeriv k (fun v ↦ poissonLaguerreSemigroup α v f y) s) x =
      iteratedDeriv k (fun v ↦ poissonLaguerreSemigroup α v f x) (t + s) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · let Φ (j : ℕ) (u : ℝ) : ℝ := ∫ y in posOrthant d,
      poissonLaguerreKernel α t x y * iteratedDeriv j (fun v ↦ poissonLaguerreSemigroup α v f y) u
    have hmem (j : ℕ) {w : ℝ} (hw : 0 < w) :
        MemLp (fun y ↦ iteratedDeriv j (fun v ↦ poissonLaguerreSemigroup α v f y) w) ⊤
          (laguerreMeasureMulti α) := by
      obtain ⟨_, _, hbd⟩ := eLpNorm_top_iteratedDeriv_poissonLaguerreSemigroup_le hα j
      exact lt_of_le_of_lt (hbd hw hf)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)
    have hderiv (j : ℕ) (u : ℝ) (hu : 0 < u) : HasDerivAt (Φ j) (Φ (j + 1) u) u := by
      let μP := volume.restrict (posOrthant d)
      obtain ⟨C, hC, hbd⟩ := abs_iteratedDeriv_poissonLaguerreSemigroup_le hα (j + 1)
      let M : ℝ := C / (u / 2) ^ (j + 1) * (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal
      have hG_meas (m : ℕ) (w : ℝ) (hw : 0 < w) : AEStronglyMeasurable (fun y ↦
          poissonLaguerreKernel α t x y *
            iteratedDeriv m (fun v ↦ poissonLaguerreSemigroup α v f y) w) μP :=
        (measurable_poissonLaguerreKernel α t x).aestronglyMeasurable.mul
          ((continuousOn_iteratedDeriv_poissonLaguerreSemigroup hα m hw hf).aestronglyMeasurable
            (measurableSet_posOrthant d))
      have hF_int : Integrable (fun y ↦ poissonLaguerreKernel α t x y *
          iteratedDeriv j (fun v ↦ poissonLaguerreSemigroup α v f y) u) μP := by
        obtain ⟨Cj, _, hbdj⟩ := abs_iteratedDeriv_poissonLaguerreSemigroup_le hα j
        refine ((integrableOn_poissonLaguerreKernel hα ht_pos hx).mul_const
          (Cj / u ^ j * (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal)).mono'
          (hG_meas j u hu) ?_
        filter_upwards [ae_restrict_mem (measurableSet_posOrthant d)] with y hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonLaguerreKernel_nonneg hα t hx hy)]
        exact mul_le_mul_of_nonneg_left (hbdj hu hf hy) (poissonLaguerreKernel_nonneg hα t hx hy)
      have h_bound : ∀ᵐ y ∂μP, ∀ w ∈ Set.Ioo (u / 2) (2 * u),
          ‖poissonLaguerreKernel α t x y *
            iteratedDeriv (j + 1) (fun v ↦ poissonLaguerreSemigroup α v f y) w‖ ≤
          poissonLaguerreKernel α t x y * M := by
        filter_upwards [ae_restrict_mem (measurableSet_posOrthant d)] with y hy w hw
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonLaguerreKernel_nonneg hα t hx hy)]
        have hle_pow : C / w ^ (j + 1) ≤ C / (u / 2) ^ (j + 1) :=
          div_le_div_of_nonneg_left hC.le (by positivity)
            (pow_le_pow_left₀ (by linarith) hw.1.le (j + 1))
        exact mul_le_mul_of_nonneg_left ((hbd (by linarith [hw.1]) hf hy).trans
            (mul_le_mul_of_nonneg_right hle_pow ENNReal.toReal_nonneg))
          (poissonLaguerreKernel_nonneg hα t hx hy)
      have h_diff : ∀ᵐ y ∂μP, ∀ w ∈ Set.Ioo (u / 2) (2 * u), HasDerivAt
          (fun v ↦ poissonLaguerreKernel α t x y *
            iteratedDeriv j (fun q ↦ poissonLaguerreSemigroup α q f y) v)
          (poissonLaguerreKernel α t x y *
            iteratedDeriv (j + 1) (fun q ↦ poissonLaguerreSemigroup α q f y) w) w := by
        filter_upwards [ae_restrict_mem (measurableSet_posOrthant d)] with y hy w hw
        exact (hasDerivAt_iteratedDeriv_of_contDiffOn_Ioi
          (contDiffOn_poissonLaguerreSemigroup_left hα hf hy) j (by linarith [hw.1])).const_mul _
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
        (Filter.Eventually.mono (isOpen_Ioi.mem_nhds hu) fun w hw ↦ hG_meas j w hw)
        hF_int (hG_meas (j + 1) u hu) h_bound
        ((integrableOn_poissonLaguerreKernel hα ht_pos hx).mul_const M) h_diff).2
    have h0_nhds : Φ 0 =ᶠ[𝓝 s] fun u ↦ poissonLaguerreSemigroup α (t + u) f x :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hs) fun u (hu : 0 < u) ↦ by
        dsimp only [Φ]; simp only [iteratedDeriv_zero]
        rw [← poissonLaguerreSemigroup_eq_setIntegral_kernel hα ht_pos
          (memLp_top_poissonLaguerreSemigroup hα hu.le hf) hx]
        exact poissonLaguerreSemigroup_add hα ht_pos.le hu.le hf hx
    have hΦ_eq := eqOn_iteratedDeriv_Ioi_of_hasDerivAt (F := Φ) hderiv k hs
    rw [h0_nhds.iteratedDeriv_eq, congrFun (iteratedDeriv_comp_const_add (n := k) (s := t)
      (f := fun v ↦ poissonLaguerreSemigroup α v f x)) s] at hΦ_eq
    rw [poissonLaguerreSemigroup_eq_setIntegral_kernel hα ht_pos (hmem k hs) hx]
    exact hΦ_eq.symm

end Papers.arxiv_2408_09165
