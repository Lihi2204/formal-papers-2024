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

public import Papers.arxiv_2408_09165.Basic
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Analysis.OrthogonalPolynomials.LaguerreBounds.HilleHardy
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Laguerre Heat Kernel and Heat Semigroup

Develops the multivariate Laguerre heat kernel `G_t^α(x, y)`, the corresponding
Lebesgue-measure kernel, and the Laguerre heat semigroup `T_t^α`
under standard Lean axioms:

* Kernel definitions (`laguerreHeatKernel`, `laguerreLebesgueHeatKernel`), symmetry, strict
  positivity, joint measurability, and continuity on `(0, ∞) × (0, ∞)^d × (0, ∞)^d`.
* Normalization `∫ y, G_t^α(x, y) dμ_α(y) = 1` via the modified Bessel power series and Gamma
  densities, `L^∞` kernel bounds, polynomial-in-`1/s` pointwise upper bounds on the Lebesgue
  kernel, and `L^∞` / `L^2` contraction plus spatial continuity of `T_t^α f`.
* Laguerre polynomial eigenfunction identities `T_t^α L_k^α = exp (-t |k|) L_k^α`, symmetry with
  respect to `laguerreMeasureMulti α`, Hilbert-basis spectral multiplier representation on `L^2`,
  and the semigroup law `T_s^α (T_t^α f) = T_{s + t}^α f`.

## Main declarations

* `Papers.arxiv_2408_09165.laguerreHeatKernel`,
  `Papers.arxiv_2408_09165.laguerreLebesgueHeatKernel`,
  `Papers.arxiv_2408_09165.laguerreHeatSemigroup`.
* `Papers.arxiv_2408_09165.integral_laguerreHeatKernel_eq_one`,
  `Papers.arxiv_2408_09165.exists_bound_laguerreLebesgueHeatKernel`,
  `Papers.arxiv_2408_09165.continuousOn_laguerreHeatSemigroup`.
* `Papers.arxiv_2408_09165.laguerreHeatSemigroup_orthoLaguerrePolyMulti`,
  `Papers.arxiv_2408_09165.laguerreHeatSemigroup_laguerrePolyMulti`,
  `Papers.arxiv_2408_09165.repr_laguerreHeatSemigroup_eq`,
  `Papers.arxiv_2408_09165.laguerreHeatSemigroup_add`.

## Source correspondence

* Section 1 (`main.tex:144-160`): `\label{eq1}`, `\label{eq2}`.
* Section 2 (`main.tex:218-245, 265-288`): `T_t^α 1 = 1`,
  Lebesgue representation `\label{eq5}`, and eigenfunction identity `T_t^α L_k^α = e^{-t|k|} L_k^α`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2408_09165

/-! ### 1. Laguerre Heat Kernel and Heat Semigroup Definitions -/

private def heatKernel1D (β t u v : ℝ) : ℝ :=
  Real.Gamma (β + 1) / (1 - Real.exp (-t)) *
    Real.exp (-(Real.exp (-t) / (1 - Real.exp (-t))) * (u + v)) *
    (Real.sqrt (Real.exp (-t) * u * v)) ^ (-β) *
    Real.besselI β (2 * Real.sqrt (Real.exp (-t) * u * v) / (1 - Real.exp (-t)))

private def lebesgueHeatKernel1D (β t u v : ℝ) : ℝ :=
  (v / u) ^ (β / 2) *
    Real.exp (-(Real.exp (-t) * u + v) / (1 - Real.exp (-t)) + β * t / 2) *
    Real.besselI β (2 * Real.sqrt (Real.exp (-t) * u * v) / (1 - Real.exp (-t)))

/-- The Laguerre heat kernel `G_t^α(x, y)` (`\label{eq2}`, `main.tex:157`) with respect to
`laguerreMeasureMulti α`. -/
def laguerreHeatKernel {d : ℕ} (α : Fin d → ℝ) (t : ℝ) (x y : Fin d → ℝ) : ℝ :=
  ∏ j : Fin d,
    (Real.Gamma (α j + 1) / (1 - Real.exp (-t)) *
      Real.exp (-(Real.exp (-t) / (1 - Real.exp (-t))) * (x j + y j)) *
      (Real.sqrt (Real.exp (-t) * x j * y j)) ^ (-α j) *
      Real.besselI (α j) (2 * Real.sqrt (Real.exp (-t) * x j * y j) / (1 - Real.exp (-t))))

/-- Definitional unfolding of `laguerreHeatKernel`. -/
theorem laguerreHeatKernel_def {d : ℕ} (α : Fin d → ℝ) (t : ℝ) (x y : Fin d → ℝ) :
    laguerreHeatKernel α t x y =
      ∏ j : Fin d,
        (Real.Gamma (α j + 1) / (1 - Real.exp (-t)) *
          Real.exp (-(Real.exp (-t) / (1 - Real.exp (-t))) * (x j + y j)) *
          (Real.sqrt (Real.exp (-t) * x j * y j)) ^ (-α j) *
          Real.besselI (α j)
            (2 * Real.sqrt (Real.exp (-t) * x j * y j) / (1 - Real.exp (-t)))) := by rfl

/-- The Lebesgue-measure Laguerre heat kernel (`\label{eq5}`, `main.tex:241-242`). -/
def laguerreLebesgueHeatKernel {d : ℕ} (α : Fin d → ℝ) (t : ℝ) (x y : Fin d → ℝ) : ℝ :=
  (1 - Real.exp (-t))⁻¹ ^ d *
    ∏ j : Fin d,
      ((y j / x j) ^ (α j / 2) *
        Real.exp (-(Real.exp (-t) * x j + y j) / (1 - Real.exp (-t)) + α j * t / 2) *
        Real.besselI (α j) (2 * Real.sqrt (Real.exp (-t) * x j * y j) / (1 - Real.exp (-t))))

/-- Definitional unfolding of `laguerreLebesgueHeatKernel`. -/
theorem laguerreLebesgueHeatKernel_def {d : ℕ} (α : Fin d → ℝ) (t : ℝ) (x y : Fin d → ℝ) :
    laguerreLebesgueHeatKernel α t x y =
      (1 - Real.exp (-t))⁻¹ ^ d *
        ∏ j : Fin d,
          ((y j / x j) ^ (α j / 2) *
            Real.exp (-(Real.exp (-t) * x j + y j) / (1 - Real.exp (-t)) + α j * t / 2) *
            Real.besselI (α j)
              (2 * Real.sqrt (Real.exp (-t) * x j * y j) / (1 - Real.exp (-t)))) := by rfl

private lemma laguerreHeatKernel_eq_prod1D {d : ℕ} (α : Fin d → ℝ) (t : ℝ) (x y : Fin d → ℝ) :
    laguerreHeatKernel α t x y = ∏ j : Fin d, heatKernel1D (α j) t (x j) (y j) :=
  rfl

private lemma laguerreLebesgueHeatKernel_eq_prod1D {d : ℕ} (α : Fin d → ℝ) (t : ℝ)
    (x y : Fin d → ℝ) :
    laguerreLebesgueHeatKernel α t x y =
      (1 - Real.exp (-t))⁻¹ ^ d * ∏ j : Fin d, lebesgueHeatKernel1D (α j) t (x j) (y j) :=
  rfl

/-- `posOrthant d` is open in `Fin d → ℝ`. -/
theorem isOpen_posOrthant (d : ℕ) : IsOpen (posOrthant d) := by
  rw [show posOrthant d = Set.pi Set.univ fun _ : Fin d ↦ Set.Ioi (0 : ℝ) by ext x; simp]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi

/-- Symmetry of the Laguerre heat kernel: `G_t^α(x, y) = G_t^α(y, x)`. -/
theorem laguerreHeatKernel_symm {d : ℕ} (α : Fin d → ℝ) (t : ℝ) (x y : Fin d → ℝ) :
    laguerreHeatKernel α t x y = laguerreHeatKernel α t y x := by
  simp only [laguerreHeatKernel_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [add_comm (x j) (y j), mul_assoc (Real.exp (-t)) (x j) (y j), mul_comm (x j) (y j),
    ← mul_assoc (Real.exp (-t)) (y j) (x j)]

private lemma heatKernel1D_pos {β t u v : ℝ} (hβ : -1 < β) (ht : 0 < t)
    (hu : 0 < u) (hv : 0 < v) : 0 < heatKernel1D β t u v := by
  have h1r : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have hΓ : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hI := Real.besselI_pos hβ
    (by positivity : 0 < 2 * Real.sqrt (Real.exp (-t) * u * v) / (1 - Real.exp (-t)))
  dsimp [heatKernel1D]; positivity

private lemma heatKernel1D_nonneg {β t : ℝ} (hβ : -1 < β) (ht : 0 < t) (u v : ℝ) :
    0 ≤ heatKernel1D β t u v := by
  have h1r : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have hΓ : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hI : 0 ≤ Real.besselI β (2 * Real.sqrt (Real.exp (-t) * u * v) / (1 - Real.exp (-t))) := by
    rcases (Real.sqrt_nonneg (Real.exp (-t) * u * v)).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero, zero_div, Real.besselI_zero]; split_ifs <;> norm_num
    · exact (Real.besselI_pos hβ (by positivity)).le
  dsimp [heatKernel1D]; positivity

/-- Strict positivity of `laguerreHeatKernel α t x y` on `(0, ∞)^d × (0, ∞)^d` for `0 < t`. -/
theorem laguerreHeatKernel_pos {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t : ℝ} (ht : 0 < t) {x y : Fin d → ℝ} (hx : x ∈ posOrthant d) (hy : y ∈ posOrthant d) :
    0 < laguerreHeatKernel α t x y :=
  Finset.prod_pos fun j _ ↦
    heatKernel1D_pos (hα j) ht (mem_posOrthant_iff.mp hx j) (mem_posOrthant_iff.mp hy j)

/-- Nonnegativity of `laguerreHeatKernel α t x y` for `0 < t` and `∀ i, -1 < α i`. -/
theorem laguerreHeatKernel_nonneg {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t : ℝ} (ht : 0 < t) (x y : Fin d → ℝ) : 0 ≤ laguerreHeatKernel α t x y :=
  Finset.prod_nonneg fun j _ ↦ heatKernel1D_nonneg (hα j) ht (x j) (y j)

/-- Strict positivity of `laguerreLebesgueHeatKernel α t x y` on `(0, ∞)^d × (0, ∞)^d`. -/
theorem laguerreLebesgueHeatKernel_pos {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t : ℝ} (ht : 0 < t) {x y : Fin d → ℝ} (hx : x ∈ posOrthant d) (hy : y ∈ posOrthant d) :
    0 < laguerreLebesgueHeatKernel α t x y := by
  have h1r : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  rw [laguerreLebesgueHeatKernel_def]
  refine mul_pos (pow_pos (inv_pos.mpr h1r) d) (Finset.prod_pos fun j _ ↦ ?_)
  have := mem_posOrthant_iff.mp hx j; have := mem_posOrthant_iff.mp hy j
  have hI := Real.besselI_pos (hα j)
    (by positivity : 0 < 2 * Real.sqrt (Real.exp (-t) * x j * y j) / (1 - Real.exp (-t)))
  positivity

/-- Nonnegativity of `laguerreLebesgueHeatKernel α t x y` on `(0, ∞)^d × (0, ∞)^d`. -/
theorem laguerreLebesgueHeatKernel_nonneg {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t : ℝ} (ht : 0 < t) {x y : Fin d → ℝ} (hx : x ∈ posOrthant d) (hy : y ∈ posOrthant d) :
    0 ≤ laguerreLebesgueHeatKernel α t x y :=
  (laguerreLebesgueHeatKernel_pos hα ht hx hy).le

private lemma heatKernel1D_mul_density_eq {β t u v : ℝ} (hβ : -1 < β) (ht : 0 < t)
    (hu : 0 < u) (hv : 0 < v) :
    heatKernel1D β t u v * (v ^ β * Real.exp (-v) / Real.Gamma (β + 1)) =
      (1 - Real.exp (-t))⁻¹ * lebesgueHeatKernel1D β t u v := by
  have h1r : 1 - Real.exp (-t) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).ne'
  have hΓ : Real.Gamma (β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hr : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hsqrt : (Real.sqrt (Real.exp (-t) * u * v)) ^ (-β) * v ^ β =
      (v / u) ^ (β / 2) * Real.exp (β * t / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * -β = -(β / 2) by ring, Real.mul_rpow (mul_pos hr hu).le hv.le,
      Real.mul_rpow hr.le hu.le, Real.rpow_def_of_pos hr (-(β / 2)), Real.log_exp,
      Real.rpow_neg hu.le, Real.div_rpow hv.le hu.le, show -t * -(β / 2) = β * t / 2 by ring,
      show Real.exp (β * t / 2) * (u ^ (β / 2))⁻¹ * v ^ (-(β / 2)) * v ^ β =
        Real.exp (β * t / 2) * (u ^ (β / 2))⁻¹ * (v ^ (-(β / 2)) * v ^ β) by ring,
      ← Real.rpow_add hv, show -(β / 2) + β = β / 2 by ring]; ring
  have hexp : Real.exp (-(Real.exp (-t) / (1 - Real.exp (-t))) * (u + v)) * Real.exp (-v) =
      Real.exp (-(Real.exp (-t) * u + v) / (1 - Real.exp (-t))) := by
    rw [← Real.exp_add]; congr 1; field_simp [h1r]; ring
  dsimp [heatKernel1D, lebesgueHeatKernel1D]
  calc _ = (Real.Gamma (β + 1) / Real.Gamma (β + 1)) * (1 - Real.exp (-t))⁻¹ *
          (Real.exp (-(Real.exp (-t) / (1 - Real.exp (-t))) * (u + v)) * Real.exp (-v)) *
          ((Real.sqrt (Real.exp (-t) * u * v)) ^ (-β) * v ^ β) *
          Real.besselI β (2 * Real.sqrt (Real.exp (-t) * u * v) / (1 - Real.exp (-t))) := by ring
    _ = _ := by rw [div_self hΓ, one_mul, hexp, hsqrt, Real.exp_add]; ring

/-- Relation between the Lebesgue-measure kernel and the `μ_α`-kernel on `(0, ∞)^d × (0, ∞)^d`. -/
theorem laguerreLebesgueHeatKernel_eq_mul_laguerreDensityMulti {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {t : ℝ} (ht : 0 < t) {x y : Fin d → ℝ}
    (hx : x ∈ posOrthant d) (hy : y ∈ posOrthant d) :
    laguerreLebesgueHeatKernel α t x y =
      laguerreHeatKernel α t x y * laguerreDensityMulti α y := by
  rw [laguerreHeatKernel_eq_prod1D, laguerreDensityMulti_def, ← Finset.prod_mul_distrib,
    laguerreLebesgueHeatKernel_eq_prod1D,
    Finset.prod_congr rfl fun j _ ↦ heatKernel1D_mul_density_eq (hα j) ht
      (mem_posOrthant_iff.mp hx j) (mem_posOrthant_iff.mp hy j),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]

private lemma measurable_heatKernel1D (β : ℝ) :
    Measurable fun p : ℝ × ℝ × ℝ ↦ heatKernel1D β p.1 p.2.1 p.2.2 := by
  have hexp : Measurable fun p : ℝ × ℝ × ℝ ↦ Real.exp (-p.1) :=
    (Real.continuous_exp.comp continuous_neg).measurable.comp measurable_fst
  have hden : Measurable fun p : ℝ × ℝ × ℝ ↦ 1 - Real.exp (-p.1) := measurable_const.sub hexp
  have hsq : Measurable fun p : ℝ × ℝ × ℝ ↦ Real.sqrt (Real.exp (-p.1) * p.2.1 * p.2.2) :=
    ((hexp.mul (measurable_fst.comp measurable_snd)).mul
      (measurable_snd.comp measurable_snd)).sqrt
  have hb : Measurable fun p : ℝ × ℝ × ℝ ↦
      Real.besselI β (2 * Real.sqrt (Real.exp (-p.1) * p.2.1 * p.2.2) / (1 - Real.exp (-p.1))) :=
    Real.measurable_besselI.comp (Measurable.prodMk (f := fun _ : ℝ × ℝ × ℝ ↦ β)
      measurable_const ((measurable_const.mul hsq).div hden))
  exact (((measurable_const.div hden).mul ((hexp.div hden).neg.mul
    ((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd))).exp).mul
    (hsq.pow_const (-β))).mul hb

private lemma measurable_laguerreHeatKernel_map {d : ℕ} (α : Fin d → ℝ) {Ω : Type*}
    [MeasurableSpace Ω] {ft : Ω → ℝ} {fx fy : Ω → Fin d → ℝ}
    (ht : Measurable ft) (hx : Measurable fx) (hy : Measurable fy) :
    Measurable fun ω ↦ laguerreHeatKernel α (ft ω) (fx ω) (fy ω) := by
  simp_rw [laguerreHeatKernel_eq_prod1D]
  exact Finset.measurable_prod Finset.univ fun j _ ↦ (measurable_heatKernel1D (α j)).comp
    (ht.prodMk (((measurable_pi_apply j).comp hx).prodMk ((measurable_pi_apply j).comp hy)))

/-- Joint measurability of `laguerreHeatKernel α` in `(t, x, y)`. -/
theorem measurable_laguerreHeatKernel_prod {d : ℕ} (α : Fin d → ℝ) :
    Measurable fun p : ℝ × (Fin d → ℝ) × (Fin d → ℝ) ↦
      laguerreHeatKernel α p.1 p.2.1 p.2.2 :=
  measurable_laguerreHeatKernel_map α measurable_fst
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)

/-- Joint measurability of `laguerreHeatKernel α t` in `(x, y)`. -/
theorem measurable_laguerreHeatKernel_pair {d : ℕ} (α : Fin d → ℝ) (t : ℝ) :
    Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ laguerreHeatKernel α t p.1 p.2 :=
  measurable_laguerreHeatKernel_map α measurable_const measurable_fst measurable_snd

/-- Measurability of `y ↦ laguerreHeatKernel α t x y`. -/
@[fun_prop]
theorem measurable_laguerreHeatKernel {d : ℕ} (α : Fin d → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    Measurable (laguerreHeatKernel α t x) :=
  measurable_laguerreHeatKernel_map α measurable_const measurable_const measurable_id

private lemma measurable_lebesgueHeatKernel1D (β : ℝ) :
    Measurable fun p : ℝ × ℝ × ℝ ↦ lebesgueHeatKernel1D β p.1 p.2.1 p.2.2 := by
  have hexp : Measurable fun p : ℝ × ℝ × ℝ ↦ Real.exp (-p.1) :=
    (Real.continuous_exp.comp continuous_neg).measurable.comp measurable_fst
  have hden : Measurable fun p : ℝ × ℝ × ℝ ↦ 1 - Real.exp (-p.1) := measurable_const.sub hexp
  have hu : Measurable fun p : ℝ × ℝ × ℝ ↦ p.2.1 := measurable_fst.comp measurable_snd
  have hv : Measurable fun p : ℝ × ℝ × ℝ ↦ p.2.2 := measurable_snd.comp measurable_snd
  have hb : Measurable fun p : ℝ × ℝ × ℝ ↦
      Real.besselI β (2 * Real.sqrt (Real.exp (-p.1) * p.2.1 * p.2.2) / (1 - Real.exp (-p.1))) :=
    Real.measurable_besselI.comp (Measurable.prodMk (f := fun _ : ℝ × ℝ × ℝ ↦ β)
      measurable_const ((measurable_const.mul (((hexp.mul hu).mul hv).sqrt)).div hden))
  have he : Measurable fun p : ℝ × ℝ × ℝ ↦
      Real.exp (-(Real.exp (-p.1) * p.2.1 + p.2.2) / (1 - Real.exp (-p.1)) + β * p.1 / 2) :=
    ((((hexp.mul hu).add hv).neg.div hden).add
      ((measurable_const.mul measurable_fst).div_const 2)).exp
  exact (((hv.div hu).pow_const _).mul he).mul hb

private lemma measurable_laguerreLebesgueHeatKernel_map {d : ℕ} (α : Fin d → ℝ) {Ω : Type*}
    [MeasurableSpace Ω] {ft : Ω → ℝ} {fx fy : Ω → Fin d → ℝ}
    (ht : Measurable ft) (hx : Measurable fx) (hy : Measurable fy) :
    Measurable fun ω ↦ laguerreLebesgueHeatKernel α (ft ω) (fx ω) (fy ω) := by
  simp_rw [laguerreLebesgueHeatKernel_eq_prod1D]
  exact (((measurable_const.sub
    ((Real.continuous_exp.comp continuous_neg).measurable.comp ht)).inv).pow_const d).mul
    (Finset.measurable_prod Finset.univ fun j _ ↦ (measurable_lebesgueHeatKernel1D (α j)).comp
      (ht.prodMk (((measurable_pi_apply j).comp hx).prodMk ((measurable_pi_apply j).comp hy))))

/-- Joint measurability of `laguerreLebesgueHeatKernel α` in `(t, x, y)`. -/
theorem measurable_laguerreLebesgueHeatKernel_prod {d : ℕ} (α : Fin d → ℝ) :
    Measurable fun p : ℝ × (Fin d → ℝ) × (Fin d → ℝ) ↦
      laguerreLebesgueHeatKernel α p.1 p.2.1 p.2.2 :=
  measurable_laguerreLebesgueHeatKernel_map α measurable_fst
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)

/-- Joint measurability of `laguerreLebesgueHeatKernel α t` in `(x, y)`. -/
theorem measurable_laguerreLebesgueHeatKernel_pair {d : ℕ} (α : Fin d → ℝ) (t : ℝ) :
    Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ laguerreLebesgueHeatKernel α t p.1 p.2 :=
  measurable_laguerreLebesgueHeatKernel_map α measurable_const measurable_fst measurable_snd

/-- Measurability of `y ↦ laguerreLebesgueHeatKernel α t x y`. -/
@[fun_prop]
theorem measurable_laguerreLebesgueHeatKernel {d : ℕ} (α : Fin d → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    Measurable (laguerreLebesgueHeatKernel α t x) :=
  measurable_laguerreLebesgueHeatKernel_map α measurable_const measurable_const measurable_id

private lemma continuousAt_besselI_arg (β : ℝ) {t u v : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hv : 0 < v) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ ↦
      Real.besselI β (2 * Real.sqrt (Real.exp (-q.1) * q.2.1 * q.2.2) / (1 - Real.exp (-q.1))))
      (t, u, v) := by
  have h1r : 1 - Real.exp (-t) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).ne'
  have harg : 2 * Real.sqrt (Real.exp (-t) * u * v) / (1 - Real.exp (-t)) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero
      (Real.sqrt_pos.mpr (mul_pos (mul_pos (Real.exp_pos _) hu) hv)).ne') h1r
  have hc_exp : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ Real.exp (-q.1)) (t, u, v) :=
    (Real.continuous_exp.comp continuous_neg).continuousAt.comp continuousAt_fst
  have hc_sq : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ Real.sqrt (Real.exp (-q.1) * q.2.1 * q.2.2))
      (t, u, v) :=
    ((hc_exp.mul (continuousAt_fst.comp continuousAt_snd)).mul
      (continuousAt_snd.comp continuousAt_snd)).sqrt
  exact (Real.continuousAt_besselI (Or.inl harg)).comp (f := fun q : ℝ × ℝ × ℝ ↦
    (β, 2 * Real.sqrt (Real.exp (-q.1) * q.2.1 * q.2.2) / (1 - Real.exp (-q.1))))
    (continuousAt_const.prodMk ((continuousAt_const.mul hc_sq).div (continuousAt_const.sub hc_exp)
      h1r))

private lemma continuousOn_heatKernel1D (β : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ heatKernel1D β p.1 p.2.1 p.2.2)
      (Set.Ioi 0 ×ˢ Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  rintro ⟨t, u, v⟩ ⟨ht, hu, hv⟩
  have h1r : 1 - Real.exp (-t) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Set.mem_Ioi.mp ht)))).ne'
  have hsq_pos : 0 < Real.sqrt (Real.exp (-t) * u * v) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos (Real.exp_pos _) hu) hv)
  have hc_exp : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ Real.exp (-q.1)) (t, u, v) :=
    (Real.continuous_exp.comp continuous_neg).continuousAt.comp continuousAt_fst
  have hc_den : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ 1 - Real.exp (-q.1)) (t, u, v) :=
    continuousAt_const.sub hc_exp
  have hc_sq : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ Real.sqrt (Real.exp (-q.1) * q.2.1 * q.2.2))
      (t, u, v) :=
    ((hc_exp.mul (continuousAt_fst.comp continuousAt_snd)).mul
      (continuousAt_snd.comp continuousAt_snd)).sqrt
  have hc_e : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦
      Real.exp (-(Real.exp (-q.1) / (1 - Real.exp (-q.1))) * (q.2.1 + q.2.2))) (t, u, v) :=
    Real.continuous_exp.continuousAt.comp ((hc_exp.div hc_den h1r).neg.mul
      ((continuousAt_fst.comp continuousAt_snd).add (continuousAt_snd.comp continuousAt_snd)))
  exact ((((continuousAt_const.div hc_den h1r).mul hc_e).mul
    (hc_sq.rpow_const (Or.inl hsq_pos.ne'))).mul
    (continuousAt_besselI_arg β ht hu hv)).continuousWithinAt

private lemma continuousOn_lebesgueHeatKernel1D (β : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ lebesgueHeatKernel1D β p.1 p.2.1 p.2.2)
      (Set.Ioi 0 ×ˢ Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  rintro ⟨t, u, v⟩ ⟨ht, hu, hv⟩
  have h1r : 1 - Real.exp (-t) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Set.mem_Ioi.mp ht)))).ne'
  have hc_exp : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ Real.exp (-q.1)) (t, u, v) :=
    (Real.continuous_exp.comp continuous_neg).continuousAt.comp continuousAt_fst
  have hc_u : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1) (t, u, v) :=
    continuousAt_fst.comp continuousAt_snd
  have hc_v : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2) (t, u, v) :=
    continuousAt_snd.comp continuousAt_snd
  have hc_pow : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ (q.2.2 / q.2.1) ^ (β / 2)) (t, u, v) :=
    (hc_v.div hc_u (Set.mem_Ioi.mp hu).ne').rpow_const (Or.inl (div_pos hv hu).ne')
  have hc_e : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦
      Real.exp (-(Real.exp (-q.1) * q.2.1 + q.2.2) / (1 - Real.exp (-q.1)) + β * q.1 / 2))
      (t, u, v) :=
    Real.continuous_exp.continuousAt.comp
      (((((hc_exp.mul hc_u).add hc_v).neg.div (continuousAt_const.sub hc_exp) h1r)).add
        ((continuousAt_const.mul continuousAt_fst).div_const 2))
  exact ((hc_pow.mul hc_e).mul (continuousAt_besselI_arg β ht hu hv)).continuousWithinAt

/-- Joint continuity of `laguerreHeatKernel α` on `(0, ∞) × (0, ∞)^d × (0, ∞)^d`. -/
theorem continuousOn_laguerreHeatKernel {d : ℕ} (α : Fin d → ℝ) :
    ContinuousOn
      (fun p : ℝ × (Fin d → ℝ) × (Fin d → ℝ) ↦ laguerreHeatKernel α p.1 p.2.1 p.2.2)
      (Set.Ioi 0 ×ˢ posOrthant d ×ˢ posOrthant d) := by
  simp_rw [laguerreHeatKernel_eq_prod1D]
  refine continuousOn_finsetProd Finset.univ fun j _ ↦ (continuousOn_heatKernel1D (α j)).comp
    (f := fun p : ℝ × (Fin d → ℝ) × (Fin d → ℝ) ↦ (p.1, p.2.1 j, p.2.2 j)) (by fun_prop)
    fun _ hp ↦ ⟨hp.1, mem_posOrthant_iff.mp hp.2.1 j, mem_posOrthant_iff.mp hp.2.2 j⟩

/-- Joint continuity of `laguerreLebesgueHeatKernel α` on `(0, ∞) × (0, ∞)^d × (0, ∞)^d`. -/
theorem continuousOn_laguerreLebesgueHeatKernel {d : ℕ} (α : Fin d → ℝ) :
    ContinuousOn
      (fun p : ℝ × (Fin d → ℝ) × (Fin d → ℝ) ↦ laguerreLebesgueHeatKernel α p.1 p.2.1 p.2.2)
      (Set.Ioi 0 ×ˢ posOrthant d ×ˢ posOrthant d) := by
  simp_rw [laguerreLebesgueHeatKernel_eq_prod1D]
  have hpre : ContinuousOn
      (fun p : ℝ × (Fin d → ℝ) × (Fin d → ℝ) ↦ (1 - Real.exp (-p.1))⁻¹ ^ d)
      (Set.Ioi 0 ×ˢ posOrthant d ×ˢ posOrthant d) := by
    rintro ⟨t, x, y⟩ ⟨ht, _, _⟩
    have h1r : 1 - Real.exp (-t) ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Set.mem_Ioi.mp ht)))).ne'
    exact (((continuousAt_const.sub ((Real.continuous_exp.comp continuous_neg).continuousAt.comp
      continuousAt_fst)).inv₀ h1r).pow d).continuousWithinAt
  refine hpre.mul (continuousOn_finsetProd Finset.univ fun j _ ↦
    (continuousOn_lebesgueHeatKernel1D (α j)).comp
      (f := fun p : ℝ × (Fin d → ℝ) × (Fin d → ℝ) ↦ (p.1, p.2.1 j, p.2.2 j)) (by fun_prop)
      fun _ hp ↦ ⟨hp.1, mem_posOrthant_iff.mp hp.2.1 j, mem_posOrthant_iff.mp hp.2.2 j⟩)

/-- The Laguerre heat semigroup `T_t^α f(x) = ∫ G_t^α(x, y) f(y) dμ_α(y)` (`\label{eq1}`,
`main.tex:150`) for `t > 0`, extended by `f x` for `t ≤ 0`. -/
def laguerreHeatSemigroup {d : ℕ} (α : Fin d → ℝ) (t : ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  if t ≤ 0 then f x else ∫ y, laguerreHeatKernel α t x y * f y ∂laguerreMeasureMulti α

/-- Definitional unfolding of `laguerreHeatSemigroup`. -/
theorem laguerreHeatSemigroup_def {d : ℕ} (α : Fin d → ℝ) (t : ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    laguerreHeatSemigroup α t f x =
      if t ≤ 0 then f x else ∫ y, laguerreHeatKernel α t x y * f y ∂laguerreMeasureMulti α := by
  rfl

/-- Evaluation of `laguerreHeatSemigroup` for nonpositive times `t ≤ 0`. -/
theorem laguerreHeatSemigroup_of_nonpos {d : ℕ} (α : Fin d → ℝ) {t : ℝ} (ht : t ≤ 0)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    laguerreHeatSemigroup α t f x = f x := by
  rw [laguerreHeatSemigroup_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht))]

/-- `T_0^α f = f`. -/
@[simp]
theorem laguerreHeatSemigroup_zero {d : ℕ} (α : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    laguerreHeatSemigroup α 0 f x = f x :=
  laguerreHeatSemigroup_of_nonpos α le_rfl f x

/-- Scalar linearity of `laguerreHeatSemigroup`. -/
theorem laguerreHeatSemigroup_const_mul {d : ℕ} (α : Fin d → ℝ) (t c : ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    laguerreHeatSemigroup α t (fun y ↦ c * f y) x = c * laguerreHeatSemigroup α t f x := by
  rw [laguerreHeatSemigroup_def, laguerreHeatSemigroup_def]; split_ifs
  · rfl
  · simp_rw [← mul_assoc, mul_comm _ c, mul_assoc]; exact integral_const_mul c _

/-- Lebesgue-measure representation of `T_t^α f(x)` (`\label{eq5}`, `main.tex:241-242`). -/
theorem laguerreHeatSemigroup_eq_setIntegral_posOrthant {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {t : ℝ} (ht : 0 < t) (f : (Fin d → ℝ) → ℝ)
    {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    laguerreHeatSemigroup α t f x =
      ∫ y in posOrthant d, laguerreLebesgueHeatKernel α t x y * f y := by
  rw [laguerreHeatSemigroup_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (ht.not_ge h)),
    integral_laguerreMeasureMulti_eq_setIntegral hα]
  refine setIntegral_congr_fun (measurableSet_posOrthant d) fun y hy ↦ ?_
  rw [smul_eq_mul, laguerreLebesgueHeatKernel_eq_mul_laguerreDensityMulti hα ht hx hy]; ring

/-! ### 2. Normalization, Kernel Bounds, `L^∞` Contraction, and Continuity -/

private lemma lebesgueHeatKernel1D_hasSum_gammaPDF {β t u v : ℝ} (ht : 0 < t)
    (hu : 0 < u) (hv : 0 < v) :
    HasSum
      (fun m : ℕ ↦
        (Real.exp (-(Real.exp (-t) * u / (1 - Real.exp (-t)))) *
            (Real.exp (-t) * u / (1 - Real.exp (-t))) ^ m / (m ! : ℝ)) *
          ProbabilityTheory.gammaPDFReal ((m : ℝ) + β + 1) (1 - Real.exp (-t))⁻¹ v)
      ((1 - Real.exp (-t))⁻¹ * lebesgueHeatKernel1D β t u v) := by
  dsimp [lebesgueHeatKernel1D]
  set r : ℝ := Real.exp (-t)
  set a : ℝ := r * u / (1 - r)
  have hr : 0 < r := Real.exp_pos (-t)
  have h1r : 0 < 1 - r := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have hpref := (Real.hasSum_besselI β (2 * Real.sqrt (r * u * v) / (1 - r))).mul_left
    ((1 - r)⁻¹ * ((v / u) ^ (β / 2) * Real.exp (-(r * u + v) / (1 - r) + β * t / 2)))
  rw [mul_assoc (1 - r)⁻¹] at hpref
  refine hpref.congr_fun fun m ↦ Eq.symm ?_
  have harg : (2 * Real.sqrt (r * u * v) / (1 - r) / 2) ^ (2 * (m : ℝ) + β) =
      (r ^ m * u ^ m * v ^ m) * (r ^ (β / 2) * u ^ (β / 2) * v ^ (β / 2)) *
        (1 - r)⁻¹ ^ m * (1 - r)⁻¹ ^ ((m : ℝ) + β) := by
    rw [show 2 * Real.sqrt (r * u * v) / (1 - r) / 2 = Real.sqrt (r * u * v) * (1 - r)⁻¹ by ring,
      Real.mul_rpow (Real.sqrt_nonneg _) (inv_nonneg.mpr h1r.le), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity : 0 ≤ r * u * v),
      show (1 / 2 : ℝ) * (2 * (m : ℝ) + β) = (m : ℝ) + β / 2 by ring,
      Real.rpow_add (by positivity : 0 < r * u * v), Real.rpow_natCast, mul_pow, mul_pow,
      Real.mul_rpow (mul_pos hr hu).le hv.le, Real.mul_rpow hr.le hu.le,
      show 2 * (m : ℝ) + β = (m : ℝ) + ((m : ℝ) + β) by ring,
      Real.rpow_add (inv_pos.mpr h1r), Real.rpow_natCast]; ring
  have hexp_r : Real.exp (β * t / 2) * r ^ (β / 2) = 1 := by
    dsimp [r]; rw [Real.rpow_def_of_pos (Real.exp_pos (-t)), Real.log_exp, ← Real.exp_add,
      show β * t / 2 + -t * (β / 2) = 0 by ring, Real.exp_zero]
  have hvu : (v / u) ^ (β / 2) * (u ^ (β / 2) * v ^ (β / 2)) = v ^ β := by
    rw [Real.div_rpow hv.le hu.le, div_eq_mul_inv, mul_assoc (v ^ (β / 2)),
      ← mul_assoc (u ^ (β / 2))⁻¹, inv_mul_cancel₀ (Real.rpow_pos_of_pos hu _).ne',
      one_mul, ← Real.rpow_add hv, add_halves]
  have hexp_s : Real.exp (-(r * u + v) / (1 - r) + β * t / 2) =
      Real.exp (-a) * Real.exp (-((1 - r)⁻¹ * v)) * Real.exp (β * t / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [a]; field_simp [h1r.ne']; ring
  have hpdf : ProbabilityTheory.gammaPDFReal ((m : ℝ) + β + 1) (1 - r)⁻¹ v =
      (1 - r)⁻¹ * (1 - r)⁻¹ ^ ((m : ℝ) + β) / Real.Gamma ((m : ℝ) + β + 1) *
        (v ^ (m : ℕ) * v ^ β) * Real.exp (-((1 - r)⁻¹ * v)) := by
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hv.le,
      show ((m : ℝ) + β + 1) - 1 = (m : ℝ) + β by ring, Real.rpow_add (inv_pos.mpr h1r),
      Real.rpow_one, Real.rpow_add hv, Real.rpow_natCast]; ring
  calc _ = (Real.exp (-a) * a ^ m / (m ! : ℝ)) * ((1 - r)⁻¹ * (1 - r)⁻¹ ^ ((m : ℝ) + β) /
          Real.Gamma ((m : ℝ) + β + 1) * (v ^ m * ((v / u) ^ (β / 2) *
          (u ^ (β / 2) * v ^ (β / 2)))) * Real.exp (-((1 - r)⁻¹ * v))) *
          (Real.exp (β * t / 2) * r ^ (β / 2)) := by
        rw [harg, hexp_s, show a ^ m = (r ^ m * u ^ m) * (1 - r)⁻¹ ^ m by
          dsimp [a]; rw [div_eq_mul_inv, mul_pow, mul_pow]]; ring
    _ = _ := by rw [hvu, hexp_r, hpdf, mul_one]

private lemma integrable_heatKernel1D {β t u : ℝ} (hβ : -1 < β) (ht : 0 < t) (hu : 0 < u) :
    Integrable (heatKernel1D β t u) (gammaMeasure (β + 1) 1) ∧
      ∫ v, heatKernel1D β t u v ∂gammaMeasure (β + 1) 1 = 1 := by
  set r : ℝ := Real.exp (-t)
  set a : ℝ := r * u / (1 - r)
  have h1r : 0 < 1 - r := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  let c : ℕ → ℝ := fun m ↦ Real.exp (-a) * a ^ m / (m ! : ℝ)
  let g : ℕ → ℝ → ℝ := fun m v ↦
    c m * ProbabilityTheory.gammaPDFReal ((m : ℝ) + β + 1) (1 - r)⁻¹ v
  have hc_nn (m : ℕ) : 0 ≤ c m := by dsimp [c]; positivity
  have hc_sum : HasSum c 1 := by
    have hmul := (by rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp a :
      HasSum (fun m : ℕ ↦ a ^ m / (m ! : ℝ)) (Real.exp a)).mul_left (Real.exp (-a))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    exact hmul.congr_fun fun m ↦ by dsimp [c]; ring
  have hg_lint (m : ℕ) :
      ∫⁻ v in Set.Ioi (0 : ℝ), ENNReal.ofReal (g m v) = ENNReal.ofReal (c m) := by
    have hm_pos : 0 < (m : ℝ) + β + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    simp_rw [show ∀ v, ENNReal.ofReal (g m v) = ENNReal.ofReal (c m) *
      ProbabilityTheory.gammaPDF ((m : ℝ) + β + 1) (1 - r)⁻¹ v from fun v ↦ by
      dsimp [g]; rw [ENNReal.ofReal_mul (hc_nn m), ProbabilityTheory.gammaPDF]]
    rw [lintegral_const_mul _ (TauCeti.Probability.measurable_gammaPDF _ _)]
    have hsplit := lintegral_add_compl (s := Set.Ioi (0 : ℝ)) (μ := volume)
      (fun v ↦ ProbabilityTheory.gammaPDF ((m : ℝ) + β + 1) (1 - r)⁻¹ v) measurableSet_Ioi
    rw [Set.compl_Ioi, setLIntegral_congr Iio_ae_eq_Iic.symm,
      ProbabilityTheory.lintegral_gammaPDF_of_nonpos le_rfl, add_zero] at hsplit
    rw [hsplit, ProbabilityTheory.lintegral_gammaPDF_eq_one hm_pos (inv_pos.mpr h1r), mul_one]
  have hlint_one :
      ∫⁻ v in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 - r)⁻¹ * lebesgueHeatKernel1D β t u v) = 1 := by
    have hker_eq : ∀ v ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 - r)⁻¹ * lebesgueHeatKernel1D β t u v)
        = ∑' m : ℕ, ENNReal.ofReal (g m v) := fun v hv ↦ by
      have hsum := lebesgueHeatKernel1D_hasSum_gammaPDF (β := β) ht hu (Set.mem_Ioi.mp hv)
      rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (hc_nn m)
        (ProbabilityTheory.gammaPDFReal_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
          (inv_pos.mpr h1r) v)) hsum.summable]
    rw [setLIntegral_congr_fun measurableSet_Ioi hker_eq, lintegral_tsum fun m ↦
        ((ProbabilityTheory.measurable_gammaPDFReal _ _).const_mul
          (c m)).ennreal_ofReal.aemeasurable,
      tsum_congr hg_lint, ← ENNReal.ofReal_tsum_of_nonneg hc_nn hc_sum.summable,
      hc_sum.tsum_eq, ENNReal.ofReal_one]
  have hmeas_le : Measurable (fun v ↦ (1 - r)⁻¹ * lebesgueHeatKernel1D β t u v) :=
    ((measurable_lebesgueHeatKernel1D β).comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))).const_mul _
  have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)]
      fun v ↦ (1 - r)⁻¹ * lebesgueHeatKernel1D β t u v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    have hI := Real.besselI_pos hβ
      (by positivity : 0 < 2 * Real.sqrt (Real.exp (-t) * u * v) / (1 - Real.exp (-t)))
    dsimp [lebesgueHeatKernel1D]; positivity
  have hint_le : IntegrableOn (fun v ↦ (1 - r)⁻¹ * lebesgueHeatKernel1D β t u v) (Set.Ioi 0) :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas_le.aestronglyMeasurable hnn_ae).mp
      (by rw [hlint_one]; exact ENNReal.one_ne_top)
  have hβ1 : 0 < β + 1 := by linarith
  have hmatch : Set.EqOn
      (fun v ↦ (1 ^ (β + 1) / Real.Gamma (β + 1) * v ^ ((β + 1) - 1) * Real.exp (-(1 * v))) •
        heatKernel1D β t u v)
      (fun v ↦ (1 - r)⁻¹ * lebesgueHeatKernel1D β t u v) (Set.Ioi 0) := fun v hv ↦ by
    simp only [Real.one_rpow, one_div, add_sub_cancel_right, one_mul, smul_eq_mul]
    rw [mul_comm, show (Real.Gamma (β + 1))⁻¹ * v ^ β * Real.exp (-v) =
      v ^ β * Real.exp (-v) / Real.Gamma (β + 1) by ring]
    exact heatKernel1D_mul_density_eq hβ ht hu hv
  refine ⟨(TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi hβ1 one_pos _).mpr
      (hint_le.congr_fun (fun v hv ↦ (hmatch hv).symm) measurableSet_Ioi), ?_⟩
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hβ1 one_pos,
    setIntegral_congr_fun measurableSet_Ioi hmatch]
  exact ENNReal.ofReal_eq_one.mp ((ofReal_integral_eq_lintegral_ofReal hint_le hnn_ae).trans
    hlint_one)

/-- Integrability of `y ↦ laguerreHeatKernel α t x y` under `laguerreMeasureMulti α`. -/
theorem integrable_laguerreHeatKernel {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t : ℝ} (ht : 0 < t) {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    Integrable (laguerreHeatKernel α t x) (laguerreMeasureMulti α) := by
  have _ (i : Fin d) : SigmaFinite (gammaMeasure (α i + 1) 1) := inferInstance
  rw [laguerreMeasureMulti_def, show laguerreHeatKernel α t x =
      fun y ↦ ∏ i : Fin d, heatKernel1D (α i) t (x i) (y i) from rfl]
  exact Integrable.fin_nat_prod (𝕜 := ℝ) (E := fun _ ↦ ℝ)
    (μ := fun i ↦ gammaMeasure (α i + 1) 1) (f := fun i v ↦ heatKernel1D (α i) t (x i) v)
    fun i ↦ (integrable_heatKernel1D (hα i) ht (mem_posOrthant_iff.mp hx i)).1

/-- Normalization of the Laguerre heat kernel (`T_t^α 1 = 1`):
`∫ y, laguerreHeatKernel α t x y ∂laguerreMeasureMulti α = 1`. -/
theorem integral_laguerreHeatKernel_eq_one {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t : ℝ} (ht : 0 < t) {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    ∫ y, laguerreHeatKernel α t x y ∂laguerreMeasureMulti α = 1 := by
  have _ (i : Fin d) : SigmaFinite (gammaMeasure (α i + 1) 1) := inferInstance
  rw [laguerreMeasureMulti_def, show laguerreHeatKernel α t x =
      fun y ↦ ∏ i : Fin d, heatKernel1D (α i) t (x i) (y i) from rfl,
    integral_fin_nat_prod_eq_prod (E := fun _ ↦ ℝ) (μ := fun i ↦ gammaMeasure (α i + 1) 1)
      (fun i v ↦ heatKernel1D (α i) t (x i) v)]
  exact Finset.prod_eq_one fun i _ ↦
    (integrable_heatKernel1D (hα i) ht (mem_posOrthant_iff.mp hx i)).2

/-- Integrability of `laguerreLebesgueHeatKernel α t x` on `posOrthant d`. -/
theorem integrableOn_laguerreLebesgueHeatKernel {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t : ℝ} (ht : 0 < t) {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    IntegrableOn (laguerreLebesgueHeatKernel α t x) (posOrthant d) := by
  refine ((integrable_laguerreMeasureMulti_iff hα).mp
    (integrable_laguerreHeatKernel hα ht hx)).congr_fun (fun y hy ↦ ?_) (measurableSet_posOrthant d)
  dsimp only
  rw [smul_eq_mul, mul_comm, laguerreLebesgueHeatKernel_eq_mul_laguerreDensityMulti hα ht hx hy]

/-- Normalization of `laguerreLebesgueHeatKernel α t x` on `(0, ∞)^d`. -/
theorem integral_laguerreLebesgueHeatKernel_eq_one {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t : ℝ} (ht : 0 < t) {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    ∫ y in posOrthant d, laguerreLebesgueHeatKernel α t x y = 1 := by
  rw [← integral_laguerreHeatKernel_eq_one hα ht hx,
    integral_laguerreMeasureMulti_eq_setIntegral hα]
  refine setIntegral_congr_fun (measurableSet_posOrthant d) fun y hy ↦ ?_
  rw [smul_eq_mul, mul_comm, laguerreLebesgueHeatKernel_eq_mul_laguerreDensityMulti hα ht hx hy]

private lemma Gamma_add_nat_add_one_ge_factorial_pred {ν : ℝ} (hν : -1 < ν) {j : ℕ} (hj : 1 ≤ j) :
    Real.Gamma (ν + 2) * ((j - 1)! : ℝ) ≤ Real.Gamma ((j : ℝ) + ν + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj; clear hj
  induction m with
  | zero => simp [show (1 : ℝ) + ν + 1 = ν + 2 by ring]
  | succ m ih =>
    rw [show ((m + 1 + 1 : ℕ) : ℝ) + ν + 1 = (((m + 1 : ℕ) : ℝ) + ν + 1) + 1 by push_cast; ring,
      Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) (m + 1)]),
      show ((m + 1 + 1 - 1)! : ℝ) = ((m + 1 : ℕ) : ℝ) * ((m + 1 - 1)! : ℝ) by
        rw [show m + 1 + 1 - 1 = (m + 1 - 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
          show m + 1 - 1 + 1 = m + 1 by omega],
      ← mul_assoc, mul_comm (Real.Gamma (ν + 2)), mul_assoc]
    exact mul_le_mul (by linarith) ih
      (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Nat.cast_nonneg _))
      (by linarith [Nat.cast_nonneg (α := ℝ) (m + 1)])

private lemma two_mul_factorial_le_four_pow_mul_sq (j : ℕ) :
    ((2 * j)! : ℝ) ≤ (4 : ℝ) ^ j * (j ! : ℝ) ^ 2 := by
  have hch1 := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ 2 * j)
  rw [show 2 * j - j = j by omega] at hch1
  have hch2 : (2 * j).choose j ≤ 4 ^ j := by
    rw [show 4 ^ j = 2 ^ (2 * j) by rw [pow_mul]; norm_num, ← Nat.sum_range_choose]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  exact_mod_cast (by rw [← hch1, sq, mul_assoc]; exact Nat.mul_le_mul_right _ hch2 :
    (2 * j)! ≤ 4 ^ j * j ! ^ 2)

private lemma besselI_le_rpow_mul_one_add_mul_exp {ν : ℝ} (hν : -1 < ν) :
    ∃ C > 0, ∀ z > 0, Real.besselI ν z ≤ C * (z / 2) ^ ν * (1 + z) * Real.exp z := by
  have hΓ1 : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ2 : 0 < Real.Gamma (ν + 2) := Real.Gamma_pos_of_pos (by linarith)
  let C : ℝ := max (Real.Gamma (ν + 1))⁻¹ (Real.Gamma (ν + 2))⁻¹
  refine ⟨C, lt_max_of_lt_left (inv_pos.mpr hΓ1), fun z hz ↦ ?_⟩
  have hs := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_besselI ν z)
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add, Nat.factorial_zero,
    Nat.cast_one, one_mul] at hs
  have hterm_le (m : ℕ) :
      (z / 2) ^ (2 * ((m + 1 : ℕ) : ℝ) + ν) /
          (((m + 1)! : ℝ) * Real.Gamma ((m + 1 : ℕ) + ν + 1)) ≤
        (Real.Gamma (ν + 2))⁻¹ * (z / 2) ^ ν * z * (z ^ (2 * m + 1) / ((2 * m + 1)! : ℝ)) := by
    have hpow : (z / 2) ^ (2 * ((m + 1 : ℕ) : ℝ) + ν) =
        (z / 2) ^ ν * (z * z ^ (2 * m + 1)) / (4 : ℝ) ^ (m + 1) := by
      rw [add_comm, Real.rpow_add (half_pos hz),
        show 2 * ((m + 1 : ℕ) : ℝ) = ((2 * (m + 1) : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, div_pow, pow_mul (2 : ℝ), show (2 : ℝ) ^ 2 = 4 by norm_num,
        show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ']; ring
    have hΓm : Real.Gamma (ν + 2) * (m ! : ℝ) ≤ Real.Gamma (((m + 1 : ℕ) : ℝ) + ν + 1) := by
      simpa [Nat.add_sub_cancel] using
        Gamma_add_nat_add_one_ge_factorial_pred hν (Nat.succ_le_succ m.zero_le)
    have h2m : ((2 * m + 1)! : ℝ) ≤ (4 : ℝ) ^ (m + 1) * ((m + 1)! : ℝ) * (m ! : ℝ) := by
      have hsq := two_mul_factorial_le_four_pow_mul_sq (m + 1)
      rw [show ((2 * (m + 1))! : ℝ) = (2 * ((m + 1 : ℕ) : ℝ)) * ((2 * m + 1)! : ℝ) by
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring,
        show (((m + 1)! : ℝ) ^ 2) = ((m + 1 : ℕ) : ℝ) * (m ! : ℝ) * ((m + 1)! : ℝ) by
          rw [sq]; nth_rw 1 [Nat.factorial_succ]; push_cast; ring] at hsq
      nlinarith [(Nat.cast_pos.mpr (Nat.succ_pos m) : (0 : ℝ) < (m + 1 : ℕ))]
    have hden : Real.Gamma (ν + 2) * ((2 * m + 1)! : ℝ) ≤
        (4 : ℝ) ^ (m + 1) * (((m + 1)! : ℝ) * Real.Gamma (((m + 1 : ℕ) : ℝ) + ν + 1)) := by
      calc _ ≤ Real.Gamma (ν + 2) * ((4 : ℝ) ^ (m + 1) * ((m + 1)! : ℝ) * (m ! : ℝ)) := by gcongr
        _ = (4 : ℝ) ^ (m + 1) * (((m + 1)! : ℝ) * (Real.Gamma (ν + 2) * (m ! : ℝ))) := by ring
        _ ≤ _ := by gcongr
    rw [hpow, div_div]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq
      (by rw [div_eq_mul_inv, mul_inv]; ring)
  have hexp_sum : HasSum (fun k : ℕ ↦ z ^ k / (k ! : ℝ)) (Real.exp z) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp z
  have hodd_sum : Summable (fun m : ℕ ↦ z ^ (2 * m + 1) / ((2 * m + 1)! : ℝ)) :=
    hexp_sum.summable.comp_injective fun a b hab ↦ by omega
  have hodd_le : ∑' m : ℕ, z ^ (2 * m + 1) / ((2 * m + 1)! : ℝ) ≤ Real.exp z :=
    hexp_sum.tsum_eq ▸ Summable.tsum_le_tsum_of_inj (fun m ↦ 2 * m + 1)
      (fun _ _ h ↦ by dsimp at h; omega) (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl)
      hodd_sum hexp_sum.summable
  have htail : Real.besselI ν z - (z / 2) ^ ν / Real.Gamma (ν + 1) ≤
      C * (z / 2) ^ ν * z * Real.exp z :=
    (hasSum_le hterm_le hs (hodd_sum.hasSum.mul_left _)).trans (by
      have := le_max_right (Real.Gamma (ν + 1))⁻¹ (Real.Gamma (ν + 2))⁻¹; gcongr)
  have h0 : (z / 2) ^ ν / Real.Gamma (ν + 1) ≤ C * (z / 2) ^ ν * Real.exp z := by
    have := Real.one_le_exp hz.le
    have := le_max_left (Real.Gamma (ν + 1))⁻¹ (Real.Gamma (ν + 2))⁻¹
    calc (z / 2) ^ ν / Real.Gamma (ν + 1)
        = (Real.Gamma (ν + 1))⁻¹ * (z / 2) ^ ν * 1 := by ring
      _ ≤ C * (z / 2) ^ ν * Real.exp z := by gcongr
  linarith

private lemma heatKernel1D_le_const {β t u : ℝ} (hβ : -1 < β) (ht : 0 < t) (hu : 0 < u) :
    ∃ M > 0, ∀ v > 0, heatKernel1D β t u v ≤ M := by
  obtain ⟨C, hC, hbd⟩ := besselI_le_rpow_mul_one_add_mul_exp hβ
  set r : ℝ := Real.exp (-t)
  have hr : 0 < r := Real.exp_pos (-t)
  have h1r : 0 < 1 - r := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have hΓ : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
  let c : ℝ := r / (2 * (1 - r))
  let B : ℝ := 2 * Real.sqrt (r * u) / (1 - r)
  let M : ℝ := Real.Gamma (β + 1) / (1 - r) * C * (1 - r) ^ (-β) *
    Real.exp (2 * u / (1 - r)) * (1 + B + B * c⁻¹)
  refine ⟨M, by positivity, fun v hv ↦ ?_⟩
  let z : ℝ := 2 * Real.sqrt (r * u * v) / (1 - r)
  have hI := hbd z (by positivity)
  have hsq : (Real.sqrt (r * u * v)) ^ (-β) * (z / 2) ^ β = (1 - r) ^ (-β) := by
    rw [show z / 2 = Real.sqrt (r * u * v) / (1 - r) by dsimp [z]; ring,
      Real.div_rpow (Real.sqrt_nonneg _) h1r.le, div_eq_mul_inv, ← Real.rpow_neg h1r.le,
      ← mul_assoc, ← Real.rpow_add (Real.sqrt_pos.mpr (by positivity)), neg_add_cancel,
      Real.rpow_zero, one_mul]
  have hamgm : -(r / (1 - r)) * (u + v) + z ≤ 2 * u / (1 - r) - c * v := by
    have hsq_nn := sq_nonneg (Real.sqrt (r * v / 2) - Real.sqrt (2 * u))
    have hprod : Real.sqrt (r * v / 2) * Real.sqrt (2 * u) = Real.sqrt (r * u * v) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    have hnum : -(r * (u + v)) + 2 * Real.sqrt (r * u * v) ≤ 2 * u - r / 2 * v := by
      rw [mul_add]; nlinarith [Real.sq_sqrt (by positivity : 0 ≤ r * v / 2),
        Real.sq_sqrt (by positivity : 0 ≤ 2 * u), (mul_pos hr hu).le]
    rw [show -(r / (1 - r)) * (u + v) + z = (-(r * (u + v)) + 2 * Real.sqrt (r * u * v)) / (1 - r)
        by dsimp [z]; ring,
      show 2 * u / (1 - r) - c * v = (2 * u - r / 2 * v) / (1 - r) by
        dsimp [c]; field_simp [h1r.ne']]
    exact div_le_div_of_nonneg_right hnum h1r.le
  have hexp_bd : Real.exp (-(r / (1 - r)) * (u + v)) * ((1 + z) * Real.exp z) ≤
      Real.exp (2 * u / (1 - r)) * (1 + B + B * c⁻¹) := by
    have hc : 0 < c := by positivity
    have hexp1 : Real.exp (-(c * v)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hexp2 : v * Real.exp (-(c * v)) ≤ c⁻¹ := by
      have hcv : c * v ≤ Real.exp (c * v) := by linarith [Real.add_one_le_exp (c * v)]
      calc _ = c⁻¹ * (c * v * Real.exp (-(c * v))) := by field_simp [hc.ne']
        _ ≤ c⁻¹ * (Real.exp (c * v) * Real.exp (-(c * v))) := by gcongr
        _ = c⁻¹ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hsqrt_le : Real.sqrt v ≤ 1 + v := by
      nlinarith [sq_nonneg (Real.sqrt v - 1), Real.sq_sqrt hv.le, Real.sqrt_nonneg v]
    have hrv : Real.sqrt v * Real.exp (-(c * v)) ≤ 1 + c⁻¹ := by
      have h1 := mul_le_mul_of_nonneg_right hsqrt_le (Real.exp_pos (-(c * v))).le; linarith
    have h1z_le : (1 + z) * Real.exp (-(c * v)) ≤ 1 + B + B * c⁻¹ := by
      rw [show z = B * Real.sqrt v by dsimp [z, B]; rw [Real.sqrt_mul (mul_pos hr hu).le]; ring,
        add_mul, one_mul, mul_assoc B]
      have hB := mul_le_mul_of_nonneg_left hrv (by positivity : 0 ≤ B); linarith
    calc _ = (1 + z) * Real.exp (-(r / (1 - r)) * (u + v) + z) := by rw [Real.exp_add]; ring
      _ ≤ (1 + z) * Real.exp (2 * u / (1 - r) - c * v) := by gcongr
      _ = Real.exp (2 * u / (1 - r)) * ((1 + z) * Real.exp (-(c * v))) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ _ := by gcongr
  dsimp [heatKernel1D, M]
  calc _ ≤ Real.Gamma (β + 1) / (1 - r) * Real.exp (-(r / (1 - r)) * (u + v)) *
          (Real.sqrt (r * u * v)) ^ (-β) * (C * (z / 2) ^ β * (1 + z) * Real.exp z) := by gcongr
    _ = Real.Gamma (β + 1) / (1 - r) * C * ((Real.sqrt (r * u * v)) ^ (-β) * (z / 2) ^ β) *
          (Real.exp (-(r / (1 - r)) * (u + v)) * ((1 + z) * Real.exp z)) := by ring
    _ ≤ Real.Gamma (β + 1) / (1 - r) * C * (1 - r) ^ (-β) *
          (Real.exp (2 * u / (1 - r)) * (1 + B + B * c⁻¹)) := by rw [hsq]; gcongr
    _ = _ := by ring

/-- Pointwise `L^∞` upper bound on `y ↦ laguerreHeatKernel α t x y` over `(0, ∞)^d`. -/
theorem exists_bound_laguerreHeatKernel {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t : ℝ} (ht : 0 < t) {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    ∃ M > 0, ∀ y ∈ posOrthant d, laguerreHeatKernel α t x y ≤ M := by
  choose M hMpos hMbd using fun j : Fin d ↦
    heatKernel1D_le_const (hα j) ht (mem_posOrthant_iff.mp hx j)
  refine ⟨∏ j : Fin d, M j, Finset.prod_pos fun j _ ↦ hMpos j, fun y hy ↦ ?_⟩
  rw [laguerreHeatKernel_eq_prod1D]
  exact Finset.prod_le_prod₀ (fun j _ ↦ heatKernel1D_nonneg (hα j) ht (x j) (y j))
    fun j _ ↦ hMbd j (y j) (mem_posOrthant_iff.mp hy j)

/-- Integrability of `y ↦ laguerreHeatKernel α t x y * f y` for any `μ_α`-integrable `f`. -/
theorem integrable_laguerreHeatKernel_mul {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t : ℝ} (ht : 0 < t) {x : Fin d → ℝ} (hx : x ∈ posOrthant d)
    {f : (Fin d → ℝ) → ℝ} (hf : Integrable f (laguerreMeasureMulti α)) :
    Integrable (fun y ↦ laguerreHeatKernel α t x y * f y) (laguerreMeasureMulti α) := by
  obtain ⟨M, _, hM⟩ := exists_bound_laguerreHeatKernel hα ht hx
  refine (hf.abs.const_mul M).mono'
    ((measurable_laguerreHeatKernel α t x).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_mem_posOrthant_laguerreMeasureMulti α] with y hy
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (laguerreHeatKernel_nonneg hα ht x y)]
  exact mul_le_mul_of_nonneg_right (hM y hy) (abs_nonneg (f y))

private lemma inv_one_sub_exp_neg_le {s : ℝ} (hs : 0 < s) :
    (1 - Real.exp (-s))⁻¹ ≤ 1 + s⁻¹ := by
  have hexp : Real.exp (-s) ≤ (1 + s)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp s])
  have hle : s / (1 + s) ≤ 1 - Real.exp (-s) := by
    have : s / (1 + s) = 1 - (1 + s)⁻¹ := by field_simp [(by linarith : 1 + s ≠ 0)]; ring
    linarith
  exact (inv_anti₀ (by positivity) hle).trans_eq (by field_simp [hs.ne']; ring)

private lemma lebesgueHeatKernel1D_le_poly {β u v : ℝ} (hβ : -1 < β) (hu : 0 < u) (hv : 0 < v) :
    ∃ C > 0, ∃ K : ℕ, ∀ s > 0, lebesgueHeatKernel1D β s u v ≤ C * (1 + s⁻¹) ^ K := by
  obtain ⟨C1, hC1, hbd⟩ := besselI_le_rpow_mul_one_add_mul_exp hβ
  let K : ℕ := Nat.ceil (max 0 β) + 1
  let C : ℝ := (v / u) ^ (β / 2) * C1 * (Real.sqrt (u * v)) ^ β * (1 + 2 * Real.sqrt (u * v))
  refine ⟨C, by positivity, K, fun s hs ↦ ?_⟩
  set r : ℝ := Real.exp (-s)
  have hr : 0 < r := Real.exp_pos (-s)
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
  have h1r_lt : 1 - r < 1 := sub_lt_self 1 hr
  have hinv_le : (1 - r)⁻¹ ≤ 1 + s⁻¹ := inv_one_sub_exp_neg_le hs
  have h1s_ge : 1 ≤ 1 + s⁻¹ := le_add_of_nonneg_right (inv_nonneg.mpr hs.le)
  set z : ℝ := 2 * Real.sqrt (r * u * v) / (1 - r)
  have hI := hbd z (by positivity)
  have hpow_z : Real.exp (β * s / 2) * (z / 2) ^ β =
      (Real.sqrt (u * v)) ^ β * (1 - r) ^ (-β) := by
    have hz2 : z / 2 = Real.exp (-s / 2) * Real.sqrt (u * v) / (1 - r) := by
      dsimp [z, r]
      rw [div_div, mul_comm (1 - Real.exp (-s)) 2, mul_div_mul_left _ _ two_ne_zero, mul_assoc,
        Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_eq_rpow, ← Real.exp_mul,
        show (-s) * (1 / 2 : ℝ) = -s / 2 by ring]
    rw [hz2, Real.div_rpow (by positivity) h1r_pos.le,
      Real.mul_rpow (Real.exp_pos _).le (Real.sqrt_nonneg _), ← Real.exp_mul,
      div_eq_mul_inv _ ((1 - r) ^ β), ← Real.rpow_neg h1r_pos.le,
      ← mul_assoc (Real.exp (β * s / 2)), ← mul_assoc (Real.exp (β * s / 2)), ← Real.exp_add,
      show β * s / 2 + -s / 2 * β = 0 by ring, Real.exp_zero, one_mul]
  have hexp_le : Real.exp (-(r * u + v) / (1 - r)) * Real.exp z ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    have hsq := sq_nonneg (Real.sqrt (r * u) - Real.sqrt v)
    rw [sub_sq, Real.sq_sqrt (mul_pos hr hu).le, Real.sq_sqrt hv.le, mul_assoc 2,
      ← Real.sqrt_mul (mul_pos hr hu).le v] at hsq
    rw [show -(r * u + v) / (1 - r) + z = (-(r * u + v) + 2 * Real.sqrt (r * u * v)) / (1 - r)
      by dsimp [z]; ring]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) h1r_pos.le
  have h1r_pow : (1 - r) ^ (-β) ≤ (1 + s⁻¹) ^ Nat.ceil (max 0 β) := by
    rcases le_total β 0 with hneg | hpos
    · exact (Real.rpow_le_one h1r_pos.le h1r_lt.le (by linarith)).trans (one_le_pow₀ h1s_ge)
    · rw [Real.rpow_neg h1r_pos.le, ← Real.inv_rpow h1r_pos.le]
      exact ((Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ h1r_pos).mpr h1r_lt.le)
        ((le_max_right 0 β).trans (Nat.le_ceil _))).trans_eq (Real.rpow_natCast _ _)).trans
        (pow_le_pow_left₀ (inv_nonneg.mpr h1r_pos.le) hinv_le _)
  have hz_bd : 1 + z ≤ (1 + 2 * Real.sqrt (u * v)) * (1 + s⁻¹) := by
    have hsq_le : Real.sqrt (r * u * v) ≤ Real.sqrt (u * v) :=
      Real.sqrt_le_sqrt (by rw [mul_assoc]; exact mul_le_of_le_one_left (mul_pos hu hv).le hr1)
    rw [show 1 + z = 1 + 2 * Real.sqrt (r * u * v) * (1 - r)⁻¹ by dsimp [z]; ring,
      show (1 + 2 * Real.sqrt (u * v)) * (1 + s⁻¹) =
        1 * (1 + s⁻¹) + 2 * Real.sqrt (u * v) * (1 + s⁻¹) by ring]
    gcongr; simpa using h1s_ge
  dsimp [lebesgueHeatKernel1D]; rw [Real.exp_add]
  calc _ ≤ (v / u) ^ (β / 2) * (Real.exp (-(r * u + v) / (1 - r)) * Real.exp (β * s / 2)) *
          (C1 * (z / 2) ^ β * (1 + z) * Real.exp z) := by gcongr
    _ = (v / u) ^ (β / 2) * C1 * (Real.exp (β * s / 2) * (z / 2) ^ β) * (1 + z) *
          (Real.exp (-(r * u + v) / (1 - r)) * Real.exp z) := by ring
    _ ≤ (v / u) ^ (β / 2) * C1 * ((Real.sqrt (u * v)) ^ β * (1 + s⁻¹) ^ Nat.ceil (max 0 β)) *
          ((1 + 2 * Real.sqrt (u * v)) * (1 + s⁻¹)) * 1 := by rw [hpow_z]; gcongr
    _ = C * (1 + s⁻¹) ^ K := by dsimp [C, K]; rw [pow_succ]; ring

/-- Polynomial-in-`1/s` pointwise bound on `laguerreLebesgueHeatKernel α s x y` for `s > 0` and
fixed `x, y ∈ posOrthant d`. -/
theorem exists_bound_laguerreLebesgueHeatKernel {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {x y : Fin d → ℝ} (hx : x ∈ posOrthant d) (hy : y ∈ posOrthant d) :
    ∃ C > 0, ∃ N : ℕ, ∀ s > 0, laguerreLebesgueHeatKernel α s x y ≤ C * (1 + s⁻¹ ^ N) := by
  choose C1D hC1D K1D hbd1D using fun j : Fin d ↦
    lebesgueHeatKernel1D_le_poly (hα j) (mem_posOrthant_iff.mp hx j) (mem_posOrthant_iff.mp hy j)
  let N : ℕ := d + ∑ j : Fin d, K1D j
  let C₀ : ℝ := ∏ j : Fin d, C1D j
  have hC₀ : 0 < C₀ := Finset.prod_pos fun j _ ↦ hC1D j
  refine ⟨C₀ * (2 : ℝ) ^ N, by positivity, N, fun s hs ↦ ?_⟩
  have h1r_pos : 0 < 1 - Real.exp (-s) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
  have hnn (j : Fin d) : 0 ≤ lebesgueHeatKernel1D (α j) s (x j) (y j) := by
    have := mem_posOrthant_iff.mp hx j; have := mem_posOrthant_iff.mp hy j
    have hI := Real.besselI_pos (hα j)
      (by positivity : 0 < 2 * Real.sqrt (Real.exp (-s) * x j * y j) / (1 - Real.exp (-s)))
    dsimp [lebesgueHeatKernel1D]; positivity
  have hprod_le : ∏ j : Fin d, lebesgueHeatKernel1D (α j) s (x j) (y j) ≤
      C₀ * (1 + s⁻¹) ^ (∑ j : Fin d, K1D j) :=
    (Finset.prod_le_prod₀ (fun j _ ↦ hnn j) fun j _ ↦ hbd1D j s hs).trans_eq
      (by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum])
  have hpow_bd : (1 + s⁻¹) ^ N ≤ (2 : ℝ) ^ N * (1 + s⁻¹ ^ N) := by
    have h1 : 1 + s⁻¹ ≤ 2 * max 1 s⁻¹ := by linarith [le_max_left 1 s⁻¹, le_max_right 1 s⁻¹]
    have hm : max 1 s⁻¹ ^ N ≤ 1 + s⁻¹ ^ N := by
      rcases le_total 1 s⁻¹ with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (inv_nonneg.mpr hs.le) N]
    exact (pow_le_pow_left₀ (by positivity) h1 N).trans
      (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hm (by positivity))
  rw [laguerreLebesgueHeatKernel_eq_prod1D]
  calc _ ≤ (1 + s⁻¹) ^ d * (C₀ * (1 + s⁻¹) ^ (∑ j : Fin d, K1D j)) :=
        mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr h1r_pos.le) (inv_one_sub_exp_neg_le hs) d)
          hprod_le (Finset.prod_nonneg fun j _ ↦ hnn j) (by positivity)
    _ = C₀ * (1 + s⁻¹) ^ N := by dsimp [N]; rw [pow_add]; ring
    _ ≤ C₀ * ((2 : ℝ) ^ N * (1 + s⁻¹ ^ N)) := by gcongr
    _ = _ := by ring

/-- The heat semigroup preserves constants on `(0, ∞)^d`: `T_t^α 1 = 1` for `0 ≤ t`. -/
theorem laguerreHeatSemigroup_one {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t : ℝ} (ht : 0 ≤ t) {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    laguerreHeatSemigroup α t (fun _ ↦ 1) x = 1 := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · exact laguerreHeatSemigroup_zero α _ x
  · rw [laguerreHeatSemigroup_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hpos.not_ge h))]
    simp_rw [mul_one]; exact integral_laguerreHeatKernel_eq_one hα hpos hx

/-- Pointwise `L^∞` contractivity on `(0, ∞)^d`: `|T_t^α f x| ≤ essSup f` for `0 < t`. -/
theorem abs_laguerreHeatSemigroup_le_essSup {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t : ℝ} (ht : 0 < t) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α))
    {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    |laguerreHeatSemigroup α t f x| ≤ (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal := by
  rw [laguerreHeatSemigroup_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (ht.not_ge h))]
  have _ : IsProbabilityMeasure (laguerreMeasureMulti α) :=
    isProbabilityMeasure_laguerreMeasureMulti hα
  calc _ ≤ ∫ y, |laguerreHeatKernel α t x y * f y| ∂laguerreMeasureMulti α := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun y ↦ laguerreHeatKernel α t x y * f y)
    _ ≤ ∫ y, laguerreHeatKernel α t x y * (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal
          ∂laguerreMeasureMulti α := by
        refine integral_mono_ae
          (integrable_laguerreHeatKernel_mul hα ht hx (hf.integrable (by simp))).abs
          ((integrable_laguerreHeatKernel hα ht hx).mul_const _) ?_
        filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := laguerreMeasureMulti α)] with y hy
        have h1 : |f y| ≤ (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal := by
          rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hy
          simpa [Real.norm_eq_abs] using ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hy
        rw [abs_mul, abs_of_nonneg (laguerreHeatKernel_nonneg hα ht x y)]
        exact mul_le_mul_of_nonneg_left h1 (laguerreHeatKernel_nonneg hα ht x y)
    _ = (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal := by
        rw [integral_mul_const, integral_laguerreHeatKernel_eq_one hα ht hx, one_mul]

private lemma rpow_neg_mul_besselI_mono {ν : ℝ} (hν : -1 < ν) {z₁ z₂ : ℝ}
    (hz₁ : 0 < z₁) (hle : z₁ ≤ z₂) :
    (z₁ / 2) ^ (-ν) * Real.besselI ν z₁ ≤ (z₂ / 2) ^ (-ν) * Real.besselI ν z₂ := by
  have hz₂ : 0 < z₂ := hz₁.trans_le hle
  have hrew (z : ℝ) (hz : 0 < z) (j : ℕ) :
      (z / 2) ^ (2 * j) / ((j ! : ℝ) * Real.Gamma (j + ν + 1)) =
        (z / 2) ^ (-ν) * ((z / 2) ^ (2 * (j : ℝ) + ν) / ((j ! : ℝ) * Real.Gamma (j + ν + 1))) := by
    rw [mul_div_assoc', ← Real.rpow_add (half_pos hz),
      show -ν + (2 * (j : ℝ) + ν) = ((2 * j : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  refine hasSum_le (fun j ↦ ?_)
    (((Real.hasSum_besselI ν z₁).mul_left ((z₁ / 2) ^ (-ν))).congr_fun (hrew z₁ hz₁))
    (((Real.hasSum_besselI ν z₂).mul_left ((z₂ / 2) ^ (-ν))).congr_fun (hrew z₂ hz₂))
  have hΓ : 0 < Real.Gamma ((j : ℝ) + ν + 1) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])
  gcongr

private lemma heatKernel1D_le_of_le_two_mul {β t u u' v : ℝ} (hβ : -1 < β) (ht : 0 < t)
    (hu : 0 < u) (hu'0 : 0 < u') (hu' : u' ≤ 2 * u) (hv : 0 < v) :
    heatKernel1D β t u' v ≤
      Real.exp (Real.exp (-t) / (1 - Real.exp (-t)) * (2 * u)) * heatKernel1D β t (2 * u) v := by
  set r : ℝ := Real.exp (-t)
  have hr : 0 < r := Real.exp_pos (-t)
  have h1r : 0 < 1 - r := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have hΓ : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
  set s' : ℝ := Real.sqrt (r * u' * v)
  set s : ℝ := Real.sqrt (r * (2 * u) * v)
  set z' : ℝ := 2 * s' / (1 - r)
  set z : ℝ := 2 * s / (1 - r)
  have hz' : 0 < z' := by positivity
  have hmono := rpow_neg_mul_besselI_mono hβ hz' (z₂ := z) (by dsimp [z', z, s', s]; gcongr)
  have hbes : s' ^ (-β) * Real.besselI β z' ≤ s ^ (-β) * Real.besselI β z := by
    rw [show s' = (1 - r) * (z' / 2) by dsimp [z']; field_simp [h1r.ne'],
      show s = (1 - r) * (z / 2) by dsimp [z]; field_simp [h1r.ne'],
      Real.mul_rpow h1r.le (half_pos hz').le, Real.mul_rpow h1r.le (by positivity),
      mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg h1r.le _)
  have hexp : Real.exp (-(r / (1 - r)) * (u' + v)) ≤
      Real.exp (r / (1 - r) * (2 * u)) * Real.exp (-(r / (1 - r)) * (2 * u + v)) := by
    rw [← Real.exp_add, Real.exp_le_exp]; linarith [show 0 ≤ r / (1 - r) * u' by positivity]
  have hI' : 0 ≤ Real.besselI β z' := (Real.besselI_pos hβ hz').le
  dsimp [heatKernel1D]
  calc _ = Real.Gamma (β + 1) / (1 - r) * Real.exp (-(r / (1 - r)) * (u' + v)) *
          (s' ^ (-β) * Real.besselI β z') := by ring
    _ ≤ Real.Gamma (β + 1) / (1 - r) *
          (Real.exp (r / (1 - r) * (2 * u)) * Real.exp (-(r / (1 - r)) * (2 * u + v))) *
          (s ^ (-β) * Real.besselI β z) := by gcongr
    _ = _ := by ring

/-- Continuity of `x ↦ T_t^α f x` on `(0, ∞)^d` for `0 < t` and `Integrable f μ_α`. -/
theorem continuousOn_laguerreHeatSemigroup_of_integrable {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {t : ℝ} (ht : 0 < t) {f : (Fin d → ℝ) → ℝ}
    (hf : Integrable f (laguerreMeasureMulti α)) :
    ContinuousOn (laguerreHeatSemigroup α t f) (posOrthant d) := by
  intro x hx
  have hU_nhds : (Set.pi Set.univ fun j ↦ Set.Ioo 0 (2 * x j)) ∈ 𝓝 x :=
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).mem_nhds
      fun j _ ↦ ⟨mem_posOrthant_iff.mp hx j, by linarith [mem_posOrthant_iff.mp hx j]⟩
  let C : ℝ := ∏ j : Fin d, Real.exp (Real.exp (-t) / (1 - Real.exp (-t)) * (2 * x j))
  let x2 : Fin d → ℝ := fun j ↦ 2 * x j
  have hx2 : x2 ∈ posOrthant d :=
    mem_posOrthant_iff.mpr fun j ↦ mul_pos two_pos (mem_posOrthant_iff.mp hx j)
  have h_bound : ∀ᶠ x' in 𝓝 x, ∀ᵐ y ∂laguerreMeasureMulti α,
      ‖laguerreHeatKernel α t x' y * f y‖ ≤ C * (laguerreHeatKernel α t x2 y * |f y|) := by
    filter_upwards [hU_nhds] with x' hx'
    filter_upwards [ae_mem_posOrthant_laguerreMeasureMulti α] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (laguerreHeatKernel_nonneg hα ht x' y)]
    have hker : laguerreHeatKernel α t x' y ≤ C * laguerreHeatKernel α t x2 y := by
      rw [laguerreHeatKernel_eq_prod1D, laguerreHeatKernel_eq_prod1D, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun j _ ↦ heatKernel1D_nonneg (hα j) ht (x' j) (y j))
        fun j _ ↦ heatKernel1D_le_of_le_two_mul (hα j) ht (mem_posOrthant_iff.mp hx j)
          (hx' j (Set.mem_univ j)).1 (hx' j (Set.mem_univ j)).2.le (mem_posOrthant_iff.mp hy j)
    nlinarith [abs_nonneg (f y)]
  have h_cont : ∀ᵐ y ∂laguerreMeasureMulti α,
      ContinuousAt (fun x' ↦ laguerreHeatKernel α t x' y * f y) x := by
    filter_upwards [ae_mem_posOrthant_laguerreMeasureMulti α] with y hy
    have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ posOrthant d ×ˢ posOrthant d) :=
      isOpen_Ioi.prod ((isOpen_posOrthant d).prod (isOpen_posOrthant d))
    exact (((continuousOn_laguerreHeatKernel α).continuousAt
      (hopen.mem_nhds (x := (t, x, y)) ⟨ht, hx, hy⟩)).comp
      (f := fun x' : Fin d → ℝ ↦ (t, x', y))
      (continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const))).mul
      continuousAt_const
  have hca_int := continuousAt_of_dominated (Eventually.of_forall fun x' ↦
    (measurable_laguerreHeatKernel α t x').aestronglyMeasurable.mul hf.aestronglyMeasurable)
    h_bound ((integrable_laguerreHeatKernel_mul hα ht hx2 hf.abs).const_mul C) h_cont
  rw [show laguerreHeatSemigroup α t f = fun x' ↦ ∫ y, laguerreHeatKernel α t x' y * f y
    ∂laguerreMeasureMulti α from funext fun x' ↦ by
      rw [laguerreHeatSemigroup_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (ht.not_ge h))]]
  exact hca_int.continuousWithinAt

/-- Spatial continuity of `T_t^α f` on `(0, ∞)^d` for `0 < t` and `MemLp f ⊤`. -/
theorem continuousOn_laguerreHeatSemigroup {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {t : ℝ} (ht : 0 < t) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f ⊤ (laguerreMeasureMulti α)) :
    ContinuousOn (laguerreHeatSemigroup α t f) (posOrthant d) := by
  have _ : IsProbabilityMeasure (laguerreMeasureMulti α) :=
    isProbabilityMeasure_laguerreMeasureMulti hα
  exact continuousOn_laguerreHeatSemigroup_of_integrable hα ht (hf.integrable (by simp))

private lemma aestronglyMeasurable_laguerreHeatSemigroup_of_integrable {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {t : ℝ} (ht : 0 < t) {f : (Fin d → ℝ) → ℝ}
    (hf : Integrable f (laguerreMeasureMulti α)) :
    AEStronglyMeasurable (laguerreHeatSemigroup α t f) (laguerreMeasureMulti α) :=
  ((continuousOn_laguerreHeatSemigroup_of_integrable hα ht hf).aestronglyMeasurable
    (measurableSet_posOrthant d)).mono_ac (laguerreMeasureMulti_absolutelyContinuous hα)

/-- `L^∞` norm bound for `laguerreHeatSemigroup`:
`eLpNorm (T_t^α f) ⊤ μ_α ≤ eLpNorm f ⊤ μ_α` for `0 ≤ t`. -/
theorem eLpNorm_top_laguerreHeatSemigroup_le {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t : ℝ} (ht : 0 ≤ t) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α)) :
    eLpNorm (laguerreHeatSemigroup α t f) ⊤ (laguerreMeasureMulti α) ≤
      eLpNorm f ⊤ (laguerreMeasureMulti α) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [show laguerreHeatSemigroup α 0 f = f from funext fun x ↦ laguerreHeatSemigroup_zero α f x]
  · have _ : IsProbabilityMeasure (laguerreMeasureMulti α) :=
      isProbabilityMeasure_laguerreMeasureMulti hα
    have hle := eLpNorm_le_of_ae_bound (p := (⊤ : ℝ≥0∞))
      (aestronglyMeasurable_laguerreHeatSemigroup_of_integrable hα hpos (hf.integrable (by simp)))
      (by filter_upwards [ae_mem_posOrthant_laguerreMeasureMulti α] with x hx
          rw [Real.norm_eq_abs]; exact abs_laguerreHeatSemigroup_le_essSup hα hpos hf hx)
    simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] at hle
    rwa [ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne] at hle

/-- `laguerreHeatSemigroup α t` maps `L^∞(μ_α)` into `L^∞(μ_α)` for `0 ≤ t`. -/
theorem memLp_top_laguerreHeatSemigroup {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t : ℝ} (ht : 0 ≤ t) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α)) :
    MemLp (laguerreHeatSemigroup α t f) ⊤ (laguerreMeasureMulti α) :=
  lt_of_le_of_lt (eLpNorm_top_laguerreHeatSemigroup_le hα ht hf) hf.eLpNorm_lt_top

/-! ### 3. Eigenfunctions, `L^2` Contraction, Spectral Expansion, and Semigroup Law -/

private lemma memLp_orthonormal_gamma {β : ℝ} (hβ : -1 < β) (m : ℕ) :
    MemLp (fun t : ℝ ↦ (Polynomial.orthonormalLaguerrePoly (β + 1) 1 m).eval t) 2
      (gammaMeasure (β + 1) 1) := by
  simpa using (Lp.memLp (Polynomial.laguerreHilbertBasis ℝ (r := β + 1) (by linarith) one_pos
    m)).ae_eq (Polynomial.coeFn_laguerreHilbertBasis ℝ (r := β + 1) (by linarith) one_pos m)

private lemma laguerreFun_mul_eq_orthonormal {β u v : ℝ} (hβ : -1 < β) (m : ℕ) :
    Real.Gamma (β + 1) * Real.laguerreFun β m u * Real.laguerreFun β m v =
      (Polynomial.orthonormalLaguerrePoly (β + 1) 1 m).eval u *
        (Polynomial.orthonormalLaguerrePoly (β + 1) 1 m).eval v *
        (u ^ (β / 2) * Real.exp (-u / 2) * (v ^ (β / 2) * Real.exp (-v / 2))) := by
  have hΓ : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h1 := congrArg (Polynomial.eval u)
    (Polynomial.unitLaguerrePoly_eq_smul_orthonormalLaguerrePoly hβ m)
  have h2 := congrArg (Polynomial.eval v)
    (Polynomial.unitLaguerrePoly_eq_smul_orthonormalLaguerrePoly hβ m)
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at h1 h2
  rw [Real.laguerreFun_def, Real.laguerreFun_def, h1, h2]
  have hsq1 : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  field_simp [(Real.sqrt_pos.mpr hΓ).ne']; rw [hsq1, Real.sq_sqrt hΓ.le]; ring

private lemma summable_abs_orthonormalLaguerrePoly_mul_exp {β t u : ℝ} (hβ : -1 < β)
    (ht : 0 < t) (hu : 0 < u) :
    Summable fun m : ℕ ↦
      |(Polynomial.orthonormalLaguerrePoly (β + 1) 1 m).eval u| * (Real.exp (-t)) ^ m := by
  set r : ℝ := Real.exp (-t)
  have hr0 : 0 < r := Real.exp_pos (-t)
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  let w : ℝ := u ^ (β / 2) * Real.exp (-u / 2)
  have hw_pos : 0 < w := by positivity
  have hsum_sq : Summable fun m : ℕ ↦
      ((Polynomial.orthonormalLaguerrePoly (β + 1) 1 m).eval u) ^ 2 * r ^ m := by
    have hsq_fun : (fun m : ℕ ↦ Real.Gamma (β + 1) * w⁻¹ ^ 2 *
          (Real.laguerreFun β m u * Real.laguerreFun β m u * r ^ m)) =
        fun m : ℕ ↦ ((Polynomial.orthonormalLaguerrePoly (β + 1) 1 m).eval u) ^ 2 * r ^ m := by
      ext m
      rw [show Real.Gamma (β + 1) * w⁻¹ ^ 2 *
            (Real.laguerreFun β m u * Real.laguerreFun β m u * r ^ m) =
          (Real.Gamma (β + 1) * Real.laguerreFun β m u * Real.laguerreFun β m u) *
            w⁻¹ ^ 2 * r ^ m by ring, laguerreFun_mul_eq_orthonormal hβ (u := u) (v := u) m]
      change _ * (w * w) * w⁻¹ ^ 2 * r ^ m = _; field_simp [hw_pos.ne']
    exact hsq_fun ▸ (Real.hasSum_laguerreFun_mul_pow hβ hu hu hr0 hr1).summable.mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    ((hsum_sq.add (summable_geometric_of_lt_one hr0.le hr1)).div_const 2)
  have h1 := sq_nonneg (|(Polynomial.orthonormalLaguerrePoly (β + 1) 1 m).eval u| - 1)
  rw [sub_sq, sq_abs] at h1; nlinarith [pow_nonneg hr0.le m]

private lemma heatKernel1D_hasSum_orthonormalLaguerrePoly {β t u v : ℝ} (hβ : -1 < β)
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) :
    HasSum
      (fun m : ℕ ↦
        (Polynomial.orthonormalLaguerrePoly (β + 1) 1 m).eval u *
          (Polynomial.orthonormalLaguerrePoly (β + 1) 1 m).eval v * (Real.exp (-t)) ^ m)
      (heatKernel1D β t u v) := by
  set r : ℝ := Real.exp (-t)
  have hr0 : 0 < r := Real.exp_pos (-t)
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  let c : ℝ := u ^ (β / 2) * Real.exp (-u / 2) * (v ^ (β / 2) * Real.exp (-v / 2))
  let w : ℝ := Real.Gamma (β + 1) * c⁻¹
  have hbase := (Real.hasSum_laguerreFun_mul_pow hβ hu hv hr0 hr1).mul_left w
  have hexp : Real.exp (-(u + v) / 2 * ((1 + r) / (1 - r))) *
      (Real.exp (-u / 2) * Real.exp (-v / 2))⁻¹ = Real.exp (-(r / (1 - r)) * (u + v)) := by
    rw [← Real.exp_add, ← Real.exp_neg, ← Real.exp_add]; congr 1; field_simp [h1r.ne']; ring
  have hpow : (u ^ (β / 2) * v ^ (β / 2))⁻¹ * r ^ (-β / 2) = (Real.sqrt (r * u * v)) ^ (-β) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ r * u * v),
      show (1 / 2 : ℝ) * -β = -(β / 2) by ring, show -β / 2 = -(β / 2) by ring,
      Real.mul_rpow (mul_pos hr0 hu).le hv.le, Real.mul_rpow hr0.le hu.le, mul_inv,
      ← Real.rpow_neg hu.le, ← Real.rpow_neg hv.le]; ring
  have hsum_eq :
      w * (r ^ (-β / 2) / (1 - r) * Real.exp (-(u + v) / 2 * ((1 + r) / (1 - r))) *
          Real.besselI β (2 * Real.sqrt (u * v * r) / (1 - r))) = heatKernel1D β t u v := by
    dsimp [w, heatKernel1D]
    rw [show c⁻¹ = (u ^ (β / 2) * v ^ (β / 2))⁻¹ * (Real.exp (-u / 2) * Real.exp (-v / 2))⁻¹ by
        dsimp [c]; rw [← mul_inv]; congr 1; ring, show u * v * r = r * u * v by ring]
    calc _ = Real.Gamma (β + 1) / (1 - r) * (Real.exp (-(u + v) / 2 * ((1 + r) / (1 - r))) *
            (Real.exp (-u / 2) * Real.exp (-v / 2))⁻¹) *
          ((u ^ (β / 2) * v ^ (β / 2))⁻¹ * r ^ (-β / 2)) *
          Real.besselI β (2 * Real.sqrt (r * u * v) / (1 - r)) := by ring
      _ = _ := by rw [hexp, hpow]
  rw [hsum_eq] at hbase
  refine hbase.congr_fun fun m ↦ Eq.symm ?_
  have hne : c ≠ 0 := by dsimp [c]; positivity
  rw [show w * (Real.laguerreFun β m u * Real.laguerreFun β m v * r ^ m) =
      (Real.Gamma (β + 1) * Real.laguerreFun β m u * Real.laguerreFun β m v) * c⁻¹ * r ^ m from
    by dsimp [w]; ring, laguerreFun_mul_eq_orthonormal hβ (u := u) (v := v) m]
  change _ * c * c⁻¹ * r ^ m = _; rw [mul_assoc _ c c⁻¹, mul_inv_cancel₀ hne, mul_one]

private lemma integral_heatKernel1D_mul_orthonormalLaguerrePoly {β t u : ℝ} (hβ : -1 < β)
    (ht : 0 < t) (hu : 0 < u) (n : ℕ) :
    ∫ v, heatKernel1D β t u v * (Polynomial.orthonormalLaguerrePoly (β + 1) 1 n).eval v
        ∂gammaMeasure (β + 1) 1 =
      (Real.exp (-t)) ^ n * (Polynomial.orthonormalLaguerrePoly (β + 1) 1 n).eval u := by
  let γ : Measure ℝ := gammaMeasure (β + 1) 1
  have _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) one_pos
  have hae_pos : ∀ᵐ v ∂γ, 0 < v := by
    have hae := ae_pos_laguerreMeasure hβ
    rw [ae_iff, laguerreMeasure_eq_smul_gammaMeasure hβ, smul_apply, smul_eq_mul,
      mul_eq_zero] at hae
    exact ae_iff.mpr (hae.resolve_left (ENNReal.ofReal_pos.mpr
      (Real.Gamma_pos_of_pos (by linarith))).ne')
  let q (m : ℕ) (v : ℝ) : ℝ := (Polynomial.orthonormalLaguerrePoly (β + 1) 1 m).eval v
  let F (m : ℕ) (v : ℝ) : ℝ := (q m u * q m v * (Real.exp (-t)) ^ m) * q n v
  have hsum_ae : ∀ᵐ v ∂γ, heatKernel1D β t u v * q n v = ∑' m : ℕ, F m v := by
    filter_upwards [hae_pos] with v hv
    exact ((heatKernel1D_hasSum_orthonormalLaguerrePoly hβ ht hu hv).mul_right (q n v)).tsum_eq.symm
  have hmeas (m : ℕ) : AEStronglyMeasurable (F m) γ :=
    (((continuous_const.mul (Polynomial.orthonormalLaguerrePoly (β + 1) 1 m).continuous).mul
      continuous_const).mul
      (Polynomial.orthonormalLaguerrePoly (β + 1) 1 n).continuous).aestronglyMeasurable
  have hnorm_sum : ∑' m : ℕ, ∫⁻ v, ‖F m v‖ₑ ∂γ ≠ ⊤ := by
    have hterm (m : ℕ) :
        ∫⁻ v, ‖F m v‖ₑ ∂γ ≤ ENNReal.ofReal (|q m u| * (Real.exp (-t)) ^ m) := by
      let b : ℝ := |q m u| * (Real.exp (-t)) ^ m
      have hdom_int : Integrable (fun v ↦ (q m v ^ 2 + q n v ^ 2) / 2) γ :=
        ((memLp_orthonormal_gamma hβ m).integrable_sq.add
          (memLp_orthonormal_gamma hβ n).integrable_sq).div_const 2
      have hsq_one (k : ℕ) : ∫ v, q k v ^ 2 ∂γ = 1 := by
        simpa [sq] using
          Polynomial.integral_orthonormalLaguerrePoly_mul_gammaMeasure (by linarith) one_pos k k
      have hlint_one : ∫⁻ v, ENNReal.ofReal ((q m v ^ 2 + q n v ^ 2) / 2) ∂γ = 1 := by
        refine (ofReal_integral_eq_lintegral_ofReal hdom_int (.of_forall fun _ ↦ by positivity))
          |>.symm.trans ?_
        rw [integral_div, integral_add (memLp_orthonormal_gamma hβ m).integrable_sq
          (memLp_orthonormal_gamma hβ n).integrable_sq, hsq_one m, hsq_one n]; norm_num
      have hle_pt (v : ℝ) :
          ‖F m v‖ₑ ≤ ENNReal.ofReal b * ENNReal.ofReal ((q m v ^ 2 + q n v ^ 2) / 2) := by
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hamgm := sq_nonneg (|q m v| - |q n v|)
        rw [sub_sq, sq_abs, sq_abs] at hamgm
        rw [show |F m v| = b * (|q m v| * |q n v|) by dsimp [F, b]; simp only [abs_mul,
          abs_of_nonneg (pow_nonneg (Real.exp_pos _).le _)]; ring]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hmeas_dom : Measurable fun v ↦ ENNReal.ofReal ((q m v ^ 2 + q n v ^ 2) / 2) :=
        ((((Polynomial.orthonormalLaguerrePoly (β + 1) 1 m).continuous.pow 2).add
          ((Polynomial.orthonormalLaguerrePoly (β + 1) 1 n).continuous.pow 2)).div_const
          2).measurable.ennreal_ofReal
      exact (lintegral_mono hle_pt).trans_eq
        (by rw [lintegral_const_mul _ hmeas_dom, hlint_one, mul_one])
    exact ne_top_of_le_ne_top (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity)
        (summable_abs_orthonormalLaguerrePoly_mul_exp hβ ht hu)]
      exact ENNReal.ofReal_ne_top) (tsum_le_tsum hterm)
  rw [integral_congr_ae hsum_ae, integral_tsum hmeas hnorm_sum]
  have hterm_int (m : ℕ) :
      ∫ v, F m v ∂γ = if m = n then q n u * (Real.exp (-t)) ^ n else 0 := by
    rw [show (fun v ↦ F m v) = fun v ↦ (q m u * (Real.exp (-t)) ^ m) * (q m v * q n v) from
        funext fun v ↦ by dsimp [F]; ring, integral_const_mul,
      Polynomial.integral_orthonormalLaguerrePoly_mul_gammaMeasure (by linarith) one_pos m n]
    split_ifs with hmn <;> first | (subst hmn; ring) | simp
  simp_rw [hterm_int]; rw [tsum_ite_eq, mul_comm]

/-- Eigenfunction identity for `laguerreHeatSemigroup` on orthonormal Laguerre polynomials:
`T_t^α Q_k^α(x) = exp (-t |k|) Q_k^α(x)` for `0 ≤ t` and `x ∈ (0, ∞)^d`. -/
theorem laguerreHeatSemigroup_orthoLaguerrePolyMulti {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t : ℝ} (ht : 0 ≤ t) (k : Fin d → ℕ) {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    laguerreHeatSemigroup α t (orthoLaguerrePolyMulti α k) x =
      Real.exp (-t * ((∑ i : Fin d, k i : ℕ) : ℝ)) * orthoLaguerrePolyMulti α k x := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · have _ (i : Fin d) : SigmaFinite (gammaMeasure (α i + 1) 1) := inferInstance
    rw [laguerreHeatSemigroup_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hpos.not_ge h)),
      laguerreMeasureMulti_def,
      show (fun y ↦ laguerreHeatKernel α t x y * orthoLaguerrePolyMulti α k y) = fun y ↦
          ∏ i : Fin d, heatKernel1D (α i) t (x i) (y i) *
            (Polynomial.orthonormalLaguerrePoly (α i + 1) 1 (k i)).eval (y i) from funext fun y ↦
        by rw [laguerreHeatKernel_eq_prod1D, orthoLaguerrePolyMulti_def, ← Finset.prod_mul_distrib],
      integral_fin_nat_prod_eq_prod (E := fun _ ↦ ℝ) (μ := fun i ↦ gammaMeasure (α i + 1) 1)
        (fun i v ↦ heatKernel1D (α i) t (x i) v *
          (Polynomial.orthonormalLaguerrePoly (α i + 1) 1 (k i)).eval v)]
    have hfac (i : Fin d) :
        ∫ v, heatKernel1D (α i) t (x i) v * (Polynomial.orthonormalLaguerrePoly (α i + 1) 1
            (k i)).eval v ∂gammaMeasure (α i + 1) 1 = Real.exp (-t * (k i : ℝ)) *
            (Polynomial.orthonormalLaguerrePoly (α i + 1) 1 (k i)).eval (x i) := by
      rw [integral_heatKernel1D_mul_orthonormalLaguerrePoly (hα i) hpos
        (mem_posOrthant_iff.mp hx i) (k i), ← Real.exp_nat_mul, mul_comm (k i : ℝ) (-t)]
    simp_rw [hfac, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, ← Nat.cast_sum,
      ← orthoLaguerrePolyMulti_def]

/-- Eigenfunction identity for `laguerreHeatSemigroup` on multivariate Laguerre polynomials:
`T_t^α L_k^α(x) = exp (-t |k|) L_k^α(x)` for `0 ≤ t` and `x ∈ (0, ∞)^d`. -/
theorem laguerreHeatSemigroup_laguerrePolyMulti {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t : ℝ} (ht : 0 ≤ t) (k : Fin d → ℕ) {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    laguerreHeatSemigroup α t (laguerrePolyMulti α k) x =
      Real.exp (-t * ((∑ i : Fin d, k i : ℕ) : ℝ)) * laguerrePolyMulti α k x := by
  let c : ℝ := ∏ i : Fin d, (-1 : ℝ) ^ k i /
    Real.sqrt (Ring.choose ((k i : ℝ) + (α i + 1) - 1) (k i))
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ div_ne_zero (pow_ne_zero _ (by norm_num))
    (Real.sqrt_pos.mpr (Polynomial.ring_choose_add_sub_one_pos (by linarith [hα i]) (k i))).ne'
  have h1 := laguerreHeatSemigroup_orthoLaguerrePolyMulti hα ht k hx
  rw [show orthoLaguerrePolyMulti α k = fun y ↦ c * laguerrePolyMulti α k y from
    funext (orthoLaguerrePolyMulti_eq_smul_laguerrePolyMulti α k), laguerreHeatSemigroup_const_mul]
    at h1
  exact mul_left_cancel₀ hc (by linarith [h1])

private lemma integrable_prod_laguerreHeatKernel_mul_sq {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {t : ℝ} (ht : 0 < t) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f 2 (laguerreMeasureMulti α)) :
    Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ laguerreHeatKernel α t p.1 p.2 * f p.2 ^ 2)
      ((laguerreMeasureMulti α).prod (laguerreMeasureMulti α)) := by
  let μ := laguerreMeasureMulti α
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_laguerreMeasureMulti hα
  refine (integrable_prod_iff' ((measurable_laguerreHeatKernel_pair α t).aestronglyMeasurable.mul
    ((hf.aestronglyMeasurable.comp_snd).pow 2))).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_mem_posOrthant_laguerreMeasureMulti α] with y hy
    dsimp only [Pi.mul_apply, Pi.pow_apply]
    rw [show (fun x ↦ laguerreHeatKernel α t x y * f y ^ 2) = fun x ↦
      laguerreHeatKernel α t y x * f y ^ 2 from funext fun x ↦ by rw [laguerreHeatKernel_symm]]
    exact (integrable_laguerreHeatKernel hα ht hy).mul_const (f y ^ 2)
  · refine hf.integrable_sq.congr ?_
    filter_upwards [ae_mem_posOrthant_laguerreMeasureMulti α] with y hy
    dsimp only [Pi.mul_apply, Pi.pow_apply]; symm
    rw [show (fun x ↦ ‖laguerreHeatKernel α t x y * f y ^ 2‖) = fun x ↦
        laguerreHeatKernel α t y x * f y ^ 2 from funext fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (laguerreHeatKernel_nonneg hα ht x y) (sq_nonneg _)),
          laguerreHeatKernel_symm],
      integral_mul_const, integral_laguerreHeatKernel_eq_one hα ht hy, one_mul]

/-- Symmetry of `laguerreHeatSemigroup α t` against `orthoLaguerrePolyMulti α k` in `L^2(μ_α)`. -/
theorem inner_laguerreHeatSemigroup_orthoLaguerrePolyMulti {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {t : ℝ} (ht : 0 ≤ t) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f 2 (laguerreMeasureMulti α)) (k : Fin d → ℕ) :
    ∫ x, orthoLaguerrePolyMulti α k x * laguerreHeatSemigroup α t f x
        ∂laguerreMeasureMulti α =
      Real.exp (-t * ((∑ i : Fin d, k i : ℕ) : ℝ)) *
        ∫ x, orthoLaguerrePolyMulti α k x * f x ∂laguerreMeasureMulti α := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · let μ := laguerreMeasureMulti α
    have _ : IsProbabilityMeasure μ := isProbabilityMeasure_laguerreMeasureMulti hα
    let Q := orthoLaguerrePolyMulti α k
    have h1_int : Integrable
        (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ Q p.1 ^ 2 * laguerreHeatKernel α t p.1 p.2)
        (μ.prod μ) := by
      refine (integrable_prod_iff
        ((((continuous_orthoLaguerrePolyMulti α k).pow 2).aestronglyMeasurable.comp_fst).mul
          (measurable_laguerreHeatKernel_pair α t).aestronglyMeasurable)).mpr ⟨?_, ?_⟩
      · filter_upwards [ae_mem_posOrthant_laguerreMeasureMulti α] with x hx
        exact (integrable_laguerreHeatKernel hα hpos hx).const_mul (Q x ^ 2)
      · refine (memLp_orthoLaguerrePolyMulti hα k).integrable_sq.congr ?_
        filter_upwards [ae_mem_posOrthant_laguerreMeasureMulti α] with x hx
        dsimp only [Pi.mul_apply, Pi.pow_apply]; symm
        rw [show (fun y ↦ ‖Q x ^ 2 * laguerreHeatKernel α t x y‖) = fun y ↦
            Q x ^ 2 * laguerreHeatKernel α t x y from funext fun y ↦
            Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (laguerreHeatKernel_nonneg hα hpos x y)),
          integral_const_mul, integral_laguerreHeatKernel_eq_one hα hpos hx, mul_one]
    have hprod_int : Integrable
        (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ Q p.1 * laguerreHeatKernel α t p.1 p.2 * f p.2)
        (μ.prod μ) := by
      refine ((h1_int.add (integrable_prod_laguerreHeatKernel_mul_sq hα hpos hf)).div_const
        2).mono' ((((continuous_orthoLaguerrePolyMulti α k).aestronglyMeasurable.comp_fst).mul
          (measurable_laguerreHeatKernel_pair α t).aestronglyMeasurable).mul
          hf.aestronglyMeasurable.comp_snd) (.of_forall fun p ↦ ?_)
      have hg : 0 ≤ laguerreHeatKernel α t p.1 p.2 := laguerreHeatKernel_nonneg hα hpos p.1 p.2
      have hamgm := sq_nonneg (|Q p.1| - |f p.2|)
      rw [sub_sq, sq_abs, sq_abs, mul_assoc 2, ← abs_mul] at hamgm
      rw [Real.norm_eq_abs, mul_right_comm, abs_mul, abs_of_nonneg hg, Pi.add_apply]
      nlinarith
    have heq1 : (fun x ↦ Q x * laguerreHeatSemigroup α t f x) =
        fun x ↦ ∫ y, Q x * laguerreHeatKernel α t x y * f y ∂μ := funext fun x ↦ by
      rw [laguerreHeatSemigroup_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hpos.not_ge h)),
        ← integral_const_mul]; exact integral_congr_ae (.of_forall fun y ↦ by ring)
    have heq2 : (fun y ↦ ∫ x, Q x * laguerreHeatKernel α t x y * f y ∂μ) =ᵐ[μ]
        fun y ↦ Real.exp (-t * ((∑ i : Fin d, k i : ℕ) : ℝ)) * (Q y * f y) := by
      filter_upwards [ae_mem_posOrthant_laguerreMeasureMulti α] with y hy
      rw [show (fun x ↦ Q x * laguerreHeatKernel α t x y * f y) = fun x ↦
          (laguerreHeatKernel α t y x * Q x) * f y from
          funext fun x ↦ by rw [laguerreHeatKernel_symm]; ring, integral_mul_const]
      have heig := laguerreHeatSemigroup_orthoLaguerrePolyMulti hα hpos.le k hy
      rw [laguerreHeatSemigroup_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hpos.not_ge h))]
        at heig
      rw [heig]; ring
    rw [heq1, integral_integral_swap hprod_int, integral_congr_ae heq2, integral_const_mul]

/-- `L^2(μ_α)` contractivity and membership of `laguerreHeatSemigroup`:
`eLpNorm (T_t^α f) 2 μ_α ≤ eLpNorm f 2 μ_α` for `0 ≤ t` and `MemLp f 2 μ_α`. -/
theorem eLpNorm_two_laguerreHeatSemigroup_le {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t : ℝ} (ht : 0 ≤ t) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 (laguerreMeasureMulti α)) :
    eLpNorm (laguerreHeatSemigroup α t f) 2 (laguerreMeasureMulti α) ≤
      eLpNorm f 2 (laguerreMeasureMulti α) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [show laguerreHeatSemigroup α 0 f = f from funext (laguerreHeatSemigroup_zero α f)]
  · let μ := laguerreMeasureMulti α
    have _ : IsProbabilityMeasure μ := isProbabilityMeasure_laguerreMeasureMulti hα
    have hf1 : Integrable f μ := hf.integrable one_le_two
    have hprod_int := integrable_prod_laguerreHeatKernel_mul_sq hα hpos hf
    have hT2_int : Integrable (fun x ↦ ∫ y, laguerreHeatKernel α t x y * f y ^ 2 ∂μ) μ :=
      hprod_int.integral_prod_left
    have hjensen : ∀ x ∈ posOrthant d,
        laguerreHeatSemigroup α t f x ^ 2 ≤ ∫ y, laguerreHeatKernel α t x y * f y ^ 2 ∂μ := by
      intro x hx; set c := laguerreHeatSemigroup α t f x
      have hint_sq := integrable_laguerreHeatKernel_mul hα hpos hx hf.integrable_sq
      have hint_f := integrable_laguerreHeatKernel_mul hα hpos hx hf1
      have h0 : 0 ≤ ∫ y, laguerreHeatKernel α t x y * (f y - c) ^ 2 ∂μ :=
        integral_nonneg fun y ↦ mul_nonneg (laguerreHeatKernel_nonneg hα hpos x y) (sq_nonneg _)
      have hsub_int : Integrable (fun y ↦ laguerreHeatKernel α t x y * f y ^ 2 -
          2 * c * (laguerreHeatKernel α t x y * f y)) μ := hint_sq.sub (hint_f.const_mul _)
      rw [show (fun y ↦ laguerreHeatKernel α t x y * (f y - c) ^ 2) = fun y ↦
            (laguerreHeatKernel α t x y * f y ^ 2 - 2 * c * (laguerreHeatKernel α t x y * f y)) +
            c ^ 2 * laguerreHeatKernel α t x y from funext fun y ↦ by ring,
        integral_add hsub_int ((integrable_laguerreHeatKernel hα hpos hx).const_mul _),
        integral_sub hint_sq (hint_f.const_mul _), integral_const_mul, integral_const_mul,
        integral_laguerreHeatKernel_eq_one hα hpos hx,
        show ∫ y, laguerreHeatKernel α t x y * f y ∂μ = c from by
          dsimp [c]; rw [laguerreHeatSemigroup_def,
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hpos.not_ge h))]] at h0
      linarith
    have hmeas_T := aestronglyMeasurable_laguerreHeatSemigroup_of_integrable hα hpos hf1
    have hTsq_int : Integrable (fun x ↦ laguerreHeatSemigroup α t f x ^ 2) μ := by
      refine hT2_int.mono' (hmeas_T.pow 2) ?_
      filter_upwards [ae_mem_posOrthant_laguerreMeasureMulti α] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hjensen x hx
    have hint_le : ∫ x, laguerreHeatSemigroup α t f x ^ 2 ∂μ ≤ ∫ y, f y ^ 2 ∂μ := by
      refine (integral_mono_ae hTsq_int hT2_int ?_).trans_eq ?_
      · filter_upwards [ae_mem_posOrthant_laguerreMeasureMulti α] with x hx; exact hjensen x hx
      · rw [integral_integral_swap hprod_int]; refine integral_congr_ae ?_
        filter_upwards [ae_mem_posOrthant_laguerreMeasureMulti α] with y hy
        rw [show (fun x ↦ laguerreHeatKernel α t x y * f y ^ 2) = fun x ↦
          laguerreHeatKernel α t y x * f y ^ 2 from funext fun x ↦ by rw [laguerreHeatKernel_symm],
          integral_mul_const, integral_laguerreHeatKernel_eq_one hα hpos hy, one_mul]
    have heq (g : (Fin d → ℝ) → ℝ) (hg_meas : AEStronglyMeasurable g μ)
        (hg_int : Integrable (fun x ↦ g x ^ 2) μ) :
        eLpNorm g 2 μ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, g x ^ 2 ∂μ) := by
      have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hg_meas
      norm_cast at h
      rw [h, ofReal_integral_eq_lintegral_ofReal hg_int (.of_forall fun _ ↦ sq_nonneg _)]
      exact lintegral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs])
    refine (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp ?_
    rw [heq _ hmeas_T hTsq_int, heq _ hf.aestronglyMeasurable hf.integrable_sq]
    exact ENNReal.ofReal_le_ofReal hint_le

/-- `laguerreHeatSemigroup α t` maps `L^2(μ_α)` into `L^2(μ_α)` for `0 ≤ t`. -/
theorem laguerreHeatSemigroup_memLp_two {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t : ℝ} (ht : 0 ≤ t) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 (laguerreMeasureMulti α)) :
    MemLp (laguerreHeatSemigroup α t f) 2 (laguerreMeasureMulti α) :=
  lt_of_le_of_lt (eLpNorm_two_laguerreHeatSemigroup_le hα ht hf) hf.eLpNorm_lt_top

/-- Hilbert-basis spectral multiplier formula for `T_t^α` on `L^2(μ_α)`. -/
theorem repr_laguerreHeatSemigroup_eq {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t : ℝ} (ht : 0 ≤ t) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 (laguerreMeasureMulti α))
    (k : Fin d → ℕ) :
    (orthoLaguerreHilbertBasisMulti α hα).repr
        ((laguerreHeatSemigroup_memLp_two hα ht hf).toLp (laguerreHeatSemigroup α t f)) k =
      Real.exp (-t * ((∑ i : Fin d, k i : ℕ) : ℝ)) *
        (orthoLaguerreHilbertBasisMulti α hα).repr (hf.toLp f) k := by
  have hT := laguerreHeatSemigroup_memLp_two hα ht hf
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    inner_orthoLaguerreHilbertBasisMulti_eq_integral hα,
    inner_orthoLaguerreHilbertBasisMulti_eq_integral hα]
  have hae1 : (fun x ↦ orthoLaguerrePolyMulti α k x * hT.toLp (laguerreHeatSemigroup α t f) x)
      =ᵐ[laguerreMeasureMulti α] fun x ↦ orthoLaguerrePolyMulti α k x *
        laguerreHeatSemigroup α t f x := hT.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]
  have hae2 : (fun x ↦ orthoLaguerrePolyMulti α k x * hf.toLp f x) =ᵐ[laguerreMeasureMulti α]
      fun x ↦ orthoLaguerrePolyMulti α k x * f x :=
    hf.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]
  rw [integral_congr_ae hae1, integral_congr_ae hae2,
    inner_laguerreHeatSemigroup_orthoLaguerrePolyMulti hα ht hf k]

/-- Almost-everywhere semigroup property `T_s^α (T_t^α f) = T_{s + t}^α f` on `L^2(μ_α)`. -/
theorem laguerreHeatSemigroup_add_memLp_two {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f 2 (laguerreMeasureMulti α)) :
    laguerreHeatSemigroup α s (laguerreHeatSemigroup α t f) =ᵐ[laguerreMeasureMulti α]
      laguerreHeatSemigroup α (s + t) f := by
  have hTf := laguerreHeatSemigroup_memLp_two hα ht hf
  have hSTf := laguerreHeatSemigroup_memLp_two hα hs hTf
  have hAdd := laguerreHeatSemigroup_memLp_two hα (add_nonneg hs ht) hf
  have heq_Lp : hSTf.toLp (laguerreHeatSemigroup α s (laguerreHeatSemigroup α t f)) =
      hAdd.toLp (laguerreHeatSemigroup α (s + t) f) := by
    apply (orthoLaguerreHilbertBasisMulti α hα).repr.injective; ext k
    rw [repr_laguerreHeatSemigroup_eq hα hs hTf k, repr_laguerreHeatSemigroup_eq hα ht hf k,
      repr_laguerreHeatSemigroup_eq hα (add_nonneg hs ht) hf k, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  exact hSTf.coeFn_toLp.symm.trans
    (by rw [congrArg (fun g : Lp ℝ 2 _ ↦ (g : _)) heq_Lp]; exact hAdd.coeFn_toLp)

/-- Pointwise semigroup law `T_s^α (T_t^α f) x = T_{s + t}^α f x` on `(0, ∞)^d` for
`0 ≤ s`, `0 ≤ t`, and `MemLp f ⊤ (laguerreMeasureMulti α)`. -/
theorem laguerreHeatSemigroup_add {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f ⊤ (laguerreMeasureMulti α)) {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    laguerreHeatSemigroup α s (laguerreHeatSemigroup α t f) x =
      laguerreHeatSemigroup α (s + t) f x := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [show laguerreHeatSemigroup α 0 f = f from funext (laguerreHeatSemigroup_zero α f),
        add_zero]
    · have _ : IsProbabilityMeasure (laguerreMeasureMulti α) :=
        isProbabilityMeasure_laguerreMeasureMulti hα
      have hae := (ae_laguerreMeasureMulti_iff_ae_posOrthant hα).mp
        (laguerreHeatSemigroup_add_memLp_two hα hs_pos.le ht_pos.le (hf.mono_exponent le_top))
      exact Measure.eqOn_open_of_ae_eq hae (isOpen_posOrthant d)
        (continuousOn_laguerreHeatSemigroup hα hs_pos
          (memLp_top_laguerreHeatSemigroup hα ht_pos.le hf))
        (continuousOn_laguerreHeatSemigroup hα (add_pos hs_pos ht_pos) hf) hx

end Papers.arxiv_2408_09165
