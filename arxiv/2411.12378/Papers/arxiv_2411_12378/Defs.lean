module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradović, Nikola Tuneski, "An
   improvement of the estimates of the modulus of the Hankel determinants of second and third
   order for the class $\mathcal{S}$ of univalent functions", arXiv:2411.12378,
   https://arxiv.org/abs/2411.12378v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
public import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.Complex.SchlichtSubclasses.RootTransform
public import PaperLib.Analysis.Complex.SchlichtSubclasses.Subclasses
public import PaperLib.Analysis.UnivalentFunctions.FeketeSzego
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel
public import PaperLib.NumberTheory.ModularForms.FaberPolynomial

import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Preliminaries, Hankel Determinants, Grunsky Coefficients, and Bounding Functions

This module formalizes the foundational definitions and Section 1 preliminary inequalities from
Milutin Obradović and Nikola Tuneski, *"An improvement of the estimates of the modulus of the
Hankel determinants of second and third order for the class $\mathcal{S}$ of univalent functions"*
(`arXiv:2411.12378`).

On the canonical carriers `Complex.IsNormalizedAnalytic` ($\mathcal{A}$), `Complex.IsSchlicht`
($\mathcal{S}$), `Complex.IsStarlikeUnivalent` ($\mathcal{S}^\star$), `Complex.IsConvexAnalytic`
($\mathcal{K}$), `Complex.IsAksentievClassU` ($\mathcal{U}$), `Complex.taylorCoeffZero` ($a_n$),
`Complex.taylorHankelDet` ($H_q(n)$), `Complex.rootTransformDisc` ($f_2(z) = \sqrt{f(z^2)}$), and
`Polynomial.grunskyCoeff`, we establish:

* Explicit determinantal expansions for $H_2(2) = a_2 a_4 - a_3^2$ and
  $H_3(1) = a_3(a_2 a_4 - a_3^2) - a_4(a_4 - a_2 a_3) + a_5(a_3 - a_2^2)$.
* Exterior Laurent coefficients `exteriorLaurentCoeff`, Grunsky coefficients `schlichtGrunskyCoeff`
  and `oddGrunskyCoeff` ($\omega_{p,q}^{(2)}$ of $f_2$), symmetry $\omega_{p,q} = \omega_{q,p}$,
  the exterior schlicht expansion of $1 / f(1/\zeta)$, and the Fekete–Szegö bound
  $|a_3 - a_2^2| \le 1$ for $f \in \mathcal{S}$.
* The first-row Grunsky inequalities $\sum_{q=1}^\infty (2q-1) |\omega_{1,2q-1}^{(2)}|^2 \le 1$,
  $|\omega_{11}|^2 + 3|\omega_{13}|^2 + 5|\omega_{15}|^2 + 7|\omega_{17}|^2 \le 1$, and the four
  componentwise square-root bounds for $|\omega_{11}|, |\omega_{13}|, |\omega_{15}|, |\omega_{17}|$.
* The planar optimization domain $D_1$ (`hankelDomainD1`) and the two bounding functions
  $F_1(x, y)$ (`hankelBoundF1`) and $F_2(x, y)$ (`hankelBoundF2`).

## Main declarations

* `Papers.arxiv_2411_12378.taylorHankelDet_two_two`,
  `Papers.arxiv_2411_12378.taylorHankelDet_three_one`: expanded formulas for $H_2(2)$ and
  $H_3(1)$.
* `Papers.arxiv_2411_12378.exteriorLaurentCoeff`,
  `Papers.arxiv_2411_12378.schlichtGrunskyCoeff`,
  `Papers.arxiv_2411_12378.oddGrunskyCoeff`: exterior Laurent coefficients and Grunsky
  coefficients of $f$ and its odd square-root lift $f_2$.
* `Papers.arxiv_2411_12378.hasExteriorSchlichtExpansion_inv_comp_inv`,
  `Papers.arxiv_2411_12378.norm_taylorCoeffZero_three_sub_sq_le_one`: exterior schlicht
  expansion of $1/f(1/\zeta)$ and the inequality $|a_3 - a_2^2| \le 1$ on $\mathcal{S}$.
* `Papers.arxiv_2411_12378.tsum_oddGrunskyCoeff_one_sq_le_one`,
  `Papers.arxiv_2411_12378.sum_four_oddGrunskyCoeff_sq_le_one`,
  `Papers.arxiv_2411_12378.norm_oddGrunskyCoeff_one_one_le_one`,
  `Papers.arxiv_2411_12378.norm_oddGrunskyCoeff_one_three_le`,
  `Papers.arxiv_2411_12378.norm_oddGrunskyCoeff_one_five_le`,
  `Papers.arxiv_2411_12378.norm_oddGrunskyCoeff_one_seven_le`: Grunsky coefficient bounds for
  $f_2$.
* `Papers.arxiv_2411_12378.hankelDomainD1`, `Papers.arxiv_2411_12378.hankelBoundF1`,
  `Papers.arxiv_2411_12378.hankelBoundF2`: domain $D_1$ and upper-bound functions $F_1, F_2$.

## Source correspondence

In `main.tex`:

* `\label{eq 1}` (lines 165–174): `taylorHankelDet_two_two`.
* `\label{eq 2}` (lines 176–184): `taylorHankelDet_three_one`.
* `\label{eq 3}` (lines 232–234): `summable_mul_norm_schlichtGrunskyCoeff_one_sq`,
  `tsum_mul_norm_schlichtGrunskyCoeff_one_sq_le_one`.
* `\label{eq 5}` (lines 244–246): `isSchlicht_oddLift`, `oddLift_sq_eq`.
* `\label{eq 6}` (lines 249–251): `summable_oddGrunskyCoeff_one_sq`,
  `tsum_oddGrunskyCoeff_one_sq_le_one`.
* `\label{eq 8}` (lines 272–290): `sum_four_oddGrunskyCoeff_sq_le_one`,
  `norm_oddGrunskyCoeff_one_one_sq_le_one`,
  `norm_oddGrunskyCoeff_one_one_three_sq_le_one`,
  `norm_oddGrunskyCoeff_one_one_three_five_sq_le_one`.
* `\label{eq 9}` (lines 292–299): `norm_oddGrunskyCoeff_one_one_le_one`,
  `norm_oddGrunskyCoeff_one_three_le`, `norm_oddGrunskyCoeff_one_five_le`,
  `norm_oddGrunskyCoeff_one_seven_le`.
* `\label{eq 13}` (lines 329–333): `hankelBoundF1`, `hankelDomainD1`,
  `mem_hankelDomainD1_oddGrunskyCoeff`.
* `\label{eq 19}` (lines 426–431): `hankelBoundF2`.

## Formalization notes

See `Papers/arxiv_2411_12378/README.md` (`## Formalization Notes`): the intermediate display at
`main.tex:282` repeats $7|\omega_{15}|^2$ in place of $7|\omega_{17}|^2$ (disproved on
$\mathcal{S}$ by `not_forall_sum_four_oddGrunskyCoeff_typo` in `ThirdHankelBound.lean` and
sharply repaired here by `sum_four_oddGrunskyCoeff_sq_le_one`).
-/

public section

open Complex PaperLib.Complex Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2411_12378

/-! ### Section 1: Hankel determinants $H_2(2)$ and $H_3(1)$ -/

/-- Equation (1): for any function $f : \mathbb{C} \to \mathbb{C}$ with Taylor coefficients
$a_n = \mathrm{taylorCoeffZero}\ f\ n$, the second-order Hankel determinant $H_2(2)$ equals
$a_2 a_4 - a_3^2$. -/
theorem taylorHankelDet_two_two (f : ℂ → ℂ) :
    taylorHankelDet f 2 2 =
      taylorCoeffZero f 2 * taylorCoeffZero f 4 - (taylorCoeffZero f 3) ^ 2 := by
  rw [taylorHankelDet_def, coeffHankelDet_two]

/-- Equation (2): for any normalized analytic function $f \in \mathcal{A}$
(`Complex.IsNormalizedAnalytic f`, where $a_1 = 1$), the third-order Hankel determinant $H_3(1)$
satisfies
$H_3(1) = a_3(a_2 a_4 - a_3^2) - a_4(a_4 - a_2 a_3) + a_5(a_3 - a_2^2)$. -/
theorem taylorHankelDet_three_one {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    taylorHankelDet f 3 1 =
      taylorCoeffZero f 3 *
          (taylorCoeffZero f 2 * taylorCoeffZero f 4 - (taylorCoeffZero f 3) ^ 2) -
        taylorCoeffZero f 4 * (taylorCoeffZero f 4 - taylorCoeffZero f 2 * taylorCoeffZero f 3) +
        taylorCoeffZero f 5 * (taylorCoeffZero f 3 - (taylorCoeffZero f 2) ^ 2) := by
  have ha1 : taylorCoeffZero f 1 = 1 := by rw [taylorCoeffZero_one, hf.deriv_zero]
  rw [taylorHankelDet_def, coeffHankelDet_def, Matrix.det_fin_three]
  simp only [coeffHankelMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero, ha1]
  ring

/-! ### Exterior Laurent coefficients and Grunsky coefficients -/

/-- The $n$-th exterior Laurent coefficient $b_n$ of the exterior inversion
$g(\zeta) = (f(\zeta^{-1}))^{-1} = \zeta + b_0 + \sum_{n=1}^\infty b_n \zeta^{-n}$, defined as the
$(n + 1)$-st Taylor coefficient at $0$ of $(\mathrm{dslope}\ f\ 0\ z)^{-1} = z / f(z)$. -/
noncomputable def exteriorLaurentCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  taylorCoeffZero (fun z ↦ (dslope f 0 z)⁻¹) (n + 1)

theorem exteriorLaurentCoeff_def (f : ℂ → ℂ) :
    exteriorLaurentCoeff f = fun n ↦ taylorCoeffZero (fun z ↦ (dslope f 0 z)⁻¹) (n + 1) := by rfl

theorem exteriorLaurentCoeff_apply (f : ℂ → ℂ) (n : ℕ) :
    exteriorLaurentCoeff f n = taylorCoeffZero (fun z ↦ (dslope f 0 z)⁻¹) (n + 1) := by rfl

/-- The $(p, q)$-th Grunsky coefficient $\omega_{p, q}$ of $f : \mathbb{C} \to \mathbb{C}$, defined
from the Faber–Grunsky coefficient `Polynomial.grunskyCoeff (exteriorLaurentCoeff f) p q` by
$\omega_{p, q} = -\frac{1}{p} b_{p, q}$. -/
noncomputable def schlichtGrunskyCoeff (f : ℂ → ℂ) (p q : ℕ) : ℂ :=
  -(((p : ℕ) : ℂ)⁻¹ * Polynomial.grunskyCoeff (exteriorLaurentCoeff f) p q)

theorem schlichtGrunskyCoeff_def (f : ℂ → ℂ) :
    schlichtGrunskyCoeff f =
      fun p q ↦ -(((p : ℕ) : ℂ)⁻¹ * Polynomial.grunskyCoeff (exteriorLaurentCoeff f) p q) := by rfl

theorem schlichtGrunskyCoeff_apply (f : ℂ → ℂ) (p q : ℕ) :
    schlichtGrunskyCoeff f p q =
      -(((p : ℕ) : ℂ)⁻¹ * Polynomial.grunskyCoeff (exteriorLaurentCoeff f) p q) := by rfl

/-- The $(p, q)$-th Grunsky coefficient $\omega_{p, q}^{(2)}$ of the odd square-root lift
$f_2(z) = \sqrt{f(z^2)} = \mathrm{rootTransformDisc}\ 2\ f\ z$. -/
noncomputable def oddGrunskyCoeff (f : ℂ → ℂ) (p q : ℕ) : ℂ :=
  schlichtGrunskyCoeff (rootTransformDisc 2 f) p q

theorem oddGrunskyCoeff_def (f : ℂ → ℂ) :
    oddGrunskyCoeff f = schlichtGrunskyCoeff (rootTransformDisc 2 f) := by rfl

theorem oddGrunskyCoeff_apply (f : ℂ → ℂ) (p q : ℕ) :
    oddGrunskyCoeff f p q = schlichtGrunskyCoeff (rootTransformDisc 2 f) p q := by rfl

/-- Symmetry $\omega_{p, q} = \omega_{q, p}$ of the Grunsky coefficients for $p, q \ge 1$. -/
theorem schlichtGrunskyCoeff_comm (f : ℂ → ℂ) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    schlichtGrunskyCoeff f p q = schlichtGrunskyCoeff f q p := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsymm := Polynomial.mul_grunskyCoeff_comm (exteriorLaurentCoeff f) hp hq
  rw [schlichtGrunskyCoeff_apply, schlichtGrunskyCoeff_apply]
  field_simp [hp0, hq0]
  linear_combination -hsymm

/-- Symmetry $\omega_{p, q}^{(2)} = \omega_{q, p}^{(2)}$ of the Grunsky coefficients of $f_2$
for $p, q \ge 1$. -/
theorem oddGrunskyCoeff_comm (f : ℂ → ℂ) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    oddGrunskyCoeff f p q = oddGrunskyCoeff f q p :=
  schlichtGrunskyCoeff_comm (rootTransformDisc 2 f) hp hq

/-- Specific symmetry $\omega_{31}^{(2)} = \omega_{13}^{(2)}$. -/
theorem oddGrunskyCoeff_three_one (f : ℂ → ℂ) :
    oddGrunskyCoeff f 3 1 = oddGrunskyCoeff f 1 3 :=
  oddGrunskyCoeff_comm f (by norm_num) (by norm_num)

/-- First-row Grunsky coefficient identity $\omega_{1, q} = -b_q$ for $q \ge 1$. -/
theorem schlichtGrunskyCoeff_one (f : ℂ → ℂ) {q : ℕ} (hq : 1 ≤ q) :
    schlichtGrunskyCoeff f 1 q = -exteriorLaurentCoeff f q := by
  rw [schlichtGrunskyCoeff_apply, Nat.cast_one, inv_one, one_mul, Polynomial.grunskyCoeff_def,
    Polynomial.faberPoly_one]
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C,
    HahnSeries.coeff_sub, LaurentSeries.coeff_simplePoleLaurent_natCast,
    HahnSeries.C_apply]
  rw [HahnSeries.coeff_single_of_ne (Nat.cast_ne_zero.mpr (by omega)), sub_zero]

/-- First-row Grunsky coefficient identity $\omega_{1, q}^{(2)} = -b_q^{(2)}$ for the odd
square-root lift $f_2$ and $q \ge 1$. -/
theorem oddGrunskyCoeff_one (f : ℂ → ℂ) {q : ℕ} (hq : 1 ≤ q) :
    oddGrunskyCoeff f 1 q = -exteriorLaurentCoeff (rootTransformDisc 2 f) q :=
  schlichtGrunskyCoeff_one (rootTransformDisc 2 f) hq

/-! ### Taylor coefficient calculus at the origin and exterior schlicht expansion -/

private lemma dslope_ne_zero_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 := by
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [hf.isNormalizedAnalytic.dslope_zero]; exact one_ne_zero
  · rw [hf.isNormalizedAnalytic.dslope_eq_div hz0]
    exact div_ne_zero
      (fun hfz ↦ hz0 (hf.injOn hz (mem_ball_self one_pos) (hfz.trans hf.map_zero.symm))) hz0

private lemma differentiableOn_inv_dslope_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f) :
    DifferentiableOn ℂ (fun z ↦ (dslope f 0 z)⁻¹) (ball 0 1) :=
  hf.isNormalizedAnalytic.differentiableOn_dslope.inv fun _ hz ↦ dslope_ne_zero_of_isSchlicht hf hz

/-- For every univalent function $f \in \mathcal{S}$, the exterior inversion
$g(\zeta) = (f(\zeta^{-1}))^{-1}$ satisfies `Complex.HasExteriorSchlichtExpansion` on
$\{|\zeta| > 1\}$ with constant term $b_0 = \mathrm{exteriorLaurentCoeff}\ f\ 0$ and coefficients
$b_n = \mathrm{exteriorLaurentCoeff}\ f\ n$. -/
theorem hasExteriorSchlichtExpansion_inv_comp_inv {f : ℂ → ℂ} (hf : IsSchlicht f) :
    HasExteriorSchlichtExpansion (fun ζ ↦ (f ζ⁻¹)⁻¹)
      (exteriorLaurentCoeff f 0) (exteriorLaurentCoeff f) := by
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf_ne : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → z ≠ 0 → f z ≠ 0 := fun hz hz0 hfz ↦
    hz0 (hf.injOn hz h0_mem (hfz.trans hf.map_zero.symm))
  have hinv_mem : ∀ {ζ : ℂ}, 1 < ‖ζ‖ → ζ⁻¹ ∈ ball (0 : ℂ) 1 := fun hζ ↦ by
    rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ hζ
  let q : ℂ → ℂ := fun z ↦ (dslope f 0 z)⁻¹
  have hq_diff : DifferentiableOn ℂ q (ball 0 1) := differentiableOn_inv_dslope_of_isSchlicht hf
  have hq0 : taylorCoeffZero q 0 = 1 := by
    rw [taylorCoeffZero_zero]; dsimp [q]; rw [hf.isNormalizedAnalytic.dslope_zero, inv_one]
  refine hasExteriorSchlichtExpansion_iff.mpr ⟨fun ζ hζ ↦ ?_, fun ζ₁ hζ₁ ζ₂ hζ₂ heq ↦ ?_,
    fun ζ hζ ↦ ?_⟩
  · have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hζ)
    exact ((hf.differentiableOn ζ⁻¹ (hinv_mem hζ)).comp ζ
      (differentiableWithinAt_inv hζ0 {z : ℂ | 1 < ‖z‖})
      fun _ hw ↦ hinv_mem hw).inv (hf_ne (hinv_mem hζ) (inv_ne_zero hζ0))
  · exact inv_inj.mp (hf.injOn (hinv_mem hζ₁) (hinv_mem hζ₂) (inv_inj.mp heq))
  · have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hζ)
    have hinv_ne : ζ⁻¹ ≠ 0 := inv_ne_zero hζ0
    have hfz_ne : f ζ⁻¹ ≠ 0 := hf_ne (hinv_mem hζ) hinv_ne
    have hsum_q := hasSum_taylorCoeffZero_mul_pow hq_diff (hinv_mem hζ)
    have hshift : HasSum (fun n : ℕ ↦ taylorCoeffZero q (n + 2) * (ζ⁻¹) ^ (n + 2))
        (q ζ⁻¹ - 1 - exteriorLaurentCoeff f 0 * ζ⁻¹) := by
      have h2 := (hasSum_nat_add_iff' 2).mpr hsum_q
      simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
        hq0, pow_one, exteriorLaurentCoeff_apply, sub_sub] using h2
    have hg_eq : (f ζ⁻¹)⁻¹ - ζ - exteriorLaurentCoeff f 0 =
        ζ * (q ζ⁻¹ - 1 - exteriorLaurentCoeff f 0 * ζ⁻¹) := by
      dsimp [q]
      rw [hf.isNormalizedAnalytic.dslope_eq_div hinv_ne, inv_div]
      field_simp [hζ0, hfz_ne]
    rw [hg_eq]
    refine (hshift.mul_left ζ).congr_fun fun n ↦ ?_
    have hexp : ζ * (ζ⁻¹) ^ (n + 2) = ζ ^ (-((n + 1 : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast, inv_pow, show n + 2 = (n + 1) + 1 by omega, pow_succ ζ (n + 1)]
      field_simp [hζ0]
    rw [exteriorLaurentCoeff_apply, show n + 1 + 1 = n + 2 from rfl, ← hexp]; ring

/-- First-row Grunsky summability for $f \in \mathcal{S}$:
$\sum_{q=1}^\infty q |\omega_{1, q}|^2 < \infty$. -/
theorem summable_mul_norm_schlichtGrunskyCoeff_one_sq {f : ℂ → ℂ} (hf : IsSchlicht f) :
    Summable (fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) * ‖schlichtGrunskyCoeff f 1 (q + 1)‖ ^ 2) := by
  have h := summable_mul_norm_sq_of_hasExteriorSchlichtExpansion
    (hasExteriorSchlichtExpansion_inv_comp_inv hf)
  refine h.congr fun q ↦ ?_
  rw [schlichtGrunskyCoeff_one f (by omega), norm_neg]

/-- Equation (3) for $x_1 = 1$ and $x_p = 0$ ($p \ge 2$): for $f \in \mathcal{S}$,
$\sum_{q=1}^\infty q |\omega_{1, q}|^2 \le 1$. -/
theorem tsum_mul_norm_schlichtGrunskyCoeff_one_sq_le_one {f : ℂ → ℂ} (hf : IsSchlicht f) :
    (∑' q : ℕ, ((q + 1 : ℕ) : ℝ) * ‖schlichtGrunskyCoeff f 1 (q + 1)‖ ^ 2) ≤ 1 := by
  have h := tsum_mul_norm_sq_le_one_of_hasExteriorSchlichtExpansion
    (hasExteriorSchlichtExpansion_inv_comp_inv hf)
  refine le_trans (le_of_eq ?_) h
  refine tsum_congr fun q ↦ ?_
  rw [schlichtGrunskyCoeff_one f (by omega), norm_neg]

private lemma taylorCoeffZero_congr_nhds_zero {f₁ f₂ : ℂ → ℂ}
    (h : f₁ =ᶠ[𝓝 (0 : ℂ)] f₂) (n : ℕ) :
    taylorCoeffZero f₁ n = taylorCoeffZero f₂ n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, h.iteratedDeriv_eq n]

private lemma taylorCoeffZero_mul_at_zero {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    taylorCoeffZero (fun z ↦ f z * g z) n =
      ∑ i ∈ Finset.range (n + 1), taylorCoeffZero f i * taylorCoeffZero g (n - i) := by
  have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [taylorCoeffZero_def,
    iteratedDeriv_fun_mul (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top), Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ n := Finset.mem_range_succ_iff.mp hi
  have hfi : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hfs : ((n - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  have hchoose : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  rw [taylorCoeffZero_def, taylorCoeffZero_def]; field_simp [hfn, hfi, hfs]
  linear_combination iteratedDeriv i f 0 * iteratedDeriv (n - i) g 0 * hchoose

private lemma taylorCoeffZero_const_at_zero (c : ℂ) (n : ℕ) :
    taylorCoeffZero (fun _ ↦ c) n = if n = 0 then c else 0 := by
  cases n with
  | zero => simp
  | succ _ => simp [taylorCoeffZero_def, iteratedDeriv_const]

/-- For $f \in \mathcal{S}$, the constant term $b_0$ of the exterior expansion of
$1 / f(1/\zeta)$ equals $-a_2$. -/
theorem exteriorLaurentCoeff_zero_eq {f : ℂ → ℂ} (hf : IsSchlicht f) :
    exteriorLaurentCoeff f 0 = -taylorCoeffZero f 2 := by
  let q : ℂ → ℂ := fun z ↦ (dslope f 0 z)⁻¹
  have h0_nhds : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
  have hq_an : AnalyticAt ℂ q 0 := (differentiableOn_inv_dslope_of_isSchlicht hf).analyticAt h0_nhds
  have hd_an : AnalyticAt ℂ (dslope f 0) 0 :=
    hf.isNormalizedAnalytic.differentiableOn_dslope.analyticAt h0_nhds
  have hev : (fun z ↦ q z * dslope f 0 z) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℂ) := by
    filter_upwards [h0_nhds] with z hz using inv_mul_cancel₀ (dslope_ne_zero_of_isSchlicht hf hz)
  have h1 := (taylorCoeffZero_congr_nhds_zero hev 1).trans (taylorCoeffZero_const_at_zero 1 1)
  rw [taylorCoeffZero_mul_at_zero hq_an hd_an 1, Finset.sum_range_succ, Finset.sum_range_one,
    taylorCoeffZero_zero,
    show q 0 = 1 by dsimp [q]; rw [hf.isNormalizedAnalytic.dslope_zero, inv_one],
    hf.isNormalizedAnalytic.taylorCoeffZero_dslope 1,
    hf.isNormalizedAnalytic.taylorCoeffZero_dslope 0, taylorCoeffZero_one f, hf.deriv_zero] at h1
  simp only [Nat.one_ne_zero, ↓reduceIte] at h1
  rw [exteriorLaurentCoeff_apply]
  linear_combination h1

/-- For $f \in \mathcal{S}$, the $\zeta^{-1}$-coefficient $b_1$ of the exterior expansion of
$1 / f(1/\zeta)$ equals $a_2^2 - a_3$. -/
theorem exteriorLaurentCoeff_one_eq {f : ℂ → ℂ} (hf : IsSchlicht f) :
    exteriorLaurentCoeff f 1 = (taylorCoeffZero f 2) ^ 2 - taylorCoeffZero f 3 := by
  let q : ℂ → ℂ := fun z ↦ (dslope f 0 z)⁻¹
  have h0_nhds : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
  have hq_an : AnalyticAt ℂ q 0 := (differentiableOn_inv_dslope_of_isSchlicht hf).analyticAt h0_nhds
  have hd_an : AnalyticAt ℂ (dslope f 0) 0 :=
    hf.isNormalizedAnalytic.differentiableOn_dslope.analyticAt h0_nhds
  have hev : (fun z ↦ q z * dslope f 0 z) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℂ) := by
    filter_upwards [h0_nhds] with z hz using inv_mul_cancel₀ (dslope_ne_zero_of_isSchlicht hf hz)
  have h2 := (taylorCoeffZero_congr_nhds_zero hev 2).trans (taylorCoeffZero_const_at_zero 1 2)
  have hq1 : taylorCoeffZero q 1 = -taylorCoeffZero f 2 := exteriorLaurentCoeff_zero_eq hf
  rw [taylorCoeffZero_mul_at_zero hq_an hd_an 2, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, taylorCoeffZero_zero,
    show q 0 = 1 by dsimp [q]; rw [hf.isNormalizedAnalytic.dslope_zero, inv_one],
    hq1, hf.isNormalizedAnalytic.taylorCoeffZero_dslope 2,
    hf.isNormalizedAnalytic.taylorCoeffZero_dslope 1,
    hf.isNormalizedAnalytic.taylorCoeffZero_dslope 0, taylorCoeffZero_one f, hf.deriv_zero] at h2
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte] at h2
  rw [exteriorLaurentCoeff_apply]
  linear_combination h2

/-- Classical inequality $|a_3 - a_2^2| \le 1$ for every univalent function $f \in \mathcal{S}$,
derived from Gronwall's area theorem applied to $1 / f(1/\zeta)$. -/
theorem norm_taylorCoeffZero_three_sub_sq_le_one {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖taylorCoeffZero f 3 - (taylorCoeffZero f 2) ^ 2‖ ≤ 1 := by
  have hb1 := norm_coeff_one_le_one_of_hasExteriorSchlichtExpansion
    (hasExteriorSchlichtExpansion_inv_comp_inv hf)
  rw [exteriorLaurentCoeff_one_eq hf, ← norm_neg] at hb1
  simpa only [neg_sub] using hb1

/-! ### Odd square-root lift $f_2(z) = \sqrt{f(z^2)}$ and Equations (5), (6), (8), (9) -/

/-- Equation (5): for $f \in \mathcal{S}$, the square-root transform
$f_2 = \mathrm{rootTransformDisc}\ 2\ f$ belongs to $\mathcal{S}$. -/
theorem isSchlicht_oddLift {f : ℂ → ℂ} (hf : IsSchlicht f) :
    IsSchlicht (rootTransformDisc 2 f) :=
  PaperLib.Complex.IsSchlicht.isSchlicht_rootTransformDisc hf (by norm_num)

/-- Equation (5): on the open unit disc $B(0, 1)$, $f_2(z)^2 = f(z^2)$. -/
theorem oddLift_sq_eq {f : ℂ → ℂ} (hf : IsSchlicht f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (rootTransformDisc 2 f z) ^ 2 = f (z ^ 2) :=
  rootTransformDisc_pow_eq (by norm_num) hf.isNormalizedAnalytic
    (fun _ hw ↦ dslope_ne_zero_of_isSchlicht hf hw) hz

/-- Summability of the odd-index first-row Grunsky series
$\sum_{q=0}^\infty (2q + 1) |\omega_{1, 2q+1}^{(2)}|^2$. -/
theorem summable_oddGrunskyCoeff_one_sq {f : ℂ → ℂ} (hf : IsSchlicht f) :
    Summable (fun q : ℕ ↦ ((2 * q + 1 : ℕ) : ℝ) * ‖oddGrunskyCoeff f 1 (2 * q + 1)‖ ^ 2) := by
  have hsum := summable_mul_norm_schlichtGrunskyCoeff_one_sq (isSchlicht_oddLift hf)
  exact hsum.comp_injective fun a b (hab : 2 * a = 2 * b) ↦ by omega

/-- Equation (6) at $x_1 = 1$, $x_{2p-1} = 0$ ($p \ge 2$): for $f \in \mathcal{S}$,
$\sum_{q=0}^\infty (2q + 1) |\omega_{1, 2q+1}^{(2)}|^2 \le 1$. -/
theorem tsum_oddGrunskyCoeff_one_sq_le_one {f : ℂ → ℂ} (hf : IsSchlicht f) :
    (∑' q : ℕ, ((2 * q + 1 : ℕ) : ℝ) * ‖oddGrunskyCoeff f 1 (2 * q + 1)‖ ^ 2) ≤ 1 := by
  have hsum := summable_mul_norm_schlichtGrunskyCoeff_one_sq (isSchlicht_oddLift hf)
  have hle := tsum_mul_norm_schlichtGrunskyCoeff_one_sq_le_one (isSchlicht_oddLift hf)
  have hinj : Function.Injective (fun q : ℕ ↦ 2 * q) := fun a b (hab : 2 * a = 2 * b) ↦ by omega
  refine (summable_oddGrunskyCoeff_one_sq hf).tsum_le_of_sum_range_le fun N ↦ ?_
  have himg := hsum.sum_le_tsum ((Finset.range N).image (fun q ↦ 2 * q)) fun _ _ ↦ by positivity
  rw [Finset.sum_image fun a _ b _ hab ↦ hinj hab] at himg
  exact himg.trans hle

/-- Consequence of Equation (8) at $x_1 = 1, x_3 = 0$: for $f \in \mathcal{S}$,
$|\omega_{11}|^2 + 3|\omega_{13}|^2 + 5|\omega_{15}|^2 + 7|\omega_{17}|^2 \le 1$. -/
theorem sum_four_oddGrunskyCoeff_sq_le_one {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖oddGrunskyCoeff f 1 1‖ ^ 2 + 3 * ‖oddGrunskyCoeff f 1 3‖ ^ 2 +
      5 * ‖oddGrunskyCoeff f 1 5‖ ^ 2 + 7 * ‖oddGrunskyCoeff f 1 7‖ ^ 2 ≤ 1 := by
  have hfin := ((summable_oddGrunskyCoeff_one_sq hf).sum_le_tsum (Finset.range 4)
    fun _ _ ↦ by positivity).trans (tsum_oddGrunskyCoeff_one_sq_le_one hf)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hfin
  norm_num at hfin
  exact hfin

/-- First partial sum bound $|\omega_{11}|^2 \le 1$. -/
theorem norm_oddGrunskyCoeff_one_one_sq_le_one {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖oddGrunskyCoeff f 1 1‖ ^ 2 ≤ 1 := by
  have h := sum_four_oddGrunskyCoeff_sq_le_one hf
  nlinarith [sq_nonneg ‖oddGrunskyCoeff f 1 3‖, sq_nonneg ‖oddGrunskyCoeff f 1 5‖,
    sq_nonneg ‖oddGrunskyCoeff f 1 7‖]

/-- Second partial sum bound $|\omega_{11}|^2 + 3|\omega_{13}|^2 \le 1$. -/
theorem norm_oddGrunskyCoeff_one_one_three_sq_le_one {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖oddGrunskyCoeff f 1 1‖ ^ 2 + 3 * ‖oddGrunskyCoeff f 1 3‖ ^ 2 ≤ 1 := by
  have h := sum_four_oddGrunskyCoeff_sq_le_one hf
  nlinarith [sq_nonneg ‖oddGrunskyCoeff f 1 5‖, sq_nonneg ‖oddGrunskyCoeff f 1 7‖]

/-- Third partial sum bound $|\omega_{11}|^2 + 3|\omega_{13}|^2 + 5|\omega_{15}|^2 \le 1$. -/
theorem norm_oddGrunskyCoeff_one_one_three_five_sq_le_one {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖oddGrunskyCoeff f 1 1‖ ^ 2 + 3 * ‖oddGrunskyCoeff f 1 3‖ ^ 2 +
      5 * ‖oddGrunskyCoeff f 1 5‖ ^ 2 ≤ 1 := by
  have h := sum_four_oddGrunskyCoeff_sq_le_one hf
  nlinarith [sq_nonneg ‖oddGrunskyCoeff f 1 7‖]

/-- Equation (9), first inequality: $|\omega_{11}| \le 1$. -/
theorem norm_oddGrunskyCoeff_one_one_le_one {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖oddGrunskyCoeff f 1 1‖ ≤ 1 := by
  have h := norm_oddGrunskyCoeff_one_one_sq_le_one hf
  nlinarith [norm_nonneg (oddGrunskyCoeff f 1 1)]

/-- Equation (9), second inequality:
$|\omega_{13}| \le \frac{1}{\sqrt{3}}\sqrt{1 - |\omega_{11}|^2}$. -/
theorem norm_oddGrunskyCoeff_one_three_le {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖oddGrunskyCoeff f 1 3‖ ≤
      1 / Real.sqrt 3 * Real.sqrt (1 - ‖oddGrunskyCoeff f 1 1‖ ^ 2) := by
  have h := norm_oddGrunskyCoeff_one_one_three_sq_le_one hf
  have hdiv : ‖oddGrunskyCoeff f 1 3‖ ^ 2 ≤ (1 - ‖oddGrunskyCoeff f 1 1‖ ^ 2) / 3 := by linarith
  have hsqrt := Real.sqrt_le_sqrt hdiv
  rw [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_div (by nlinarith [sq_nonneg ‖oddGrunskyCoeff f 1 3‖]),
    div_eq_inv_mul, ← one_div] at hsqrt
  exact hsqrt

/-- Equation (9), third inequality:
$|\omega_{15}| \le \frac{1}{\sqrt{5}}\sqrt{1 - |\omega_{11}|^2 - 3|\omega_{13}|^2}$. -/
theorem norm_oddGrunskyCoeff_one_five_le {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖oddGrunskyCoeff f 1 5‖ ≤
      1 / Real.sqrt 5 *
        Real.sqrt (1 - ‖oddGrunskyCoeff f 1 1‖ ^ 2 - 3 * ‖oddGrunskyCoeff f 1 3‖ ^ 2) := by
  have h := norm_oddGrunskyCoeff_one_one_three_five_sq_le_one hf
  have hdiv : ‖oddGrunskyCoeff f 1 5‖ ^ 2 ≤
      (1 - ‖oddGrunskyCoeff f 1 1‖ ^ 2 - 3 * ‖oddGrunskyCoeff f 1 3‖ ^ 2) / 5 := by linarith
  have hsqrt := Real.sqrt_le_sqrt hdiv
  rw [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_div (by nlinarith [sq_nonneg ‖oddGrunskyCoeff f 1 5‖]),
    div_eq_inv_mul, ← one_div] at hsqrt
  exact hsqrt

/-- Equation (9), fourth inequality:
$|\omega_{17}| \le
\frac{1}{\sqrt{7}}\sqrt{1 - |\omega_{11}|^2 - 3|\omega_{13}|^2 - 5|\omega_{15}|^2}$. -/
theorem norm_oddGrunskyCoeff_one_seven_le {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖oddGrunskyCoeff f 1 7‖ ≤
      1 / Real.sqrt 7 *
        Real.sqrt (1 - ‖oddGrunskyCoeff f 1 1‖ ^ 2 - 3 * ‖oddGrunskyCoeff f 1 3‖ ^ 2 -
          5 * ‖oddGrunskyCoeff f 1 5‖ ^ 2) := by
  have h := sum_four_oddGrunskyCoeff_sq_le_one hf
  have hdiv : ‖oddGrunskyCoeff f 1 7‖ ^ 2 ≤
      (1 - ‖oddGrunskyCoeff f 1 1‖ ^ 2 - 3 * ‖oddGrunskyCoeff f 1 3‖ ^ 2 -
        5 * ‖oddGrunskyCoeff f 1 5‖ ^ 2) / 7 := by linarith
  have hsqrt := Real.sqrt_le_sqrt hdiv
  rw [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_div (by nlinarith [sq_nonneg ‖oddGrunskyCoeff f 1 7‖]),
    div_eq_inv_mul, ← one_div] at hsqrt
  exact hsqrt

/-! ### Domain $D_1$ and bounding functions $F_1(x, y)$ and $F_2(x, y)$ -/

/-- The optimization domain
$D_1 = \{(x, y) \in \mathbb{R}^2 :
0 \le x \le 1,\ 0 \le y \le \frac{1}{\sqrt{3}}\sqrt{1 - x^2}\}$. -/
def hankelDomainD1 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧
    p.2 ≤ 1 / Real.sqrt 3 * Real.sqrt (1 - p.1 ^ 2)}

theorem hankelDomainD1_def :
    hankelDomainD1 =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧
        p.2 ≤ 1 / Real.sqrt 3 * Real.sqrt (1 - p.1 ^ 2)} := by
  rfl

@[simp]
theorem mem_hankelDomainD1_iff {p : ℝ × ℝ} :
    p ∈ hankelDomainD1 ↔
      0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 / Real.sqrt 3 * Real.sqrt (1 - p.1 ^ 2) := by rfl

/-- For every $(x, y) \in D_1$, $x^2 + 3 y^2 \le 1$ (equivalently $0 \le 1 - x^2 - 3y^2$). -/
theorem sub_sq_sub_three_mul_sq_nonneg_of_mem_hankelDomainD1 {x y : ℝ}
    (h : (x, y) ∈ hankelDomainD1) : 0 ≤ 1 - x ^ 2 - 3 * y ^ 2 := by
  rcases mem_hankelDomainD1_iff.mp h with ⟨hx0, hx1, hy0, hy⟩
  have hx_sq : 0 ≤ 1 - x ^ 2 := by nlinarith
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hy_mul : Real.sqrt 3 * y ≤ Real.sqrt (1 - x ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hy h3.le
    rwa [← mul_assoc, mul_one_div_cancel h3.ne', one_mul] at h1
  have hsq := pow_le_pow_left₀ (by positivity) hy_mul 2
  rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hx_sq] at hsq
  linarith

/-- For every univalent function $f \in \mathcal{S}$, the pair
$(|\omega_{11}|, |\omega_{13}|)$ belongs to $D_1$. -/
theorem mem_hankelDomainD1_oddGrunskyCoeff {f : ℂ → ℂ} (hf : IsSchlicht f) :
    (‖oddGrunskyCoeff f 1 1‖, ‖oddGrunskyCoeff f 1 3‖) ∈ hankelDomainD1 :=
  mem_hankelDomainD1_iff.mpr ⟨norm_nonneg _, norm_oddGrunskyCoeff_one_one_le_one hf,
    norm_nonneg _, norm_oddGrunskyCoeff_one_three_le hf⟩

/-- Equation (13): the second-order Hankel determinant bounding function
$F_1(x, y) = \frac{4}{\sqrt{5}} x \sqrt{1 - x^2 - 3y^2} + x^4 + 4y^2$. -/
noncomputable def hankelBoundF1 (x y : ℝ) : ℝ :=
  4 / Real.sqrt 5 * x * Real.sqrt (1 - x ^ 2 - 3 * y ^ 2) + x ^ 4 + 4 * y ^ 2

theorem hankelBoundF1_def :
    hankelBoundF1 = fun x y ↦
      4 / Real.sqrt 5 * x * Real.sqrt (1 - x ^ 2 - 3 * y ^ 2) + x ^ 4 + 4 * y ^ 2 := by rfl

theorem hankelBoundF1_apply (x y : ℝ) :
    hankelBoundF1 x y =
      4 / Real.sqrt 5 * x * Real.sqrt (1 - x ^ 2 - 3 * y ^ 2) + x ^ 4 + 4 * y ^ 2 := by rfl

/-- Equation (19): the third-order Hankel determinant bounding function
$F_2(x, y) = \left(\frac{2}{\sqrt{7}} + 4xy + 2x^3\right)\sqrt{1 - x^2 - 3y^2}
+ \frac{4}{5} - \frac{4}{5}x^2 - \frac{12}{5}y^2 + 3x^2y^2 + 2y^3$. -/
noncomputable def hankelBoundF2 (x y : ℝ) : ℝ :=
  (2 / Real.sqrt 7 + 4 * x * y + 2 * x ^ 3) * Real.sqrt (1 - x ^ 2 - 3 * y ^ 2) +
    4 / 5 - 4 / 5 * x ^ 2 - 12 / 5 * y ^ 2 + 3 * x ^ 2 * y ^ 2 + 2 * y ^ 3

theorem hankelBoundF2_def :
    hankelBoundF2 = fun x y ↦
      (2 / Real.sqrt 7 + 4 * x * y + 2 * x ^ 3) * Real.sqrt (1 - x ^ 2 - 3 * y ^ 2) +
        4 / 5 - 4 / 5 * x ^ 2 - 12 / 5 * y ^ 2 + 3 * x ^ 2 * y ^ 2 + 2 * y ^ 3 := by rfl

theorem hankelBoundF2_apply (x y : ℝ) :
    hankelBoundF2 x y =
      (2 / Real.sqrt 7 + 4 * x * y + 2 * x ^ 3) * Real.sqrt (1 - x ^ 2 - 3 * y ^ 2) +
        4 / 5 - 4 / 5 * x ^ 2 - 12 / 5 * y ^ 2 + 3 * x ^ 2 * y ^ 2 + 2 * y ^ 3 := by rfl

end Papers.arxiv_2411_12378
