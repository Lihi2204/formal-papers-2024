module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariángeles Gómez-Molleda, Joan-C. Lario,
   "Ruler and compass constructions in the Lemniscate and the 17-gon", arXiv:2410.14349 (v1),
   https://arxiv.org/abs/2410.14349v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Lemniscate
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Addition

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bernoulli Lemniscate, Arc Length, Lemniscate Sine, and Fagnano Addition

This module formalizes the analytic and geometric foundations of the Bernoulli lemniscate
$(x^2 + y^2)^2 = x^2 - y^2$ (polar equation $r^2 = \cos(2\theta)$), the elliptic arc-length
integral $s(r) = \int_0^r (1 - x^4)^{-1/2}\,dx$, the petal length $\omega = 2 s(1)$, the real
and complex lemniscate sine functions $\varphi(s)$ and $\varphi_{\mathbb{C}}(z)$ (Gauss's
$\mathrm{sl}$), periodicity over $\Lambda = \mathbb{Z}(1 + i)\omega + \mathbb{Z}(1 - i)\omega$,
and Fagnano's addition and subtraction laws.

## Main declarations

* `Papers.arxiv_2410_14349.lemniscateSet`,
  `Papers.arxiv_2410_14349.polarLemniscatePoint`,
  `Papers.arxiv_2410_14349.polarLemniscatePoint_mem_lemniscateSet_iff`:
  the Bernoulli lemniscate in `EuclideanSpace ℝ (Fin 2)` and its polar characterization.
* `Papers.arxiv_2410_14349.lemniscatePetalLength`,
  `Papers.arxiv_2410_14349.lemniscateArcLength`,
  `Papers.arxiv_2410_14349.lemniscateArcLength_one`,
  `Papers.arxiv_2410_14349.strictMonoOn_lemniscateArcLength_Ioo`:
  petal length $\omega$ and the arc-length elliptic integral $s(r)$ on $(-1, 1)$.
* `Papers.arxiv_2410_14349.lemniscateSin`,
  `Papers.arxiv_2410_14349.lemniscateSinDeriv`,
  `Papers.arxiv_2410_14349.lemniscateSinDeriv_sq`,
  `Papers.arxiv_2410_14349.lemniscateSin_periodic`,
  `Papers.arxiv_2410_14349.lemniscateSin_antiperiodic`,
  `Papers.arxiv_2410_14349.lemniscateArcLength_lemniscateSin`,
  `Papers.arxiv_2410_14349.lemniscateSin_lemniscateArcLength`:
  real lemniscate sine $\varphi(s)$ inverting $s(r)$ on $[-\omega/2, \omega/2]$.
* `Papers.arxiv_2410_14349.lemniscateSin_add`,
  `Papers.arxiv_2410_14349.lemniscateSin_sub`,
  `Papers.arxiv_2410_14349.fagnano_arcLength_add`,
  `Papers.arxiv_2410_14349.fagnano_arcLength_sub`:
  Fagnano--Euler addition and subtraction laws.
* `Papers.arxiv_2410_14349.complexLemniscateSin`,
  `Papers.arxiv_2410_14349.complexLemniscateSinDeriv`,
  `Papers.arxiv_2410_14349.complexLemniscateSin_conj`,
  `Papers.arxiv_2410_14349.complexLemniscateSin_add_lattice`,
  `Papers.arxiv_2410_14349.complexLemniscateSinDeriv_sq`:
  complex lemniscate sine $\varphi_{\mathbb{C}}(z)$ with period lattice
  $\Lambda = \mathbb{Z}(1 + i)\omega + \mathbb{Z}(1 - i)\omega$.

## Source correspondence

* Section 1 (lines 127--176 of
  `Arxiv_main_lemniscate.tex`):
  - Affine and polar lemniscate equations (`(x^2+y^2)^2 = x^2-y^2`, `r^2 = \cos(2\theta)`):
    `lemniscateSet`, `polarLemniscatePoint`, `polarLemniscatePoint_mem_lemniscateSet_iff`.
  - Arc-length integral `s(r)` and petal length `\omega`:
    `lemniscateArcLength`, `lemniscatePetalLength`, `lemniscateArcLength_one`.
  - Elliptic function `\varphi(s)` with lattice `\Lambda` and conjugation symmetry:
    `lemniscateSin`, `complexLemniscateSin`, `complexLemniscateSin_conj`,
    `complexLemniscateSin_add_lattice`.
  - Fagnano--Euler addition law:
    `lemniscateSin_add`, `fagnano_arcLength_add`, `fagnano_arcLength_sub`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_14349

open EuclideanGeometry MeasureTheory Real Set TauCeti.Real

/-! ### Affine and polar equations of the Bernoulli lemniscate -/

/-- The Bernoulli lemniscate $\{(x, y) \in \mathbb{R}^2 \mid (x^2 + y^2)^2 = x^2 - y^2\}$. -/
@[expose] def lemniscateSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (p 0 ^ 2 + p 1 ^ 2) ^ 2 = p 0 ^ 2 - p 1 ^ 2}

/-- Definitional unfolding of `lemniscateSet`. -/
lemma lemniscateSet_def :
    lemniscateSet = {p : EuclideanSpace ℝ (Fin 2) | (p 0 ^ 2 + p 1 ^ 2) ^ 2 = p 0 ^ 2 - p 1 ^ 2} :=
  rfl

/-- Membership characterization for `lemniscateSet`. -/
@[simp, grind =]
lemma mem_lemniscateSet_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ lemniscateSet ↔ (p 0 ^ 2 + p 1 ^ 2) ^ 2 = p 0 ^ 2 - p 1 ^ 2 :=
  Iff.rfl

/-- The origin `(0, 0)` lies on `lemniscateSet`. -/
lemma zero_mem_lemniscateSet : planarPoint 0 0 ∈ lemniscateSet := by
  simp

/-- The right vertex `(1, 0)` lies on `lemniscateSet`. -/
lemma one_zero_mem_lemniscateSet : planarPoint 1 0 ∈ lemniscateSet := by
  simp

/-- The left vertex `(-1, 0)` lies on `lemniscateSet`. -/
lemma neg_one_zero_mem_lemniscateSet : planarPoint (-1) 0 ∈ lemniscateSet := by
  simp

/-- A point written in polar coordinates $r_\theta = (r \cos\theta, r \sin\theta)$. -/
@[expose] noncomputable def polarLemniscatePoint (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (r * cos θ) (r * sin θ)

/-- Definitional unfolding of `polarLemniscatePoint`. -/
lemma polarLemniscatePoint_def (r θ : ℝ) :
    polarLemniscatePoint r θ = planarPoint (r * cos θ) (r * sin θ) :=
  rfl

/-- Polar membership characterization: $r_\theta$ lies on the lemniscate if and only if
$r = 0$ or $r^2 = \cos(2\theta)$. -/
theorem polarLemniscatePoint_mem_lemniscateSet_iff (r θ : ℝ) :
    polarLemniscatePoint r θ ∈ lemniscateSet ↔ r = 0 ∨ r ^ 2 = cos (2 * θ) := by
  rw [polarLemniscatePoint_def, mem_lemniscateSet_iff, planarPoint_apply_zero,
    planarPoint_apply_one]
  have h1 : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by
    calc (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 * (cos θ ^ 2 + sin θ ^ 2) := by ring
      _ = r ^ 2 := by rw [cos_sq_add_sin_sq, mul_one]
  have h2 : (r * cos θ) ^ 2 - (r * sin θ) ^ 2 = r ^ 2 * cos (2 * θ) := by
    rw [cos_two_mul']
    ring
  rw [h1, h2]
  constructor
  · intro h
    have hfac : r ^ 2 * (r ^ 2 - cos (2 * θ)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hfac with hr2 | hcos
    · exact Or.inl (sq_eq_zero_iff.mp hr2)
    · exact Or.inr (sub_eq_zero.mp hcos)
  · rintro (rfl | hr2)
    · simp
    · rw [hr2]
      ring

/-- Sufficient polar condition $r^2 = \cos(2\theta)$ for $r_\theta \in \mathrm{lemniscateSet}$. -/
theorem polarLemniscatePoint_mem_lemniscateSet_of_sq_eq {r θ : ℝ} (h : r ^ 2 = cos (2 * θ)) :
    polarLemniscatePoint r θ ∈ lemniscateSet :=
  (polarLemniscatePoint_mem_lemniscateSet_iff r θ).mpr (Or.inr h)

/-! ### Petal length and arc-length elliptic integral -/

/-- The length $\omega = 2 \int_0^1 (1 - x^4)^{-1/2}\,dx$ of one petal of the lemniscate. -/
@[expose] noncomputable def lemniscatePetalLength : ℝ :=
  lemniscateConstant

/-- Definitional unfolding of `lemniscatePetalLength`. -/
lemma lemniscatePetalLength_def : lemniscatePetalLength = lemniscateConstant :=
  rfl

/-- Positivity $0 < \omega$ of the petal length. -/
theorem lemniscatePetalLength_pos : 0 < lemniscatePetalLength :=
  lemniscateConstant_pos

/-- Relation $\omega = \sqrt{2}\,K(1/\sqrt{2})$ with the complete elliptic integral. -/
theorem lemniscatePetalLength_eq_sqrt_two_mul_legendreK :
    lemniscatePetalLength = √2 * legendreK (1 / √2) :=
  lemniscateConstant_eq_sqrt_two_mul_legendreK

/-- The lemniscate arc-length function $s(r) = \int_0^r (1 - x^4)^{-1/2}\,dx$. -/
@[expose] noncomputable def lemniscateArcLength (r : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..r, (1 - x ^ 4) ^ (-1 / 2 : ℝ)

/-- Definitional unfolding of `lemniscateArcLength`. -/
lemma lemniscateArcLength_def (r : ℝ) :
    lemniscateArcLength r = ∫ x in (0 : ℝ)..r, (1 - x ^ 4) ^ (-1 / 2 : ℝ) :=
  rfl

/-- The arc length at $r = 0$ is $s(0) = 0$. -/
@[simp]
theorem lemniscateArcLength_zero : lemniscateArcLength 0 = 0 := by
  simp [lemniscateArcLength_def]

/-- The arc length at $r = 1$ is half a petal length: $s(1) = \omega / 2$. -/
@[simp]
theorem lemniscateArcLength_one : lemniscateArcLength 1 = lemniscatePetalLength / 2 := by
  rw [lemniscateArcLength_def, lemniscatePetalLength_def, lemniscateConstant_def]
  ring

/-- Oddness $s(-r) = -s(r)$ of the arc-length integral. -/
@[simp]
theorem lemniscateArcLength_neg (r : ℝ) : lemniscateArcLength (-r) = -lemniscateArcLength r := by
  rw [lemniscateArcLength_def, lemniscateArcLength_def]
  have h := intervalIntegral.integral_comp_neg (fun x : ℝ ↦ (1 - x ^ 4) ^ (-1 / 2 : ℝ))
    (a := 0) (b := r)
  have hev : (fun x : ℝ ↦ (1 - (-x) ^ 4) ^ (-1 / 2 : ℝ)) =
      (fun x : ℝ ↦ (1 - x ^ 4) ^ (-1 / 2 : ℝ)) := by
    ext x
    congr 2
    ring
  rw [neg_zero, hev] at h
  rw [intervalIntegral.integral_symm]
  linarith

private lemma pow_four_lt_one_of_abs_lt_one {x : ℝ} (hx : |x| < 1) : x ^ 4 < 1 := by
  have h1 : |x| ^ 4 < 1 := by
    have hp := pow_lt_pow_left₀ hx (abs_nonneg x) (by norm_num : 4 ≠ 0)
    simpa using hp
  have h2 : x ^ 4 = |x| ^ 4 := by
    calc x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = (|x| ^ 2) ^ 2 := by rw [sq_abs]
      _ = |x| ^ 4 := by ring
  linarith

/-- For $|r| < 1$, the derivative of $s(r)$ is $(1 - r^4)^{-1/2}$. -/
theorem hasDerivAt_lemniscateArcLength {r : ℝ} (hr : |r| < 1) :
    HasDerivAt lemniscateArcLength ((1 - r ^ 4) ^ (-1 / 2 : ℝ)) r := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (1 - x ^ 4) ^ (-1 / 2 : ℝ)) (Ioo (-1) 1) := by
    refine ContinuousOn.rpow_const ?_ fun x hx ↦ Or.inl ?_
    · fun_prop
    · linarith [pow_four_lt_one_of_abs_lt_one (abs_lt.mpr hx)]
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 4) ^ (-1 / 2 : ℝ)) volume 0 r := by
    refine (hcont.mono ?_).intervalIntegrable
    intro x hx
    by_cases hr0 : 0 ≤ r
    · rw [uIcc_of_le hr0] at hx
      exact ⟨by linarith [hx.1], lt_of_le_of_lt hx.2 (abs_lt.mp hr).2⟩
    · push Not at hr0
      rw [uIcc_of_ge hr0.le] at hx
      exact ⟨lt_of_lt_of_le (abs_lt.mp hr).1 hx.1, by linarith [hx.2]⟩
  exact intervalIntegral.integral_hasDerivAt_right hint
    ((hcont.stronglyMeasurableAtFilter isOpen_Ioo) r (abs_lt.mp hr))
    (hcont.continuousAt (isOpen_Ioo.mem_nhds (abs_lt.mp hr)))

/-- Strict monotonicity of $s(r)$ on the open interval $(-1, 1)$. -/
theorem strictMonoOn_lemniscateArcLength_Ioo :
    StrictMonoOn lemniscateArcLength (Ioo (-1 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo (-1 : ℝ) 1) ?_ ?_
  · intro x hx
    exact (hasDerivAt_lemniscateArcLength (abs_lt.mpr hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_lemniscateArcLength (abs_lt.mpr hx)).deriv]
    exact rpow_pos_of_pos (by linarith [pow_four_lt_one_of_abs_lt_one (abs_lt.mpr hx)]) _

/-! ### Real lemniscate sine $\varphi(s)$ and its derivative -/

private lemma lemniscateModulus_sq : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
  simp

private lemma lemniscateModulus_sq_lt_one : (1 / √2 : ℝ) ^ 2 < 1 := by
  rw [lemniscateModulus_sq]
  norm_num

/-- Gauss's real lemniscate sine $\varphi(s) = \mathrm{sl}(s)$, defined via Jacobi elliptic
functions at modulus $k = 1/\sqrt{2}$ by
$\varphi(s) = \mathrm{sn}(\sqrt{2}\,s, k) / (\sqrt{2}\,\mathrm{dn}(\sqrt{2}\,s, k))$. -/
@[expose] noncomputable def lemniscateSin (s : ℝ) : ℝ :=
  jacobiSn (1 / √2) (√2 * s) / (√2 * jacobiDn (1 / √2) (√2 * s))

/-- Definitional unfolding of `lemniscateSin`. -/
lemma lemniscateSin_def (s : ℝ) :
    lemniscateSin s =
      jacobiSn (1 / √2) (√2 * s) / (√2 * jacobiDn (1 / √2) (√2 * s)) :=
  rfl

/-- The derivative $\varphi'(s) = \mathrm{cn}(\sqrt{2}\,s, 1/\sqrt{2}) /
\mathrm{dn}(\sqrt{2}\,s, 1/\sqrt{2})^2$ of the real lemniscate sine. -/
@[expose] noncomputable def lemniscateSinDeriv (s : ℝ) : ℝ :=
  jacobiCn (1 / √2) (√2 * s) / jacobiDn (1 / √2) (√2 * s) ^ 2

/-- Definitional unfolding of `lemniscateSinDeriv`. -/
lemma lemniscateSinDeriv_def (s : ℝ) :
    lemniscateSinDeriv s =
      jacobiCn (1 / √2) (√2 * s) / jacobiDn (1 / √2) (√2 * s) ^ 2 :=
  rfl

/-- $\varphi(0) = 0$. -/
@[simp]
theorem lemniscateSin_zero : lemniscateSin 0 = 0 := by
  simp [lemniscateSin_def]

/-- $\varphi'(0) = 1$. -/
@[simp]
theorem lemniscateSinDeriv_zero : lemniscateSinDeriv 0 = 1 := by
  simp [lemniscateSinDeriv_def]

/-- Oddness $\varphi(-s) = -\varphi(s)$. -/
@[simp]
theorem lemniscateSin_neg (s : ℝ) : lemniscateSin (-s) = -lemniscateSin s := by
  simp [lemniscateSin_def, neg_div]

/-- Evenness $\varphi'(-s) = \varphi'(s)$. -/
@[simp]
theorem lemniscateSinDeriv_neg (s : ℝ) : lemniscateSinDeriv (-s) = lemniscateSinDeriv s := by
  simp [lemniscateSinDeriv_def]

private lemma sqrt_two_mul_half_petalLength :
    √2 * (lemniscatePetalLength / 2) = legendreK (1 / √2) := by
  rw [lemniscatePetalLength_eq_sqrt_two_mul_legendreK]
  have h2 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt zero_le_two
  calc √2 * (√2 * legendreK (1 / √2) / 2) = (√2 : ℝ) ^ 2 * legendreK (1 / √2) / 2 := by ring
    _ = legendreK (1 / √2) := by rw [h2]; ring

private lemma sqrt_two_mul_petalLength :
    √2 * lemniscatePetalLength = 2 * legendreK (1 / √2) := by
  rw [lemniscatePetalLength_eq_sqrt_two_mul_legendreK]
  have h2 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt zero_le_two
  calc √2 * (√2 * legendreK (1 / √2)) = (√2 : ℝ) ^ 2 * legendreK (1 / √2) := by ring
    _ = 2 * legendreK (1 / √2) := by rw [h2]

/-- At the half-petal length $\omega / 2$, $\varphi(\omega / 2) = 1$. -/
@[simp]
theorem lemniscateSin_half_petalLength : lemniscateSin (lemniscatePetalLength / 2) = 1 := by
  rw [lemniscateSin_def, sqrt_two_mul_half_petalLength,
    jacobiSn_legendreK lemniscateModulus_sq_lt_one,
    jacobiDn_legendreK lemniscateModulus_sq_lt_one, lemniscateModulus_sq]
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h12, sqrt_div zero_le_one, sqrt_one, mul_one_div_cancel (by positivity), div_one]

/-- At $-\omega / 2$, $\varphi(-\omega / 2) = -1$. -/
theorem lemniscateSin_neg_half_petalLength :
    lemniscateSin (-(lemniscatePetalLength / 2)) = -1 := by
  rw [lemniscateSin_neg, lemniscateSin_half_petalLength]

/-- Antiperiodicity $\varphi(s + \omega) = -\varphi(s)$. -/
theorem lemniscateSin_antiperiodic : Function.Antiperiodic lemniscateSin lemniscatePetalLength := by
  intro s
  rw [lemniscateSin_def, lemniscateSin_def, mul_add, sqrt_two_mul_petalLength,
    jacobiSn_antiperiodic lemniscateModulus_sq_lt_one,
    jacobiDn_periodic lemniscateModulus_sq_lt_one, neg_div]

/-- Antiperiodicity $\varphi'(s + \omega) = -\varphi'(s)$. -/
theorem lemniscateSinDeriv_antiperiodic :
    Function.Antiperiodic lemniscateSinDeriv lemniscatePetalLength := by
  intro s
  rw [lemniscateSinDeriv_def, lemniscateSinDeriv_def, mul_add, sqrt_two_mul_petalLength,
    jacobiCn_antiperiodic lemniscateModulus_sq_lt_one,
    jacobiDn_periodic lemniscateModulus_sq_lt_one, neg_div]

/-- Full-lemniscate periodicity $\varphi(s + 2\omega) = \varphi(s)$. -/
theorem lemniscateSin_periodic : Function.Periodic lemniscateSin (2 * lemniscatePetalLength) :=
  lemniscateSin_antiperiodic.periodic_two_mul

/-- Full-lemniscate periodicity $\varphi'(s + 2\omega) = \varphi'(s)$. -/
theorem lemniscateSinDeriv_periodic :
    Function.Periodic lemniscateSinDeriv (2 * lemniscatePetalLength) :=
  lemniscateSinDeriv_antiperiodic.periodic_two_mul

/-- At the petal length $\omega$, $\varphi(\omega) = 0$. -/
@[simp]
theorem lemniscateSin_petalLength : lemniscateSin lemniscatePetalLength = 0 := by
  have h : lemniscateSin (0 + lemniscatePetalLength) = -lemniscateSin 0 :=
    lemniscateSin_antiperiodic 0
  rw [zero_add, lemniscateSin_zero, neg_zero] at h
  exact h

/-- At $2\omega$, $\varphi(2\omega) = 0$. -/
@[simp]
theorem lemniscateSin_two_mul_petalLength : lemniscateSin (2 * lemniscatePetalLength) = 0 := by
  have h : lemniscateSin (0 + 2 * lemniscatePetalLength) = lemniscateSin 0 :=
    lemniscateSin_periodic 0
  rw [zero_add, lemniscateSin_zero] at h
  exact h

/-- Differentiability of $\varphi(s)$ on $\mathbb{R}$:
`HasDerivAt lemniscateSin (lemniscateSinDeriv s) s`. -/
theorem hasDerivAt_lemniscateSin (s : ℝ) :
    HasDerivAt lemniscateSin (lemniscateSinDeriv s) s := by
  set k : ℝ := 1 / √2
  have hk : k ^ 2 < 1 := lemniscateModulus_sq_lt_one
  have hk2 : k ^ 2 = 1 / 2 := lemniscateModulus_sq
  have harg : HasDerivAt (fun t : ℝ ↦ √2 * t) √2 s := by
    simpa using (hasDerivAt_id s).const_mul √2
  have hsn : HasDerivAt (fun t : ℝ ↦ jacobiSn k (√2 * t))
      (jacobiCn k (√2 * s) * jacobiDn k (√2 * s) * √2) s :=
    (hasDerivAt_jacobiSn hk (√2 * s)).comp s harg
  have hdn : HasDerivAt (fun t : ℝ ↦ √2 * jacobiDn k (√2 * t))
      (√2 * (-k ^ 2 * jacobiSn k (√2 * s) * jacobiCn k (√2 * s) * √2)) s :=
    ((hasDerivAt_jacobiDn hk (√2 * s)).comp s harg).const_mul √2
  have hdn_ne : √2 * jacobiDn k (√2 * s) ≠ 0 :=
    mul_ne_zero (by positivity) (jacobiDn_pos hk (√2 * s)).ne'
  have hquot := hsn.fun_div hdn hdn_ne
  have hfun : (fun y ↦ jacobiSn k (√2 * y) / (√2 * jacobiDn k (√2 * y))) = lemniscateSin := rfl
  rw [hfun] at hquot
  convert hquot using 1
  rw [lemniscateSinDeriv_def]
  have hdn_sq := jacobiDn_sq hk.le (√2 * s)
  rw [hk2] at hdn_sq ⊢
  field_simp [hdn_ne]
  rw [hdn_sq]
  ring

/-- First-order differential equation $(\varphi'(s))^2 = 1 - \varphi(s)^4$. -/
theorem lemniscateSinDeriv_sq (s : ℝ) :
    lemniscateSinDeriv s ^ 2 = 1 - lemniscateSin s ^ 4 := by
  set k : ℝ := 1 / √2
  set u : ℝ := √2 * s
  have hk : k ^ 2 ≤ 1 := lemniscateModulus_sq_lt_one.le
  have hk2 : k ^ 2 = 1 / 2 := lemniscateModulus_sq
  have hdn_ne : jacobiDn k u ≠ 0 := (jacobiDn_pos lemniscateModulus_sq_lt_one u).ne'
  have hsc : jacobiSn k u ^ 2 + jacobiCn k u ^ 2 = 1 := jacobiSn_sq_add_jacobiCn_sq k u
  have hdn : jacobiDn k u ^ 2 = 1 - (1 / 2 : ℝ) * jacobiSn k u ^ 2 := by
    simpa [hk2] using jacobiDn_sq hk u
  have h2 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt zero_le_two
  rw [lemniscateSinDeriv_def, lemniscateSin_def]
  change (jacobiCn k u / jacobiDn k u ^ 2) ^ 2 = 1 - (jacobiSn k u / (√2 * jacobiDn k u)) ^ 4
  field_simp [hdn_ne]
  have h2pow : (√2 : ℝ) ^ 4 = 4 := by
    calc (√2 : ℝ) ^ 4 = ((√2 : ℝ) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [h2]; norm_num
  rw [h2pow]
  calc jacobiCn k u ^ 2 * 4 = (1 - jacobiSn k u ^ 2) * 4 := by linear_combination 4 * hsc
    _ = (1 - 1 / 2 * jacobiSn k u ^ 2) ^ 2 * 4 - jacobiSn k u ^ 4 := by ring
    _ = (jacobiDn k u ^ 2) ^ 2 * 4 - jacobiSn k u ^ 4 := by rw [← hdn]
    _ = jacobiDn k u ^ 4 * 4 - jacobiSn k u ^ 4 := by ring

/-- Bound $\varphi(s)^2 \le 1$ for all $s \in \mathbb{R}$. -/
theorem lemniscateSin_sq_le_one (s : ℝ) : lemniscateSin s ^ 2 ≤ 1 := by
  have h4 : lemniscateSin s ^ 4 ≤ 1 := by
    have hsq := lemniscateSinDeriv_sq s
    have hnn : 0 ≤ lemniscateSinDeriv s ^ 2 := sq_nonneg _
    linarith
  nlinarith [sq_nonneg (lemniscateSin s), sq_nonneg (lemniscateSin s ^ 2 - 1)]

/-- Bound $|\varphi(s)| \le 1$ for all $s \in \mathbb{R}$. -/
theorem lemniscateSin_abs_le_one (s : ℝ) : |lemniscateSin s| ≤ 1 := by
  have h1 : |lemniscateSin s| ^ 2 ≤ 1 ^ 2 := by
    rw [sq_abs, one_pow]
    exact lemniscateSin_sq_le_one s
  nlinarith [abs_nonneg (lemniscateSin s)]

/-- On $[-\omega/2, \omega/2]$, $\varphi'(s) \ge 0$. -/
theorem lemniscateSinDeriv_nonneg_of_mem_Icc {s : ℝ}
    (hs : s ∈ Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2)) :
    0 ≤ lemniscateSinDeriv s := by
  rw [lemniscateSinDeriv_def]
  refine div_nonneg ?_ (sq_nonneg _)
  rw [jacobiCn_def]
  refine cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
  · have h1 : -(legendreK (1 / √2)) ≤ √2 * s := by
      rw [← sqrt_two_mul_half_petalLength]
      nlinarith [hs.1, Real.sqrt_pos.mpr zero_lt_two]
    have h2 := (strictMono_jacobiAm (1 / √2)).monotone h1
    rw [jacobiAm_neg, jacobiAm_legendreK lemniscateModulus_sq_lt_one] at h2
    exact h2
  · have h1 : √2 * s ≤ legendreK (1 / √2) := by
      rw [← sqrt_two_mul_half_petalLength]
      nlinarith [hs.2, Real.sqrt_pos.mpr zero_lt_two]
    have h2 := (strictMono_jacobiAm (1 / √2)).monotone h1
    rw [jacobiAm_legendreK lemniscateModulus_sq_lt_one] at h2
    exact h2

/-- On $[-\omega/2, \omega/2]$, $\varphi'(s) = \sqrt{1 - \varphi(s)^4}$. -/
theorem lemniscateSinDeriv_eq_sqrt {s : ℝ}
    (hs : s ∈ Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2)) :
    lemniscateSinDeriv s = √(1 - lemniscateSin s ^ 4) := by
  rw [← lemniscateSinDeriv_sq s, sqrt_sq (lemniscateSinDeriv_nonneg_of_mem_Icc hs)]

/-- On the open interval $(-\omega/2, \omega/2)$, $|\varphi(s)| < 1$. -/
theorem lemniscateSin_abs_lt_one_of_mem_Ioo {s : ℝ}
    (hs : s ∈ Ioo (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2)) :
    |lemniscateSin s| < 1 := by
  by_contra hge
  push Not at hge
  have heq : |lemniscateSin s| = 1 := le_antisymm (lemniscateSin_abs_le_one s) hge
  have h4 : lemniscateSin s ^ 4 = 1 := by
    have h2 : lemniscateSin s ^ 2 = 1 := by
      rw [← sq_abs, heq, one_pow]
    calc lemniscateSin s ^ 4 = (lemniscateSin s ^ 2) ^ 2 := by ring
      _ = 1 := by rw [h2, one_pow]
  have hderiv0 : lemniscateSinDeriv s = 0 := by
    have hsq := lemniscateSinDeriv_sq s
    rw [h4, sub_self] at hsq
    exact sq_eq_zero_iff.mp hsq
  rw [lemniscateSinDeriv_def] at hderiv0
  have hdn_ne : jacobiDn (1 / √2) (√2 * s) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (jacobiDn_pos lemniscateModulus_sq_lt_one _).ne'
  have hcn0 : jacobiCn (1 / √2) (√2 * s) = 0 := (div_eq_zero_iff.mp hderiv0).resolve_right hdn_ne
  rw [jacobiCn_def] at hcn0
  have hlt1 : -(π / 2) < jacobiAm (1 / √2) (√2 * s) := by
    have h1 : -(legendreK (1 / √2)) < √2 * s := by
      rw [← sqrt_two_mul_half_petalLength]
      nlinarith [hs.1, Real.sqrt_pos.mpr zero_lt_two]
    have h2 := strictMono_jacobiAm (1 / √2) h1
    rw [jacobiAm_neg, jacobiAm_legendreK lemniscateModulus_sq_lt_one] at h2
    exact h2
  have hlt2 : jacobiAm (1 / √2) (√2 * s) < π / 2 := by
    have h1 : √2 * s < legendreK (1 / √2) := by
      rw [← sqrt_two_mul_half_petalLength]
      nlinarith [hs.2, Real.sqrt_pos.mpr zero_lt_two]
    have h2 := strictMono_jacobiAm (1 / √2) h1
    rw [jacobiAm_legendreK lemniscateModulus_sq_lt_one] at h2
    exact h2
  exact (cos_pos_of_mem_Ioo ⟨hlt1, hlt2⟩).ne' hcn0

/-- Right-inverse identity $s(\varphi(t)) = t$ for $t \in [-\omega/2, \omega/2]$. -/
theorem lemniscateArcLength_lemniscateSin {t : ℝ}
    (ht : t ∈ Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2)) :
    lemniscateArcLength (lemniscateSin t) = t := by
  have h0_mem : (0 : ℝ) ∈ Ioo (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
    ⟨by linarith [lemniscatePetalLength_pos], by linarith [lemniscatePetalLength_pos]⟩
  have hderiv : ∀ u ∈ Ioo (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2),
      HasDerivAt (fun v ↦ lemniscateArcLength (lemniscateSin v) - v) 0 u := by
    intro u hu
    have habs : |lemniscateSin u| < 1 := lemniscateSin_abs_lt_one_of_mem_Ioo hu
    have hcomp := (hasDerivAt_lemniscateArcLength habs).comp u (hasDerivAt_lemniscateSin u)
    have hsq := lemniscateSinDeriv_sq u
    have hpos : 0 < lemniscateSinDeriv u := by
      have hnn := lemniscateSinDeriv_nonneg_of_mem_Icc (Ioo_subset_Icc_self hu)
      refine lt_of_le_of_ne hnn ?_
      intro h0
      have h4 : lemniscateSin u ^ 4 = 1 := by
        rw [← h0, zero_pow two_ne_zero] at hsq
        linarith
      linarith [pow_four_lt_one_of_abs_lt_one habs]
    have h14 : 0 < 1 - lemniscateSin u ^ 4 := by linarith [sq_pos_of_pos hpos]
    have hprod : (1 - lemniscateSin u ^ 4) ^ (-1 / 2 : ℝ) * lemniscateSinDeriv u = 1 := by
      rw [show (-1 / 2 : ℝ) = -((1 / 2 : ℝ)) by norm_num, rpow_neg h14.le, ← sqrt_eq_rpow,
        ← lemniscateSinDeriv_eq_sqrt (Ioo_subset_Icc_self hu), inv_mul_cancel₀ hpos.ne']
    have hcomp' : HasDerivAt (fun v ↦ lemniscateArcLength (lemniscateSin v)) 1 u := by
      simpa [Function.comp_def, hprod] using hcomp
    have hsub_id : HasDerivAt (fun v ↦ lemniscateArcLength (lemniscateSin v) - v) (1 - 1) u :=
      hcomp'.sub (hasDerivAt_id u)
    simpa using hsub_id
  have hconst_Ioo : ∀ u ∈ Ioo (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2),
      lemniscateArcLength (lemniscateSin u) = u := by
    intro u hu
    have hdiff : DifferentiableOn ℝ (fun v ↦ lemniscateArcLength (lemniscateSin v) - v)
        (Ioo (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2)) :=
      fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt
    have hcon := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff
      (fun x hx ↦ (hderiv x hx).deriv) hu h0_mem
    simp only [lemniscateSin_zero, lemniscateArcLength_zero, sub_self] at hcon
    linarith
  rcases eq_or_lt_of_le ht.1 with rfl | hgt1
  · simp
  · rcases eq_or_lt_of_le ht.2 with rfl | hlt2
    · simp
    · exact hconst_Ioo t ⟨hgt1, hlt2⟩

/-- Strict monotonicity of $\varphi$ on $[-\omega/2, \omega/2]$. -/
theorem strictMonoOn_lemniscateSin :
    StrictMonoOn lemniscateSin
      (Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2)) := by
  have hmono : MonotoneOn lemniscateSin
      (Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ ↦ (hasDerivAt_lemniscateSin x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hasDerivAt_lemniscateSin x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hasDerivAt_lemniscateSin x).deriv]
    exact lemniscateSinDeriv_nonneg_of_mem_Icc (interior_subset hx)
  intro a ha b hb hab
  refine lt_of_le_of_ne (hmono ha hb hab.le) ?_
  intro heq
  have hs : lemniscateArcLength (lemniscateSin a) = lemniscateArcLength (lemniscateSin b) := by
    rw [heq]
  rw [lemniscateArcLength_lemniscateSin ha, lemniscateArcLength_lemniscateSin hb] at hs
  linarith

private lemma pow_four_le_one_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : x ^ 4 ≤ 1 := by
  have hp := pow_le_one₀ (abs_nonneg x) hx (n := 4)
  have h2 : x ^ 4 = |x| ^ 4 := by
    calc x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = (|x| ^ 2) ^ 2 := by rw [sq_abs]
      _ = |x| ^ 4 := by ring
  linarith

private lemma integral_one_sub_pow_four_pos_of_lt_one {r : ℝ} (hr1 : -1 < r) (hr2 : r < 1) :
    0 < ∫ x in r..1, (1 - x ^ 4) ^ (-1 / 2 : ℝ) := by
  set m : ℝ := (r + 1) / 2
  have hrm : r < m := by dsimp [m]; linarith
  have hm1 : m < 1 := by dsimp [m]; linarith
  have hm0 : 0 ≤ m := by dsimp [m]; linarith
  have hcont_rm : ContinuousOn (fun x : ℝ ↦ (1 - x ^ 4) ^ (-1 / 2 : ℝ)) (uIcc r m) := by
    refine ContinuousOn.rpow_const (by fun_prop) fun x hx ↦ Or.inl ?_
    rw [uIcc_of_le hrm.le] at hx
    have hx1 : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    linarith [pow_four_lt_one_of_abs_lt_one hx1]
  have hpos1 : 0 < ∫ x in r..m, (1 - x ^ 4) ^ (-1 / 2 : ℝ) := by
    have hcont_rm' : ContinuousOn (fun x : ℝ ↦ (1 - x ^ 4) ^ (-1 / 2 : ℝ)) (Icc r m) := by
      rwa [uIcc_of_le hrm.le] at hcont_rm
    refine intervalIntegral.integral_pos hrm hcont_rm' ?_ ⟨m, ⟨hrm.le, le_rfl⟩, ?_⟩
    · intro x hx
      have hx1 : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hpos_x : 0 < 1 - x ^ 4 := by linarith [pow_four_lt_one_of_abs_lt_one hx1]
      exact (rpow_pos_of_pos hpos_x (-1 / 2 : ℝ)).le
    · have hm_abs : |m| < 1 := abs_lt.mpr ⟨by linarith, hm1⟩
      have hpos_m : 0 < 1 - m ^ 4 := by linarith [pow_four_lt_one_of_abs_lt_one hm_abs]
      exact rpow_pos_of_pos hpos_m (-1 / 2 : ℝ)
  have hnonneg2 : 0 ≤ ∫ x in m..1, (1 - x ^ 4) ^ (-1 / 2 : ℝ) := by
    refine intervalIntegral.integral_nonneg hm1.le fun x hx ↦ ?_
    have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    have hnn_x : 0 ≤ 1 - x ^ 4 := by linarith [pow_four_le_one_of_abs_le_one hx_abs]
    exact rpow_nonneg hnn_x (-1 / 2 : ℝ)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (a := r) (b := m) (c := 1)
    hcont_rm.intervalIntegrable
    (intervalIntegrable_one_sub_pow_four_rpow.mono_set
      (uIcc_subset_uIcc
        (by rw [uIcc_of_le zero_le_one]; exact ⟨hm0, hm1.le⟩)
        (by rw [uIcc_of_le zero_le_one]; exact ⟨zero_le_one, le_rfl⟩)))
  linarith

private lemma lemniscateArcLength_lt_half_petalLength {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    lemniscateArcLength r < lemniscatePetalLength / 2 := by
  by_cases hr0 : r ≤ 0
  · have hle : lemniscateArcLength r ≤ 0 := by
      rw [lemniscateArcLength_def]
      have hge : 0 ≤ ∫ x in r..(0 : ℝ), (1 - x ^ 4) ^ (-1 / 2 : ℝ) := by
        refine intervalIntegral.integral_nonneg hr0 fun x hx ↦ ?_
        have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hr.1], by linarith [hx.2]⟩
        have hnn_x : 0 ≤ 1 - x ^ 4 := by linarith [pow_four_le_one_of_abs_le_one hx_abs]
        exact rpow_nonneg hnn_x (-1 / 2 : ℝ)
      rw [intervalIntegral.integral_symm] at hge
      linarith
    linarith [lemniscatePetalLength_pos]
  · push Not at hr0
    have hp := integral_one_sub_pow_four_pos_of_lt_one hr.1 hr.2
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := r) (c := 1)
      (intervalIntegrable_one_sub_pow_four_rpow.mono_set
        (uIcc_subset_uIcc
          (by rw [uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
          (by rw [uIcc_of_le zero_le_one]; exact ⟨hr0.le, hr.2.le⟩)))
      (intervalIntegrable_one_sub_pow_four_rpow.mono_set
        (uIcc_subset_uIcc
          (by rw [uIcc_of_le zero_le_one]; exact ⟨hr0.le, hr.2.le⟩)
          (by rw [uIcc_of_le zero_le_one]; exact ⟨zero_le_one, le_rfl⟩)))
    rw [← lemniscateArcLength_def, ← lemniscateArcLength_def, lemniscateArcLength_one] at hadd
    linarith

private lemma lemniscateArcLength_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    lemniscateArcLength r ∈
      Ioo (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) := by
  refine ⟨?_, lemniscateArcLength_lt_half_petalLength hr⟩
  have hneg : -r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hlt := lemniscateArcLength_lt_half_petalLength hneg
  rw [lemniscateArcLength_neg] at hlt
  linarith

/-- Left-inverse identity $\varphi(s(r)) = r$ for $r \in [-1, 1]$. -/
theorem lemniscateSin_lemniscateArcLength {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) :
    lemniscateSin (lemniscateArcLength r) = r := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr1
  · simp
  · rcases eq_or_lt_of_le hr.2 with rfl | hr2
    · simp
    · have hr_oo : r ∈ Ioo (-1 : ℝ) 1 := ⟨hr1, hr2⟩
      have hbound := lemniscateArcLength_mem_Ioo hr_oo
      have hsin_oo : lemniscateSin (lemniscateArcLength r) ∈ Ioo (-1 : ℝ) 1 :=
        abs_lt.mp (lemniscateSin_abs_lt_one_of_mem_Ioo hbound)
      have heq := lemniscateArcLength_lemniscateSin (Ioo_subset_Icc_self hbound)
      exact strictMonoOn_lemniscateArcLength_Ioo.injOn hsin_oo hr_oo heq

/-! ### Fagnano--Euler addition and subtraction laws -/

/-- **Fagnano--Euler addition theorem** for the real lemniscate sine $\varphi$:
$\varphi(u + v) = \frac{\varphi(u)\,\varphi'(v) + \varphi(v)\,\varphi'(u)}
{1 + \varphi(u)^2 \varphi(v)^2}$. -/
theorem lemniscateSin_add (u v : ℝ) :
    lemniscateSin (u + v) =
      (lemniscateSin u * lemniscateSinDeriv v + lemniscateSin v * lemniscateSinDeriv u) /
        (1 + lemniscateSin u ^ 2 * lemniscateSin v ^ 2) := by
  set k : ℝ := 1 / √2
  set a : ℝ := √2 * u
  set b : ℝ := √2 * v
  have hk : k ^ 2 < 1 := lemniscateModulus_sq_lt_one
  have hk2 : k ^ 2 = 1 / 2 := lemniscateModulus_sq
  have hda : jacobiDn k a ≠ 0 := (jacobiDn_pos hk a).ne'
  have hdb : jacobiDn k b ≠ 0 := (jacobiDn_pos hk b).ne'
  have hden : 1 - k ^ 2 * jacobiSn k a ^ 2 * jacobiSn k b ^ 2 ≠ 0 :=
    (one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hk a b).ne'
  have h2 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt zero_le_two
  have hsn_add : jacobiSn k (a + b) =
      (jacobiSn k a * jacobiCn k b * jacobiDn k b + jacobiSn k b * jacobiCn k a * jacobiDn k a) /
        (1 - k ^ 2 * jacobiSn k a ^ 2 * jacobiSn k b ^ 2) := jacobiSn_add hk a b
  have hdn_add : jacobiDn k (a + b) =
      (jacobiDn k a * jacobiDn k b - k ^ 2 * jacobiSn k a * jacobiCn k a *
        jacobiSn k b * jacobiCn k b) / (1 - k ^ 2 * jacobiSn k a ^ 2 * jacobiSn k b ^ 2) :=
    jacobiDn_add hk a b
  have hdn_ab_ne : jacobiDn k (a + b) ≠ 0 := (jacobiDn_pos hk (a + b)).ne'
  have hsca : jacobiSn k a ^ 2 + jacobiCn k a ^ 2 = 1 := jacobiSn_sq_add_jacobiCn_sq k a
  have hscb : jacobiSn k b ^ 2 + jacobiCn k b ^ 2 = 1 := jacobiSn_sq_add_jacobiCn_sq k b
  have hdna : jacobiDn k a ^ 2 = 1 - (1 / 2 : ℝ) * jacobiSn k a ^ 2 := by
    simpa [hk2] using jacobiDn_sq hk.le a
  have hdnb : jacobiDn k b ^ 2 = 1 - (1 / 2 : ℝ) * jacobiSn k b ^ 2 := by
    simpa [hk2] using jacobiDn_sq hk.le b
  rw [lemniscateSin_def, lemniscateSin_def, lemniscateSin_def,
    lemniscateSinDeriv_def, lemniscateSinDeriv_def]
  have hab : √2 * (u + v) = a + b := by ring
  rw [hab, hsn_add, hdn_add]
  have hnum_ne : jacobiDn k a * jacobiDn k b -
      k ^ 2 * jacobiSn k a * jacobiCn k a * jacobiSn k b * jacobiCn k b ≠ 0 := by
    intro h0
    apply hdn_ab_ne
    rw [hdn_add, h0, zero_div]
  have hden2 : (√2 * jacobiDn k a) ^ 2 * (√2 * jacobiDn k b) ^ 2 +
      jacobiSn k a ^ 2 * jacobiSn k b ^ 2 ≠ 0 := by positivity
  have hden_ne : 1 - 1 / 2 * jacobiSn k a ^ 2 * jacobiSn k b ^ 2 ≠ 0 := by
    convert hden using 1
    rw [hk2]
  have hden_pos : 0 < 1 - 1 / 2 * jacobiSn k a ^ 2 * jacobiSn k b ^ 2 := by
    have hpos' : 0 < 1 - k ^ 2 * jacobiSn k a ^ 2 * jacobiSn k b ^ 2 :=
      one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hk a b
    convert hpos' using 2
    rw [hk2]
  have hda2_db2 : jacobiDn k a ^ 2 * jacobiDn k b ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hda) (pow_ne_zero 2 hdb)
  rw [hk2] at hnum_ne ⊢
  field_simp [hda, hdb, hda2_db2, hden_ne, hnum_ne, hden2]
  field_simp [hda2_db2]
  have h2pow : (√2 : ℝ) ^ 4 = 4 := by
    calc (√2 : ℝ) ^ 4 = ((√2 : ℝ) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [h2]; norm_num
  rw [h2pow]
  set sa := jacobiSn k a
  set ca := jacobiCn k a
  set da := jacobiDn k a
  set sb := jacobiSn k b
  set cb := jacobiCn k b
  set db := jacobiDn k b
  have hca2 : ca ^ 2 = 1 - sa ^ 2 := by linear_combination hsca
  have hcb2 : cb ^ 2 = 1 - sb ^ 2 := by linear_combination hscb
  have h1 : db ^ 2 + 1 / 2 * sb ^ 2 * ca ^ 2 = 1 - 1 / 2 * sa ^ 2 * sb ^ 2 := by
    rw [hdnb, hca2]; ring
  have h2_id : da ^ 2 + 1 / 2 * sa ^ 2 * cb ^ 2 = 1 - 1 / 2 * sa ^ 2 * sb ^ 2 := by
    rw [hdna, hcb2]; ring
  have h3 : 4 * (da * db - 1 / 2 * sa * ca * sb * cb) * (da * db + 1 / 2 * sa * ca * sb * cb) =
      (1 - 1 / 2 * sa ^ 2 * sb ^ 2) * (4 * da ^ 2 * db ^ 2 + sa ^ 2 * sb ^ 2) := by
    calc 4 * (da * db - 1 / 2 * sa * ca * sb * cb) * (da * db + 1 / 2 * sa * ca * sb * cb)
        = 4 * da ^ 2 * db ^ 2 - sa ^ 2 * sb ^ 2 * ca ^ 2 * cb ^ 2 := by ring
      _ = 4 * (1 - 1 / 2 * sa ^ 2) * (1 - 1 / 2 * sb ^ 2) -
            sa ^ 2 * sb ^ 2 * (1 - sa ^ 2) * (1 - sb ^ 2) := by
            rw [hdna, hdnb, hca2, hcb2]
      _ = (1 - 1 / 2 * sa ^ 2 * sb ^ 2) *
            (4 * (1 - 1 / 2 * sa ^ 2) * (1 - 1 / 2 * sb ^ 2) + sa ^ 2 * sb ^ 2) := by ring
      _ = (1 - 1 / 2 * sa ^ 2 * sb ^ 2) * (4 * da ^ 2 * db ^ 2 + sa ^ 2 * sb ^ 2) := by
            rw [← hdna, ← hdnb]
  have h4 : (sa * cb * db + sb * ca * da) * (da * db + 1 / 2 * sa * ca * sb * cb) =
      (1 - 1 / 2 * sa ^ 2 * sb ^ 2) * (sa * cb * da + sb * ca * db) := by
    calc (sa * cb * db + sb * ca * da) * (da * db + 1 / 2 * sa * ca * sb * cb)
        = sa * cb * da * (db ^ 2 + 1 / 2 * sb ^ 2 * ca ^ 2) +
            sb * ca * db * (da ^ 2 + 1 / 2 * sa ^ 2 * cb ^ 2) := by ring
      _ = (1 - 1 / 2 * sa ^ 2 * sb ^ 2) * (sa * cb * da + sb * ca * db) := by
            rw [h1, h2_id]; ring
  have hconj_ne : da * db + 1 / 2 * sa * ca * sb * cb ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h3
    have hpos_rhs : 0 < (1 - 1 / 2 * sa ^ 2 * sb ^ 2) * (4 * da ^ 2 * db ^ 2 + sa ^ 2 * sb ^ 2) :=
      mul_pos hden_pos (by positivity)
    linarith
  have hden2' : 2 - sa ^ 2 * sb ^ 2 ≠ 0 := by linarith
  have hnum2' : db * da * 2 - sa * cb * sb * ca ≠ 0 := by
    have hnum_rw : db * da * 2 - sa * cb * sb * ca =
        2 * (da * db - 1 / 2 * sa * ca * sb * cb) := by ring
    rw [hnum_rw]
    exact mul_ne_zero two_ne_zero hnum_ne
  have hden_outer : ((2 - sa ^ 2 * sb ^ 2) * (db * da * 2 - sa * cb * sb * ca)) ≠ 0 :=
    mul_ne_zero hden2' hnum2'
  have hda2_db2' : da ^ 2 * db ^ 2 ≠ 0 := hda2_db2
  rw [div_eq_div_iff hden_outer hda2_db2']
  have hadd_div : 4 + sa ^ 2 * sb ^ 2 / (da ^ 2 * db ^ 2) =
      (4 * da ^ 2 * db ^ 2 + sa ^ 2 * sb ^ 2) / (da ^ 2 * db ^ 2) := by
    rw [add_div' _ _ _ hda2_db2']
    ring
  rw [hadd_div, mul_div_assoc', div_mul_cancel₀ _ hda2_db2']
  apply mul_right_cancel₀ hconj_ne
  calc (sa * cb * db + sb * ca * da) * 2 * (2 - sa ^ 2 * sb ^ 2) *
          (4 * da ^ 2 * db ^ 2 + sa ^ 2 * sb ^ 2) *
          (da * db + 1 / 2 * sa * ca * sb * cb)
      = 2 * (2 - sa ^ 2 * sb ^ 2) *
          ((sa * cb * db + sb * ca * da) * (da * db + 1 / 2 * sa * ca * sb * cb)) *
          (4 * da ^ 2 * db ^ 2 + sa ^ 2 * sb ^ 2) := by ring
    _ = 2 * (2 - sa ^ 2 * sb ^ 2) *
          ((1 - 1 / 2 * sa ^ 2 * sb ^ 2) * (sa * cb * da + sb * ca * db)) *
          (4 * da ^ 2 * db ^ 2 + sa ^ 2 * sb ^ 2) := by rw [h4]
    _ = 2 * (2 - sa ^ 2 * sb ^ 2) * (sa * cb * da + sb * ca * db) *
          ((1 - 1 / 2 * sa ^ 2 * sb ^ 2) * (4 * da ^ 2 * db ^ 2 + sa ^ 2 * sb ^ 2)) := by ring
    _ = 2 * (2 - sa ^ 2 * sb ^ 2) * (sa * cb * da + sb * ca * db) *
          (4 * (da * db - 1 / 2 * sa * ca * sb * cb) * (da * db + 1 / 2 * sa * ca * sb * cb)) := by
          rw [← h3]
    _ = 4 * (sa * da * cb + sb * db * ca) *
          ((2 - sa ^ 2 * sb ^ 2) * (db * da * 2 - sa * cb * sb * ca)) *
          (da * db + 1 / 2 * sa * ca * sb * cb) := by ring

/-- **Fagnano--Euler subtraction theorem** for the real lemniscate sine $\varphi$:
$\varphi(u - v) = \frac{\varphi(u)\,\varphi'(v) - \varphi(v)\,\varphi'(u)}
{1 + \varphi(u)^2 \varphi(v)^2}$. -/
theorem lemniscateSin_sub (u v : ℝ) :
    lemniscateSin (u - v) =
      (lemniscateSin u * lemniscateSinDeriv v - lemniscateSin v * lemniscateSinDeriv u) /
        (1 + lemniscateSin u ^ 2 * lemniscateSin v ^ 2) := by
  rw [sub_eq_add_neg, lemniscateSin_add, lemniscateSin_neg, lemniscateSinDeriv_neg]
  ring

/-- **Fagnano's arc-length addition equivalence** (paper line 173): for $r, u, t \in [0, 1]$ with
$s(r) + s(u) \le \omega / 2$, $s(t) = s(r) + s(u)$ holds if and only if
$t = \frac{r\sqrt{1 - u^4} + u\sqrt{1 - r^4}}{1 + r^2 u^2}$. -/
theorem fagnano_arcLength_add {r u t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hsum : lemniscateArcLength r + lemniscateArcLength u ≤
      lemniscatePetalLength / 2) :
    lemniscateArcLength t = lemniscateArcLength r + lemniscateArcLength u ↔
      t = (r * √(1 - u ^ 4) + u * √(1 - r ^ 4)) / (1 + r ^ 2 * u ^ 2) := by
  have hr1 : r ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hu1 : u ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
  have ht1 : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have hsr_nn : 0 ≤ lemniscateArcLength r := by
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · simp
    · rcases eq_or_lt_of_le hr.2 with rfl | hr2
      · rw [lemniscateArcLength_one]; linarith [lemniscatePetalLength_pos]
      · have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
        have hlt := strictMonoOn_lemniscateArcLength_Ioo h0 ⟨by linarith, hr2⟩ hr0
        simpa using hlt.le
  have hsu_nn : 0 ≤ lemniscateArcLength u := by
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · simp
    · rcases eq_or_lt_of_le hu.2 with rfl | hu2
      · rw [lemniscateArcLength_one]; linarith [lemniscatePetalLength_pos]
      · have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
        have hlt := strictMonoOn_lemniscateArcLength_Ioo h0 ⟨by linarith, hu2⟩ hu0
        simpa using hlt.le
  have hsum_mem : lemniscateArcLength r + lemniscateArcLength u ∈
      Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
    ⟨by linarith [lemniscatePetalLength_pos], hsum⟩
  have hsr_mem : lemniscateArcLength r ∈
      Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
    ⟨by linarith [lemniscatePetalLength_pos], by linarith⟩
  have hsu_mem : lemniscateArcLength u ∈
      Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
    ⟨by linarith [lemniscatePetalLength_pos], by linarith⟩
  have hsin_sum : lemniscateSin (lemniscateArcLength r + lemniscateArcLength u) =
      (r * √(1 - u ^ 4) + u * √(1 - r ^ 4)) / (1 + r ^ 2 * u ^ 2) := by
    rw [lemniscateSin_add, lemniscateSinDeriv_eq_sqrt hsr_mem,
      lemniscateSinDeriv_eq_sqrt hsu_mem, lemniscateSin_lemniscateArcLength hr1,
      lemniscateSin_lemniscateArcLength hu1]
  constructor
  · intro heq
    have := congrArg lemniscateSin heq
    rw [lemniscateSin_lemniscateArcLength ht1, hsin_sum] at this
    exact this
  · intro heq
    rw [heq, ← hsin_sum, lemniscateArcLength_lemniscateSin hsum_mem]

private lemma lemniscateArcLength_le_half_petalLength {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) :
    lemniscateArcLength r ≤ lemniscatePetalLength / 2 := by
  rcases eq_or_lt_of_le hr.2 with rfl | hr2
  · rw [lemniscateArcLength_one]
  · rcases eq_or_lt_of_le hr.1 with rfl | hr1
    · rw [lemniscateArcLength_neg, lemniscateArcLength_one]
      linarith [lemniscatePetalLength_pos]
    · exact (lemniscateArcLength_lt_half_petalLength ⟨hr1, hr2⟩).le

/-- **Fagnano's arc-length subtraction equivalence**: for $0 \le u \le r \le 1$ and $v \in [0, 1]$,
$s(v) = s(r) - s(u)$ holds if and only if
$v = \frac{r\sqrt{1 - u^4} - u\sqrt{1 - r^4}}{1 + r^2 u^2}$. -/
theorem fagnano_arcLength_sub {r u v : ℝ} (hu0 : 0 ≤ u) (hur : u ≤ r) (hr1 : r ≤ 1)
    (hv : v ∈ Icc (0 : ℝ) 1) :
    lemniscateArcLength v = lemniscateArcLength r - lemniscateArcLength u ↔
      v = (r * √(1 - u ^ 4) - u * √(1 - r ^ 4)) / (1 + r ^ 2 * u ^ 2) := by
  have hr_mem : r ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hr1⟩
  have hu_mem : u ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hv_mem : v ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hv.1], hv.2⟩
  have hsu_nn : 0 ≤ lemniscateArcLength u := by
    rcases eq_or_lt_of_le hu0 with rfl | hu_pos
    · simp
    · rcases eq_or_lt_of_le (by linarith : u ≤ 1) with rfl | hu_lt1
      · rw [lemniscateArcLength_one]; linarith [lemniscatePetalLength_pos]
      · have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
        have hlt := strictMonoOn_lemniscateArcLength_Ioo h0 ⟨by linarith, hu_lt1⟩ hu_pos
        simpa using hlt.le
  have hsr_nn : 0 ≤ lemniscateArcLength r := by
    rcases eq_or_lt_of_le (by linarith : (0 : ℝ) ≤ r) with rfl | hr_pos
    · simp
    · rcases eq_or_lt_of_le hr1 with rfl | hr_lt1
      · rw [lemniscateArcLength_one]; linarith [lemniscatePetalLength_pos]
      · have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
        have hlt := strictMonoOn_lemniscateArcLength_Ioo h0 ⟨by linarith, hr_lt1⟩ hr_pos
        simpa using hlt.le
  have hsr_le : lemniscateArcLength r ≤ lemniscatePetalLength / 2 :=
    lemniscateArcLength_le_half_petalLength hr_mem
  have hsu_le : lemniscateArcLength u ≤ lemniscatePetalLength / 2 :=
    lemniscateArcLength_le_half_petalLength hu_mem
  have hsr_mem : lemniscateArcLength r ∈
      Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
    ⟨by linarith [lemniscatePetalLength_pos], hsr_le⟩
  have hsu_mem : lemniscateArcLength u ∈
      Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
    ⟨by linarith [lemniscatePetalLength_pos], hsu_le⟩
  have hsu_le_sr : lemniscateArcLength u ≤ lemniscateArcLength r := by
    by_contra hgt
    push Not at hgt
    have hsin_lt := strictMonoOn_lemniscateSin hsr_mem hsu_mem hgt
    rw [lemniscateSin_lemniscateArcLength hr_mem, lemniscateSin_lemniscateArcLength hu_mem]
      at hsin_lt
    linarith
  have hdiff_mem : lemniscateArcLength r - lemniscateArcLength u ∈
      Icc (-(lemniscatePetalLength / 2)) (lemniscatePetalLength / 2) :=
    ⟨by linarith [lemniscatePetalLength_pos], by linarith⟩
  have hsin_diff : lemniscateSin (lemniscateArcLength r - lemniscateArcLength u) =
      (r * √(1 - u ^ 4) - u * √(1 - r ^ 4)) / (1 + r ^ 2 * u ^ 2) := by
    rw [lemniscateSin_sub, lemniscateSinDeriv_eq_sqrt hsr_mem,
      lemniscateSinDeriv_eq_sqrt hsu_mem, lemniscateSin_lemniscateArcLength hr_mem,
      lemniscateSin_lemniscateArcLength hu_mem]
  constructor
  · intro heq
    have := congrArg lemniscateSin heq
    rw [lemniscateSin_lemniscateArcLength hv_mem, hsin_diff] at this
    exact this
  · intro heq
    rw [heq, ← hsin_diff, lemniscateArcLength_lemniscateSin hdiff_mem]

/-! ### Complex lemniscate sine $\varphi_{\mathbb{C}}(z)$ and period lattice $\Lambda$ -/

/-- Complex lemniscate sine $\varphi_{\mathbb{C}}(x + i y) =
\frac{\varphi(x)\varphi'(y) + i\,\varphi(y)\varphi'(x)}{1 - \varphi(x)^2\varphi(y)^2}$. -/
@[expose] noncomputable def complexLemniscateSin (z : ℂ) : ℂ :=
  (((lemniscateSin z.re * lemniscateSinDeriv z.im : ℝ) : ℂ) +
    Complex.I * ((lemniscateSin z.im * lemniscateSinDeriv z.re : ℝ) : ℂ)) /
    (1 - ((lemniscateSin z.re : ℝ) : ℂ) ^ 2 * ((lemniscateSin z.im : ℝ) : ℂ) ^ 2)

/-- Definitional unfolding of `complexLemniscateSin`. -/
lemma complexLemniscateSin_def (z : ℂ) :
    complexLemniscateSin z =
      (((lemniscateSin z.re * lemniscateSinDeriv z.im : ℝ) : ℂ) +
        Complex.I * ((lemniscateSin z.im * lemniscateSinDeriv z.re : ℝ) : ℂ)) /
        (1 - ((lemniscateSin z.re : ℝ) : ℂ) ^ 2 * ((lemniscateSin z.im : ℝ) : ℂ) ^ 2) :=
  rfl

/-- Complex derivative $\varphi_{\mathbb{C}}'(x + i y)$ of the complex lemniscate sine. -/
@[expose] noncomputable def complexLemniscateSinDeriv (z : ℂ) : ℂ :=
  let sx : ℂ := ((lemniscateSin z.re : ℝ) : ℂ)
  let spx : ℂ := ((lemniscateSinDeriv z.re : ℝ) : ℂ)
  let sy : ℂ := ((lemniscateSin z.im : ℝ) : ℂ)
  let spy : ℂ := ((lemniscateSinDeriv z.im : ℝ) : ℂ)
  (spx * spy * (1 + sx ^ 2 * sy ^ 2) - 2 * Complex.I * sx * sy * (sx ^ 2 - sy ^ 2)) /
    (1 - sx ^ 2 * sy ^ 2) ^ 2

/-- Definitional unfolding of `complexLemniscateSinDeriv`. -/
lemma complexLemniscateSinDeriv_def (z : ℂ) :
    complexLemniscateSinDeriv z =
      let sx : ℂ := ((lemniscateSin z.re : ℝ) : ℂ)
      let spx : ℂ := ((lemniscateSinDeriv z.re : ℝ) : ℂ)
      let sy : ℂ := ((lemniscateSin z.im : ℝ) : ℂ)
      let spy : ℂ := ((lemniscateSinDeriv z.im : ℝ) : ℂ)
      (spx * spy * (1 + sx ^ 2 * sy ^ 2) - 2 * Complex.I * sx * sy * (sx ^ 2 - sy ^ 2)) /
        (1 - sx ^ 2 * sy ^ 2) ^ 2 :=
  rfl

/-- Restriction of $\varphi_{\mathbb{C}}$ to real arguments:
$\varphi_{\mathbb{C}}(x) = \varphi(x)$. -/
@[simp]
theorem complexLemniscateSin_ofReal (x : ℝ) :
    complexLemniscateSin x = ((lemniscateSin x : ℝ) : ℂ) := by
  simp [complexLemniscateSin_def]

/-- Restriction of $\varphi_{\mathbb{C}}'$ to real arguments:
$\varphi_{\mathbb{C}}'(x) = \varphi'(x)$. -/
@[simp]
theorem complexLemniscateSinDeriv_ofReal (x : ℝ) :
    complexLemniscateSinDeriv x = ((lemniscateSinDeriv x : ℝ) : ℂ) := by
  simp [complexLemniscateSinDeriv_def]

/-- Conjugation symmetry $\varphi_{\mathbb{C}}(\overline{z}) = \overline{\varphi_{\mathbb{C}}(z)}$
(paper line 149). -/
@[simp]
theorem complexLemniscateSin_conj (z : ℂ) :
    complexLemniscateSin (starRingEnd ℂ z) = starRingEnd ℂ (complexLemniscateSin z) := by
  rw [complexLemniscateSin_def, complexLemniscateSin_def, Complex.conj_re, Complex.conj_im,
    lemniscateSin_neg, lemniscateSinDeriv_neg]
  simp only [map_div₀, map_add, map_sub, map_one, map_mul, map_pow, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_neg, Complex.ofReal_mul]
  ring

/-- Periodicity of $\varphi_{\mathbb{C}}$ under the lattice generator $(1 + i)\omega$. -/
theorem complexLemniscateSin_add_one_add_I_mul_omega (z : ℂ) :
    complexLemniscateSin (z + (1 + Complex.I) * (lemniscatePetalLength : ℂ)) =
      complexLemniscateSin z := by
  have hre : (z + (1 + Complex.I) * (lemniscatePetalLength : ℂ)).re =
      z.re + lemniscatePetalLength := by
    simp
  have him : (z + (1 + Complex.I) * (lemniscatePetalLength : ℂ)).im =
      z.im + lemniscatePetalLength := by
    simp
  rw [complexLemniscateSin_def, complexLemniscateSin_def, hre, him,
    lemniscateSin_antiperiodic, lemniscateSin_antiperiodic,
    lemniscateSinDeriv_antiperiodic, lemniscateSinDeriv_antiperiodic]
  simp only [Complex.ofReal_neg, neg_mul, mul_neg, neg_neg, neg_sq]

/-- Periodicity of $\varphi_{\mathbb{C}}$ under the lattice generator $(1 - i)\omega$. -/
theorem complexLemniscateSin_add_one_sub_I_mul_omega (z : ℂ) :
    complexLemniscateSin (z + (1 - Complex.I) * (lemniscatePetalLength : ℂ)) =
      complexLemniscateSin z := by
  have hre : (z + (1 - Complex.I) * (lemniscatePetalLength : ℂ)).re =
      z.re + lemniscatePetalLength := by
    simp
  have him : (z + (1 - Complex.I) * (lemniscatePetalLength : ℂ)).im =
      z.im - lemniscatePetalLength := by
    simp [sub_eq_add_neg]
  have hsin_sub : lemniscateSin (z.im - lemniscatePetalLength) = -lemniscateSin z.im := by
    have h := lemniscateSin_antiperiodic (z.im - lemniscatePetalLength)
    rw [sub_add_cancel] at h
    linarith
  have hd_sub : lemniscateSinDeriv (z.im - lemniscatePetalLength) = -lemniscateSinDeriv z.im := by
    have h := lemniscateSinDeriv_antiperiodic (z.im - lemniscatePetalLength)
    rw [sub_add_cancel] at h
    linarith
  rw [complexLemniscateSin_def, complexLemniscateSin_def, hre, him,
    lemniscateSin_antiperiodic, hsin_sub, lemniscateSinDeriv_antiperiodic, hd_sub]
  simp only [Complex.ofReal_neg, neg_mul, mul_neg, neg_neg, neg_sq]

/-- Double periodicity of $\varphi_{\mathbb{C}}$ with respect to the Gaussian-integer period
lattice $\Lambda = \mathbb{Z}(1 + i)\omega + \mathbb{Z}(1 - i)\omega$ (paper lines 145--147). -/
theorem complexLemniscateSin_add_lattice (z : ℂ) (m n : ℤ) :
    complexLemniscateSin (z + (m : ℂ) * ((1 + Complex.I) * (lemniscatePetalLength : ℂ)) +
      (n : ℂ) * ((1 - Complex.I) * (lemniscatePetalLength : ℂ))) = complexLemniscateSin z := by
  set g₁ : ℂ := (1 + Complex.I) * (lemniscatePetalLength : ℂ)
  set g₂ : ℂ := (1 - Complex.I) * (lemniscatePetalLength : ℂ)
  have hm : ∀ k : ℤ, ∀ w : ℂ, complexLemniscateSin (w + (k : ℂ) * g₁) = complexLemniscateSin w := by
    intro k
    induction k using Int.induction_on with
    | zero => intro w; simp
    | succ k ih =>
      intro w
      have heq : w + (((k : ℤ) + 1 : ℤ) : ℂ) * g₁ = (w + ((k : ℤ) : ℂ) * g₁) + g₁ := by
        push_cast; ring
      rw [heq, complexLemniscateSin_add_one_add_I_mul_omega, ih]
    | pred k ih =>
      intro w
      have heq : (w + (-(k : ℤ) - 1 : ℂ) * g₁) + g₁ = w + (-(k : ℤ) : ℂ) * g₁ := by
        ring
      have hstep := complexLemniscateSin_add_one_add_I_mul_omega
        (w + (-(k : ℤ) - 1 : ℂ) * g₁)
      rw [heq] at hstep
      have hih : complexLemniscateSin (w + (-(k : ℤ) : ℂ) * g₁) = complexLemniscateSin w := by
        simpa using ih w
      rw [hih] at hstep
      simpa using hstep.symm
  have hn : ∀ k : ℤ, ∀ w : ℂ, complexLemniscateSin (w + (k : ℂ) * g₂) = complexLemniscateSin w := by
    intro k
    induction k using Int.induction_on with
    | zero => intro w; simp
    | succ k ih =>
      intro w
      have heq : w + (((k : ℤ) + 1 : ℤ) : ℂ) * g₂ = (w + ((k : ℤ) : ℂ) * g₂) + g₂ := by
        push_cast; ring
      rw [heq, complexLemniscateSin_add_one_sub_I_mul_omega, ih]
    | pred k ih =>
      intro w
      have heq : (w + (-(k : ℤ) - 1 : ℂ) * g₂) + g₂ = w + (-(k : ℤ) : ℂ) * g₂ := by
        ring
      have hstep := complexLemniscateSin_add_one_sub_I_mul_omega
        (w + (-(k : ℤ) - 1 : ℂ) * g₂)
      rw [heq] at hstep
      have hih : complexLemniscateSin (w + (-(k : ℤ) : ℂ) * g₂) = complexLemniscateSin w := by
        simpa using ih w
      rw [hih] at hstep
      simpa using hstep.symm
  rw [hn, hm]

/-- Complex differential equation $(\varphi_{\mathbb{C}}'(z))^2 = 1 - \varphi_{\mathbb{C}}(z)^4$. -/
theorem complexLemniscateSinDeriv_sq (z : ℂ)
    (hden : 1 - ((lemniscateSin z.re : ℝ) : ℂ) ^ 2 * ((lemniscateSin z.im : ℝ) : ℂ) ^ 2 ≠ 0) :
    complexLemniscateSinDeriv z ^ 2 = 1 - complexLemniscateSin z ^ 4 := by
  rw [complexLemniscateSinDeriv_def, complexLemniscateSin_def]
  dsimp only
  simp only [Complex.ofReal_mul]
  have hsqx : ((lemniscateSinDeriv z.re : ℝ) : ℂ) ^ 2 =
      1 - ((lemniscateSin z.re : ℝ) : ℂ) ^ 4 := by
    exact_mod_cast lemniscateSinDeriv_sq z.re
  have hsqy : ((lemniscateSinDeriv z.im : ℝ) : ℂ) ^ 2 =
      1 - ((lemniscateSin z.im : ℝ) : ℂ) ^ 4 := by
    exact_mod_cast lemniscateSinDeriv_sq z.im
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  field_simp [hden]
  set sx : ℂ := ((lemniscateSin z.re : ℝ) : ℂ)
  set spx : ℂ := ((lemniscateSinDeriv z.re : ℝ) : ℂ)
  set sy : ℂ := ((lemniscateSin z.im : ℝ) : ℂ)
  set spy : ℂ := ((lemniscateSinDeriv z.im : ℝ) : ℂ)
  have h4x : spx ^ 4 = (1 - sx ^ 4) ^ 2 := by
    calc spx ^ 4 = (spx ^ 2) ^ 2 := by ring
      _ = (1 - sx ^ 4) ^ 2 := by rw [hsqx]
  have h4y : spy ^ 4 = (1 - sy ^ 4) ^ 2 := by
    calc spy ^ 4 = (spy ^ 2) ^ 2 := by ring
      _ = (1 - sy ^ 4) ^ 2 := by rw [hsqy]
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [hI2]; ring
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hI2]; norm_num
  have hbinom : (spy * sx + spx * sy * Complex.I) ^ 4 =
      sx ^ 4 * (1 - sy ^ 4) ^ 2 + 4 * Complex.I * sx ^ 3 * sy * spx * spy * (1 - sy ^ 4) +
        6 * (-1) * sx ^ 2 * sy ^ 2 * (1 - sx ^ 4) * (1 - sy ^ 4) +
        4 * (-Complex.I) * sx * sy ^ 3 * spx * (1 - sx ^ 4) * spy +
        1 * sy ^ 4 * (1 - sx ^ 4) ^ 2 := by
    calc (spy * sx + spx * sy * Complex.I) ^ 4
        = sx ^ 4 * spy ^ 4 + 4 * Complex.I * sx ^ 3 * sy * spx * spy * spy ^ 2 +
            6 * Complex.I ^ 2 * sx ^ 2 * sy ^ 2 * spx ^ 2 * spy ^ 2 +
            4 * Complex.I ^ 3 * sx * sy ^ 3 * spx * spx ^ 2 * spy +
            Complex.I ^ 4 * sy ^ 4 * spx ^ 4 := by ring
      _ = sx ^ 4 * (1 - sy ^ 4) ^ 2 + 4 * Complex.I * sx ^ 3 * sy * spx * spy * (1 - sy ^ 4) +
            6 * (-1) * sx ^ 2 * sy ^ 2 * (1 - sx ^ 4) * (1 - sy ^ 4) +
            4 * (-Complex.I) * sx * sy ^ 3 * spx * (1 - sx ^ 4) * spy +
            1 * sy ^ 4 * (1 - sx ^ 4) ^ 2 := by
            rw [h4x, h4y, hsqx, hsqy, hI2, hI3, hI4]
  calc (spx * spy * (1 + sx ^ 2 * sy ^ 2) - sx * sy * 2 * Complex.I * (sx ^ 2 - sy ^ 2)) ^ 2
      = spx ^ 2 * spy ^ 2 * (1 + sx ^ 2 * sy ^ 2) ^ 2 -
          4 * Complex.I * spx * spy * sx * sy * (sx ^ 2 - sy ^ 2) * (1 + sx ^ 2 * sy ^ 2) +
          4 * Complex.I ^ 2 * sx ^ 2 * sy ^ 2 * (sx ^ 2 - sy ^ 2) ^ 2 := by ring
    _ = (1 - sx ^ 4) * (1 - sy ^ 4) * (1 + sx ^ 2 * sy ^ 2) ^ 2 -
          4 * Complex.I * spx * spy * sx * sy * (sx ^ 2 - sy ^ 2) * (1 + sx ^ 2 * sy ^ 2) -
          4 * sx ^ 2 * sy ^ 2 * (sx ^ 2 - sy ^ 2) ^ 2 := by
          rw [hsqx, hsqy, hI2]; ring
    _ = (1 - sx ^ 2 * sy ^ 2) ^ 4 -
          (sx ^ 4 * (1 - sy ^ 4) ^ 2 + 4 * Complex.I * sx ^ 3 * sy * spx * spy * (1 - sy ^ 4) +
            6 * (-1) * sx ^ 2 * sy ^ 2 * (1 - sx ^ 4) * (1 - sy ^ 4) +
            4 * (-Complex.I) * sx * sy ^ 3 * spx * (1 - sx ^ 4) * spy +
            1 * sy ^ 4 * (1 - sx ^ 4) ^ 2) := by ring
    _ = (1 - sx ^ 2 * sy ^ 2) ^ 4 - (spy * sx + spx * sy * Complex.I) ^ 4 := by
          rw [← hbinom]

end Papers.arxiv_2410_14349
