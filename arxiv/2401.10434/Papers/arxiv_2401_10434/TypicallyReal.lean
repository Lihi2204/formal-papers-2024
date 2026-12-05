module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boyong Long, "Some coefficient estimates on
   complex valued kernel $\alpha$-harmonic mappings", arXiv:2401.10434v1,
   https://arxiv.org/abs/2401.10434v1, DOI: https://doi.org/10.1007/s00605-026-02245-8. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2401_10434.Kernel
public import Papers.arxiv_2401_10434.Representation
public import Papers.arxiv_2401_10434.SpecialBounds

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Coefficient Estimates for Typically Real Kernel $\alpha$-Harmonic Mappings

This module formalizes Section 1 and Section 2 (Theorem 1.5, equations `(1.8)` and
`(2.12)`--`(2.14)`) of Boyong Long, *"Some coefficient estimates on complex valued kernel
$\alpha$-harmonic mappings"* (`arXiv:2401.10434`):

- Conjugation symmetry $u(\bar{z}) = \overline{u(z)}$ and sine series expansion `(2.12)` for
  kernel $\alpha$-harmonic mappings with real series coefficients, together with the difference
  quotient `alphaDiffQuot` (whose continuous extension on the real axis is
  $\partial_z u - \partial_{\bar z} u$, matching $\mathcal{D}(0) = 1 - c_{-1}$).
- Positivity of $\mathrm{Im} u(z)$ on the upper half-disk `upperHalfDisk` for
  $u \in TS_{H_\alpha}$ via univalence, reflection symmetry, and the vertical derivative
  $\left.\frac{d}{dt}\right|_{t=0}\mathrm{Im} u(it) = 1 - c_{-1} > 0$.
- Chebyshev sine bound `abs_sin_nat_mul_le`, sine orthogonality `integral_sin_nat_mul_sin_nat`,
  termwise integration `(2.13)`--`(2.14)` on $(0, \pi)$ giving the radial estimate for
  $r \in (0, 1)$, and dominated convergence as $r \to 1^-$ yielding `typicallyReal_coeff_bound`,
  `typicallyReal_coeff_bound_beta`, and `typicallyReal_coeff_bound_gamma` (Theorem 1.5, `(1.8)`).
- Joint non-vacuity witnesses on `id` ($\alpha = 1$ and $\alpha = -1/2$) and an affine harmonic
  mapping with $c_{-1} = 1/4 \ne 0$ ($\alpha = 0$).

All declarations are formalized under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2401_10434

/-! ### Conjugation Symmetry, Difference Quotient, and Sine Series Expansion `(2.12)` -/

/-- The upper half-disk $\mathbb{D}^+ = \{z \in \mathbb{D} : \mathrm{Im} z > 0\}$. -/
def upperHalfDisk : Set ℂ :=
  { z ∈ Complex.openUnitDisk | 0 < z.im }

/-- Definitional unfolding of `upperHalfDisk`. -/
lemma upperHalfDisk_def : upperHalfDisk = { z ∈ Complex.openUnitDisk | 0 < z.im } := by rfl

/-- Membership characterization for `upperHalfDisk`. -/
@[simp, grind =]
lemma mem_upperHalfDisk_iff {z : ℂ} :
    z ∈ upperHalfDisk ↔ z ∈ Complex.openUnitDisk ∧ 0 < z.im := Iff.rfl

/-- Difference quotient $\mathcal{D}(z)$ from Section 2 of `arXiv:2401.10434`: for
$z \notin \mathbb{R}$, $(u(z) - u(\bar z)) / (z - \bar z)$; on the real axis
$z.\mathrm{im} = 0$, the continuous limit $\partial_z u(z) - \partial_{\bar z} u(z)$, matching
$\mathcal{D}(0) = 1 - c_{-1}$ and the sine series `(2.12)`. -/
def alphaDiffQuot (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z.im = 0 then Complex.planarWirtingerDeriv u z - Complex.planarWirtingerDerivBar u z
  else (u z - u (star z)) / (z - star z)

/-- Pointwise evaluation of `alphaDiffQuot`. -/
@[simp, grind =]
lemma alphaDiffQuot_apply (u : ℂ → ℂ) (z : ℂ) :
    alphaDiffQuot u z =
      if z.im = 0 then Complex.planarWirtingerDeriv u z - Complex.planarWirtingerDerivBar u z
      else (u z - u (star z)) / (z - star z) := by rfl

/-- Function-level unfolding of `alphaDiffQuot`. -/
lemma alphaDiffQuot_def (u : ℂ → ℂ) :
    alphaDiffQuot u = fun z ↦
      if z.im = 0 then Complex.planarWirtingerDeriv u z - Complex.planarWirtingerDerivBar u z
      else (u z - u (star z)) / (z - star z) := by rfl

/-- Evaluation of `alphaDiffQuot` on the real axis. -/
lemma alphaDiffQuot_of_im_eq_zero {u : ℂ → ℂ} {z : ℂ} (hz : z.im = 0) :
    alphaDiffQuot u z =
      Complex.planarWirtingerDeriv u z - Complex.planarWirtingerDerivBar u z := by
  simp [hz]

/-- Evaluation of `alphaDiffQuot` off the real axis. -/
lemma alphaDiffQuot_of_im_ne_zero {u : ℂ → ℂ} {z : ℂ} (hz : z.im ≠ 0) :
    alphaDiffQuot u z = (u z - u (star z)) / (z - star z) := by
  simp [hz]

/-- Conjugation symmetry $u(\bar z) = \overline{u(z)}$ on `Complex.openUnitDisk` for any
$\alpha$-harmonic power series with real coefficients. -/
theorem map_star_of_hasAlphaSeries_real {α : ℝ} {u : ℂ → ℂ} {c : ℤ → ℝ}
    (hc : HasAlphaSeries α u (fun k ↦ (c k : ℂ))) {z : ℂ} (hz : z ∈ Complex.openUnitDisk) :
    u (star z) = star (u z) := by
  have hz_star : star z ∈ Complex.openUnitDisk := by
    simpa [Complex.mem_openUnitDisk_iff, norm_star] using hz
  have h1 := ((hasAlphaSeries_iff.mp hc).2 z hz)
  have h2 := ((hasAlphaSeries_iff.mp hc).2 (star z) hz_star)
  rw [h1.2.2, h2.2.2]
  have hstar_add :
      star ((∑' k : ℕ, (c (k : ℤ) : ℂ) * z ^ k) +
          ∑' k : ℕ, (c (-(k + 1 : ℤ)) : ℂ) * (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) *
            (star z) ^ (k + 1)) =
        star (∑' k : ℕ, (c (k : ℤ) : ℂ) * z ^ k) +
          star (∑' k : ℕ, (c (-(k + 1 : ℤ)) : ℂ) * (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) *
            (star z) ^ (k + 1)) :=
    star_add _ _
  rw [hstar_add]
  have htsum1 :
      star (∑' k : ℕ, (c (k : ℤ) : ℂ) * z ^ k) =
        ∑' k : ℕ, (c (k : ℤ) : ℂ) * (star z) ^ k := by
    have hmap := Complex.conjCLE.toContinuousLinearMap.map_tsum h1.1
    change star (∑' k : ℕ, (c (k : ℤ) : ℂ) * z ^ k) =
      ∑' k : ℕ, star ((c (k : ℤ) : ℂ) * z ^ k) at hmap
    rw [hmap]
    refine tsum_congr fun k ↦ ?_
    simp [star_mul, star_pow, mul_comm]
  have htsum2 :
      star (∑' k : ℕ, (c (-(k + 1 : ℤ)) : ℂ) * (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) *
          (star z) ^ (k + 1)) =
        ∑' k : ℕ, (c (-(k + 1 : ℤ)) : ℂ) * (kernelP α (k + 1) (‖star z‖ ^ 2) : ℂ) *
          (star (star z)) ^ (k + 1) := by
    have hmap := Complex.conjCLE.toContinuousLinearMap.map_tsum h1.2.1
    change star (∑' k : ℕ, (c (-(k + 1 : ℤ)) : ℂ) * (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) *
        (star z) ^ (k + 1)) =
      ∑' k : ℕ, star ((c (-(k + 1 : ℤ)) : ℂ) * (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) *
        (star z) ^ (k + 1)) at hmap
    rw [hmap]
    refine tsum_congr fun k ↦ ?_
    simp [star_mul, star_pow]
    ring
  rw [htsum1, htsum2]

private lemma unitCircleParam_pow (θ : ℝ) (n : ℕ) :
    (Complex.unitCircleParam θ) ^ n = Complex.unitCircleParam ((n : ℝ) * θ) := by
  rw [Complex.unitCircleParam_def, Complex.unitCircleParam_def, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma unitCircleParam_im (θ : ℝ) :
    (Complex.unitCircleParam θ).im = Real.sin θ := by
  rw [Complex.unitCircleParam_def, mul_comm, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]

private lemma radial_mul_unitCircleParam_mem_disk {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    (r : ℂ) * Complex.unitCircleParam θ ∈ Complex.openUnitDisk := by
  rw [Complex.mem_openUnitDisk_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    Complex.norm_unitCircleParam, mul_one]
  exact hr1

private lemma ofReal_mul_im (r : ℝ) (w : ℂ) : ((r : ℂ) * w).im = r * w.im := by
  simp [Complex.mul_im]

private lemma radial_unitCircleParam_pow_im (r θ : ℝ) (n : ℕ) :
    (((r : ℂ) * Complex.unitCircleParam θ) ^ n).im = r ^ n * Real.sin ((n : ℕ) * θ) := by
  rw [mul_pow, ← Complex.ofReal_pow, unitCircleParam_pow, ofReal_mul_im, unitCircleParam_im]

private lemma radial_star_unitCircleParam_pow_im (r θ : ℝ) (n : ℕ) :
    ((star ((r : ℂ) * Complex.unitCircleParam θ)) ^ n).im =
      -(r ^ n * Real.sin ((n : ℕ) * θ)) := by
  rw [← star_pow, Complex.star_def, Complex.conj_im, radial_unitCircleParam_pow_im]

private lemma sub_star_eq_two_im_mul_I (w : ℂ) :
    w - star w = (2 * w.im : ℝ) * Complex.I := by
  apply Complex.ext
  · simp
  · simp; ring

/-- Sine series expansion `(2.12)` for $\mathrm{Im} u(r e^{i\theta}) / r$ on
`Complex.openUnitDisk` when `u` has an $\alpha$-harmonic power series with real coefficients. -/
theorem im_div_r_eq_tsum_sin_of_hasAlphaSeries {α : ℝ} {u : ℂ → ℂ} {c : ℤ → ℝ}
    (hc : HasAlphaSeries α u (fun k ↦ (c k : ℂ))) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (θ : ℝ) :
    (u ((r : ℂ) * Complex.unitCircleParam θ)).im / r =
      ∑' n : ℕ,
        ((c (n + 1 : ℤ) - c (-(n + 1 : ℤ)) * kernelP α (n + 1) (r ^ 2)) * r ^ n) *
          Real.sin ((n + 1 : ℕ) * θ) := by
  set z : ℂ := (r : ℂ) * Complex.unitCircleParam θ
  have hz : z ∈ Complex.openUnitDisk := radial_mul_unitCircleParam_mem_disk hr0.le hr1 θ
  have hser := (hasAlphaSeries_iff.mp hc).2 z hz
  have hz_norm : ‖z‖ ^ 2 = r ^ 2 := by
    simp [z, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hs1_shift :
      Summable (fun n : ℕ ↦ (c (n + 1 : ℤ) : ℂ) * z ^ (n + 1)) := by
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hser.1
  have him1_term (n : ℕ) :
      ((c (n + 1 : ℤ) : ℂ) * z ^ (n + 1)).im =
        c (n + 1 : ℤ) * r ^ (n + 1) * Real.sin ((n + 1 : ℕ) * θ) := by
    rw [ofReal_mul_im, radial_unitCircleParam_pow_im, mul_assoc]
  have him2_term (n : ℕ) :
      ((c (-(n + 1 : ℤ)) : ℂ) * (kernelP α (n + 1) (‖z‖ ^ 2) : ℂ) *
          (star z) ^ (n + 1)).im =
        (-c (-(n + 1 : ℤ)) * kernelP α (n + 1) (r ^ 2) * r ^ (n + 1)) *
          Real.sin ((n + 1 : ℕ) * θ) := by
    rw [hz_norm, ← Complex.ofReal_mul, ofReal_mul_im, radial_star_unitCircleParam_pow_im]
    ring
  have him1 :
      (∑' k : ℕ, (c (k : ℤ) : ℂ) * z ^ k).im =
        ∑' n : ℕ, c (n + 1 : ℤ) * r ^ (n + 1) * Real.sin ((n + 1 : ℕ) * θ) := by
    rw [hser.1.tsum_eq_zero_add]
    simp only [Nat.cast_zero, pow_zero, mul_one, Complex.add_im, Complex.ofReal_im, zero_add]
    have hmap := Complex.imCLM.map_tsum hs1_shift
    change (∑' n : ℕ, (c (↑(n + 1) : ℤ) : ℂ) * z ^ (n + 1)).im =
      ∑' n : ℕ, ((c (↑(n + 1) : ℤ) : ℂ) * z ^ (n + 1)).im at hmap
    rw [hmap]
    exact tsum_congr him1_term
  have him2 :
      (∑' k : ℕ, (c (-(k + 1 : ℤ)) : ℂ) * (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) *
          (star z) ^ (k + 1)).im =
        ∑' n : ℕ, (-c (-(n + 1 : ℤ)) * kernelP α (n + 1) (r ^ 2) * r ^ (n + 1)) *
          Real.sin ((n + 1 : ℕ) * θ) := by
    have hmap := Complex.imCLM.map_tsum hser.2.1
    change (∑' n : ℕ, (c (-(n + 1 : ℤ)) : ℂ) * (kernelP α (n + 1) (‖z‖ ^ 2) : ℂ) *
        (star z) ^ (n + 1)).im =
      ∑' n : ℕ, ((c (-(n + 1 : ℤ)) : ℂ) * (kernelP α (n + 1) (‖z‖ ^ 2) : ℂ) *
        (star z) ^ (n + 1)).im at hmap
    rw [hmap]
    exact tsum_congr him2_term
  have hsum_im1 :
      Summable (fun n : ℕ ↦ c (n + 1 : ℤ) * r ^ (n + 1) * Real.sin ((n + 1 : ℕ) * θ)) :=
    (Complex.imCLM.summable hs1_shift).congr him1_term
  have hsum_im2 :
      Summable (fun n : ℕ ↦
        (-c (-(n + 1 : ℤ)) * kernelP α (n + 1) (r ^ 2) * r ^ (n + 1)) *
          Real.sin ((n + 1 : ℕ) * θ)) :=
    (Complex.imCLM.summable hser.2.1).congr him2_term
  rw [hser.2.2, Complex.add_im, him1, him2, ← hsum_im1.tsum_add hsum_im2, div_eq_mul_inv,
    ← tsum_mul_right]
  refine tsum_congr fun n ↦ ?_
  have hr_ne : r ≠ 0 := hr0.ne'
  rw [pow_succ]
  field_simp [hr_ne]
  ring

/-- Formula `(2.12)` expressed via `alphaDiffQuot` for $0 < r < 1$ and $0 < \theta < \pi$. -/
theorem alphaDiffQuot_eq_tsum_sin_div {α : ℝ} {u : ℂ → ℂ} {c : ℤ → ℝ}
    (hc : HasAlphaSeries α u (fun k ↦ (c k : ℂ))) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    alphaDiffQuot u ((r : ℂ) * Complex.unitCircleParam θ) =
      (((∑' n : ℕ,
        ((c (n + 1 : ℤ) - c (-(n + 1 : ℤ)) * kernelP α (n + 1) (r ^ 2)) * r ^ n) *
          (Real.sin ((n + 1 : ℕ) * θ) / Real.sin θ)) : ℝ) : ℂ) := by
  set z : ℂ := (r : ℂ) * Complex.unitCircleParam θ
  have hz : z ∈ Complex.openUnitDisk := radial_mul_unitCircleParam_mem_disk hr0.le hr1 θ
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hzim : z.im = r * Real.sin θ := by
    dsimp only [z]
    rw [ofReal_mul_im, unitCircleParam_im]
  have hzim_pos : 0 < z.im := hzim ▸ mul_pos hr0 hsin_pos
  rw [alphaDiffQuot_of_im_ne_zero hzim_pos.ne', map_star_of_hasAlphaSeries_real hc hz]
  have hden_ne : (2 * z.im : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos two_pos hzim_pos).ne'
  rw [sub_star_eq_two_im_mul_I (u z), sub_star_eq_two_im_mul_I z]
  have hfrac : (((2 * (u z).im : ℝ) : ℂ) * Complex.I) / (((2 * z.im : ℝ) : ℂ) * Complex.I) =
      (((u z).im / z.im : ℝ) : ℂ) := by
    push_cast
    field_simp [hden_ne, Complex.I_ne_zero]
  rw [hfrac, hzim, ← div_div, im_div_r_eq_tsum_sin_of_hasAlphaSeries hc hr0 hr1 θ,
    div_eq_mul_inv, ← tsum_mul_right]
  congr 1
  refine tsum_congr fun n ↦ ?_
  ring

/-- At the origin $z = 0$, $\mathcal{D}(0) = 1 - c_{-1}$ with positive real part when
$u \in TS_{H_\alpha}$. -/
theorem alphaDiffQuot_zero_of_mem_TSHAlpha {α : ℝ} {u : ℂ → ℂ} {c : ℤ → ℝ}
    (hu : u ∈ TSHAlpha α) (hc : HasAlphaSeries α u (fun k ↦ (c k : ℂ))) :
    alphaDiffQuot u 0 = ((1 - c (-1) : ℝ) : ℂ) ∧ 0 < (alphaDiffQuot u 0).re := by
  obtain ⟨hsh, _⟩ := mem_TSHAlpha_iff.mp hu
  obtain ⟨_, _, _, _, hc1⟩ := mem_SHAlpha_iff.mp hsh
  have hcm1 : Complex.planarWirtingerDerivBar u 0 = (c (-1) : ℂ) :=
    hc.coeff_neg_one_eq_wirtingerBar.symm
  have hnorm : |c (-1)| < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using shAlpha_coeff_neg_one_norm_lt_one hsh hc
  have hval : alphaDiffQuot u 0 = ((1 - c (-1) : ℝ) : ℂ) := by
    rw [alphaDiffQuot_of_im_eq_zero Complex.zero_im, hc1, hcm1]
    push_cast
    ring
  refine ⟨hval, ?_⟩
  rw [hval, Complex.ofReal_re]
  linarith [(abs_lt.mp hnorm).2]

/-! ### Positivity on the Upper Half-Disk -/

private lemma isConnected_upperHalfDisk : IsConnected upperHalfDisk := by
  have hconv : Convex ℝ upperHalfDisk :=
    (convex_ball (0 : ℂ) 1).inter (convex_halfSpace_im_gt 0)
  have hne : upperHalfDisk.Nonempty := ⟨Complex.I / 2, by
    refine ⟨?_, ?_⟩
    · rw [Complex.mem_openUnitDisk_iff]
      norm_num
    · simp⟩
  exact hconv.isConnected hne

private lemma im_ne_zero_of_mem_upperHalfDisk {α : ℝ} {u : ℂ → ℂ} {c : ℤ → ℝ}
    (hu : u ∈ SHAlpha α) (hc : HasAlphaSeries α u (fun k ↦ (c k : ℂ)))
    {z : ℂ} (hz : z ∈ upperHalfDisk) : (u z).im ≠ 0 := by
  obtain ⟨_, hinj, _, _, _⟩ := mem_SHAlpha_iff.mp hu
  obtain ⟨hz_disk, hz_im⟩ := mem_upperHalfDisk_iff.mp hz
  have hstar_disk : star z ∈ Complex.openUnitDisk := by
    simpa [Complex.mem_openUnitDisk_iff, norm_star] using hz_disk
  have hne_pt : z ≠ star z := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have hne_u : u z ≠ u (star z) := fun h ↦ hne_pt (hinj hz_disk hstar_disk h)
  rw [map_star_of_hasAlphaSeries_real hc hz_disk] at hne_u
  intro him0
  apply hne_u
  apply Complex.ext
  · simp
  · simp [him0]

private lemma exists_im_pos_on_upperHalfDisk {α : ℝ} {u : ℂ → ℂ} {c : ℤ → ℝ}
    (hu : u ∈ SHAlpha α) (hc : HasAlphaSeries α u (fun k ↦ (c k : ℂ))) :
    ∃ z₀ ∈ upperHalfDisk, 0 < (u z₀).im := by
  obtain ⟨hharm, _, _, hu0, hc1⟩ := mem_SHAlpha_iff.mp hu
  have h0_disk : (0 : ℂ) ∈ Complex.openUnitDisk := by simp
  have hu_diff : DifferentiableAt ℝ u 0 := hharm.differentiableAt h0_disk
  have hline : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).ofReal_comp
    simpa using h1.mul_const Complex.I
  have h0_eq : ((0 : ℝ) : ℂ) * Complex.I = 0 := by simp
  have hcomp : HasDerivAt (fun t : ℝ ↦ u ((t : ℂ) * Complex.I))
      (fderiv ℝ u 0 Complex.I) 0 := by
    have hu_at : HasFDerivAt u (fderiv ℝ u (((0 : ℝ) : ℂ) * Complex.I))
        (((0 : ℝ) : ℂ) * Complex.I) := by
      rw [h0_eq]; exact hu_diff.hasFDerivAt
    have hf := hu_at.comp_hasDerivAt 0 hline
    simpa [h0_eq, Function.comp_def] using hf
  have him_deriv : HasDerivAt (fun t : ℝ ↦ (u ((t : ℂ) * Complex.I)).im)
      (fderiv ℝ u 0 Complex.I).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hcomp
  have hval_deriv : (fderiv ℝ u 0 Complex.I).im = 1 - c (-1) := by
    rw [Complex.fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar u 0 Complex.I,
      hc1, ← hc.coeff_neg_one_eq_wirtingerBar]
    simp [Complex.conj_I]
    ring
  have hpos_deriv : 0 < (fderiv ℝ u 0 Complex.I).im := by
    rw [hval_deriv]
    have hnorm : |c (-1)| < 1 := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using shAlpha_coeff_neg_one_norm_lt_one hu hc
    linarith [(abs_lt.mp hnorm).2]
  rw [hval_deriv] at him_deriv
  have hslope :
      Tendsto (fun t : ℝ ↦ t⁻¹ * (u ((t : ℂ) * Complex.I)).im) (𝓝[>] 0) (𝓝 (1 - c (-1))) := by
    simpa [slope, zero_add, hu0, smul_eq_mul, Complex.ofReal_zero, zero_mul] using
      him_deriv.tendsto_slope_zero_right
  have hev_pos :
      ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t⁻¹ * (u ((t : ℂ) * Complex.I)).im :=
    hslope (Ioi_mem_nhds (hval_deriv ▸ hpos_deriv))
  have hev_mem : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ht_slope, ht_ioo⟩ := (hev_pos.and hev_mem).exists
  have him_pos : 0 < (u ((t : ℂ) * Complex.I)).im := by
    nlinarith [inv_pos.mpr ht_ioo.1]
  refine ⟨(t : ℂ) * Complex.I, ?_, him_pos⟩
  refine ⟨?_, ?_⟩
  · rw [Complex.mem_openUnitDisk_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht_ioo.1.le, Complex.norm_I, mul_one]
    exact ht_ioo.2
  · simp [ht_ioo.1]

/-- Positivity of $\mathrm{Im} u(z)$ on `upperHalfDisk` for every $u \in TS_{H_\alpha}$. -/
theorem im_pos_of_mem_upperHalfDisk_of_mem_TSHAlpha {α : ℝ} {u : ℂ → ℂ}
    (hu : u ∈ TSHAlpha α) {z : ℂ} (hz : z ∈ upperHalfDisk) : 0 < (u z).im := by
  obtain ⟨hsh, c, hc⟩ := mem_TSHAlpha_iff.mp hu
  obtain ⟨hharm, _, _, _, _⟩ := mem_SHAlpha_iff.mp hsh
  obtain ⟨z₀, hz₀_mem, hz₀_pos⟩ := exists_im_pos_on_upperHalfDisk hsh hc
  have hcont : ContinuousOn (fun w : ℂ ↦ (u w).im) upperHalfDisk :=
    Complex.continuous_im.comp_continuousOn
      (hharm.contDiffOn.continuousOn.mono fun _ hw ↦ (mem_upperHalfDisk_iff.mp hw).1)
  have him_pre : IsPreconnected ((fun w : ℂ ↦ (u w).im) '' upperHalfDisk) :=
    isConnected_upperHalfDisk.isPreconnected.image _ hcont
  by_contra hle
  rw [not_lt] at hle
  have hne : (u z).im ≠ 0 := im_ne_zero_of_mem_upperHalfDisk hsh hc hz
  have hlt : (u z).im < 0 := lt_of_le_of_ne hle hne
  have h0_mem : (0 : ℝ) ∈ (fun w : ℂ ↦ (u w).im) '' upperHalfDisk :=
    him_pre.ordConnected.out ⟨z, hz, rfl⟩ ⟨z₀, hz₀_mem, rfl⟩ ⟨hlt.le, hz₀_pos.le⟩
  obtain ⟨w, hw_mem, hw0⟩ := h0_mem
  exact im_ne_zero_of_mem_upperHalfDisk hsh hc hw_mem hw0

/-- Positivity of $\mathcal{D}(z)$ on `upperHalfDisk` for every $u \in TS_{H_\alpha}$. -/
theorem alphaDiffQuot_pos_on_upperHalfDisk {α : ℝ} {u : ℂ → ℂ}
    (hu : u ∈ TSHAlpha α) {z : ℂ} (hz : z ∈ upperHalfDisk) :
    0 < (alphaDiffQuot u z).re := by
  obtain ⟨_, c, hc⟩ := mem_TSHAlpha_iff.mp hu
  obtain ⟨hz_disk, hz_im⟩ := mem_upperHalfDisk_iff.mp hz
  have hu_im : 0 < (u z).im := im_pos_of_mem_upperHalfDisk_of_mem_TSHAlpha hu hz
  rw [alphaDiffQuot_of_im_ne_zero hz_im.ne', map_star_of_hasAlphaSeries_real hc hz_disk]
  have hden_ne : (2 * z.im : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos hz_im).ne'
  rw [sub_star_eq_two_im_mul_I (u z), sub_star_eq_two_im_mul_I z]
  have hfrac : (((2 * (u z).im : ℝ) : ℂ) * Complex.I) / (((2 * z.im : ℝ) : ℂ) * Complex.I) =
      (((u z).im / z.im : ℝ) : ℂ) := by
    push_cast
    field_simp [hden_ne, Complex.I_ne_zero]
  rw [hfrac, Complex.ofReal_re]
  exact div_pos hu_im hz_im

/-- Nonnegativity of $\mathrm{Im} u(r e^{i\theta}) / r$ for $0 < r < 1$ and
$\theta \in [0, \pi]$ when $u \in TS_{H_\alpha}$. -/
theorem im_div_r_nonneg_of_mem_TSHAlpha {α : ℝ} {u : ℂ → ℂ} (hu : u ∈ TSHAlpha α)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    0 ≤ (u ((r : ℂ) * Complex.unitCircleParam θ)).im / r := by
  obtain ⟨_, c, hc⟩ := mem_TSHAlpha_iff.mp hu
  set z : ℂ := (r : ℂ) * Complex.unitCircleParam θ
  have hz_disk : z ∈ Complex.openUnitDisk := radial_mul_unitCircleParam_mem_disk hr0.le hr1 θ
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
  · have hz_real : star z = z := by
      apply Complex.ext <;> simp [z, Complex.unitCircleParam_def]
    have hustar : u z = star (u z) := by
      have h := map_star_of_hasAlphaSeries_real hc hz_disk
      rwa [hz_real] at h
    have him0 : (u z).im = 0 := by
      have him := congrArg Complex.im hustar
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    simp [him0]
  · rcases eq_or_lt_of_le hθ.2 with rfl | hθpi
    · have hpi : Complex.unitCircleParam Real.pi = -1 := by
        rw [Complex.unitCircleParam_def, mul_comm, Complex.exp_pi_mul_I]
      have hz_real : star z = z := by
        apply Complex.ext <;> simp [z, hpi]
      have hustar : u z = star (u z) := by
        have h := map_star_of_hasAlphaSeries_real hc hz_disk
        rwa [hz_real] at h
      have him0 : (u z).im = 0 := by
        have him := congrArg Complex.im hustar
        simp only [Complex.star_def, Complex.conj_im] at him
        linarith
      simp [him0]
    · have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
      have hz_im : 0 < z.im := by
        dsimp only [z]
        rw [ofReal_mul_im, unitCircleParam_im]
        exact mul_pos hr0 hsin_pos
      exact (div_pos (im_pos_of_mem_upperHalfDisk_of_mem_TSHAlpha hu ⟨hz_disk, hz_im⟩) hr0).le

/-! ### Chebyshev Sine Bound, Orthogonality, and Termwise Integration `(2.13)`--`(2.14)` -/

/-- Chebyshev sine bound: $|\sin(k\theta)| \le k \sin \theta$ for all $k \in \mathbb{N}$ and
$\theta \in [0, \pi]$. -/
theorem abs_sin_nat_mul_le :
    ∀ (k : ℕ) {θ : ℝ}, θ ∈ Set.Icc 0 Real.pi → |Real.sin (k * θ)| ≤ (k : ℝ) * Real.sin θ
  | 0, θ, _ => by simp
  | k + 1, θ, hθ => by
    have ih := abs_sin_nat_mul_le k hθ
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.sin_add]
    calc
      |Real.sin (k * θ) * Real.cos θ + Real.cos (k * θ) * Real.sin θ|
          ≤ |Real.sin (k * θ) * Real.cos θ| + |Real.cos (k * θ) * Real.sin θ| :=
            abs_add_le _ _
      _ = |Real.sin (k * θ)| * |Real.cos θ| + |Real.cos (k * θ)| * |Real.sin θ| := by
            rw [abs_mul, abs_mul]
      _ ≤ ((k : ℝ) * Real.sin θ) * 1 + 1 * Real.sin θ := by
            gcongr
            · exact Real.abs_cos_le_one θ
            · exact Real.abs_cos_le_one _
            · rw [abs_of_nonneg hsin_nn]
      _ = ((k : ℝ) + 1) * Real.sin θ := by ring

private lemma integral_cos_int_mul_zero_pi (n : ℤ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ) * θ) = if n = 0 then Real.pi else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
    have hn_ne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun x : ℝ ↦ Real.sin ((n : ℝ) * x) / (n : ℝ)) (Real.cos ((n : ℝ) * θ)) θ :=
      fun θ _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ (n : ℝ) * x) (n : ℝ) θ := by
          simpa using (hasDerivAt_id θ).const_mul (n : ℝ)
        have h2 := (Real.hasDerivAt_sin ((n : ℝ) * θ)).comp θ h1
        have h3 := h2.div_const (n : ℝ)
        refine h3.congr_deriv ?_
        field_simp [hn_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have hsin_pi : Real.sin ((n : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi n
    simp [hsin_pi]

/-- Orthogonality of $\{\sin((m+1)\theta)\}_{m \in \mathbb{N}}$ on $[0, \pi]$. -/
theorem integral_sin_nat_mul_sin_nat (m k : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin ((m + 1 : ℕ) * θ) * Real.sin ((k + 1 : ℕ) * θ) =
      if m = k then Real.pi / 2 else 0 := by
  have hprod :
      (fun θ : ℝ ↦ Real.sin ((m + 1 : ℕ) * θ) * Real.sin ((k + 1 : ℕ) * θ)) =
        fun θ : ℝ ↦
          (Real.cos ((((m : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ) -
            Real.cos ((((m : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * θ)) / 2 := by
    ext θ
    have h1 : (((m : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ =
        ((m + 1 : ℕ) : ℝ) * θ - ((k + 1 : ℕ) : ℝ) * θ := by
      push_cast
      ring
    have h2 : (((m : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * θ =
        ((m + 1 : ℕ) : ℝ) * θ + ((k + 1 : ℕ) : ℝ) * θ := by
      push_cast
      ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring
  rw [hprod, intervalIntegral.integral_div]
  have hi1 : IntervalIntegrable
      (fun θ : ℝ ↦ Real.cos ((((m : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ)) volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun θ : ℝ ↦ Real.cos ((((m : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * θ)) volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi1 hi2, integral_cos_int_mul_zero_pi ((m : ℤ) - k),
    integral_cos_int_mul_zero_pi ((m : ℤ) + k + 2)]
  have hpos : (m : ℤ) + k + 2 ≠ 0 := by omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpos), sub_zero]
  by_cases hmk : m = k
  · simp [hmk]
  · have hdiff0 : (m : ℤ) - k ≠ 0 := by omega
    simp [hmk, hdiff0]

private lemma kernelP_abs_le_on_disk (α : ℝ) (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    |kernelP α k x| ≤ max ((1 - x) ^ α) 1 := by
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖t ^ (k - 1) * (1 - t * x) ^ α‖ ≤ max ((1 - x) ^ α) 1 := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have htx_pos : 0 < 1 - t * x := by
      have htx_le : t * x ≤ x := mul_le_of_le_one_left hx0 ht.2
      linarith
    have hpow_le : t ^ (k - 1) ≤ 1 := pow_le_one₀ ht.1.le ht.2
    have hpow_nn : 0 ≤ t ^ (k - 1) := pow_nonneg ht.1.le _
    have hrpow_nn : 0 ≤ (1 - t * x) ^ α := Real.rpow_nonneg htx_pos.le _
    rw [Real.norm_of_nonneg (mul_nonneg hpow_nn hrpow_nn)]
    have hrpow_le : (1 - t * x) ^ α ≤ max ((1 - x) ^ α) 1 := by
      rcases le_or_gt 0 α with hα | hα
      · have h1 : (1 - t * x) ^ α ≤ (1 : ℝ) ^ α :=
          Real.rpow_le_rpow htx_pos.le (by nlinarith [ht.1, hx0]) hα
        rw [Real.one_rpow] at h1
        exact h1.trans (le_max_right _ _)
      · have h1 : (1 - t * x) ^ α ≤ (1 - x) ^ α :=
          Real.rpow_le_rpow_of_nonpos h1x_pos (by nlinarith [ht.2, hx0]) hα.le
        exact h1.trans (le_max_left _ _)
    calc t ^ (k - 1) * (1 - t * x) ^ α ≤ 1 * (1 - t * x) ^ α := by gcongr
      _ = (1 - t * x) ^ α := one_mul _
      _ ≤ max ((1 - x) ^ α) 1 := hrpow_le
  rw [kernelP_apply]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hint

private lemma summable_sine_coeff_norm {α : ℝ} {u : ℂ → ℂ} {c : ℤ → ℝ}
    (hc : HasAlphaSeries α u (fun k ↦ (c k : ℂ))) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦
      |(c (n + 1 : ℤ) - c (-(n + 1 : ℤ)) * kernelP α (n + 1) (r ^ 2)) * r ^ n| := by
  set R : ℝ := (1 + r) / (2 * r)
  have hR1 : 1 < R := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have hRr : R * r < 1 := by
    have : R * r = (1 + r) / 2 := by dsimp only [R]; field_simp [hr0.ne']
    linarith
  obtain ⟨C, hC0, hC⟩ := (hasAlphaSeries_iff.mp hc).1.exists_norm_le hR1
  have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  set M₀ : ℝ := max ((1 - r ^ 2) ^ α) 1
  have hM₀_nn : 0 ≤ M₀ := le_trans zero_le_one (le_max_right _ _)
  have hgeom : Summable fun n : ℕ ↦ (C * R * (1 + M₀)) * (R * r) ^ n :=
    (summable_geometric_of_lt_one (by positivity) hRr).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hgeom
  have hnat1 : ((n + 1 : ℤ)).natAbs = n + 1 := by omega
  have hc1 : |c (n + 1 : ℤ)| ≤ C * R ^ (n + 1) := by
    have h := hC (n + 1 : ℤ)
    rwa [Complex.norm_real, Real.norm_eq_abs, hnat1] at h
  have hnat_abs : (-(n + 1 : ℤ)).natAbs = n + 1 := by omega
  have hc2 : |c (-(n + 1 : ℤ))| ≤ C * R ^ (n + 1) := by
    have h := hC (-(n + 1 : ℤ))
    rwa [Complex.norm_real, Real.norm_eq_abs, hnat_abs] at h
  have hP : |kernelP α (n + 1) (r ^ 2)| ≤ M₀ := kernelP_abs_le_on_disk α (n + 1) hr2_nn hr2_lt
  rw [abs_mul, abs_of_nonneg (pow_nonneg hr0.le n)]
  calc |c (n + 1 : ℤ) - c (-(n + 1 : ℤ)) * kernelP α (n + 1) (r ^ 2)| * r ^ n
      ≤ (|c (n + 1 : ℤ)| + |c (-(n + 1 : ℤ))| * |kernelP α (n + 1) (r ^ 2)|) * r ^ n := by
        gcongr
        exact (abs_sub _ _).trans (by rw [abs_mul])
    _ ≤ (C * R ^ (n + 1) + (C * R ^ (n + 1)) * M₀) * r ^ n := by gcongr
    _ = C * R * (1 + M₀) * (R * r) ^ n := by rw [pow_succ', mul_pow]; ring

private lemma integral_im_div_r_mul_sin {α : ℝ} {u : ℂ → ℂ} {c : ℤ → ℝ}
    (hc : HasAlphaSeries α u (fun k ↦ (c k : ℂ))) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (k : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi,
        ((u ((r : ℂ) * Complex.unitCircleParam θ)).im / r) * Real.sin ((k + 1 : ℕ) * θ) =
      ((c (k + 1 : ℤ) - c (-(k + 1 : ℤ)) * kernelP α (k + 1) (r ^ 2)) * r ^ k) *
        (Real.pi / 2) := by
  let a : ℕ → ℝ := fun n ↦
    (c (n + 1 : ℤ) - c (-(n + 1 : ℤ)) * kernelP α (n + 1) (r ^ 2)) * r ^ n
  have hsum_a : Summable fun n : ℕ ↦ |a n| := summable_sine_coeff_norm hc hr0 hr1
  have hsum_term (θ : ℝ) : Summable fun n : ℕ ↦ a n * Real.sin ((n + 1 : ℕ) * θ) :=
    Summable.of_norm_bounded hsum_a fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) Real.pi)
  let F : ℕ → ℝ → ℝ := fun n θ ↦ a n * Real.sin ((n + 1 : ℕ) * θ) * Real.sin ((k + 1 : ℕ) * θ)
  have hF_int (n : ℕ) : Integrable (F n) μ := by
    have hcont : Continuous (F n) := by fun_prop
    exact hcont.integrableOn_Ioc
  have hF_norm_le (n : ℕ) (θ : ℝ) : ‖F n θ‖ ≤ |a n| := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |a n| * |Real.sin ((n + 1 : ℕ) * θ)| ≤ |a n| * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
    have h2 : |a n| * |Real.sin ((n + 1 : ℕ) * θ)| * |Real.sin ((k + 1 : ℕ) * θ)| ≤
        (|a n| * 1) * 1 :=
      mul_le_mul h1 (Real.abs_sin_le_one _) (abs_nonneg _) (mul_nonneg (abs_nonneg _) zero_le_one)
    simpa only [mul_one] using h2
  have hF_sum_int : Summable fun n : ℕ ↦ ∫ θ, ‖F n θ‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (hsum_a.mul_left Real.pi)
    have h_const : Integrable (fun _ : ℝ ↦ |a n|) μ := integrableOn_const (by simp)
    have hle := integral_mono (hF_int n).norm h_const (hF_norm_le n)
    simpa [μ, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal Real.pi_pos.le] using hle
  have hswap := (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum_int).symm
  have heq_fn :
      (fun θ : ℝ ↦
        ((u ((r : ℂ) * Complex.unitCircleParam θ)).im / r) * Real.sin ((k + 1 : ℕ) * θ)) =
      fun θ : ℝ ↦ ∑' n : ℕ, F n θ := by
    ext θ
    rw [im_div_r_eq_tsum_sin_of_hasAlphaSeries hc hr0 hr1 θ, ← (hsum_term θ).tsum_mul_right]
  rw [heq_fn, intervalIntegral.integral_of_le Real.pi_pos.le]
  change ∫ θ, (∑' n : ℕ, F n θ) ∂μ = a k * (Real.pi / 2)
  rw [hswap]
  have hterm_int (n : ℕ) : ∫ θ, F n θ ∂μ = if n = k then a k * (Real.pi / 2) else 0 := by
    have heq : (∫ θ, F n θ ∂μ) =
        a n * ∫ θ in (0 : ℝ)..Real.pi,
          Real.sin ((n + 1 : ℕ) * θ) * Real.sin ((k + 1 : ℕ) * θ) := by
      rw [← intervalIntegral.integral_of_le Real.pi_pos.le,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      dsimp only [F]
      ring
    rw [heq, integral_sin_nat_mul_sin_nat n k]
    by_cases hnk : n = k
    · subst hnk; simp
    · simp [hnk]
  simp_rw [hterm_int]
  rw [tsum_eq_single k]
  · simp
  · intro n hnk
    simp [hnk]

/-- Radial inequality `(2.13)`--`(2.14)` for $0 < r < 1$ and $k \ge 2$:
$|c_k - c_{-k} P_{\alpha,k}(r^2)| r^{k-1} \le k (1 - c_{-1} P_{\alpha,1}(r^2))$. -/
theorem typicallyReal_coeff_bound_radial {α : ℝ} {u : ℂ → ℂ} {c : ℤ → ℝ}
    (hu : u ∈ TSHAlpha α) (hc : HasAlphaSeries α u (fun n ↦ (c n : ℂ)))
    {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    |c (k : ℤ) - c (-(k : ℤ)) * kernelP α k (r ^ 2)| * r ^ (k - 1) ≤
      (k : ℝ) * (1 - c (-1) * kernelP α 1 (r ^ 2)) := by
  have hk_ge1 : 1 ≤ k := by omega
  have hkm1 : k - 1 + 1 = k := Nat.sub_add_cancel hk_ge1
  have h_Ik := integral_im_div_r_mul_sin hc hr0 hr1 (k - 1)
  have h_I1 := integral_im_div_r_mul_sin hc hr0 hr1 0
  have hsh : u ∈ SHAlpha α := (mem_TSHAlpha_iff.mp hu).1
  have hharm : IsAlphaHarmonic α u := (mem_SHAlpha_iff.mp hsh).1
  have hc1 : c 1 = 1 := by
    have h := hc.coeff_one_eq_wirtinger
    rw [(mem_SHAlpha_iff.mp hsh).2.2.2.2] at h
    exact Complex.ofReal_inj.mp h
  have hcast_k : ((k - 1 : ℕ) : ℤ) + 1 = (k : ℤ) := by omega
  rw [hkm1, hcast_k] at h_Ik
  simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, Nat.cast_one] at h_I1
  rw [hc1] at h_I1
  let f : ℝ → ℝ := fun θ ↦ (u ((r : ℂ) * Complex.unitCircleParam θ)).im / r
  have hcont_u : Continuous (fun θ : ℝ ↦ u ((r : ℂ) * Complex.unitCircleParam θ)) := by
    refine hharm.contDiffOn.continuousOn.comp_continuous
      (continuous_const.mul Complex.continuous_unitCircleParam) fun θ ↦ ?_
    exact radial_mul_unitCircleParam_mem_disk hr0.le hr1 θ
  have hcont_f : Continuous f := (Complex.continuous_im.comp hcont_u).div_const r
  have hint1 : IntervalIntegrable (fun θ ↦ |f θ * Real.sin ((k : ℝ) * θ)|) volume 0 Real.pi :=
    (Continuous.abs (hcont_f.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun θ ↦ f θ * ((k : ℝ) * Real.sin θ)) volume 0 Real.pi :=
    (hcont_f.mul (continuous_const.mul Real.continuous_sin)).intervalIntegrable _ _
  have h_abs_Ik :
      |c (k : ℤ) - c (-(k : ℤ)) * kernelP α k (r ^ 2)| * r ^ (k - 1) * (Real.pi / 2) =
        |∫ θ in (0 : ℝ)..Real.pi, f θ * Real.sin ((k : ℝ) * θ)| := by
    have hlhs :
        |c (k : ℤ) - c (-(k : ℤ)) * kernelP α k (r ^ 2)| * r ^ (k - 1) * (Real.pi / 2) =
          |((c (k : ℤ) - c (-(k : ℤ)) * kernelP α k (r ^ 2)) * r ^ (k - 1)) * (Real.pi / 2)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr0.le (k - 1)),
        abs_of_pos (half_pos Real.pi_pos)]
    rw [hlhs, ← h_Ik]
  have h_le_int :
      |∫ θ in (0 : ℝ)..Real.pi, f θ * Real.sin ((k : ℝ) * θ)| ≤
        ∫ θ in (0 : ℝ)..Real.pi, f θ * ((k : ℝ) * Real.sin θ) := by
    calc |∫ θ in (0 : ℝ)..Real.pi, f θ * Real.sin ((k : ℝ) * θ)|
        ≤ ∫ θ in (0 : ℝ)..Real.pi, |f θ * Real.sin ((k : ℝ) * θ)| :=
          intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
      _ ≤ ∫ θ in (0 : ℝ)..Real.pi, f θ * ((k : ℝ) * Real.sin θ) := by
          refine intervalIntegral.integral_mono_on Real.pi_pos.le hint1 hint2 fun θ hθ ↦ ?_
          have hf_nn : 0 ≤ f θ := im_div_r_nonneg_of_mem_TSHAlpha hu hr0 hr1 hθ
          rw [abs_mul, abs_of_nonneg hf_nn]
          exact mul_le_mul_of_nonneg_left (abs_sin_nat_mul_le k hθ) hf_nn
  have h_rhs_eq :
      ∫ θ in (0 : ℝ)..Real.pi, f θ * ((k : ℝ) * Real.sin θ) =
        (k : ℝ) * (1 - c (-1) * kernelP α 1 (r ^ 2)) * (Real.pi / 2) := by
    have hpull : (fun θ : ℝ ↦ f θ * ((k : ℝ) * Real.sin θ)) =
        fun θ : ℝ ↦ (k : ℝ) * (f θ * Real.sin (1 * θ)) := by
      ext θ; simp; ring
    rw [hpull, intervalIntegral.integral_const_mul]
    change (k : ℝ) * (∫ θ in (0 : ℝ)..Real.pi,
      ((u ((r : ℂ) * Complex.unitCircleParam θ)).im / r) * Real.sin (1 * θ)) = _
    rw [h_I1]
    ring
  have h_pi2 : 0 < Real.pi / 2 := half_pos Real.pi_pos
  nlinarith [h_abs_Ik, h_le_int, h_rhs_eq, h_pi2]

/-! ### Limit $r \to 1^-$ and Theorem 1.5 `(1.8)` -/

private lemma tendsto_kernelP_one {α : ℝ} (hα : -1 < α) {k : ℕ} :
    Tendsto (fun x : ℝ ↦ kernelP α k x) (𝓝[<] 1) (𝓝 (kernelP α k 1)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let F : ℝ → ℝ → ℝ := fun x t ↦ t ^ (k - 1) * (1 - t * x) ^ α
  let f : ℝ → ℝ := fun t ↦ t ^ (k - 1) * (1 - t * 1) ^ α
  let bound : ℝ → ℝ := if 0 ≤ α then fun _ ↦ 1 else fun t ↦ (1 - t) ^ α
  have hF_meas : ∀ᶠ x in 𝓝[<] (1 : ℝ), AEStronglyMeasurable (F x) μ := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    have hcont : ContinuousOn (F x) (Set.Icc 0 1) := by
      refine ContinuousOn.mul (by fun_prop) (ContinuousOn.rpow_const ?_ fun t ht ↦ ?_)
      · exact continuousOn_const.sub (continuousOn_id.mul continuousOn_const)
      · have htx : t * x ≤ x := mul_le_of_le_one_left hx.1.le ht.2
        exact Or.inl (by linarith [hx.2])
    exact (hcont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have h_bound_int : Integrable bound μ := by
    by_cases hα0 : 0 ≤ α
    · simp only [bound, hα0, ↓reduceIte]
      exact integrableOn_const (by simp)
    · simp only [bound, hα0, ↓reduceIte]
      have h_rpow : IntervalIntegrable (fun u : ℝ ↦ u ^ α) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' hα
      have h_sub := (h_rpow.comp_sub_left 1).symm
      have hi : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ α) volume 0 1 := by
        simpa [sub_self] using h_sub
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hi
  have h_bound : ∀ᶠ x in 𝓝[<] (1 : ℝ), ∀ᵐ t ∂μ, ‖F x t‖ ≤ bound t := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
    have htx_pos : 0 < 1 - t * x := by
      have htx : t * x ≤ x := mul_le_of_le_one_left hx.1.le ht.2.le
      linarith [hx.2]
    have hpow_le : t ^ (k - 1) ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.1.le _) (Real.rpow_nonneg htx_pos.le _))]
    by_cases hα0 : 0 ≤ α
    · simp only [bound, hα0, ↓reduceIte]
      have hr1 : (1 - t * x) ^ α ≤ 1 :=
        Real.rpow_le_one htx_pos.le (by nlinarith [ht.1, hx.1]) hα0
      calc t ^ (k - 1) * (1 - t * x) ^ α ≤ 1 * 1 :=
            mul_le_mul hpow_le hr1 (Real.rpow_nonneg htx_pos.le _) zero_le_one
        _ = 1 := one_mul 1
    · simp only [bound, hα0, ↓reduceIte]
      have hα_neg : α ≤ 0 := le_of_not_ge hα0
      have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
      have hr1 : (1 - t * x) ^ α ≤ (1 - t) ^ α :=
        Real.rpow_le_rpow_of_nonpos h1t_pos (by nlinarith [ht.1, hx.2]) hα_neg
      calc t ^ (k - 1) * (1 - t * x) ^ α ≤ 1 * (1 - t) ^ α :=
            mul_le_mul hpow_le hr1 (Real.rpow_nonneg htx_pos.le _) zero_le_one
        _ = (1 - t) ^ α := one_mul _
  have h_lim : ∀ᵐ t ∂μ, Tendsto (fun x : ℝ ↦ F x t) (𝓝[<] 1) (𝓝 (f t)) := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
    have h1t_ne : 1 - t * 1 ≠ 0 := by linarith [ht.2]
    have hcont : ContinuousAt (fun x : ℝ ↦ F x t) 1 := by
      refine ContinuousAt.mul continuousAt_const (ContinuousAt.rpow_const ?_ (Or.inl h1t_ne))
      exact continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    bound hF_meas h_bound h_bound_int h_lim
  have heq : (fun x : ℝ ↦ kernelP α k x) = fun x : ℝ ↦ ∫ t, F x t ∂μ := by
    ext x
    rw [kernelP_apply, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hval1 : kernelP α k 1 = ∫ t, f t ∂μ := by
    rw [kernelP_apply, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [heq, hval1]
  exact htend

private lemma tendsto_kernelP_sq_one {α : ℝ} (hα : -1 < α) {k : ℕ} :
    Tendsto (fun r : ℝ ↦ kernelP α k (r ^ 2)) (𝓝[<] 1) (𝓝 (kernelP α k 1)) := by
  have hsq : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[<] (1 : ℝ)) (𝓝[<] (1 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun r : ℝ ↦ r ^ 2) 1 := (continuous_pow 2).continuousAt
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      rw [Set.mem_Iio]
      nlinarith [hr.1, hr.2]
  exact (tendsto_kernelP_one hα).comp hsq

/-- Positivity of the denominator $1 - c_{-1} P_{\alpha,1}(1) = 1 - c_{-1}/(\alpha+1)$ under
the hypotheses of Theorem 1.5 (`arXiv:2401.10434`). -/
theorem typicallyReal_denom_pos {α : ℝ} {u : ℂ → ℂ} {c : ℤ → ℝ}
    (hu : u ∈ TSHAlpha α) (hc : HasAlphaSeries α u (fun n ↦ (c n : ℂ)))
    (hα : 0 ≤ α ∨ (α ∈ Set.Ioo (-1 : ℝ) 0 ∧ |c (-1)| < 1 + α)) :
    0 < 1 - c (-1) * kernelP α 1 1 := by
  have hsh : u ∈ SHAlpha α := (mem_TSHAlpha_iff.mp hu).1
  have hα_gt : -1 < α := (mem_SHAlpha_iff.mp hsh).1.alpha_gt_neg_one
  rw [kernelP_one_eq_inv hα_gt]
  have hcm1_lt1 : |c (-1)| < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using shAlpha_coeff_neg_one_norm_lt_one hsh hc
  rcases hα with hnonneg | ⟨hioo, hcm1⟩
  · have hpos_inv : 0 < (α + 1)⁻¹ := inv_pos.mpr (by linarith)
    have hle_inv : (α + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hmul : c (-1) * (α + 1)⁻¹ ≤ |c (-1)| * (α + 1)⁻¹ :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hpos_inv.le
    have hlt1 : |c (-1)| * (α + 1)⁻¹ < 1 := by
      calc |c (-1)| * (α + 1)⁻¹ ≤ |c (-1)| * 1 := mul_le_mul_of_nonneg_left hle_inv (abs_nonneg _)
        _ = |c (-1)| := mul_one _
        _ < 1 := hcm1_lt1
    linarith
  · have hpos1α : 0 < 1 + α := by linarith [hioo.1]
    have hmul : c (-1) * (α + 1)⁻¹ ≤ |c (-1)| * (α + 1)⁻¹ :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (inv_pos.mpr (by linarith)).le
    have hlt1 : |c (-1)| * (α + 1)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by linarith)]
      linarith
    linarith

/-- **Theorem 1.5 (`\label{theorem1.5}`, `\label{1.8}`)** of `arXiv:2401.10434`: for
$u \in TS_{H_\alpha}$ with real coefficients $\{c_k\}_{k \in \mathbb{Z}}$ and $k \ge 2$, if
either $\alpha \ge 0$ or $\alpha \in (-1, 0)$ with $|c_{-1}| < 1 + \alpha$, then
$1 - c_{-1} P_{\alpha,1}(1) \ne 0$ and
$$\left|\frac{c_k - c_{-k} P_{\alpha,k}(1)}{1 - c_{-1} P_{\alpha,1}(1)}\right| \le k.$$ -/
theorem typicallyReal_coeff_bound {α : ℝ} {u : ℂ → ℂ} {c : ℤ → ℝ} {k : ℕ}
    (hu : u ∈ TSHAlpha α) (hc : HasAlphaSeries α u (fun n ↦ (c n : ℂ))) (hk : 2 ≤ k)
    (hα : 0 ≤ α ∨ (α ∈ Set.Ioo (-1 : ℝ) 0 ∧ |c (-1)| < 1 + α)) :
    1 - c (-1) * kernelP α 1 1 ≠ 0 ∧
      |(c (k : ℤ) - c (-(k : ℤ)) * kernelP α k 1) / (1 - c (-1) * kernelP α 1 1)| ≤
        (k : ℝ) := by
  have hden_pos : 0 < 1 - c (-1) * kernelP α 1 1 := typicallyReal_denom_pos hu hc hα
  refine ⟨hden_pos.ne', ?_⟩
  have hsh : u ∈ SHAlpha α := (mem_TSHAlpha_iff.mp hu).1
  have hα_gt : -1 < α := (mem_SHAlpha_iff.mp hsh).1.alpha_gt_neg_one
  have hk1 : 1 ≤ k := by omega
  have h_lhs :
      Tendsto (fun r : ℝ ↦ |c (k : ℤ) - c (-(k : ℤ)) * kernelP α k (r ^ 2)| * r ^ (k - 1))
        (𝓝[<] 1) (𝓝 |c (k : ℤ) - c (-(k : ℤ)) * kernelP α k 1|) := by
    have hP := tendsto_kernelP_sq_one (k := k) hα_gt
    have hpow : Tendsto (fun r : ℝ ↦ r ^ (k - 1)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have hcont : ContinuousAt (fun r : ℝ ↦ r ^ (k - 1)) 1 := (continuous_pow (k - 1)).continuousAt
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have h1 :
        Tendsto (fun r : ℝ ↦ |c (k : ℤ) - c (-(k : ℤ)) * kernelP α k (r ^ 2)| * r ^ (k - 1))
          (𝓝[<] 1) (𝓝 (|c (k : ℤ) - c (-(k : ℤ)) * kernelP α k 1| * 1)) :=
      ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hP)).abs).mul hpow
    simpa using h1
  have h_rhs :
      Tendsto (fun r : ℝ ↦ (k : ℝ) * (1 - c (-1) * kernelP α 1 (r ^ 2)))
        (𝓝[<] 1) (𝓝 ((k : ℝ) * (1 - c (-1) * kernelP α 1 1))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub
      (tendsto_const_nhds.mul (tendsto_kernelP_sq_one (k := 1) hα_gt)))
  have hev_le :
      ∀ᶠ r : ℝ in 𝓝[<] 1,
        |c (k : ℤ) - c (-(k : ℤ)) * kernelP α k (r ^ 2)| * r ^ (k - 1) ≤
          (k : ℝ) * (1 - c (-1) * kernelP α 1 (r ^ 2)) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact typicallyReal_coeff_bound_radial hu hc hk hr.1 hr.2
  have hlim_le :
      |c (k : ℤ) - c (-(k : ℤ)) * kernelP α k 1| ≤
        (k : ℝ) * (1 - c (-1) * kernelP α 1 1) :=
    le_of_tendsto_of_tendsto h_lhs h_rhs hev_le
  rw [abs_div, abs_of_pos hden_pos]
  exact (div_le_iff₀ hden_pos).mpr hlim_le

/-! ### Beta and Gamma Formulations of Theorem 1.5 `(1.8)` -/

private lemma kernelP_one_eq_probBeta {α : ℝ} (hα : -1 < α) {k : ℕ} (hk : 1 ≤ k) :
    kernelP α k 1 = ProbabilityTheory.beta (k : ℝ) (α + 1) := by
  rw [kernelP_one_eq_beta hα hk, ProbabilityTheory.beta]
  ring_nf

/-- Beta-function formulation of **Theorem 1.5 (`\label{theorem1.5}`, `\label{1.8}`)**
using $P_{\alpha,k}(1) = B(k, \alpha + 1)$ (`ProbabilityTheory.beta`). -/
theorem typicallyReal_coeff_bound_beta {α : ℝ} {u : ℂ → ℂ} {c : ℤ → ℝ} {k : ℕ}
    (hu : u ∈ TSHAlpha α) (hc : HasAlphaSeries α u (fun n ↦ (c n : ℂ))) (hk : 2 ≤ k)
    (hα : 0 ≤ α ∨ (α ∈ Set.Ioo (-1 : ℝ) 0 ∧ |c (-1)| < 1 + α)) :
    1 - c (-1) * ProbabilityTheory.beta 1 (α + 1) ≠ 0 ∧
      |(c (k : ℤ) - c (-(k : ℤ)) * ProbabilityTheory.beta (k : ℝ) (α + 1)) /
          (1 - c (-1) * ProbabilityTheory.beta 1 (α + 1))| ≤
        (k : ℝ) := by
  have hsh : u ∈ SHAlpha α := (mem_TSHAlpha_iff.mp hu).1
  have hα_gt : -1 < α := (mem_SHAlpha_iff.mp hsh).1.alpha_gt_neg_one
  have hk1 : 1 ≤ k := by omega
  have hmain := typicallyReal_coeff_bound hu hc hk hα
  rwa [kernelP_one_eq_probBeta hα_gt hk1, kernelP_one_eq_probBeta hα_gt le_rfl,
    Nat.cast_one] at hmain

/-- Gamma-ratio formulation of **Theorem 1.5 (`\label{theorem1.5}`, `\label{1.8}`)** using
$P_{\alpha,k}(1) = \frac{\Gamma(\alpha+1)\Gamma(k)}{\Gamma(k+\alpha+1)}$. -/
theorem typicallyReal_coeff_bound_gamma {α : ℝ} {u : ℂ → ℂ} {c : ℤ → ℝ} {k : ℕ}
    (hu : u ∈ TSHAlpha α) (hc : HasAlphaSeries α u (fun n ↦ (c n : ℂ))) (hk : 2 ≤ k)
    (hα : 0 ≤ α ∨ (α ∈ Set.Ioo (-1 : ℝ) 0 ∧ |c (-1)| < 1 + α)) :
    1 - c (-1) * (α + 1)⁻¹ ≠ 0 ∧
      |(c (k : ℤ) - c (-(k : ℤ)) *
          (Real.Gamma (α + 1) * Real.Gamma (k : ℝ) / Real.Gamma ((k : ℝ) + α + 1))) /
          (1 - c (-1) * (α + 1)⁻¹)| ≤
        (k : ℝ) := by
  have hsh : u ∈ SHAlpha α := (mem_TSHAlpha_iff.mp hu).1
  have hα_gt : -1 < α := (mem_SHAlpha_iff.mp hsh).1.alpha_gt_neg_one
  have hk1 : 1 ≤ k := by omega
  have hmain := typicallyReal_coeff_bound hu hc hk hα
  rwa [kernelP_one_eq_beta hα_gt hk1, kernelP_one_eq_inv hα_gt] at hmain

/-! ### Non-Vacuity Witnesses -/

private lemma hasAlphaSeries_congr_coeffs {α : ℝ} {u : ℂ → ℂ} {c₁ c₂ : ℤ → ℂ}
    (h : HasAlphaSeries α u c₁) (heq : ∀ k, c₁ k = c₂ k) : HasAlphaSeries α u c₂ := by
  have : c₁ = c₂ := funext heq
  subst this
  exact h

private def idRealCoeff (k : ℤ) : ℝ :=
  if k = 1 then 1 else 0

private lemma idCoeff_eq_zero {k : ℤ} (hk : k ≠ 1) : (idRealCoeff k : ℂ) = 0 := by
  simp [idRealCoeff, hk]

private lemma idCoeff_one : (idRealCoeff 1 : ℂ) = 1 := by
  simp [idRealCoeff]

private lemma hasAlphaSeries_id (α : ℝ) :
    HasAlphaSeries α id (fun n : ℤ ↦ (idRealCoeff n : ℂ)) := by
  refine hasAlphaSeries_iff.mpr ⟨?_, fun z _ ↦ ?_⟩
  · refine hasUnitConvergenceRadius_iff.mpr fun R hR ↦ ?_
    rw [Filter.eventually_cofinite]
    refine (({0, 1} : Finset ℤ).finite_toSet).subset fun k hk ↦ ?_
    simp only [Set.mem_ofPred_eq, not_le, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton] at hk ⊢
    by_contra hnot
    push Not at hnot
    have hk0 : k ≠ 0 := hnot.1
    have hk1 : k ≠ 1 := hnot.2
    have hnat_ne : ((k.natAbs : ℝ)⁻¹) ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hk0))
    have hzero : ‖(idRealCoeff k : ℂ)‖ ^ ((k.natAbs : ℝ)⁻¹) = 0 := by
      rw [idCoeff_eq_zero hk1, norm_zero, Real.zero_rpow hnat_ne]
    linarith
  · have hs1 : Summable fun k : ℕ ↦ (idRealCoeff (k : ℤ) : ℂ) * z ^ k := by
      refine summable_of_ne_finset_zero (s := {1}) fun k hk ↦ ?_
      have hk1 : (k : ℤ) ≠ 1 := by
        simp only [Finset.mem_singleton] at hk
        omega
      rw [idCoeff_eq_zero hk1, zero_mul]
    have hzero_neg (k : ℕ) :
        (idRealCoeff (-(k + 1 : ℤ)) : ℂ) *
            (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1) = 0 := by
      rw [idCoeff_eq_zero (by omega), zero_mul, zero_mul]
    have hs2 : Summable fun k : ℕ ↦
        (idRealCoeff (-(k + 1 : ℤ)) : ℂ) *
          (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1) := by
      simp_rw [hzero_neg]
      exact summable_zero
    refine ⟨hs1, hs2, ?_⟩
    have ht1 : (∑' k : ℕ, (idRealCoeff (k : ℤ) : ℂ) * z ^ k) = z := by
      rw [tsum_eq_single 1]
      · simp [idCoeff_one]
      · intro k hk
        rw [idCoeff_eq_zero (by omega), zero_mul]
    have ht2 : (∑' k : ℕ,
        (idRealCoeff (-(k + 1 : ℤ)) : ℂ) *
          (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1)) = 0 := by
      simp_rw [hzero_neg]
      exact tsum_zero
    rw [ht1, ht2, add_zero, id_eq]

private lemma mem_TSHAlpha_id {α : ℝ} (hα : -1 < α) : (id : ℂ → ℂ) ∈ TSHAlpha α := by
  have hharm : IsAlphaHarmonic α (id : ℂ → ℂ) := by
    have hpow := isAlphaHarmonic_pow hα 1
    have hid_eq : (id : ℂ → ℂ) = fun w : ℂ ↦ w ^ 1 := by ext w; simp
    rw [hid_eq]
    exact hpow
  have hsh : (id : ℂ → ℂ) ∈ SHAlpha α :=
    mem_SHAlpha_iff.mpr ⟨hharm, Set.injOn_id _, isAlphaSensePreservingOnDisk_id, rfl,
      Complex.planarWirtingerDeriv_id' 0⟩
  exact mem_TSHAlpha_iff.mpr ⟨hsh, idRealCoeff, hasAlphaSeries_id α⟩

/-- Non-vacuity witness for Theorem 1.5 in the nonnegative case ($\alpha = 1$), showing `id`
jointly satisfies all hypotheses of `typicallyReal_coeff_bound`. -/
theorem typicallyReal_id_witness_nonneg :
    let c : ℤ → ℝ := fun n ↦ if n = 1 then 1 else 0
    (id : ℂ → ℂ) ∈ TSHAlpha 1 ∧
      HasAlphaSeries 1 id (fun n ↦ (c n : ℂ)) ∧
      (0 ≤ (1 : ℝ)) ∧
      (1 - c (-1) * kernelP 1 1 1 ≠ 0 ∧
        |(c (2 : ℤ) - c (-(2 : ℤ)) * kernelP 1 2 1) / (1 - c (-1) * kernelP 1 1 1)| ≤
          (2 : ℝ)) := by
  intro c
  have hu : (id : ℂ → ℂ) ∈ TSHAlpha 1 := mem_TSHAlpha_id (by norm_num)
  have hc : HasAlphaSeries 1 id (fun n ↦ (c n : ℂ)) :=
    hasAlphaSeries_congr_coeffs (hasAlphaSeries_id 1) fun _ ↦ rfl
  exact ⟨hu, hc, zero_le_one, typicallyReal_coeff_bound hu hc le_rfl (Or.inl zero_le_one)⟩

/-- Non-vacuity witness for Theorem 1.5 in the negative case ($\alpha = -1/2$), showing `id`
jointly satisfies all hypotheses of `typicallyReal_coeff_bound`. -/
theorem typicallyReal_id_witness_neg :
    let c : ℤ → ℝ := fun n ↦ if n = 1 then 1 else 0
    (id : ℂ → ℂ) ∈ TSHAlpha (-1 / 2) ∧
      HasAlphaSeries (-1 / 2) id (fun n ↦ (c n : ℂ)) ∧
      ((-1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 0 ∧ |c (-1)| < 1 + (-1 / 2 : ℝ)) ∧
      (1 - c (-1) * kernelP (-1 / 2) 1 1 ≠ 0 ∧
        |(c (2 : ℤ) - c (-(2 : ℤ)) * kernelP (-1 / 2) 2 1) /
            (1 - c (-1) * kernelP (-1 / 2) 1 1)| ≤
          (2 : ℝ)) := by
  intro c
  have hu : (id : ℂ → ℂ) ∈ TSHAlpha (-1 / 2) := mem_TSHAlpha_id (by norm_num)
  have hc : HasAlphaSeries (-1 / 2) id (fun n ↦ (c n : ℂ)) :=
    hasAlphaSeries_congr_coeffs (hasAlphaSeries_id (-1 / 2)) fun _ ↦ rfl
  have hcond : (-1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 0 ∧ |c (-1)| < 1 + (-1 / 2 : ℝ) := by
    dsimp only [c]
    norm_num
  exact ⟨hu, hc, hcond, typicallyReal_coeff_bound hu hc le_rfl (Or.inr hcond)⟩

private def affineRealCoeff (k : ℤ) : ℝ :=
  if k = 1 then 1 else if k = -1 then 1 / 4 else 0

private lemma affineCoeff_eq_zero {k : ℤ} (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    (affineRealCoeff k : ℂ) = 0 := by
  simp [affineRealCoeff, hk1, hkm1]

private lemma affineCoeff_one : (affineRealCoeff 1 : ℂ) = 1 := by
  simp [affineRealCoeff]

private lemma affineCoeff_neg_one : (affineRealCoeff (-1) : ℂ) = (1 / 4 : ℂ) := by
  norm_num [affineRealCoeff]

private lemma hasAlphaSeries_affine_zero :
    HasAlphaSeries 0 (fun z : ℂ ↦ z + (1 / 4 : ℂ) * star z)
      (fun n : ℤ ↦ (affineRealCoeff n : ℂ)) := by
  refine hasAlphaSeries_iff.mpr ⟨?_, fun z _ ↦ ?_⟩
  · refine hasUnitConvergenceRadius_iff.mpr fun R hR ↦ ?_
    rw [Filter.eventually_cofinite]
    refine (({-1, 0, 1} : Finset ℤ).finite_toSet).subset fun k hk ↦ ?_
    simp only [Set.mem_ofPred_eq, not_le, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton] at hk ⊢
    by_contra hnot
    push Not at hnot
    have hnat_ne : ((k.natAbs : ℝ)⁻¹) ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hnot.2.1))
    have hzero : ‖(affineRealCoeff k : ℂ)‖ ^ ((k.natAbs : ℝ)⁻¹) = 0 := by
      rw [affineCoeff_eq_zero hnot.2.2 hnot.1, norm_zero, Real.zero_rpow hnat_ne]
    linarith
  · have hs1 : Summable fun k : ℕ ↦ (affineRealCoeff (k : ℤ) : ℂ) * z ^ k := by
      refine summable_of_ne_finset_zero (s := {1}) fun k hk ↦ ?_
      have hk1 : (k : ℤ) ≠ 1 := by
        simp only [Finset.mem_singleton] at hk; omega
      rw [affineCoeff_eq_zero hk1 (by omega), zero_mul]
    have hs2 : Summable fun k : ℕ ↦
        (affineRealCoeff (-(k + 1 : ℤ)) : ℂ) *
          (kernelP 0 (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1) := by
      refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
      have hk0 : k ≠ 0 := by
        simp only [Finset.mem_singleton] at hk; exact hk
      rw [affineCoeff_eq_zero (by omega) (by omega), zero_mul, zero_mul]
    refine ⟨hs1, hs2, ?_⟩
    have ht1 : (∑' k : ℕ, (affineRealCoeff (k : ℤ) : ℂ) * z ^ k) = z := by
      rw [tsum_eq_single 1]
      · simp [affineCoeff_one]
      · intro k hk
        rw [affineCoeff_eq_zero (by omega) (by omega), zero_mul]
    have ht2 : (∑' k : ℕ,
        (affineRealCoeff (-(k + 1 : ℤ)) : ℂ) *
          (kernelP 0 (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1)) = (1 / 4 : ℂ) * star z := by
      rw [tsum_eq_single 0]
      · simp [affineCoeff_neg_one]
      · intro k hk
        rw [affineCoeff_eq_zero (by omega) (by omega), zero_mul, zero_mul]
    rw [ht1, ht2]

/-- Non-vacuity witness with $c_{-1} = 1/4 \ne 0$: the affine harmonic mapping
$u(z) = z + \frac{1}{4}\bar{z}$ lies in $TS_{H_0}$ and jointly satisfies all hypotheses of
`typicallyReal_coeff_bound`. -/
theorem typicallyReal_affine_witness_zero :
    let u : ℂ → ℂ := fun z ↦ z + (1 / 4 : ℂ) * star z
    let c : ℤ → ℝ := fun n ↦ if n = 1 then 1 else if n = -1 then 1 / 4 else 0
    u ∈ TSHAlpha 0 ∧
      HasAlphaSeries 0 u (fun n ↦ (c n : ℂ)) ∧
      c (-1) ≠ 0 ∧
      (1 - c (-1) * kernelP 0 1 1 ≠ 0 ∧
        |(c (2 : ℤ) - c (-(2 : ℤ)) * kernelP 0 2 1) / (1 - c (-1) * kernelP 0 1 1)| ≤
          (2 : ℝ)) := by
  intro u c
  have hc : HasAlphaSeries 0 u (fun n ↦ (c n : ℂ)) :=
    hasAlphaSeries_congr_coeffs hasAlphaSeries_affine_zero fun _ ↦ rfl
  have hharm : IsAlphaHarmonic 0 u :=
    alphaHarmonic_of_hasAlphaSeries (by norm_num) hc
  have hinj : Set.InjOn u Complex.openUnitDisk := by
    intro z₁ _ z₂ _ heq
    have hsub : z₁ - z₂ = -((1 / 4 : ℂ) * star (z₁ - z₂)) := by
      have h : z₁ + (1 / 4 : ℂ) * star z₁ = z₂ + (1 / 4 : ℂ) * star z₂ := heq
      rw [star_sub]
      linear_combination h
    have hnorm : ‖z₁ - z₂‖ = (1 / 4 : ℝ) * ‖z₁ - z₂‖ := by
      calc ‖z₁ - z₂‖ = ‖-((1 / 4 : ℂ) * star (z₁ - z₂))‖ := by rw [← hsub]
        _ = ‖(1 / 4 : ℂ)‖ * ‖star (z₁ - z₂)‖ := by rw [norm_neg, norm_mul]
        _ = (1 / 4 : ℝ) * ‖z₁ - z₂‖ := by rw [norm_star]; norm_num
    have h0 : ‖z₁ - z₂‖ = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hstar_u : (star ∘ u) = fun z : ℂ ↦ star z + (1 / 4 : ℂ) * z := by
    ext z
    simp only [u, Function.comp_apply, star_add, star_mul, star_star, star_div₀, star_one]
    norm_num
    ring
  have hdz : ∀ z : ℂ, Complex.planarWirtingerDeriv u z = 1 :=
    fun z ↦ by
      have hL : u =
          ⇑(ContinuousLinearMap.id ℝ ℂ +
            (1 / 4 : ℝ) • Complex.conjCLE.toContinuousLinearMap) := by
        ext w
        simp [u, Complex.real_smul]
      rw [hL, Complex.planarWirtingerDeriv_eq_fderiv, ContinuousLinearMap.fderiv]
      simp only [add_apply, ContinuousLinearMap.coe_id', id_eq, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_one, Complex.conj_I,
        Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      ring_nf
      simp only [Complex.I_sq]
      ring
  have hd_star :
      ∀ z : ℂ, Complex.planarWirtingerDeriv (star ∘ u) z = (1 / 4 : ℂ) := fun z ↦ by
    have hL : (star ∘ u) =
        ⇑(Complex.conjCLE.toContinuousLinearMap +
          (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℂ) := by
      ext w
      rw [hstar_u]
      simp [Complex.real_smul]
    rw [hL, Complex.planarWirtingerDeriv_eq_fderiv, ContinuousLinearMap.fderiv]
    simp only [add_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_one,
      Complex.conj_I, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_id', id_eq,
      Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hsp : IsAlphaSensePreservingOnDisk u := by
    rw [isAlphaSensePreservingOnDisk_iff]
    intro z₀ _
    rw [isAlphaSensePreservingAt_iff]
    refine ⟨⟨0, by simp, by rw [hdz 0]; exact one_ne_zero⟩,
      Eventually.of_forall (fun z ↦ by rw [hdz z]; exact one_ne_zero),
      (1 / 4 : ℂ), by norm_num, ?_⟩
    have hquot :
        (fun z : ℂ ↦
            Complex.planarWirtingerDeriv (star ∘ u) z /
              Complex.planarWirtingerDeriv u z) =
          fun _ ↦ (1 / 4 : ℂ) := by
      ext z
      rw [hd_star z, hdz z, div_one]
    rw [hquot]
    exact tendsto_const_nhds
  have hu0 : u 0 = 0 := by simp [u]
  have hu_sh : u ∈ SHAlpha 0 :=
    mem_SHAlpha_iff.mpr ⟨hharm, hinj, hsp, hu0, hdz 0⟩
  have hu_tsh : u ∈ TSHAlpha 0 :=
    mem_TSHAlpha_iff.mpr ⟨hu_sh, affineRealCoeff, hasAlphaSeries_affine_zero⟩
  have hcm1 : c (-1) ≠ 0 := by
    dsimp only [c]
    norm_num
  refine ⟨hu_tsh, hc, hcm1, typicallyReal_coeff_bound hu_tsh hc le_rfl (Or.inl le_rfl)⟩

end Papers.arxiv_2401_10434
