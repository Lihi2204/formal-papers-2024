module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suliang Si, "Increasing stability in the
   n-dimensional inverse source problem with multi-frequencies", arXiv:2402.15976 (v1),
   https://arxiv.org/abs/2402.15976v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15976.Defs

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Harmonic-Measure Two-Constants Bound on the Complex Sector

This module constructs the explicit harmonic-measure function on the slit sector
$S \setminus [0, L]$, proves the unconditional stability-exponent producer
`stabilityExponent_isStabilityExponentBound`, and establishes the sharp scale-homogeneous
two-constants bound on `sectorS` together with a genuine-carrier counterexample to the
unnormalized $V < 1$ bound.

## Main declarations

* `Papers.arxiv_2402_15976.sectorHarmonicMeasure`: explicit harmonic measure of $[0, L]$ in the
  sector $S \setminus [0, L]$.
* `Papers.arxiv_2402_15976.stabilityExponent`: restriction $\mu(L, s)$ of
  `sectorHarmonicMeasure L` to real frequencies $s > L$.
* `Papers.arxiv_2402_15976.stabilityExponent_isStabilityExponentBound`: unconditional proof that
  `stabilityExponent L` satisfies `IsStabilityExponentBound L` for every $L > 0$.
* `Papers.arxiv_2402_15976.sector_two_constants_bound`: sharp two-constants analytic
  continuation bound $\|J(s)\| \le V^{1 - \mu(s)} \epsilon^{\mu(s)}$ on $(L, +\infty)$.
* `Papers.arxiv_2402_15976.not_sector_bound_unnormalized`: genuine-carrier counterexample
  showing that the unnormalized bound $\|J(s)\| \le V \epsilon^{\mu(s)}$ fails when $V < 1$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.15976v1`):
* Lemma 3.3 (`main.tex:352-375`) — `sector_two_constants_bound`,
  `sector_two_constants_bound_of_one_le`, `stabilityExponent_isStabilityExponentBound`, and
  counterexample `not_sector_bound_unnormalized`.

## Formalization Notes

In `main.tex:357` (Lemma 3.3), the paper writes $|J(z)| \le V \epsilon^{\mu(z)}$ instead of the
two-constants bound $|J(z)| \le V^{1 - \mu(z)} \epsilon^{\mu(z)}$ (which coincides up to $V \ge 1$
absorption only when $V \ge 1$, and fails for $0 < \epsilon < V < 1$; see
`not_sector_bound_unnormalized`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_15976

open Complex Filter MeasureTheory Metric Set TopologicalSpace
open scoped Real Topology

/-! ### Geometry of the Right Complex Sector `sectorS` -/

/-- Coordinate characterization of the open right complex sector
$S = \{z \in \mathbb{C} \setminus \{0\} : -\frac{\pi}{4} < \arg z < \frac{\pi}{4}\}$:
$z \in S \iff 0 < \mathrm{Re}\,z \wedge |\mathrm{Im}\,z| < \mathrm{Re}\,z$. -/
theorem mem_sectorS_iff_re_im {z : ℂ} :
    z ∈ sectorS ↔ 0 < z.re ∧ |z.im| < z.re := by
  rw [mem_sectorS_iff]
  have hpi4_mem : Real.pi / 4 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hnpi4_mem : -(Real.pi / 4) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  constructor
  · rintro ⟨hz0, hlow, hhigh⟩
    have habs_lt : |z.arg| < Real.pi / 2 :=
      abs_lt.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hz_re : 0 < z.re :=
      (Complex.abs_arg_lt_pi_div_two_iff.mp habs_lt).resolve_right hz0
    have harg_mem : z.arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := abs_lt.mp habs_lt
    have ht1 : -1 < Real.tan z.arg := by
      have h := Real.strictMonoOn_tan hnpi4_mem harg_mem hlow
      rwa [Real.tan_neg, Real.tan_pi_div_four] at h
    have ht2 : Real.tan z.arg < 1 := by
      have h := Real.strictMonoOn_tan harg_mem hpi4_mem hhigh
      rwa [Real.tan_pi_div_four] at h
    rw [Complex.tan_arg] at ht1 ht2
    have him1 : -z.re < z.im := by
      have := (lt_div_iff₀ hz_re).mp ht1; linarith
    have him2 : z.im < z.re := by
      have := (div_lt_iff₀ hz_re).mp ht2; linarith
    exact ⟨hz_re, abs_lt.mpr ⟨him1, him2⟩⟩
  · rintro ⟨hz_re, him_abs⟩
    have hz0 : z ≠ 0 := by
      intro h; subst h; simp at hz_re
    have habs_lt : |z.arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_re)
    have harg_mem : z.arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := abs_lt.mp habs_lt
    obtain ⟨him1, him2⟩ := abs_lt.mp him_abs
    have ht1 : Real.tan (-(Real.pi / 4)) < Real.tan z.arg := by
      rw [Real.tan_neg, Real.tan_pi_div_four, Complex.tan_arg, lt_div_iff₀ hz_re]
      linarith
    have ht2 : Real.tan z.arg < Real.tan (Real.pi / 4) := by
      rw [Real.tan_pi_div_four, Complex.tan_arg, div_lt_iff₀ hz_re]
      linarith
    have hlow : -(Real.pi / 4) < z.arg := by
      by_contra hle
      rw [not_lt] at hle
      exact not_le_of_gt ht1 (Real.strictMonoOn_tan.monotoneOn harg_mem hnpi4_mem hle)
    have hhigh : z.arg < Real.pi / 4 := by
      by_contra hge
      rw [not_lt] at hge
      exact not_le_of_gt ht2 (Real.strictMonoOn_tan.monotoneOn hpi4_mem harg_mem hge)
    exact ⟨hz0, hlow, hhigh⟩

/-- The sector `sectorS` is an open subset of $\mathbb{C}$. -/
theorem isOpen_sectorS : IsOpen sectorS := by
  have heq : sectorS = {z : ℂ | 0 < z.re ∧ |z.im| < z.re} := by
    ext z; exact mem_sectorS_iff_re_im
  rw [heq]
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) Complex.continuous_re)

/-- Exact topological closure of `sectorS`:
$\overline{S} = \{z \in \mathbb{C} : 0 \le \mathrm{Re}\,z \wedge |\mathrm{Im}\,z| \le
\mathrm{Re}\,z\}$. -/
theorem closure_sectorS_eq :
    closure sectorS = {z : ℂ | 0 ≤ z.re ∧ |z.im| ≤ z.re} := by
  apply Subset.antisymm
  · refine closure_minimal (fun z hz ↦ ?_) ?_
    · obtain ⟨h1, h2⟩ := mem_sectorS_iff_re_im.mp hz
      exact ⟨h1.le, h2.le⟩
    · exact (isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le (continuous_abs.comp Complex.continuous_im) Complex.continuous_re)
  · rintro z ⟨hz_re, hz_im⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨z + ((ε / 2 : ℝ) : ℂ), ?_, ?_⟩
    · rw [mem_sectorS_iff_re_im]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
      exact ⟨by linarith, by linarith⟩
    · rw [dist_eq_norm]
      have hsub : z - (z + ((ε / 2 : ℝ) : ℂ)) = -((ε / 2 : ℝ) : ℂ) := by ring
      rw [hsub, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith

private lemma abs_arg_le_pi_div_four_of_mem_closure_sectorS {z : ℂ}
    (hz : z ∈ closure sectorS) : |z.arg| ≤ Real.pi / 4 := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp only [Complex.arg_zero, abs_zero]; positivity
  rw [closure_sectorS_eq] at hz
  rcases hz with ⟨hz_re_nn, hz_im_le⟩
  have hz_re : 0 < z.re := by
    rcases hz_re_nn.eq_or_lt with h0 | hpos
    · exfalso
      have him0 : z.im = 0 := abs_nonpos_iff.mp (hz_im_le.trans h0.symm.le)
      exact hz0 (Complex.ext h0.symm him0)
    · exact hpos
  have habs_lt : |z.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_re)
  have harg_mem : z.arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := abs_lt.mp habs_lt
  have hpi4_mem : Real.pi / 4 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hnpi4_mem : -(Real.pi / 4) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨him1, him2⟩ := abs_le.mp hz_im_le
  have ht1 : Real.tan (-(Real.pi / 4)) ≤ Real.tan z.arg := by
    rw [Real.tan_neg, Real.tan_pi_div_four, Complex.tan_arg, le_div_iff₀ hz_re]
    linarith
  have ht2 : Real.tan z.arg ≤ Real.tan (Real.pi / 4) := by
    rw [Real.tan_pi_div_four, Complex.tan_arg, div_le_iff₀ hz_re]
    linarith
  refine abs_le.mpr ⟨?_, ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    exact not_lt_of_ge ht1 (Real.strictMonoOn_tan harg_mem hnpi4_mem hlt)
  · by_contra hgt
    rw [not_le] at hgt
    exact not_lt_of_ge ht2 (Real.strictMonoOn_tan hpi4_mem harg_mem hgt)

private lemma abs_arg_eq_pi_div_four_of_frontier_sectorS {z : ℂ}
    (hz_cl : z ∈ closure sectorS) (hz_not : z ∉ sectorS) (hz_ne : z ≠ 0) :
    0 < z.re ∧ |z.arg| = Real.pi / 4 := by
  have habs_le := abs_arg_le_pi_div_four_of_mem_closure_sectorS hz_cl
  rw [closure_sectorS_eq] at hz_cl
  rcases hz_cl with ⟨hz_re_nn, hz_im_le⟩
  have hz_re : 0 < z.re := by
    rcases hz_re_nn.eq_or_lt with h0 | hpos
    · exfalso
      have him0 : z.im = 0 := abs_nonpos_iff.mp (hz_im_le.trans h0.symm.le)
      exact hz_ne (Complex.ext h0.symm him0)
    · exact hpos
  refine ⟨hz_re, ?_⟩
  rcases habs_le.lt_or_eq with hlt | heq
  · exfalso
    apply hz_not
    rw [mem_sectorS_iff]
    exact ⟨hz_ne, (abs_lt.mp hlt).1, (abs_lt.mp hlt).2⟩
  · exact heq

/-! ### Explicit Slit-Sector Harmonic Measure and Stability Exponent -/

private def sectorPowerMap (γ L : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (((4 * γ : ℝ) : ℂ) * Complex.log (z / (L : ℂ))) - 1

private def sectorSqrtMap (γ L : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (((1 / 2 : ℝ) : ℂ) * Complex.log (sectorPowerMap γ L z))

private def sectorCayleyMap (γ L : ℝ) (z : ℂ) : ℂ :=
  (sectorSqrtMap γ L z + Complex.I) / (sectorSqrtMap γ L z - Complex.I)

private def sectorHolomorphicMeasure (γ L : ℝ) (z : ℂ) : ℂ :=
  (-Complex.I / (Real.pi : ℂ)) * Complex.log (sectorCayleyMap γ L z)

/-- Explicit harmonic measure of the real segment $[0, L]$ in the slit sector
$S \setminus [0, L]$, given by the real part of the conformal Cayley-logarithm map on
$\sqrt{(z/L)^4 - 1}$. -/
def sectorHarmonicMeasure (L : ℝ) (z : ℂ) : ℝ :=
  (sectorHolomorphicMeasure 1 L z).re

/-- Explicit real-axis stability exponent $\mu(L, s) = \mathrm{sectorHarmonicMeasure}\;L\;s$. -/
def stabilityExponent (L s : ℝ) : ℝ :=
  sectorHarmonicMeasure L (s : ℂ)

theorem stabilityExponent_def (L s : ℝ) :
    stabilityExponent L s = sectorHarmonicMeasure L (s : ℂ) := by
  rfl

private lemma self_le_tan_of_mem_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (Real.pi / 2)) :
    θ ≤ Real.tan θ := by
  rcases hθ.1.eq_or_lt with rfl | hpos
  · simp
  let g : ℝ → ℝ := fun x ↦ Real.tan x - x
  have hcos_pos : ∀ x ∈ Set.Icc 0 θ, 0 < Real.cos x := fun x hx ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], lt_of_le_of_lt hx.2 hθ.2⟩
  have hderiv : ∀ x ∈ Set.Icc 0 θ, HasDerivAt g (1 / (Real.cos x) ^ 2 - 1) x := fun x hx ↦ by
    simpa [g] using (Real.hasDerivAt_tan (hcos_pos x hx).ne').fun_sub (hasDerivAt_id x)
  have hc : ContinuousOn g (Set.Icc 0 θ) :=
    fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hslope⟩ := exists_hasDerivAt_eq_slope g
    (fun x ↦ 1 / (Real.cos x) ^ 2 - 1) hpos hc fun x hx ↦ hderiv x ⟨hx.1.le, hx.2.le⟩
  have hcos_c_pos : 0 < Real.cos c := hcos_pos c ⟨hc_mem.1.le, hc_mem.2.le⟩
  have hcos_sq_le : (Real.cos c) ^ 2 ≤ 1 := by
    have h1 := Real.cos_le_one c
    nlinarith [hcos_c_pos]
  have hd_nn : 0 ≤ 1 / (Real.cos c) ^ 2 - 1 := by
    rw [sub_nonneg]
    exact one_le_one_div (sq_pos_of_pos hcos_c_pos) hcos_sq_le
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero, eq_div_iff hpos.ne'] at hslope
  have hge : 0 ≤ g θ := by nlinarith [hd_nn, hpos, hslope]
  dsimp [g] at hge
  linarith

private lemma re_neg_I_div_pi_mul_log (q : ℂ) :
    ((-Complex.I / (Real.pi : ℂ)) * Complex.log q).re = q.arg / Real.pi := by
  have hlog : Complex.log q = (Real.log ‖q‖ : ℂ) + (q.arg : ℂ) * Complex.I := by
    rw [← Complex.re_add_im (Complex.log q), Complex.log_re, Complex.log_im]
  have hdiv : -Complex.I / (Real.pi : ℂ) = (-((Real.pi)⁻¹ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hlog, hdiv]
  have hmul : ((-((Real.pi)⁻¹ : ℝ) : ℂ) * Complex.I) *
      ((Real.log ‖q‖ : ℂ) + (q.arg : ℂ) * Complex.I) =
      ((q.arg / Real.pi : ℝ) : ℂ) - (((Real.log ‖q‖ / Real.pi : ℝ) : ℂ) * Complex.I) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hmul]
  simp

private lemma sectorPowerMap_eq_polar {γ L : ℝ} (hL : 0 < L) {z : ℂ} (hz : z ≠ 0) :
    sectorPowerMap γ L z =
      (((‖z‖ / L) ^ (4 * γ) * Real.cos (4 * γ * z.arg) - 1 : ℝ) : ℂ) +
        (((‖z‖ / L) ^ (4 * γ) * Real.sin (4 * γ * z.arg) : ℝ) : ℂ) * Complex.I := by
  have hL_inv : 0 < L⁻¹ := inv_pos.mpr hL
  have hζ_norm : ‖z / (L : ℂ)‖ = ‖z‖ / L := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hL.le]
  have hζ_pos : 0 < ‖z‖ / L := div_pos (norm_pos_iff.mpr hz) hL
  have hζ_arg : (z / (L : ℂ)).arg = z.arg := by
    have heq : z / (L : ℂ) = ((L⁻¹ : ℝ) : ℂ) * z := by
      rw [div_eq_mul_inv, mul_comm, Complex.ofReal_inv]
    rw [heq, Complex.arg_real_mul z hL_inv]
  dsimp only [sectorPowerMap]
  have hlog : ((4 * γ : ℝ) : ℂ) * Complex.log (z / (L : ℂ)) =
      ((4 * γ * Real.log (‖z‖ / L) : ℝ) : ℂ) + ((4 * γ * z.arg : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.re_add_im (Complex.log (z / (L : ℂ))), Complex.log_re, Complex.log_im,
      hζ_norm, hζ_arg]
    push_cast; ring
  rw [hlog, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp]
  have hrpow : Real.exp (4 * γ * Real.log (‖z‖ / L)) = (‖z‖ / L) ^ (4 * γ) := by
    rw [Real.rpow_def_of_pos hζ_pos, mul_comm]
  rw [hrpow, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_mul]
  ring

private lemma sectorPowerMap_re_im {γ L : ℝ} (hL : 0 < L) {z : ℂ} (hz : z ≠ 0) :
    (sectorPowerMap γ L z).re = (‖z‖ / L) ^ (4 * γ) * Real.cos (4 * γ * z.arg) - 1 ∧
      (sectorPowerMap γ L z).im = (‖z‖ / L) ^ (4 * γ) * Real.sin (4 * γ * z.arg) := by
  rw [sectorPowerMap_eq_polar hL hz]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  constructor <;> ring

private lemma sectorPowerMap_mem_slitPlane {γ L : ℝ} (hγ : 0 < γ) (hL : 0 < L) {z : ℂ}
    (hz : z ≠ 0) (harg : |4 * γ * z.arg| < Real.pi)
    (hnotK : z ∉ Complex.ofReal '' Set.Icc 0 L) :
    sectorPowerMap γ L z ∈ Complex.slitPlane := by
  rw [Complex.slitPlane_eq_union]
  by_contra hnot
  have hre_le : (sectorPowerMap γ L z).re ≤ 0 := not_lt.mp fun h ↦ hnot (Or.inl h)
  have him_eq : (sectorPowerMap γ L z).im = 0 := not_ne_iff.mp fun h ↦ hnot (Or.inr h)
  obtain ⟨hre_val, him_val⟩ := sectorPowerMap_re_im (γ := γ) hL hz
  rw [him_val] at him_eq
  have hr_pos : 0 < (‖z‖ / L) ^ (4 * γ) :=
    Real.rpow_pos_of_pos (div_pos (norm_pos_iff.mpr hz) hL) _
  have hsin0 : Real.sin (4 * γ * z.arg) = 0 :=
    (mul_eq_zero.mp him_eq).resolve_left hr_pos.ne'
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp harg
  have harg0 : z.arg = 0 := by
    rcases lt_trichotomy (4 * γ * z.arg) 0 with hneg | hz_a | hpos
    · exfalso; exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg hlow).ne hsin0
    · nlinarith [hγ]
    · exfalso; exact (Real.sin_pos_of_pos_of_lt_pi hpos hhigh).ne' hsin0
  obtain ⟨hz_re_nn, hz_im0⟩ := Complex.arg_eq_zero_iff.mp harg0
  have hz_eq : z = (z.re : ℂ) :=
    Complex.ext (Complex.ofReal_re z.re).symm (hz_im0.trans (Complex.ofReal_im z.re).symm)
  have hz_norm : ‖z‖ = z.re := by
    conv_lhs => rw [hz_eq]
    rw [Complex.norm_real, Real.norm_of_nonneg hz_re_nn]
  rw [hre_val, harg0, mul_zero, Real.cos_zero, mul_one, hz_norm] at hre_le
  have hrpow_le : (z.re / L) ^ (4 * γ) ≤ 1 := by linarith
  have hdiv_le : z.re / L ≤ 1 := by
    by_contra hgt
    rw [not_le] at hgt
    have : 1 < (z.re / L) ^ (4 * γ) := Real.one_lt_rpow hgt (by positivity)
    linarith
  have hz_le_L : z.re ≤ L := (div_le_one hL).mp hdiv_le
  exact hnotK ⟨z.re, ⟨hz_re_nn, hz_le_L⟩, hz_eq.symm⟩

private lemma cayley_properties_of_slitPlane {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    let τ := Complex.exp (((1 / 2 : ℝ) : ℂ) * Complex.log w)
    let q := (τ + Complex.I) / (τ - Complex.I)
    let D := τ.re ^ 2 + (τ.im - 1) ^ 2
    0 < τ.re ∧ τ - Complex.I ≠ 0 ∧ 0 < D ∧
      τ ^ 2 = w ∧ τ.re ^ 2 + τ.im ^ 2 = ‖w‖ ∧
      q.re = (‖w‖ - 1) / D ∧ q.im = (2 * τ.re) / D ∧
      0 < q.im ∧ q ∈ Complex.slitPlane ∧
      q.arg / Real.pi ∈ Set.Ioo 0 1 := by
  intro τ q D
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have harg_ne : w.arg ≠ Real.pi := Complex.slitPlane_arg_ne_pi hw
  have harg_lt : w.arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi w) harg_ne
  have harg_gt : -Real.pi < w.arg := Complex.neg_pi_lt_arg w
  have hhalf_mem : (1 / 2 : ℝ) * w.arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, by linarith⟩
  have hτ_polar : τ = ((Real.sqrt ‖w‖ * Real.cos ((1 / 2) * w.arg) : ℝ) : ℂ) +
      ((Real.sqrt ‖w‖ * Real.sin ((1 / 2) * w.arg) : ℝ) : ℂ) * Complex.I := by
    dsimp only [τ]
    have hlog : ((1 / 2 : ℝ) : ℂ) * Complex.log w =
        (((1 / 2) * Real.log ‖w‖ : ℝ) : ℂ) + (((1 / 2) * w.arg : ℝ) : ℂ) * Complex.I := by
      rw [← Complex.re_add_im (Complex.log w), Complex.log_re, Complex.log_im]
      push_cast; ring
    rw [hlog, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp]
    have hsqrt : Real.exp ((1 / 2) * Real.log ‖w‖) = Real.sqrt ‖w‖ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hw_pos, mul_comm]
    rw [hsqrt, Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  have hτ_re : 0 < τ.re := by
    have hre : τ.re = Real.sqrt ‖w‖ * Real.cos ((1 / 2) * w.arg) := by
      rw [hτ_polar]
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hre]
    exact mul_pos (Real.sqrt_pos.mpr hw_pos) (Real.cos_pos_of_mem_Ioo hhalf_mem)
  have hsub_ne : τ - Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hτ_sq : τ ^ 2 = w := by
    dsimp only [τ]
    rw [sq, ← Complex.exp_add]
    have hsum : ((1 / 2 : ℝ) : ℂ) * Complex.log w + ((1 / 2 : ℝ) : ℂ) * Complex.log w =
        Complex.log w := by push_cast; ring
    rw [hsum, Complex.exp_log hw0]
  have hτ_norm_sq : τ.re ^ 2 + τ.im ^ 2 = ‖w‖ := by
    have h1 : ‖τ ^ 2‖ = ‖w‖ := by rw [hτ_sq]
    rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
    nlinarith
  have hq_eq : q = (((‖w‖ - 1) / D : ℝ) : ℂ) + (((2 * τ.re) / D : ℝ) : ℂ) * Complex.I := by
    dsimp only [q]
    rw [div_eq_iff hsub_ne, ← hτ_norm_sq]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    · have hD_eq : D = τ.re ^ 2 + (τ.im - 1) ^ 2 := rfl
      rw [hD_eq]
      field_simp [hD_pos.ne']
      ring
    · have hD_eq : D = τ.re ^ 2 + (τ.im - 1) ^ 2 := rfl
      rw [hD_eq]
      field_simp [hD_pos.ne']
      ring
  have hq_re : q.re = (‖w‖ - 1) / D := by rw [hq_eq]; simp
  have hq_im : q.im = (2 * τ.re) / D := by rw [hq_eq]; simp
  have hq_im_pos : 0 < q.im := by rw [hq_im]; positivity
  have hq_slit : q ∈ Complex.slitPlane := by
    rw [Complex.slitPlane_eq_union]
    exact Or.inr hq_im_pos.ne'
  have harg_pos : 0 < q.arg := by
    have hnn : 0 ≤ q.arg := Complex.arg_nonneg_iff.mpr hq_im_pos.le
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have him0 := (Complex.arg_eq_zero_iff.mp h0.symm).2
    linarith
  have harg_lt_pi : q.arg < Real.pi :=
    Complex.arg_lt_pi_iff.mpr (Or.inr hq_im_pos.ne')
  refine ⟨hτ_re, hsub_ne, hD_pos, hτ_sq, hτ_norm_sq, hq_re, hq_im, hq_im_pos, hq_slit, ?_⟩
  exact ⟨div_pos harg_pos Real.pi_pos, (div_lt_one Real.pi_pos).mpr harg_lt_pi⟩

private lemma sectorCayley_properties {γ L : ℝ} {z : ℂ}
    (hw : sectorPowerMap γ L z ∈ Complex.slitPlane) :
    let w := sectorPowerMap γ L z
    let τ := sectorSqrtMap γ L z
    let q := sectorCayleyMap γ L z
    let D := τ.re ^ 2 + (τ.im - 1) ^ 2
    0 < τ.re ∧ τ - Complex.I ≠ 0 ∧ 0 < D ∧
      τ ^ 2 = w ∧ τ.re ^ 2 + τ.im ^ 2 = ‖w‖ ∧
      q.re = (‖w‖ - 1) / D ∧ q.im = (2 * τ.re) / D ∧
      0 < q.im ∧ q ∈ Complex.slitPlane ∧
      q.arg / Real.pi ∈ Set.Ioo 0 1 :=
  cayley_properties_of_slitPlane hw

private lemma differentiableAt_sectorHolomorphicMeasure {γ L : ℝ} (hγ : 0 < γ) (hL : 0 < L)
    {z : ℂ} (hz_re : 0 < z.re) (harg : |4 * γ * z.arg| < Real.pi)
    (hnotK : z ∉ Complex.ofReal '' Set.Icc 0 L) :
    DifferentiableAt ℂ (sectorHolomorphicMeasure γ L) z ∧
      (sectorHolomorphicMeasure γ L z).re ∈ Set.Ioo 0 1 := by
  have hz_ne : z ≠ 0 := by intro h; subst h; simp at hz_re
  have hζ_slit : z / (L : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.slitPlane_eq_union]
    left
    change 0 < (z / (L : ℂ)).re
    have hre : (z / (L : ℂ)).re = z.re / L := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul]
      ring
    rw [hre]
    exact div_pos hz_re hL
  have hw_slit : sectorPowerMap γ L z ∈ Complex.slitPlane :=
    sectorPowerMap_mem_slitPlane hγ hL hz_ne harg hnotK
  obtain ⟨_, hsub_ne, _, _, _, _, _, _, hq_slit, hmem_Ioo⟩ :=
    sectorCayley_properties hw_slit
  have hd_ζ : DifferentiableAt ℂ (fun u : ℂ ↦ u / (L : ℂ)) z :=
    differentiableAt_id.div_const (L : ℂ)
  have hd_w : DifferentiableAt ℂ (sectorPowerMap γ L) z := by
    unfold sectorPowerMap
    exact ((Complex.differentiableAt_log hζ_slit).comp z hd_ζ |>.const_mul
      ((4 * γ : ℝ) : ℂ)).cexp.sub (differentiableAt_const 1)
  have hd_τ : DifferentiableAt ℂ (sectorSqrtMap γ L) z := by
    unfold sectorSqrtMap
    exact ((Complex.differentiableAt_log hw_slit).comp z hd_w |>.const_mul
      ((1 / 2 : ℝ) : ℂ)).cexp
  have hd_q : DifferentiableAt ℂ (sectorCayleyMap γ L) z := by
    unfold sectorCayleyMap
    exact (hd_τ.add (differentiableAt_const Complex.I)).div
      (hd_τ.sub (differentiableAt_const Complex.I)) hsub_ne
  have hd_H : DifferentiableAt ℂ (sectorHolomorphicMeasure γ L) z := by
    unfold sectorHolomorphicMeasure
    exact ((Complex.differentiableAt_log hq_slit).comp z hd_q).const_mul
      (-Complex.I / (Real.pi : ℂ))
  refine ⟨hd_H, ?_⟩
  dsimp [sectorHolomorphicMeasure]
  rw [re_neg_I_div_pi_mul_log]
  exact hmem_Ioo

/-- Every point of the slit sector $S \setminus [0, L]$ ($L > 0$) has harmonic measure strictly in
$(0, 1)$. -/
theorem sectorHarmonicMeasure_mem_Ioo {L : ℝ} (hL : 0 < L) {z : ℂ}
    (hz : z ∈ sectorS) (hnotK : z ∉ Complex.ofReal '' Set.Icc 0 L) :
    sectorHarmonicMeasure L z ∈ Set.Ioo 0 1 := by
  obtain ⟨hz_re, -⟩ := mem_sectorS_iff_re_im.mp hz
  obtain ⟨_, hlow, hhigh⟩ := mem_sectorS_iff.mp hz
  have harg : |4 * (1 : ℝ) * z.arg| < Real.pi :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  exact (differentiableAt_sectorHolomorphicMeasure zero_lt_one hL hz_re harg hnotK).2

/-- For every $L > 0$ and $s > L$, the stability exponent $\mu(L, s)$ lies strictly in $(0, 1)$. -/
theorem stabilityExponent_mem_Ioo {L s : ℝ} (hL : 0 < L) (hs : L < s) :
    stabilityExponent L s ∈ Set.Ioo 0 1 := by
  rw [stabilityExponent_def]
  have hs_pos : 0 < s := hL.trans hs
  have hs_mem : (s : ℂ) ∈ sectorS := by
    rw [mem_sectorS_iff_re_im]
    simp [hs_pos]
  have hnotK : (s : ℂ) ∉ Complex.ofReal '' Set.Icc 0 L := by
    rintro ⟨x, hx, hxeq⟩
    have hxs : x = s := Complex.ofReal_injective hxeq
    linarith [hx.2]
  exact sectorHarmonicMeasure_mem_Ioo hL hs_mem hnotK

/-- Unconditional producer: for every $L > 0$, `stabilityExponent L` satisfies the explicit
two-regime harmonic-measure lower bound `IsStabilityExponentBound L`. -/
theorem stabilityExponent_isStabilityExponentBound {L : ℝ} (hL : 0 < L) :
    IsStabilityExponentBound L (stabilityExponent L) := by
  have hexplicit : ∀ s : ℝ, L < s →
      let t := Real.sqrt ((s / L) ^ 4 - 1)
      let q : ℂ := (((t ^ 2 - 1) / (t ^ 2 + 1) : ℝ) : ℂ) +
        (((2 * t) / (t ^ 2 + 1) : ℝ) : ℂ) * Complex.I
      0 < t ∧ t ^ 2 = (s / L) ^ 4 - 1 ∧ ‖q‖ = 1 ∧
        q.re = (t ^ 2 - 1) / (t ^ 2 + 1) ∧
        q.im = (2 * t) / (t ^ 2 + 1) ∧
        0 < q.im ∧
        stabilityExponent L s = q.arg / Real.pi := by
    intro s hs
    have hs_pos : 0 < s := hL.trans hs
    have hquot_gt : 1 < s / L := (one_lt_div hL).mpr hs
    have hpow_gt : 1 < (s / L) ^ 4 := one_lt_pow₀ hquot_gt (by norm_num)
    have hsub_pos : 0 < (s / L) ^ 4 - 1 := sub_pos.mpr hpow_gt
    let t : ℝ := Real.sqrt ((s / L) ^ 4 - 1)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hsub_pos
    have ht_sq : t ^ 2 = (s / L) ^ 4 - 1 := Real.sq_sqrt hsub_pos.le
    have hs_div : (s : ℂ) / (L : ℂ) = ((s / L : ℝ) : ℂ) := (Complex.ofReal_div s L).symm
    have hw_eq : sectorPowerMap 1 L (s : ℂ) = (((s / L) ^ 4 - 1 : ℝ) : ℂ) := by
      dsimp [sectorPowerMap]
      rw [hs_div, ← Complex.ofReal_log (div_pos hs_pos hL).le]
      have hmul : ((4 * (1 : ℝ) : ℝ) : ℂ) * (Real.log (s / L) : ℂ) =
          ((4 * Real.log (s / L) : ℝ) : ℂ) := by push_cast; ring
      rw [hmul, ← Complex.ofReal_exp]
      have hexp4 : Real.exp (4 * Real.log (s / L)) = (s / L) ^ 4 := by
        have h := Real.rpow_natCast (s / L) 4
        rw [Real.rpow_def_of_pos (div_pos hs_pos hL)] at h
        have hmul4 : Real.log (s / L) * (4 : ℕ) = 4 * Real.log (s / L) := by push_cast; ring
        rw [← h, ← hmul4]
      rw [hexp4]
      push_cast; ring
    have hτ_eq : sectorSqrtMap 1 L (s : ℂ) = (t : ℂ) := by
      dsimp [sectorSqrtMap]
      rw [hw_eq, ← Complex.ofReal_log hsub_pos.le]
      have hmul : ((1 / 2 : ℝ) : ℂ) * (Real.log ((s / L) ^ 4 - 1) : ℂ) =
          (((1 / 2) * Real.log ((s / L) ^ 4 - 1) : ℝ) : ℂ) := by push_cast; ring
      rw [hmul, ← Complex.ofReal_exp]
      congr 1
      dsimp [t]
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hsub_pos, mul_comm]
    let q : ℂ := (((t ^ 2 - 1) / (t ^ 2 + 1) : ℝ) : ℂ) +
      (((2 * t) / (t ^ 2 + 1) : ℝ) : ℂ) * Complex.I
    have hden_pos : 0 < t ^ 2 + 1 := by positivity
    have hsub_ne : (t : ℂ) - Complex.I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this
    have hq_re_val : q.re = (t ^ 2 - 1) / (t ^ 2 + 1) := by
      dsimp [q]
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hq_im_val : q.im = (2 * t) / (t ^ 2 + 1) := by
      dsimp [q]
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hq_eq : sectorCayleyMap 1 L (s : ℂ) = q := by
      dsimp [sectorCayleyMap, q]
      rw [hτ_eq, div_eq_iff hsub_ne]
      apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im] <;> field_simp [hden_pos.ne'] <;> ring
    have hq_norm : ‖q‖ = 1 := by
      have h1 : ‖q‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hq_re_val, hq_im_val]
        field_simp [hden_pos.ne']; ring
      nlinarith [norm_nonneg q]
    have hq_im : 0 < q.im := by
      rw [hq_im_val]
      exact div_pos (mul_pos two_pos ht_pos) hden_pos
    refine ⟨ht_pos, ht_sq, hq_norm, hq_re_val, hq_im_val, hq_im, ?_⟩
    rw [stabilityExponent_def]
    dsimp [sectorHarmonicMeasure, sectorHolomorphicMeasure]
    rw [hq_eq, re_neg_I_div_pi_mul_log]
  rw [isStabilityExponentBound_iff]
  constructor
  · intro s hs
    obtain ⟨ht_pos, ht_sq, hq_norm, hq_re_val, _, hq_im, hmu_eq⟩ := hexplicit s hs.1
    set t := Real.sqrt ((s / L) ^ 4 - 1)
    set q : ℂ := (((t ^ 2 - 1) / (t ^ 2 + 1) : ℝ) : ℂ) +
      (((2 * t) / (t ^ 2 + 1) : ℝ) : ℂ) * Complex.I
    have hs_lt : s / L < (2 : ℝ) ^ ((1 : ℝ) / 4) := (div_lt_iff₀ hL).mpr hs.2
    have h2_pow : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
    have hpow4_lt : (s / L) ^ 4 < 2 := by
      have h1 : (s / L) ^ 4 < ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 :=
        pow_lt_pow_left₀ hs_lt (div_nonneg (hL.trans hs.1).le hL.le) (by norm_num)
      linarith
    have hq_re_neg : q.re < 0 := by
      rw [hq_re_val]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
    have hq_ne : q ≠ 0 := by intro h; rw [h, norm_zero] at hq_norm; norm_num at hq_norm
    have harg_gt : Real.pi / 2 < q.arg := by
      by_contra hle
      rw [not_lt] at hle
      have hcos_nn : 0 ≤ Real.cos q.arg :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Complex.arg_nonneg_iff.mpr hq_im.le, Real.pi_pos],
          hle⟩
      rw [Complex.cos_arg hq_ne, hq_norm, div_one] at hcos_nn
      linarith
    rw [hmu_eq, le_div_iff₀ Real.pi_pos]
    linarith
  · intro s hs
    have h2_gt1 : 1 < (2 : ℝ) ^ ((1 : ℝ) / 4) := Real.one_lt_rpow one_lt_two (by positivity)
    have hs_gt_L : L < s := (by nlinarith : L < (2 : ℝ) ^ ((1 : ℝ) / 4) * L).trans hs
    obtain ⟨ht_pos, ht_sq, hq_norm, _, hq_im_val, hq_im, hmu_eq⟩ := hexplicit s hs_gt_L
    set t := Real.sqrt ((s / L) ^ 4 - 1)
    set q : ℂ := (((t ^ 2 - 1) / (t ^ 2 + 1) : ℝ) : ℂ) +
      (((2 * t) / (t ^ 2 + 1) : ℝ) : ℂ) * Complex.I
    have hs_gt : (2 : ℝ) ^ ((1 : ℝ) / 4) < s / L := (lt_div_iff₀ hL).mpr hs
    have h2_pow : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
    have hpow4_gt : 2 < (s / L) ^ 4 := by
      have h1 : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 < (s / L) ^ 4 :=
        pow_lt_pow_left₀ hs_gt (by positivity) (by norm_num)
      linarith
    have harg_nn : 0 ≤ q.arg := Complex.arg_nonneg_iff.mpr hq_im.le
    have hsin_le : (2 * t) / (t ^ 2 + 1) ≤ q.arg := by
      have h1 : Real.sin q.arg ≤ q.arg := Real.sin_le harg_nn
      have h2 : Real.sin q.arg = (2 * t) / (t ^ 2 + 1) := by
        rw [Complex.sin_arg, hq_norm, div_one, hq_im_val]
      linarith
    have ht_inv_le : t⁻¹ ≤ (2 * t) / (t ^ 2 + 1) := by
      rw [inv_eq_one_div, div_le_div_iff₀ ht_pos (by positivity)]
      nlinarith
    have hrpow_eq : ((s / L) ^ 4 - 1) ^ (-(1 : ℝ) / 2) = t⁻¹ := by
      have hpos : 0 < (s / L) ^ 4 - 1 := by linarith
      have hneg : -(1 : ℝ) / 2 = -((1 : ℝ) / 2) := by ring
      rw [hneg, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
    rw [hmu_eq, hrpow_eq, div_eq_inv_mul (q.arg) Real.pi]
    exact mul_le_mul_of_nonneg_left (ht_inv_le.trans hsin_le) (inv_nonneg.mpr Real.pi_pos.le)

/-! ### Asymptotic Boundary Decay of Regularized Harmonic Measure -/

private lemma sectorHolomorphicMeasure_le_on_ray {γ L δ : ℝ}
    (hγ : γ ∈ Set.Ioo (2 / 3) 1) (hL : 0 < L) (hδ : 0 < δ) {z : ℂ}
    (hz_cl : z ∈ closure sectorS) (hz_not : z ∉ sectorS) (hz_norm : δ ≤ ‖z‖) :
    (sectorHolomorphicMeasure γ L z).re ≤
      (4 / Real.sqrt (min ((δ / L) ^ 4) 1)) * (1 - γ) := by
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (hδ.trans_le hz_norm)
  obtain ⟨_, habs_arg⟩ := abs_arg_eq_pi_div_four_of_frontier_sectorS hz_cl hz_not hz_ne
  have hγ_pos : 0 < γ := by linarith [hγ.1]
  have hnotK : z ∉ Complex.ofReal '' Set.Icc 0 L := by
    rintro ⟨x, hx, rfl⟩
    rw [Complex.arg_ofReal_of_nonneg hx.1, abs_zero] at habs_arg
    linarith [Real.pi_pos]
  have harg_lt : |4 * γ * z.arg| < Real.pi := by
    rw [abs_mul, abs_mul, abs_of_pos four_pos, abs_of_pos hγ_pos, habs_arg]
    nlinarith [hγ.2, Real.pi_pos]
  have hw_slit : sectorPowerMap γ L z ∈ Complex.slitPlane :=
    sectorPowerMap_mem_slitPlane hγ_pos hL hz_ne harg_lt hnotK
  obtain ⟨_, _, hD_pos, hτ_sq, hτ_norm_sq, hq_re, hq_im, hq_im_pos, _, _⟩ :=
    sectorCayley_properties hw_slit
  obtain ⟨hw_re_pol, hw_im_pol⟩ := sectorPowerMap_re_im (γ := γ) hL hz_ne
  dsimp only [sectorHolomorphicMeasure]
  rw [re_neg_I_div_pi_mul_log]
  generalize sectorPowerMap γ L z = w at hw_re_pol hw_im_pol hτ_sq hτ_norm_sq hq_re
  generalize sectorSqrtMap γ L z = τ at hD_pos hτ_sq hτ_norm_sq hq_re hq_im
  generalize sectorCayleyMap γ L z = q at hq_re hq_im hq_im_pos ⊢
  let t : ℝ := (‖z‖ / L) ^ (4 * γ)
  let t₀ : ℝ := min ((δ / L) ^ 4) 1
  have ht₀_pos : 0 < t₀ := lt_min (pow_pos (div_pos hδ hL) 4) zero_lt_one
  have ht_ge : t₀ ≤ t := by
    have hquot : δ / L ≤ ‖z‖ / L := div_le_div_of_nonneg_right hz_norm hL.le
    have ht_quot : (δ / L) ^ (4 * γ) ≤ t :=
      Real.rpow_le_rpow (div_pos hδ hL).le hquot (by positivity)
    by_cases h1 : δ / L ≤ 1
    · have h4 : (δ / L) ^ (4 : ℝ) ≤ (δ / L) ^ (4 * γ) :=
        Real.rpow_le_rpow_of_exponent_ge (div_pos hδ hL) h1 (by linarith [hγ.2])
      rw [Real.rpow_ofNat] at h4
      exact (min_le_left _ _).trans (h4.trans ht_quot)
    · rw [not_le] at h1
      have hge1 : 1 ≤ (δ / L) ^ (4 * γ) := Real.one_le_rpow h1.le (by positivity)
      exact (min_le_right _ _).trans (hge1.trans ht_quot)
  have ht_pos : 0 < t := ht₀_pos.trans_le ht_ge
  let ψ : ℝ := (1 - γ) * Real.pi
  have hψ_pos : 0 < ψ := mul_pos (by linarith [hγ.2]) Real.pi_pos
  have hψ_lt : ψ < Real.pi / 3 := by dsimp [ψ]; nlinarith [hγ.1, Real.pi_pos]
  have hcos_ψ : 1 / 2 < Real.cos ψ := by
    have h1 := Real.strictAntiOn_cos ⟨hψ_pos.le, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hψ_lt
    rwa [Real.cos_pi_div_three] at h1
  have h4arg : |4 * γ * z.arg| = Real.pi - ψ := by
    rw [abs_mul, abs_mul, abs_of_pos four_pos, abs_of_pos hγ_pos, habs_arg]
    dsimp [ψ]; ring
  have hcos_eq : Real.cos (4 * γ * z.arg) = -Real.cos ψ := by
    rw [← Real.cos_abs, h4arg, Real.cos_pi_sub]
  have hsin_sq : (Real.sin (4 * γ * z.arg)) ^ 2 = (Real.sin ψ) ^ 2 := by
    have h1 : |Real.sin (4 * γ * z.arg)| = Real.sin ψ := by
      rcases abs_cases (4 * γ * z.arg) with ⟨heq, _⟩ | ⟨heq, _⟩
      · have hval : 4 * γ * z.arg = Real.pi - ψ := by linarith [h4arg]
        rw [hval, Real.sin_pi_sub, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hψ_pos
          (by linarith [Real.pi_pos]))]
      · have hval : 4 * γ * z.arg = -(Real.pi - ψ) := by linarith [h4arg]
        rw [hval, Real.sin_neg, abs_neg, Real.sin_pi_sub,
          abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hψ_pos (by linarith [Real.pi_pos]))]
    rw [← sq_abs, h1]
  have hw_re : w.re = -(1 + t * Real.cos ψ) := by
    rw [hw_re_pol, hcos_eq]; dsimp only [t]; ring
  have hw_im_sq : w.im ^ 2 = t ^ 2 * (Real.sin ψ) ^ 2 := by
    rw [hw_im_pol]; dsimp only [t]; rw [mul_pow, hsin_sq]
  have hw_norm_ge : 1 + t / 2 ≤ ‖w‖ := by
    calc
      1 + t / 2 ≤ 1 + t * Real.cos ψ := by nlinarith only [ht_pos, hcos_ψ]
      _ = |w.re| := by rw [hw_re, abs_neg, abs_of_pos (by nlinarith only [ht_pos, hcos_ψ])]
      _ ≤ ‖w‖ := Complex.abs_re_le_norm w
  have hw_norm_sq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h2u_sq : 2 * τ.re ^ 2 = ‖w‖ + w.re := by
    have hre_sq : (τ ^ 2).re = w.re := congrArg Complex.re hτ_sq
    have hexp_re : (τ ^ 2).re = τ.re ^ 2 - τ.im ^ 2 := by
      rw [sq, Complex.mul_re]; ring
    linarith only [hτ_norm_sq, hre_sq, hexp_re]
  have hsin_le_ψ : (Real.sin ψ) ^ 2 ≤ ψ ^ 2 := by
    have hs_pos : 0 ≤ Real.sin ψ := (Real.sin_pos_of_pos_of_lt_pi hψ_pos
      (by linarith only [hψ_lt, Real.pi_pos])).le
    exact pow_le_pow_left₀ hs_pos (Real.sin_le hψ_pos.le) 2
  have hu_le : τ.re ≤ Real.sqrt t * ψ := by
    have hprod : (‖w‖ + w.re) * (‖w‖ - w.re) = w.im ^ 2 := by
      nlinarith only [hw_norm_sq]
    have hden_gt : t ≤ ‖w‖ - w.re := by
      have hneg_re : 1 + t / 2 ≤ -w.re := by rw [hw_re]; nlinarith only [ht_pos, hcos_ψ]
      linarith only [hw_norm_ge, hneg_re]
    have hsum_le : ‖w‖ + w.re ≤ t * ψ ^ 2 := by
      have h1 : (‖w‖ + w.re) * t ≤ (t * ψ ^ 2) * t := by
        have hnn : 0 ≤ ‖w‖ + w.re := by linarith only [h2u_sq, sq_nonneg τ.re]
        calc
          (‖w‖ + w.re) * t ≤ (‖w‖ + w.re) * (‖w‖ - w.re) :=
            mul_le_mul_of_nonneg_left hden_gt hnn
          _ = t ^ 2 * (Real.sin ψ) ^ 2 := by rw [hprod, hw_im_sq]
          _ ≤ t ^ 2 * ψ ^ 2 := mul_le_mul_of_nonneg_left hsin_le_ψ (sq_nonneg t)
          _ = (t * ψ ^ 2) * t := by ring
      exact le_of_mul_le_mul_right h1 ht_pos
    have hu_sq : τ.re ^ 2 ≤ (Real.sqrt t * ψ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ht_pos.le]
      linarith only [h2u_sq, hsum_le, sq_nonneg τ.re]
    exact le_of_sq_le_sq hu_sq (mul_nonneg (Real.sqrt_nonneg _) hψ_pos.le)
  have hwm1_ge : t / 2 ≤ ‖w‖ - 1 := by linarith only [hw_norm_ge]
  have hq_re_pos : 0 < q.re := by
    rw [hq_re]; exact div_pos (by linarith only [ht_pos, hwm1_ge]) hD_pos
  have harg_mem : q.arg ∈ Set.Ico 0 (Real.pi / 2) :=
    ⟨Complex.arg_nonneg_iff.mpr hq_im_pos.le,
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hq_re_pos)⟩
  have htan_eq : Real.tan q.arg = (2 * τ.re) / (‖w‖ - 1) := by
    rw [Complex.tan_arg, hq_im, hq_re, div_div_div_cancel_right₀ hD_pos.ne']
  have htan_le : Real.tan q.arg ≤ (4 / Real.sqrt t₀) * ψ := by
    rw [htan_eq]
    calc
      (2 * τ.re) / (‖w‖ - 1) ≤ (2 * (Real.sqrt t * ψ)) / (t / 2) :=
        div_le_div₀ (by positivity) (by linarith only [hu_le]) (by positivity) hwm1_ge
      _ = (4 / Real.sqrt t) * ψ := by
        have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
        have hst_sq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
        field_simp [hst_pos.ne', ht_pos.ne']
        nlinarith only [hst_sq]
      _ ≤ (4 / Real.sqrt t₀) * ψ := by
        refine mul_le_mul_of_nonneg_right ?_ hψ_pos.le
        exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr ht₀_pos)
          (Real.sqrt_le_sqrt ht_ge)
  have harg_le := (self_le_tan_of_mem_Ico harg_mem).trans htan_le
  rw [div_le_iff₀ Real.pi_pos]
  dsimp [ψ, t₀] at harg_le
  linarith only [harg_le]

private lemma sectorHolomorphicMeasure_le_on_outer_sphere {γ L R_big : ℝ}
    (hγ : γ ∈ Set.Ioo (2 / 3) 1) (hL : 0 < L) (hR : 2 * L < R_big) {z : ℂ}
    (hz_cl : z ∈ closure sectorS) (hz_norm : ‖z‖ = R_big) :
    (sectorHolomorphicMeasure γ L z).re ≤
      4 / (Real.pi * Real.sqrt ((R_big / L) ^ 2 - 1)) := by
  have hz_pos : 0 < ‖z‖ := by linarith
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hγ_pos : 0 < γ := by linarith [hγ.1]
  have hnotK : z ∉ Complex.ofReal '' Set.Icc 0 L := by
    rintro ⟨x, hx, rfl⟩
    rw [Complex.norm_real, Real.norm_of_nonneg hx.1] at hz_norm
    linarith [hx.2]
  have habs_arg := abs_arg_le_pi_div_four_of_mem_closure_sectorS hz_cl
  have harg_lt : |4 * γ * z.arg| < Real.pi := by
    rw [abs_mul, abs_mul, abs_of_pos four_pos, abs_of_pos hγ_pos]
    nlinarith [hγ.2, habs_arg, Real.pi_pos]
  have hw_slit : sectorPowerMap γ L z ∈ Complex.slitPlane :=
    sectorPowerMap_mem_slitPlane hγ_pos hL hz_ne harg_lt hnotK
  obtain ⟨_, _, hD_pos, _, hτ_norm_sq, hq_re, hq_im, hq_im_pos, _, _⟩ :=
    sectorCayley_properties hw_slit
  have hquot_gt2 : 2 < R_big / L := (lt_div_iff₀ hL).mpr (by linarith)
  have hζ_norm : ‖Complex.exp (((4 * γ : ℝ) : ℂ) * Complex.log (z / (L : ℂ)))‖ =
      (R_big / L) ^ (4 * γ) := by
    have hdiv_norm : ‖z / (L : ℂ)‖ = R_big / L := by
      rw [norm_div, hz_norm, Complex.norm_real, Real.norm_of_nonneg hL.le]
    rw [Complex.norm_exp]
    have hre : (((4 * γ : ℝ) : ℂ) * Complex.log (z / (L : ℂ))).re =
        4 * γ * Real.log (R_big / L) := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.log_re, hdiv_norm]
      ring
    rw [hre, Real.rpow_def_of_pos (by positivity), mul_comm]
  have hrpow_ge : (R_big / L) ^ 2 ≤ (R_big / L) ^ (4 * γ) := by
    rw [← Real.rpow_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hγ.1])
  have hw_norm_ge : (R_big / L) ^ 2 - 1 ≤ ‖sectorPowerMap γ L z‖ := by
    have htri := norm_sub_norm_le
      (Complex.exp (((4 * γ : ℝ) : ℂ) * Complex.log (z / (L : ℂ)))) (1 : ℂ)
    rw [hζ_norm, norm_one] at htri
    dsimp [sectorPowerMap]; linarith
  dsimp only [sectorHolomorphicMeasure]
  rw [re_neg_I_div_pi_mul_log]
  generalize sectorPowerMap γ L z = w at hw_norm_ge hτ_norm_sq hq_re
  generalize sectorSqrtMap γ L z = τ at hD_pos hτ_norm_sq hq_re hq_im
  generalize sectorCayleyMap γ L z = q at hq_re hq_im hq_im_pos ⊢
  have hsq_gt4 : 4 < (R_big / L) ^ 2 := by nlinarith
  have hw_gt3 : 3 < ‖w‖ := by linarith
  have hwm1_ge : ‖w‖ / 2 ≤ ‖w‖ - 1 := by linarith
  have hu_le : τ.re ≤ Real.sqrt ‖w‖ :=
    Real.le_sqrt_of_sq_le (by nlinarith [hτ_norm_sq, sq_nonneg τ.im])
  have hq_re_pos : 0 < q.re := by rw [hq_re]; exact div_pos (by linarith) hD_pos
  have harg_mem : q.arg ∈ Set.Ico 0 (Real.pi / 2) :=
    ⟨Complex.arg_nonneg_iff.mpr hq_im_pos.le,
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hq_re_pos)⟩
  have htan_le : Real.tan q.arg ≤ 4 / Real.sqrt ((R_big / L) ^ 2 - 1) := by
    rw [Complex.tan_arg, hq_im, hq_re, div_div_div_cancel_right₀ hD_pos.ne']
    calc
      (2 * τ.re) / (‖w‖ - 1) ≤ (2 * Real.sqrt ‖w‖) / (‖w‖ / 2) :=
        div_le_div₀ (by positivity) (by linarith) (by positivity) hwm1_ge
      _ = 4 / Real.sqrt ‖w‖ := by
        have hw_pos : 0 < ‖w‖ := by linarith
        have hsw_pos : 0 < Real.sqrt ‖w‖ := Real.sqrt_pos.mpr hw_pos
        have hsw_sq : Real.sqrt ‖w‖ * Real.sqrt ‖w‖ = ‖w‖ := Real.mul_self_sqrt hw_pos.le
        field_simp [hw_pos.ne', hsw_pos.ne']
        nlinarith [hsw_sq]
      _ ≤ 4 / Real.sqrt ((R_big / L) ^ 2 - 1) :=
        div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by linarith))
          (Real.sqrt_le_sqrt hw_norm_ge)
  have harg_le := (self_le_tan_of_mem_Ico harg_mem).trans htan_le
  rw [div_le_iff₀ Real.pi_pos]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  calc
    q.arg ≤ 4 / Real.sqrt ((R_big / L) ^ 2 - 1) := harg_le
    _ = 4 / (Real.pi * Real.sqrt ((R_big / L) ^ 2 - 1)) * Real.pi := by field_simp [hpi_ne]

/-! ### Repaired Two-Constants Sector Bound and Unnormalized Counterexample -/

/-- Complex-sector two-constants analytic continuation bound: if $J : \mathbb{C} \to \mathbb{C}$ is
holomorphic on `sectorS`, continuous on `closure sectorS`, bounded by $V \ge 0$ on
`closure sectorS`, and bounded by $\epsilon \ge 0$ on the real segment $[0, L]$ ($L > 0$), then at
every $z \in S \setminus [0, L]$,
$$\|J(z)\| \le V^{1 - \omega(L, z)}\,\epsilon^{\omega(L, z)},$$
where $\omega(L, z) = \mathrm{sectorHarmonicMeasure}\;L\;z \in (0, 1)$. -/
theorem sector_two_constants_bound_complex {L V ε : ℝ} (hL : 0 < L)
    (hV : 0 ≤ V) (hε : 0 ≤ ε) {J : ℂ → ℂ}
    (hJ_hol : DifferentiableOn ℂ J sectorS)
    (hJ_cont : ContinuousOn J (closure sectorS))
    (hJ_sect : ∀ z ∈ closure sectorS, ‖J z‖ ≤ V)
    (hJ_seg : ∀ x ∈ Set.Icc 0 L, ‖J (x : ℂ)‖ ≤ ε)
    {z : ℂ} (hz : z ∈ sectorS) (hnotK : z ∉ Complex.ofReal '' Set.Icc 0 L) :
    ‖J z‖ ≤ V ^ (1 - sectorHarmonicMeasure L z) * ε ^ (sectorHarmonicMeasure L z) := by
  let μz : ℝ := sectorHarmonicMeasure L z
  obtain ⟨hμ_pos, hμ_lt1⟩ := sectorHarmonicMeasure_mem_Ioo hL hz hnotK
  have h1μ_pos : 0 < 1 - μz := sub_pos.mpr hμ_lt1
  rcases hV.eq_or_lt with rfl | hV_pos
  · have hJ0 : ‖J z‖ ≤ 0 := hJ_sect z (subset_closure hz)
    have h0 : ‖J z‖ = 0 := le_antisymm hJ0 (norm_nonneg _)
    rw [h0, Real.zero_rpow h1μ_pos.ne', zero_mul]
  by_cases hVε : V ≤ ε
  · calc
      ‖J z‖ ≤ V := hJ_sect z (subset_closure hz)
      _ = V ^ ((1 - μz) + μz) := by rw [sub_add_cancel, Real.rpow_one]
      _ = V ^ (1 - μz) * V ^ μz := Real.rpow_add hV_pos _ _
      _ ≤ V ^ (1 - μz) * ε ^ μz :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hV_pos.le hVε hμ_pos.le)
          (Real.rpow_nonneg hV_pos.le _)
  rw [not_le] at hVε
  have hstrict : ∀ ε₁ ∈ Set.Ioo ε V, ‖J z‖ ≤ V ^ (1 - μz) * ε₁ ^ μz := by
    intro ε₁ hε₁
    have hε₁_pos : 0 < ε₁ := hε.trans_lt hε₁.1
    have hlog_pos : 0 < Real.log (V / ε₁) := Real.log_pos ((one_lt_div hε₁_pos).mpr hε₁.2)
    let Kseg : Set ℂ := Complex.ofReal '' Set.Icc 0 L
    have hK_comp : IsCompact Kseg := isCompact_Icc.image Complex.continuous_ofReal
    have h0_mem_K : (0 : ℂ) ∈ Kseg := ⟨0, ⟨le_rfl, hL.le⟩, Complex.ofReal_zero⟩
    have hK_sub_cl : Kseg ⊆ closure sectorS := by
      rintro _ ⟨x, hx, rfl⟩; rw [closure_sectorS_eq]; simp [hx.1]
    -- Open neighborhood `W_open` of `Kseg` avoiding `z` with `‖J‖ < ε₁` on `closure sectorS`.
    have hrel_open : IsOpen ((Subtype.val : closure sectorS → ℂ) ⁻¹'
        {u : ℂ | ‖J u‖ < ε₁ ∧ u ≠ z}) := by
      have hc_sub : Continuous (fun u : closure sectorS ↦ ‖J (u : ℂ)‖) :=
        continuous_norm.comp (hJ_cont.comp_continuous continuous_subtype_val fun u ↦ u.2)
      exact (isOpen_lt hc_sub continuous_const).inter
        (isOpen_ne_fun continuous_subtype_val continuous_const)
    obtain ⟨W_open, hW_open, hW_pre⟩ := isOpen_induced_iff.mp hrel_open
    have hK_sub_W : Kseg ⊆ W_open := by
      intro u hu
      have hu_cl : u ∈ closure sectorS := hK_sub_cl hu
      rcases hu with ⟨x, hx, rfl⟩
      have hmem : (⟨(x : ℂ), hu_cl⟩ : closure sectorS) ∈
          (Subtype.val : closure sectorS → ℂ) ⁻¹' {w : ℂ | ‖J w‖ < ε₁ ∧ w ≠ z} :=
        ⟨(hJ_seg x hx).trans_lt hε₁.1, fun heq ↦ hnotK ⟨x, hx, heq⟩⟩
      rw [← hW_pre] at hmem
      exact hmem
    obtain ⟨δ, hδ_pos, hcthick_sub⟩ := hK_comp.exists_cthickening_subset_open hW_open hK_sub_W
    have hz_not_cthick : z ∉ Metric.cthickening δ Kseg := by
      intro hmem
      have hz_cl : z ∈ closure sectorS := subset_closure hz
      have hpre : (⟨z, hz_cl⟩ : closure sectorS) ∈ Subtype.val ⁻¹' W_open := hcthick_sub hmem
      rw [hW_pre] at hpre
      exact hpre.2 rfl
    have hJ_le_cthick : ∀ u ∈ closure sectorS, u ∈ Metric.cthickening δ Kseg → ‖J u‖ ≤ ε₁ := by
      intro u hu_cl hu_ct
      have hpre : (⟨u, hu_cl⟩ : closure sectorS) ∈ Subtype.val ⁻¹' W_open := hcthick_sub hu_ct
      rw [hW_pre] at hpre
      exact hpre.1.le
    let c_δ : ℝ := 4 / Real.sqrt (min ((δ / L) ^ 4) 1)
    have hc_δ_pos : 0 < c_δ :=
      div_pos (by norm_num) (Real.sqrt_pos.mpr (lt_min (pow_pos (div_pos hδ_pos hL) 4) zero_lt_one))
    have hbound_γ : ∀ γ ∈ Set.Ioo ((2 : ℝ) / 3) 1,
        ‖J z‖ * Real.exp (Real.log (V / ε₁) * (sectorHolomorphicMeasure γ L z).re - Real.log V) ≤
          Real.exp (Real.log (V / ε₁) * (c_δ * (1 - γ))) := by
      intro γ hγ
      let α_γ : ℝ := c_δ * (1 - γ)
      have hα_pos : 0 < α_γ := mul_pos hc_δ_pos (by linarith [hγ.2])
      let R_big : ℝ := max (‖z‖ + 1) (2 * L + L * (1 + (4 / α_γ) ^ 2))
      have hR_gt_z : ‖z‖ < R_big := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hR_gt_2L : 2 * L < R_big := by
        have : 0 < L * (1 + (4 / α_γ) ^ 2) := by positivity
        exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hβ_le_α : 4 / (Real.pi * Real.sqrt ((R_big / L) ^ 2 - 1)) ≤ α_γ := by
        have hquot_ge : 2 + (1 + (4 / α_γ) ^ 2) ≤ R_big / L := by
          rw [le_div_iff₀ hL]
          have hle := le_max_right (‖z‖ + 1) (2 * L + L * (1 + (4 / α_γ) ^ 2))
          linarith
        have hsq_ge : (4 / α_γ) ^ 2 ≤ (R_big / L) ^ 2 - 1 := by
          nlinarith [sq_nonneg (4 / α_γ), hquot_ge]
        have hsqrt_ge : 4 / α_γ ≤ Real.sqrt ((R_big / L) ^ 2 - 1) := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 / α_γ)]
          exact Real.sqrt_le_sqrt hsq_ge
        have hden_ge : 4 / α_γ ≤ Real.pi * Real.sqrt ((R_big / L) ^ 2 - 1) := by
          have hpi_ge1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
          nlinarith [Real.sqrt_nonneg ((R_big / L) ^ 2 - 1)]
        rw [div_le_iff₀ (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by nlinarith [hquot_ge])))]
        have := (div_le_iff₀ hα_pos).mp hden_ge
        linarith
      let U : Set ℂ := (sectorS ∩ Metric.ball 0 R_big) \ Metric.cthickening δ Kseg
      have hU_open : IsOpen U :=
        (isOpen_sectorS.inter Metric.isOpen_ball).sdiff Metric.isClosed_cthickening
      have hU_bdd : Bornology.IsBounded U := Metric.isBounded_ball.subset fun _ hu ↦ hu.1.2
      have hz_mem_U : z ∈ U := ⟨⟨hz, mem_ball_zero_iff.mpr hR_gt_z⟩, hz_not_cthick⟩
      have hcl_U : ∀ u ∈ closure U,
          u ∈ closure sectorS ∧ ‖u‖ ≤ R_big ∧ u ∉ Metric.thickening δ Kseg ∧
            δ ≤ ‖u‖ ∧ u ∉ Kseg := by
        intro u hu
        have hsub_S : U ⊆ sectorS := fun _ hw ↦ hw.1.1
        have hsub_B : U ⊆ Metric.ball 0 R_big := fun _ hw ↦ hw.1.2
        have hsub_T : U ⊆ (Metric.thickening δ Kseg)ᶜ := fun _ hw hth ↦
          hw.2 (Metric.thickening_subset_cthickening δ Kseg hth)
        have hu_sect : u ∈ closure sectorS := closure_mono hsub_S hu
        have hu_ball : u ∈ Metric.closedBall (0 : ℂ) R_big :=
          closure_ball_subset_closedBall (closure_mono hsub_B hu)
        have hu_nthick : u ∉ Metric.thickening δ Kseg :=
          closure_minimal hsub_T Metric.isOpen_thickening.isClosed_compl hu
        have hu_norm_ge : δ ≤ ‖u‖ := by
          by_contra hlt; rw [not_le] at hlt
          exact hu_nthick (Metric.ball_subset_thickening h0_mem_K δ (mem_ball_zero_iff.mpr hlt))
        exact ⟨hu_sect, mem_closedBall_zero_iff.mp hu_ball, hu_nthick, hu_norm_ge,
          fun hk ↦ hu_nthick (Metric.self_subset_thickening hδ_pos Kseg hk)⟩
      have hd_H_cl : ∀ u ∈ closure U,
          DifferentiableAt ℂ (sectorHolomorphicMeasure γ L) u ∧
            (sectorHolomorphicMeasure γ L u).re ∈ Set.Ioo 0 1 := by
        intro u hu
        obtain ⟨hu_sect, _, _, hu_norm_ge, hu_notK⟩ := hcl_U u hu
        have hu_ne : u ≠ 0 := norm_pos_iff.mp (hδ_pos.trans_le hu_norm_ge)
        have hu_re : 0 < u.re := by
          have hu_mem := hu_sect
          rw [closure_sectorS_eq] at hu_mem
          obtain ⟨hre_nn, him_le⟩ := hu_mem
          rcases hre_nn.eq_or_lt with h0 | hpos
          · exfalso
            exact hu_ne (Complex.ext h0.symm (abs_nonpos_iff.mp (him_le.trans h0.symm.le)))
          · exact hpos
        have habs_arg := abs_arg_le_pi_div_four_of_mem_closure_sectorS hu_sect
        have hγ_pos : 0 < γ := by linarith [hγ.1]
        have harg_lt : |4 * γ * u.arg| < Real.pi := by
          rw [abs_mul, abs_mul, abs_of_pos four_pos, abs_of_pos hγ_pos]
          have h1 : 4 * γ * |u.arg| ≤ 4 * γ * (Real.pi / 4) :=
            mul_le_mul_of_nonneg_left habs_arg (by positivity)
          have h2 : γ * Real.pi < 1 * Real.pi := mul_lt_mul_of_pos_right hγ.2 Real.pi_pos
          linarith only [h1, h2]
        exact differentiableAt_sectorHolomorphicMeasure hγ_pos hL hu_re harg_lt hu_notK
      let F : ℂ → ℂ := fun u ↦
        J u * Complex.exp (((Real.log (V / ε₁) : ℝ) : ℂ) * sectorHolomorphicMeasure γ L u -
          (Real.log V : ℂ))
      have hd_F : DiffContOnCl ℂ F U :=
        ⟨(hJ_hol.mono (show U ⊆ sectorS from fun _ hw ↦ hw.1.1)).mul fun u hu ↦
          (((hd_H_cl u (subset_closure hu)).1.const_mul _).sub
            (differentiableAt_const _)).cexp.differentiableWithinAt,
         (hJ_cont.mono (show closure U ⊆ closure sectorS from fun u hu ↦ (hcl_U u hu).1)).mul
          fun u hu ↦ (((hd_H_cl u hu).1.const_mul _).sub
            (differentiableAt_const _)).cexp.continuousAt.continuousWithinAt⟩
      have hnorm_F : ∀ u : ℂ, ‖F u‖ =
          ‖J u‖ * Real.exp (Real.log (V / ε₁) * (sectorHolomorphicMeasure γ L u).re -
            Real.log V) := fun u ↦ by
        dsimp [F]; rw [norm_mul, Complex.norm_exp]; congr 2; simp [Complex.mul_re]
      let C_R : ℝ := Real.exp (Real.log (V / ε₁) * α_γ)
      have hC_ge1 : 1 ≤ C_R := Real.one_le_exp (mul_nonneg hlog_pos.le hα_pos.le)
      have hfront : ∀ u ∈ frontier U, ‖F u‖ ≤ C_R := by
        intro u hu_fr
        have hu_cl : u ∈ closure U := hu_fr.1
        have hu_notU : u ∉ U := by
          have h := hu_fr.2
          rwa [hU_open.interior_eq] at h
        obtain ⟨hu_sect, hu_le_R, _, hu_norm_ge, _⟩ := hcl_U u hu_cl
        obtain ⟨_, hu_re_Ioo⟩ := hd_H_cl u hu_cl
        rw [hnorm_F]
        by_cases hu_ct : u ∈ Metric.cthickening δ Kseg
        · have hJu : ‖J u‖ ≤ ε₁ := hJ_le_cthick u hu_sect hu_ct
          have hexp_eq : ε₁ * Real.exp (Real.log (V / ε₁) *
                (sectorHolomorphicMeasure γ L u).re - Real.log V) =
              Real.exp (-(1 - (sectorHolomorphicMeasure γ L u).re) * Real.log (V / ε₁)) := by
            have h1 : ε₁ = Real.exp (Real.log ε₁) := (Real.exp_log hε₁_pos).symm
            calc
              ε₁ * Real.exp (Real.log (V / ε₁) *
                  (sectorHolomorphicMeasure γ L u).re - Real.log V) =
                  Real.exp (Real.log ε₁) * Real.exp (Real.log (V / ε₁) *
                    (sectorHolomorphicMeasure γ L u).re - Real.log V) :=
                congrArg (· * _) h1
              _ = Real.exp (Real.log ε₁ + (Real.log (V / ε₁) *
                    (sectorHolomorphicMeasure γ L u).re - Real.log V)) :=
                (Real.exp_add _ _).symm
              _ = Real.exp (-(1 - (sectorHolomorphicMeasure γ L u).re) * Real.log (V / ε₁)) := by
                congr 1
                rw [Real.log_div hV_pos.ne' hε₁_pos.ne']
                ring
          have hexp_le1 : Real.exp (-(1 - (sectorHolomorphicMeasure γ L u).re) *
              Real.log (V / ε₁)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sub_pos.mpr hu_re_Ioo.2])
          calc
            ‖J u‖ * Real.exp (Real.log (V / ε₁) * (sectorHolomorphicMeasure γ L u).re -
                Real.log V) ≤
              ε₁ * Real.exp (Real.log (V / ε₁) * (sectorHolomorphicMeasure γ L u).re -
                Real.log V) := mul_le_mul_of_nonneg_right hJu (Real.exp_pos _).le
            _ ≤ 1 := by rw [hexp_eq]; exact hexp_le1
            _ ≤ C_R := hC_ge1
        · have hnot_inter : u ∉ sectorS ∩ Metric.ball 0 R_big := fun hm ↦ hu_notU ⟨hm, hu_ct⟩
          have hJu : ‖J u‖ ≤ V := hJ_sect u hu_sect
          have hH_le_α : (sectorHolomorphicMeasure γ L u).re ≤ α_γ := by
            by_cases hu_in_S : u ∈ sectorS
            · have hu_not_ball : u ∉ Metric.ball 0 R_big := fun hb ↦ hnot_inter ⟨hu_in_S, hb⟩
              have hu_eq_R : ‖u‖ = R_big :=
                le_antisymm hu_le_R (not_lt.mp (mt mem_ball_zero_iff.mpr hu_not_ball))
              exact (sectorHolomorphicMeasure_le_on_outer_sphere hγ hL hR_gt_2L
                hu_sect hu_eq_R).trans hβ_le_α
            · exact sectorHolomorphicMeasure_le_on_ray hγ hL hδ_pos hu_sect hu_in_S hu_norm_ge
          calc
            ‖J u‖ * Real.exp (Real.log (V / ε₁) * (sectorHolomorphicMeasure γ L u).re -
                Real.log V) ≤
              V * Real.exp (Real.log (V / ε₁) * α_γ - Real.log V) := by
              refine mul_le_mul hJu (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hV_pos.le
              nlinarith [hlog_pos, hH_le_α]
            _ = C_R := by
              dsimp [C_R]
              rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log hV_pos]
              field_simp [hV_pos.ne']
      have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hd_F hfront
        (subset_closure hz_mem_U)
      rwa [hnorm_F] at hmax
    -- Pass to the limit along `γSeq m = 1 - 1 / (m + 4) → 1` as `m → ∞`.
    let γSeq : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 4)
    have hγSeq_mem : ∀ m : ℕ, γSeq m ∈ Set.Ioo ((2 : ℝ) / 3) 1 := by
      intro m
      have hm_pos : (0 : ℝ) < (m : ℝ) + 4 := by positivity
      have hm_gt3 : (3 : ℝ) < (m : ℝ) + 4 := by
        have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      have hdiv_lt : 1 / ((m : ℝ) + 4) < 1 / 3 :=
        one_div_lt_one_div_of_lt three_pos hm_gt3
      have hdiv_pos : 0 < 1 / ((m : ℝ) + 4) := one_div_pos.mpr hm_pos
      exact ⟨by dsimp [γSeq]; linarith, by dsimp [γSeq]; linarith⟩
    have ht_γSeq : Tendsto γSeq atTop (𝓝 1) := by
      have ht0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 4)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [γSeq] using tendsto_const_nhds.sub ht0
    have hw1_slit : sectorPowerMap 1 L z ∈ Complex.slitPlane := by
      obtain ⟨_, hlow, hhigh⟩ := mem_sectorS_iff.mp hz
      exact sectorPowerMap_mem_slitPlane zero_lt_one hL
        (mem_sectorS_iff.mp hz).1 (abs_lt.mpr ⟨by linarith, by linarith⟩) hnotK
    obtain ⟨_, hsub1_ne, _, _, _, _, _, _, hq1_slit, _⟩ := cayley_properties_of_slitPlane hw1_slit
    have hc_pow_γ : Continuous (fun γ : ℝ ↦ sectorPowerMap γ L z) := by
      dsimp [sectorPowerMap]
      exact (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).mul
          continuous_const)).sub continuous_const
    have hc_sqrt_γ : ContinuousAt (fun γ : ℝ ↦ sectorSqrtMap γ L z) 1 := by
      unfold sectorSqrtMap
      have hlog_c : ContinuousAt (fun γ : ℝ ↦ Complex.log (sectorPowerMap γ L z)) 1 :=
        ContinuousAt.comp (g := Complex.log) (f := fun γ : ℝ ↦ sectorPowerMap γ L z)
          (Complex.differentiableAt_log hw1_slit).continuousAt hc_pow_γ.continuousAt
      exact Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hlog_c)
    have hc_cay_γ : ContinuousAt (fun γ : ℝ ↦ sectorCayleyMap γ L z) 1 := by
      unfold sectorCayleyMap
      exact (hc_sqrt_γ.add continuousAt_const).div
        (hc_sqrt_γ.sub continuousAt_const) hsub1_ne
    have hc_H_γ : ContinuousAt (fun γ : ℝ ↦ (sectorHolomorphicMeasure γ L z).re) 1 := by
      unfold sectorHolomorphicMeasure
      have hlog_q : ContinuousAt (fun γ : ℝ ↦ Complex.log (sectorCayleyMap γ L z)) 1 :=
        ContinuousAt.comp (g := Complex.log) (f := fun γ : ℝ ↦ sectorCayleyMap γ L z)
          (Complex.differentiableAt_log hq1_slit).continuousAt hc_cay_γ
      exact Complex.continuous_re.continuousAt.comp (continuousAt_const.mul hlog_q)
    have ht_lhs : Tendsto (fun m : ℕ ↦
          ‖J z‖ * Real.exp (Real.log (V / ε₁) *
            (sectorHolomorphicMeasure (γSeq m) L z).re - Real.log V))
        atTop (𝓝 (‖J z‖ * Real.exp (Real.log (V / ε₁) * μz - Real.log V))) := by
      refine Tendsto.const_mul ‖J z‖ ?_
      have hc_inner : ContinuousAt
          (fun γ : ℝ ↦ Real.exp (Real.log (V / ε₁) *
            (sectorHolomorphicMeasure γ L z).re - Real.log V)) 1 :=
        Real.continuous_exp.continuousAt.comp
          ((continuousAt_const.mul hc_H_γ).sub continuousAt_const)
      exact hc_inner.tendsto.comp ht_γSeq
    have ht_rhs : Tendsto (fun m : ℕ ↦ Real.exp (Real.log (V / ε₁) * (c_δ * (1 - γSeq m))))
        atTop (𝓝 1) := by
      have hc0 : Continuous (fun γ : ℝ ↦ Real.exp (Real.log (V / ε₁) * (c_δ * (1 - γ)))) :=
        Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.mul (continuous_const.sub continuous_id)))
      have hval1 : Real.exp (Real.log (V / ε₁) * (c_δ * (1 - (1 : ℝ)))) = 1 := by simp
      have ht1 := hc0.continuousAt.tendsto.comp ht_γSeq
      rw [hval1] at ht1
      exact ht1
    have hlim := le_of_tendsto_of_tendsto ht_lhs ht_rhs
      (Eventually.of_forall fun m ↦ hbound_γ (γSeq m) (hγSeq_mem m))
    have hexp_pos : 0 < Real.exp (Real.log (V / ε₁) * μz - Real.log V) := Real.exp_pos _
    have hinv_eq : (Real.exp (Real.log (V / ε₁) * μz - Real.log V))⁻¹ =
        V ^ (1 - μz) * ε₁ ^ μz := by
      rw [← Real.exp_neg, Real.rpow_def_of_pos hV_pos, Real.rpow_def_of_pos hε₁_pos,
        ← Real.exp_add, Real.log_div hV_pos.ne' hε₁_pos.ne']
      congr 1; ring
    calc
      ‖J z‖ = (‖J z‖ * Real.exp (Real.log (V / ε₁) * μz - Real.log V)) *
          (Real.exp (Real.log (V / ε₁) * μz - Real.log V))⁻¹ := by field_simp [hexp_pos.ne']
      _ ≤ 1 * (Real.exp (Real.log (V / ε₁) * μz - Real.log V))⁻¹ :=
        mul_le_mul_of_nonneg_right hlim (inv_nonneg.mpr hexp_pos.le)
      _ = V ^ (1 - μz) * ε₁ ^ μz := by rw [one_mul, hinv_eq]
  -- Pass `εSeq m = ε + (V - ε) / (m + 2) → ε` as `m → ∞`.
  let εSeq : ℕ → ℝ := fun m ↦ ε + (V - ε) / ((m : ℝ) + 2)
  have hεSeq_mem : ∀ m : ℕ, εSeq m ∈ Set.Ioo ε V := by
    intro m
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hm_gt1 : (1 : ℝ) < (m : ℝ) + 2 := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hpos : 0 < (V - ε) / ((m : ℝ) + 2) := div_pos (by linarith) hm_pos
    have hlt : (V - ε) / ((m : ℝ) + 2) < V - ε :=
      div_lt_self (by linarith) hm_gt1
    exact ⟨by dsimp [εSeq]; linarith, by dsimp [εSeq]; linarith⟩
  have ht_εSeq : Tendsto εSeq atTop (𝓝 ε) := by
    have ht0 : Tendsto (fun m : ℕ ↦ (V - ε) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [εSeq] using tendsto_const_nhds.add ht0
  have ht_rpow : Tendsto (fun m : ℕ ↦ V ^ (1 - μz) * (εSeq m) ^ μz) atTop
      (𝓝 (V ^ (1 - μz) * ε ^ μz)) :=
    Tendsto.const_mul _
      ((Real.continuousAt_rpow_const ε μz (Or.inr hμ_pos.le)).tendsto.comp ht_εSeq)
  exact ge_of_tendsto ht_rpow (Eventually.of_forall fun m ↦ hstrict (εSeq m) (hεSeq_mem m))

/-- Sharp repaired two-constants bound on the real ray $(L, +\infty)$: if $J : \mathbb{C} \to
\mathbb{C}$ is holomorphic on `sectorS`, continuous on `closure sectorS`, bounded by $V \ge 0$ on
`closure sectorS`, and bounded by $\epsilon \ge 0$ on $[0, L]$ ($L > 0$), then for every $s > L$,
$$\|J(s)\| \le V^{1 - \mu(L, s)}\,\epsilon^{\mu(L, s)},$$
where $\mu(L, s) = \mathrm{stabilityExponent}\;L\;s$. -/
theorem sector_two_constants_bound {L V ε : ℝ} (hL : 0 < L)
    (hV : 0 ≤ V) (hε : 0 ≤ ε) {J : ℂ → ℂ}
    (hJ_hol : DifferentiableOn ℂ J sectorS)
    (hJ_cont : ContinuousOn J (closure sectorS))
    (hJ_sect : ∀ z ∈ closure sectorS, ‖J z‖ ≤ V)
    (hJ_seg : ∀ x ∈ Set.Icc 0 L, ‖J (x : ℂ)‖ ≤ ε)
    {s : ℝ} (hs : L < s) :
    ‖J (s : ℂ)‖ ≤ V ^ (1 - stabilityExponent L s) * ε ^ (stabilityExponent L s) := by
  have hs_pos : 0 < s := hL.trans hs
  have hs_mem : (s : ℂ) ∈ sectorS := by
    rw [mem_sectorS_iff_re_im]; simp [hs_pos]
  have hnotK : (s : ℂ) ∉ Complex.ofReal '' Set.Icc 0 L := by
    rintro ⟨x, hx, hxeq⟩
    have hxs : x = s := Complex.ofReal_injective hxeq
    linarith [hx.2]
  rw [stabilityExponent_def]
  exact sector_two_constants_bound_complex hL hV hε hJ_hol hJ_cont hJ_sect hJ_seg hs_mem hnotK

/-- Specialization of `sector_two_constants_bound` when $V \ge 1$: since $1 - \mu(L, s) > 0$,
$V^{1 - \mu(L, s)} \le V$, recovering $\|J(s)\| \le V\,\epsilon^{\mu(L, s)}$. -/
theorem sector_two_constants_bound_of_one_le {L V ε : ℝ} (hL : 0 < L)
    (hV : 1 ≤ V) (hε : 0 ≤ ε) {J : ℂ → ℂ}
    (hJ_hol : DifferentiableOn ℂ J sectorS)
    (hJ_cont : ContinuousOn J (closure sectorS))
    (hJ_sect : ∀ z ∈ closure sectorS, ‖J z‖ ≤ V)
    (hJ_seg : ∀ x ∈ Set.Icc 0 L, ‖J (x : ℂ)‖ ≤ ε)
    {s : ℝ} (hs : L < s) :
    ‖J (s : ℂ)‖ ≤ V * ε ^ (stabilityExponent L s) := by
  have hbase := sector_two_constants_bound hL (zero_le_one.trans hV) hε
    hJ_hol hJ_cont hJ_sect hJ_seg hs
  obtain ⟨_, hμ_lt1⟩ := stabilityExponent_mem_Ioo hL hs
  have hV_pow : V ^ (1 - stabilityExponent L s) ≤ V := by
    conv_rhs => rw [← Real.rpow_one V]
    exact Real.rpow_le_rpow_of_exponent_le hV (by linarith)
  exact hbase.trans (mul_le_mul_of_nonneg_right hV_pow (Real.rpow_nonneg hε _))

/-- Genuine-carrier counterexample to the unnormalized bound $\|J(s)\| \le V\,\epsilon^{\mu(s)}$:
for $L = 1$, $V = \frac{1}{4}$, $\epsilon = \frac{1}{8}$, and $J(z) = \frac{z}{4(z + 1)}$, $J$
satisfies every hypothesis on `sectorS` and $[0, 1]$, yet for EVERY function $\mu : \mathbb{R} \to
\mathbb{R}$ satisfying `IsStabilityExponentBound 1 μ`, the unnormalized bound fails at
$s = \frac{11}{10} > 1$. -/
theorem not_sector_bound_unnormalized :
    ∃ (L V ε : ℝ) (J : ℂ → ℂ),
      0 < L ∧ 0 < V ∧ 0 < ε ∧
      DifferentiableOn ℂ J sectorS ∧
      ContinuousOn J (closure sectorS) ∧
      (∀ z ∈ closure sectorS, ‖J z‖ ≤ V) ∧
      (∀ x ∈ Set.Icc 0 L, ‖J (x : ℂ)‖ ≤ ε) ∧
      ∀ μ : ℝ → ℝ, IsStabilityExponentBound L μ →
        ¬ (∀ s > L, ‖J (s : ℂ)‖ ≤ V * ε ^ (μ s)) := by
  let J : ℂ → ℂ := fun z ↦ z / (4 * (z + 1))
  refine ⟨1, 1 / 4, 1 / 8, J, zero_lt_one, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨hz_re, -⟩ := mem_sectorS_iff_re_im.mp hz
    have hne : (4 : ℂ) * (z + 1) ≠ 0 :=
      mul_ne_zero (by norm_num) fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
    have hd_den : DifferentiableAt ℂ (fun u : ℂ ↦ (4 : ℂ) * (u + 1)) z :=
      (differentiableAt_id.add (differentiableAt_const (1 : ℂ))).const_mul (4 : ℂ)
    exact (differentiableAt_id.div hd_den hne).differentiableWithinAt
  · intro z hz
    have hz_mem := hz
    rw [closure_sectorS_eq] at hz_mem
    obtain ⟨hz_re, -⟩ := hz_mem
    have hne : (4 : ℂ) * (z + 1) ≠ 0 :=
      mul_ne_zero (by norm_num) fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
    exact (continuousAt_id.div
      (continuousAt_const.mul (continuousAt_id.add continuousAt_const)) hne).continuousWithinAt
  · intro z hz
    have hz_mem := hz
    rw [closure_sectorS_eq] at hz_mem
    obtain ⟨hz_re, -⟩ := hz_mem
    dsimp [J]
    rw [norm_div, norm_mul, show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
    have hden_ge : ‖z‖ ≤ ‖z + 1‖ := by
      have hsq : ‖z‖ ^ 2 ≤ ‖z + 1‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
        nlinarith
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    have hzp1_pos : 0 < ‖z + 1‖ := by
      have hre : 1 ≤ (z + 1).re := by simp; linarith
      exact lt_of_lt_of_le zero_lt_one (hre.trans (Complex.re_le_norm _))
    rw [div_le_iff₀ (by positivity)]
    linarith
  · rintro x ⟨hx0, hx1⟩
    dsimp [J]
    have hx_eq : ((x : ℂ) / (4 * ((x : ℂ) + 1))) = ((x / (4 * (x + 1)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hx_eq, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hx0 (by linarith)),
      div_le_iff₀ (by linarith)]
    linarith
  · intro μ hμ hall
    have hs_mem : (11 : ℝ) / 10 ∈ Set.Ioo (1 : ℝ) ((2 : ℝ) ^ ((1 : ℝ) / 4) * 1) := by
      refine ⟨by norm_num, ?_⟩
      rw [mul_one]
      by_contra hge
      rw [not_lt] at hge
      have hpow : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 ≤ ((11 : ℝ) / 10) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hge 4
      have h2 : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
      rw [h2] at hpow
      norm_num at hpow
    have hμ_ge : (1 : ℝ) / 2 ≤ μ (11 / 10) := (isStabilityExponentBound_iff.mp hμ).1 _ hs_mem
    have hval := hall (11 / 10) (by norm_num)
    have hJ_val : ‖J (((11 / 10 : ℝ) : ℂ))‖ = 11 / 84 := by
      dsimp [J]
      have hc : (((11 / 10 : ℝ) : ℂ) / (4 * (((11 / 10 : ℝ) : ℂ) + 1))) =
          (((11 / 84 : ℝ)) : ℂ) := by push_cast; norm_num
      rw [hc, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    rw [hJ_val] at hval
    have hrpow_le : ((1 : ℝ) / 8) ^ (μ (11 / 10)) ≤ ((1 : ℝ) / 8) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hμ_ge
    have hrhs_le : (1 : ℝ) / 4 * ((1 : ℝ) / 8) ^ (μ (11 / 10)) ≤
        (1 : ℝ) / 4 * ((1 : ℝ) / 8) ^ ((1 : ℝ) / 2) := by linarith
    have h11_le : (11 : ℝ) / 84 ≤ (1 : ℝ) / 4 * ((1 : ℝ) / 8) ^ ((1 : ℝ) / 2) :=
      hval.trans hrhs_le
    have hsq_le : ((11 : ℝ) / 84) ^ 2 ≤ ((1 : ℝ) / 4 * ((1 : ℝ) / 8) ^ ((1 : ℝ) / 2)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) h11_le 2
    have hrpow_sq : (((1 : ℝ) / 8) ^ ((1 : ℝ) / 2)) ^ 2 = (1 : ℝ) / 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [mul_pow, hrpow_sq] at hsq_le
    norm_num at hsq_le

end Papers.arxiv_2402_15976
