module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "Minimization of Dirichlet
   energy of j−degree mappings between annuli", arXiv:2405.08902,
   https://arxiv.org/abs/2405.08902v1, DOI: https://doi.org/10.1016/j.na.2024.113671. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2405_08902.RadialHarmonicODE

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Stationary Degree-$j$ Radial Harmonic Mappings and Existence Theorem

This module formalizes the stationary degree-$j$ radial harmonic mapping $g^\circ$ between
concentric annuli $\mathbb{A}(1, r)$ and $\mathbb{A}(1, R)$ in David Kalaj,
*Minimization of Dirichlet energy of $j$-degree mappings between annuli* (`arXiv:2405.08902v1`,
Sections 1.4 and 2).

## Main declarations

* `Papers.arxiv_2405_08902.stationaryHarmonicMap`,
  `Papers.arxiv_2405_08902.stationaryRadialProfile`: the stationary radial harmonic mapping
  $g^\circ(z) = \frac{r^j R - r^{2j}}{1 - r^{2j}} \bar{z}^{-j} +
  \frac{1 - r^j R}{1 - r^{2j}} z^j$ and its radial profile $G(t)$.
* `Papers.arxiv_2405_08902.stationaryHarmonicMap_eq_radialDegreeJMap`,
  `Papers.arxiv_2405_08902.harmonicOnNhd_stationaryHarmonicMap`,
  `Papers.arxiv_2405_08902.stationaryHarmonicMap_conformal`,
  `Papers.arxiv_2405_08902.stationaryHarmonicMap_critical`: polar representation, planar
  harmonicity on $\mathbb{C} \setminus \{0\}$, boundary normalizations, conformal specialization
  ($R = r^j$), and critical Nitsche specialization ($r = r_\circ$).
* `Papers.arxiv_2405_08902.strictMonoOn_stationaryRadialProfile_iff`,
  `Papers.arxiv_2405_08902.strictMonoOn_stationaryRadialProfile_iff_generalNitscheBound`,
Papers.arxiv_2405_08902.forall_mem_Icc_stationaryRadialProfile_deriv_num_iff_generalNitscheBound
  : exact equivalence between radial monotonicity on $[1, r]$, nonnegativity of
  $r^j(R - r^j) + \rho^{2j}(r^j R - 1)$, and the degree-$j$ Nitsche bound.
* `Papers.arxiv_2405_08902.image_stationaryHarmonicMap_openAnnulus`,
  `Papers.arxiv_2405_08902.det_fderiv_stationaryHarmonicMap_pos`,
  `Papers.arxiv_2405_08902.ncard_fiber_stationaryHarmonicMap_openAnnulus`,
  `Papers.arxiv_2405_08902.eqOn_stationaryRadialProfile_of_harmonicOnNhd`,
  `Papers.arxiv_2405_08902.exists_radialDegreeJMap_harmonicOnNhd_iff_generalNitscheBound`:
  annulus surjectivity, positivity of the real Jacobian determinant, exact $j$-to-$1$ fiber
  cardinality, radial profile uniqueness, and the radial harmonic existence equivalence.

## Source correspondence

Corresponds to `arXiv:2405.08902v1` (`DegreeJEnergy.tex`), Sections 1.4 and 2:

* `\label{cini}`, `\label{theoj}` (radial harmonic part):
  `Papers.arxiv_2405_08902.stationaryHarmonicMap`,
  `Papers.arxiv_2405_08902.stationaryRadialProfile`,
  `Papers.arxiv_2405_08902.stationaryHarmonicMap_eq_radialDegreeJMap`,
  `Papers.arxiv_2405_08902.harmonicOnNhd_stationaryHarmonicMap`,
  `Papers.arxiv_2405_08902.strictMonoOn_stationaryRadialProfile_iff`,
  `Papers.arxiv_2405_08902.image_stationaryHarmonicMap_openAnnulus`,
  `Papers.arxiv_2405_08902.det_fderiv_stationaryHarmonicMap_pos`,
  `Papers.arxiv_2405_08902.ncard_fiber_stationaryHarmonicMap_openAnnulus`,
  `Papers.arxiv_2405_08902.eqOn_stationaryRadialProfile_of_harmonicOnNhd`,
  `Papers.arxiv_2405_08902.exists_radialDegreeJMap_harmonicOnNhd_iff_generalNitscheBound`.

## Formalization Notes

* None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2405_08902

open Complex Filter Function InnerProductSpace Metric Real Set
open scoped ComplexConjugate Topology

section StationaryHarmonicMap

/-- The stationary degree-$j$ radial harmonic mapping $g^\circ : \mathbb{C} \to \mathbb{C}$ between
$\mathbb{A}(1, r)$ and $\mathbb{A}(1, R)$:
$g^\circ(z) = \frac{r^j R - r^{2j}}{1 - r^{2j}} \bar{z}^{-j} + \frac{1 - r^j R}{1 - r^{2j}} z^j$. -/
noncomputable def stationaryHarmonicMap (j : ℕ) (r R : ℝ) (z : ℂ) : ℂ :=
  (((r ^ j * R - r ^ (2 * j)) / (1 - r ^ (2 * j)) : ℝ) : ℂ) * (starRingEnd ℂ z) ^ (-(j : ℤ)) +
    (((1 - r ^ j * R) / (1 - r ^ (2 * j)) : ℝ) : ℂ) * z ^ j

/-- Definitional equation for `Papers.arxiv_2405_08902.stationaryHarmonicMap`. -/
theorem stationaryHarmonicMap_def (j : ℕ) (r R : ℝ) :
    stationaryHarmonicMap j r R = fun z ↦
      (((r ^ j * R - r ^ (2 * j)) / (1 - r ^ (2 * j)) : ℝ) : ℂ) * (starRingEnd ℂ z) ^ (-(j : ℤ)) +
        (((1 - r ^ j * R) / (1 - r ^ (2 * j)) : ℝ) : ℂ) * z ^ j := rfl

@[simp, grind =]
theorem stationaryHarmonicMap_apply (j : ℕ) (r R : ℝ) (z : ℂ) :
    stationaryHarmonicMap j r R z =
      (((r ^ j * R - r ^ (2 * j)) / (1 - r ^ (2 * j)) : ℝ) : ℂ) * (starRingEnd ℂ z) ^ (-(j : ℤ)) +
        (((1 - r ^ j * R) / (1 - r ^ (2 * j)) : ℝ) : ℂ) * z ^ j := rfl

/-- The stationary radial profile $G(t) = \frac{r^j R - r^{2j}}{1 - r^{2j}} t^{-j} +
\frac{1 - r^j R}{1 - r^{2j}} t^j$ of `stationaryHarmonicMap`. -/
noncomputable def stationaryRadialProfile (j : ℕ) (r R : ℝ) (t : ℝ) : ℝ :=
  (r ^ j * R - r ^ (2 * j)) / (1 - r ^ (2 * j)) * t ^ (-(j : ℤ)) +
    (1 - r ^ j * R) / (1 - r ^ (2 * j)) * t ^ j

/-- Definitional equation for `Papers.arxiv_2405_08902.stationaryRadialProfile`. -/
theorem stationaryRadialProfile_def (j : ℕ) (r R : ℝ) :
    stationaryRadialProfile j r R = fun t ↦
      (r ^ j * R - r ^ (2 * j)) / (1 - r ^ (2 * j)) * t ^ (-(j : ℤ)) +
        (1 - r ^ j * R) / (1 - r ^ (2 * j)) * t ^ j := rfl

@[simp, grind =]
theorem stationaryRadialProfile_apply (j : ℕ) (r R : ℝ) (t : ℝ) :
    stationaryRadialProfile j r R t =
      (r ^ j * R - r ^ (2 * j)) / (1 - r ^ (2 * j)) * t ^ (-(j : ℤ)) +
        (1 - r ^ j * R) / (1 - r ^ (2 * j)) * t ^ j := rfl

/-- On $\mathbb{C} \setminus \{0\}$, `stationaryHarmonicMap j r R` coincides with the degree-$j$
radial mapping with profile `stationaryRadialProfile j r R`. -/
theorem stationaryHarmonicMap_eq_radialDegreeJMap (j : ℕ) (r R : ℝ) {z : ℂ} (hz : z ≠ 0) :
    stationaryHarmonicMap j r R z = radialDegreeJMap j (stationaryRadialProfile j r R) z := by
  have hn_ne : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hcz : conj z = (‖z‖ : ℂ) ^ 2 / z := by
    have hmul : z * conj z = (‖z‖ : ℂ) ^ 2 := by rw [mul_conj, normSq_eq_norm_sq]; norm_cast
    exact eq_div_of_mul_eq hz (by rw [mul_comm]; exact hmul)
  have hcz_pow : (conj z) ^ (-(j : ℤ)) =
      ((‖z‖ ^ (-(j : ℤ)) : ℝ) : ℂ) * (z / (‖z‖ : ℂ)) ^ (j : ℤ) := by
    rw [hcz, zpow_neg, zpow_natCast, div_pow, inv_div, div_zpow, zpow_natCast,
      ← ofReal_zpow, zpow_neg, zpow_natCast, ← ofReal_pow]
    have hp : ((‖z‖ : ℂ) ^ 2) ^ j = (‖z‖ : ℂ) ^ j * (‖z‖ : ℂ) ^ j := by
      rw [← pow_mul, mul_comm 2 j, mul_two, pow_add]
    rw [ofReal_pow, ofReal_pow, hp]
    simp only [ofReal_inv, ofReal_pow]
    field_simp [hn_ne, pow_ne_zero j hn_ne]
  have hz_pow : z ^ j = ((‖z‖ ^ j : ℝ) : ℂ) * (z / (‖z‖ : ℂ)) ^ (j : ℤ) := by
    rw [zpow_natCast, div_pow, ← ofReal_pow]
    field_simp [pow_ne_zero j hn_ne]
  rw [radialDegreeJMap_of_ne_zero j (stationaryRadialProfile j r R) hz,
    stationaryHarmonicMap_apply, stationaryRadialProfile_apply, hcz_pow, hz_pow, ofReal_add,
    ofReal_mul, ofReal_mul]
  ring

/-- `stationaryHarmonicMap j r R` is harmonic on $\{0\}^c$. -/
theorem harmonicOnNhd_stationaryHarmonicMap (j : ℕ) (r R : ℝ) :
    HarmonicOnNhd (stationaryHarmonicMap j r R) ({0}ᶜ : Set ℂ) := by
  intro z hz
  have hz' : z ≠ 0 := hz
  have h1 : HarmonicAt (fun w : ℂ ↦
      (((r ^ j * R - r ^ (2 * j)) / (1 - r ^ (2 * j)) : ℝ) : ℂ) *
        (conj w) ^ (-(j : ℤ))) z := by
    have ha : HarmonicAt (fun w : ℂ ↦ conj ((conj w) ^ (-(j : ℤ)))) z := by
      have hfn : (fun w : ℂ ↦ conj ((conj w) ^ (-(j : ℤ)))) = fun w : ℂ ↦ w ^ (-(j : ℤ)) := by
        ext w; rw [← map_zpow₀, conj_conj]
      rw [hfn]
      refine ContDiffAt.harmonicAt ?_
      simp only [zpow_neg, zpow_natCast]
      fun_prop (disch := exact pow_ne_zero j hz')
    have hharm_conj : HarmonicAt (fun w : ℂ ↦ (conj w) ^ (-(j : ℤ))) z :=
      (harmonicAt_comp_CLE_iff conjCLE).1 ha
    exact hharm_conj.comp_CLM
      ((ContinuousLinearMap.mul ℂ ℂ
        (((r ^ j * R - r ^ (2 * j)) / (1 - r ^ (2 * j)) : ℝ) : ℂ)).restrictScalars ℝ)
  have h2 : HarmonicAt (fun w : ℂ ↦
      (((1 - r ^ j * R) / (1 - r ^ (2 * j)) : ℝ) : ℂ) * w ^ j) z :=
    ContDiffAt.harmonicAt (by fun_prop)
  exact h1.add h2

/-- `stationaryHarmonicMap j r R` is harmonic on `openAnnulus 1 r`. -/
theorem harmonicOnNhd_stationaryHarmonicMap_openAnnulus (j : ℕ) (r R : ℝ) :
    HarmonicOnNhd (stationaryHarmonicMap j r R) (openAnnulus 1 r) :=
  (harmonicOnNhd_stationaryHarmonicMap j r R).mono fun _ hz ↦
    ne_zero_of_mem_openAnnulus zero_le_one hz

/-- Inner boundary normalization `stationaryRadialProfile j r R 1 = 1` for `0 < j`, `1 < r`. -/
@[grind =]
theorem stationaryRadialProfile_one {j : ℕ} {r R : ℝ} (hj : 0 < j) (hr : 1 < r) :
    stationaryRadialProfile j r R 1 = 1 := by
  have h1r : 1 - r ^ (2 * j) ≠ 0 := by
    have : 1 < r ^ (2 * j) := one_lt_pow₀ hr (by omega)
    linarith
  rw [stationaryRadialProfile_apply, one_zpow, one_pow, mul_one, mul_one]
  field_simp [h1r]; ring

/-- Outer boundary normalization `stationaryRadialProfile j r R r = R` for `0 < j`, `1 < r`. -/
@[grind =]
theorem stationaryRadialProfile_self {j : ℕ} {r R : ℝ} (hj : 0 < j) (hr : 1 < r) :
    stationaryRadialProfile j r R r = R := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hrj : r ^ j ≠ 0 := pow_ne_zero j hr0.ne'
  have h1r : 1 - r ^ (2 * j) ≠ 0 := by
    have : 1 < r ^ (2 * j) := one_lt_pow₀ hr (by omega)
    linarith
  have hr2 : r ^ (2 * j) = r ^ j * r ^ j := by rw [← pow_add, two_mul]
  rw [stationaryRadialProfile_apply, zpow_neg, zpow_natCast]
  field_simp [h1r, hrj]; rw [hr2]; ring

/-- Inner circle norm `‖stationaryHarmonicMap j r R z‖ = 1` for `‖z‖ = 1`. -/
theorem norm_stationaryHarmonicMap_sphere_one {j : ℕ} {r R : ℝ} (hj : 0 < j) (hr : 1 < r)
    {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    ‖stationaryHarmonicMap j r R z‖ = 1 := by
  rw [mem_sphere_zero_iff_norm] at hz
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hnn : 0 ≤ stationaryRadialProfile j r R ‖z‖ := by
    rw [hz, stationaryRadialProfile_one hj hr]; norm_num
  rw [stationaryHarmonicMap_eq_radialDegreeJMap j r R hz_ne,
    norm_radialDegreeJMap_of_nonneg j hz_ne hnn, hz, stationaryRadialProfile_one hj hr]

/-- Outer circle norm `‖stationaryHarmonicMap j r R z‖ = R` for `‖z‖ = r` (`0 ≤ R`). -/
theorem norm_stationaryHarmonicMap_sphere_self {j : ℕ} {r R : ℝ} (hj : 0 < j) (hr : 1 < r)
    (hR : 0 ≤ R) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) r) :
    ‖stationaryHarmonicMap j r R z‖ = R := by
  rw [mem_sphere_zero_iff_norm] at hz
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; linarith)
  have hnn : 0 ≤ stationaryRadialProfile j r R ‖z‖ := by
    rw [hz, stationaryRadialProfile_self hj hr]; exact hR
  rw [stationaryHarmonicMap_eq_radialDegreeJMap j r R hz_ne,
    norm_radialDegreeJMap_of_nonneg j hz_ne hnn, hz, stationaryRadialProfile_self hj hr]

/-- Conformal specialization: when $R = r^j$ and $0 < j$, $1 < r$, `stationaryHarmonicMap j r R`
equals $z \mapsto z^j$. -/
theorem stationaryHarmonicMap_conformal {j : ℕ} {r : ℝ} (hj : 0 < j) (hr : 1 < r) (z : ℂ) :
    stationaryHarmonicMap j r (r ^ j) z = z ^ j := by
  have h1r : 1 - r ^ (2 * j) ≠ 0 := by
    have : 1 < r ^ (2 * j) := one_lt_pow₀ hr (by omega)
    linarith
  have hr2 : r ^ j * r ^ j - r ^ (2 * j) = 0 := by rw [← pow_add, two_mul, sub_self]
  have hrj : 1 - r ^ j * r ^ j = 1 - r ^ (2 * j) := by rw [← pow_add, two_mul]
  rw [stationaryHarmonicMap_apply, hr2, zero_div, ofReal_zero, zero_mul, zero_add,
    hrj, div_self h1r, ofReal_one, one_mul]

/-- Critical Nitsche specialization: when $r = r_\circ(j, R)$, $0 < j$, and $1 < R$,
`stationaryHarmonicMap j r R z = 2⁻¹ * (z ^ j + (conj z) ^ (-(j : ℤ)))`. -/
theorem stationaryHarmonicMap_critical {j : ℕ} {R : ℝ} (hj : 0 < j) (hR : 1 < R) (z : ℂ) :
    stationaryHarmonicMap j (criticalNitscheRadius j R) R z =
      (2 : ℂ)⁻¹ * (z ^ j + (starRingEnd ℂ z) ^ (-(j : ℤ))) := by
  set r₀ := criticalNitscheRadius j R
  have hr₀ : 1 < r₀ := one_lt_criticalNitscheRadius hj hR
  have hspec := criticalNitscheRadius_spec hj hR.le
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀
  have hr₀j_ne : r₀ ^ j ≠ 0 := pow_ne_zero j hr₀_pos.ne'
  have h1r : 1 - r₀ ^ (2 * j) ≠ 0 := by
    have : 1 < r₀ ^ (2 * j) := one_lt_pow₀ hr₀ (by omega)
    linarith
  have hR_eq : r₀ ^ j * R = (1 / 2 : ℝ) * (1 + r₀ ^ (2 * j)) := by
    have hz : r₀ ^ (-(j : ℤ)) = (r₀ ^ j)⁻¹ := by rw [zpow_neg, zpow_natCast]
    rw [hz] at hspec; field_simp [hr₀j_ne] at hspec ⊢; linarith
  have hc1 : (r₀ ^ j * R - r₀ ^ (2 * j)) / (1 - r₀ ^ (2 * j)) = (2 : ℝ)⁻¹ := by
    rw [hR_eq]; field_simp [h1r]; ring
  have hc2 : (1 - r₀ ^ j * R) / (1 - r₀ ^ (2 * j)) = (2 : ℝ)⁻¹ := by
    rw [hR_eq]; field_simp [h1r]; ring
  rw [stationaryHarmonicMap_apply, hc1, hc2]; push_cast; ring

private lemma zpow_neg_sub_one_mul_pow_two_mul {t : ℝ} (ht : t ≠ 0) {j : ℕ} (hj : 0 < j) :
    t ^ (-(j : ℤ) - 1) * t ^ (2 * j) = t ^ (j - 1) := by
  cases j with
  | zero => omega
  | succ n =>
    have hsum : (-((n + 1 : ℕ) : ℤ) - 1) + ((2 * (n + 1) : ℕ) : ℤ) = (n : ℤ) := by omega
    rw [← zpow_natCast t (2 * (n + 1)), ← zpow_add₀ ht, hsum, Nat.add_sub_cancel, zpow_natCast]

private lemma pow_pred_mul_self {t : ℝ} {j : ℕ} (hj : 0 < j) :
    t ^ (j - 1) * t = t ^ j := by
  cases j with
  | zero => omega
  | succ n => simp [pow_succ]

/-- Explicit derivative of `stationaryRadialProfile j r R` for $0 < t$. -/
theorem hasDerivAt_stationaryRadialProfile {j : ℕ} {r R t : ℝ} (ht : 0 < t) :
    HasDerivAt (stationaryRadialProfile j r R)
      ((j : ℝ) * t ^ (-(j : ℤ) - 1) / (r ^ (2 * j) - 1) *
        (r ^ j * (R - r ^ j) + t ^ (2 * j) * (r ^ j * R - 1))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (-(j : ℤ))) ((-(j : ℝ)) * t ^ (-(j : ℤ) - 1)) t := by
    simpa using hasDerivAt_zpow (-(j : ℤ)) t (Or.inl ht.ne')
  have h2 : HasDerivAt (fun s : ℝ ↦ s ^ j) ((j : ℝ) * t ^ (j - 1)) t := by
    simpa using hasDerivAt_pow j t
  have hd := ((h1.const_mul ((r ^ j * R - r ^ (2 * j)) / (1 - r ^ (2 * j)))).add
    (h2.const_mul ((1 - r ^ j * R) / (1 - r ^ (2 * j)))))
  refine hd.congr_deriv ?_
  cases j with
  | zero => simp
  | succ n =>
    by_cases h1r : 1 - r ^ (2 * (n + 1)) = 0
    · have hr2 : r ^ (2 * (n + 1)) = 1 := by linarith
      simp [hr2]
    · have hr2' : r ^ (2 * (n + 1)) - 1 ≠ 0 := fun h ↦ h1r (by linarith)
      have hpow_rel : t ^ (-((n + 1 : ℕ) : ℤ) - 1) * t ^ (2 * (n + 1)) = t ^ (n + 1 - 1) :=
        zpow_neg_sub_one_mul_pow_two_mul ht.ne' (Nat.succ_pos n)
      have h_pow_r : r ^ (2 * (n + 1)) = r ^ (n + 1) * r ^ (n + 1) := by
        rw [two_mul, pow_add]
      have h_neg1 : 1 - r ^ (2 * (n + 1)) = -(r ^ (2 * (n + 1)) - 1) := by ring
      have h_lhs : (r ^ (n + 1) * R - r ^ (2 * (n + 1))) / (1 - r ^ (2 * (n + 1))) *
            (-((n + 1 : ℕ) : ℝ) * t ^ (-((n + 1 : ℕ) : ℤ) - 1)) +
          (1 - r ^ (n + 1) * R) / (1 - r ^ (2 * (n + 1))) *
            (((n + 1 : ℕ) : ℝ) * t ^ (n + 1 - 1)) =
          ((n + 1 : ℕ) : ℝ) / (r ^ (2 * (n + 1)) - 1) *
            ((r ^ (n + 1) * R - r ^ (2 * (n + 1))) * t ^ (-((n + 1 : ℕ) : ℤ) - 1) +
              (r ^ (n + 1) * R - 1) * t ^ (n + 1 - 1)) := by
        rw [h_neg1]; field_simp [hr2']; ring
      have h_rhs : ((n + 1 : ℕ) : ℝ) * t ^ (-((n + 1 : ℕ) : ℤ) - 1) / (r ^ (2 * (n + 1)) - 1) *
            (r ^ (n + 1) * (R - r ^ (n + 1)) + t ^ (2 * (n + 1)) * (r ^ (n + 1) * R - 1)) =
          ((n + 1 : ℕ) : ℝ) / (r ^ (2 * (n + 1)) - 1) *
            ((r ^ (n + 1) * R - r ^ (2 * (n + 1))) * t ^ (-((n + 1 : ℕ) : ℤ) - 1) +
              (r ^ (n + 1) * R - 1) * (t ^ (-((n + 1 : ℕ) : ℤ) - 1) * t ^ (2 * (n + 1)))) := by
        rw [h_pow_r]; ring
      rw [h_lhs, h_rhs, hpow_rel]

/-- Continuity of `stationaryRadialProfile j r R` on $(0, \infty)$. -/
theorem continuousOn_stationaryRadialProfile {j : ℕ} {r R : ℝ} :
    ContinuousOn (stationaryRadialProfile j r R) (Ioi 0) :=
  fun _ ht ↦ (hasDerivAt_stationaryRadialProfile ht).continuousAt.continuousWithinAt

private lemma nitsche_poly_nonneg {j : ℕ} {r R : ℝ} (hr : 1 < r)
    (hnb : generalNitscheBound j r R) :
    0 ≤ r ^ j * (R - r ^ j) + (r ^ j * R - 1) := by
  have hrj_pos : 0 < r ^ j := pow_pos (zero_lt_one.trans hr) j
  rw [generalNitscheBound_iff, zpow_neg, zpow_natCast] at hnb
  field_simp [hrj_pos.ne'] at hnb
  have hpow2 : r ^ (2 * j) = r ^ j * r ^ j := by rw [← pow_add, two_mul]
  linarith

private lemma nitsche_lead_pos {j : ℕ} {r R : ℝ} (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) :
    0 < r ^ j * R - 1 := by
  have hrj_gt : 1 < r ^ j := one_lt_pow₀ hr hj.ne'
  nlinarith

/-- Strict positivity of the derivative of `stationaryRadialProfile j r R` for $1 < t$ under
`generalNitscheBound j r R`. -/
theorem hasDerivAt_stationaryRadialProfile_pos_of_gt_one {j : ℕ} {r R t : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : generalNitscheBound j r R)
    (ht : 1 < t) :
    0 < (j : ℝ) * t ^ (-(j : ℤ) - 1) / (r ^ (2 * j) - 1) *
      (r ^ j * (R - r ^ j) + t ^ (2 * j) * (r ^ j * R - 1)) := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hr2_gt : 1 < r ^ (2 * j) := one_lt_pow₀ hr (by omega)
  have hpref : 0 < (j : ℝ) * t ^ (-(j : ℤ) - 1) / (r ^ (2 * j) - 1) :=
    div_pos (mul_pos (Nat.cast_pos.mpr hj) (zpow_pos ht0 _)) (sub_pos.mpr hr2_gt)
  have h0 := nitsche_poly_nonneg hr hnb
  have hlead := nitsche_lead_pos hj hr hR
  have ht2_gt : 1 < t ^ (2 * j) := one_lt_pow₀ ht (by omega)
  have hquad : 0 < r ^ j * (R - r ^ j) + t ^ (2 * j) * (r ^ j * R - 1) := by nlinarith
  exact mul_pos hpref hquad

/-- Nonnegativity of the derivative of `stationaryRadialProfile j r R` for $1 \le t$ under
`generalNitscheBound j r R`. -/
theorem hasDerivAt_stationaryRadialProfile_nonneg {j : ℕ} {r R t : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : generalNitscheBound j r R)
    (ht : 1 ≤ t) :
    0 ≤ (j : ℝ) * t ^ (-(j : ℤ) - 1) / (r ^ (2 * j) - 1) *
      (r ^ j * (R - r ^ j) + t ^ (2 * j) * (r ^ j * R - 1)) := by
  rcases ht.eq_or_lt with rfl | ht_gt
  · have hr2_gt : 1 < r ^ (2 * j) := one_lt_pow₀ hr (by omega)
    have hpref : 0 ≤ (j : ℝ) * (1 : ℝ) ^ (-(j : ℤ) - 1) / (r ^ (2 * j) - 1) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg j) (zpow_nonneg zero_le_one _))
        (sub_pos.mpr hr2_gt).le
    have hquad : 0 ≤ r ^ j * (R - r ^ j) + (1 : ℝ) ^ (2 * j) * (r ^ j * R - 1) := by
      rw [one_pow, one_mul]; exact nitsche_poly_nonneg hr hnb
    exact mul_nonneg hpref hquad
  · exact (hasDerivAt_stationaryRadialProfile_pos_of_gt_one hj hr hR hnb ht_gt).le

/-- Equivalence between the polynomial positivity condition
$\forall \rho \in [1, r],\, 0 \le r^j(R - r^j) + \rho^{2j}(r^j R - 1)$ and
`generalNitscheBound j r R` (for $0 < j$, $1 < r$, $1 < R$). -/
theorem forall_mem_Icc_stationaryRadialProfile_deriv_num_iff_generalNitscheBound
    {j : ℕ} {r R : ℝ} (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) :
    (∀ ρ ∈ Icc 1 r, 0 ≤ r ^ j * (R - r ^ j) + ρ ^ (2 * j) * (r ^ j * R - 1)) ↔
      generalNitscheBound j r R := by
  have hrj_pos : 0 < r ^ j := pow_pos (zero_lt_one.trans hr) j
  constructor
  · intro h
    have h1 := h 1 ⟨le_rfl, hr.le⟩
    rw [one_pow, one_mul] at h1
    rw [generalNitscheBound_iff, zpow_neg, zpow_natCast]
    field_simp [hrj_pos.ne']
    have hpow2 : r ^ (2 * j) = r ^ j * r ^ j := by rw [← pow_add, two_mul]
    linarith
  · intro hnb ρ hρ
    have h0 := nitsche_poly_nonneg hr hnb
    have hlead := nitsche_lead_pos hj hr hR
    have hρ2 : 1 ≤ ρ ^ (2 * j) := one_le_pow₀ hρ.1
    nlinarith

/-- Equivalence between strict monotonicity of `stationaryRadialProfile j r R` on `[1, r]` and
`generalNitscheBound j r R` (for $0 < j$, $1 < r$, $1 < R$). -/
theorem strictMonoOn_stationaryRadialProfile_iff_generalNitscheBound {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) :
    StrictMonoOn (stationaryRadialProfile j r R) (Icc 1 r) ↔ generalNitscheBound j r R := by
  constructor
  · intro hsm
    have hnonneg : ∀ ρ ∈ Ioo 1 r,
        0 ≤ (j : ℝ) * ρ ^ (-(j : ℤ) - 1) / (r ^ (2 * j) - 1) *
          (r ^ j * (R - r ^ j) + ρ ^ (2 * j) * (r ^ j * R - 1)) := by
      intro ρ hρ
      have hd := hasDerivAt_stationaryRadialProfile (j := j) (r := r) (R := R)
        (zero_lt_one.trans hρ.1)
      have hacc : AccPt ρ (𝓟 (Icc 1 r)) := by
        rw [accPt_iff_frequently_nhdsNE]
        have hmem : Ioo 1 r ∈ 𝓝[≠] ρ := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hρ)
        exact (Filter.eventually_of_mem hmem fun _ hy ↦ Ioo_subset_Icc_self hy).frequently
      exact (hd.hasDerivWithinAt).nonneg_of_monotoneOn hacc hsm.monotoneOn
    let F : ℝ → ℝ := fun ρ ↦
      (j : ℝ) * ρ ^ (-(j : ℤ) - 1) / (r ^ (2 * j) - 1) *
        (r ^ j * (R - r ^ j) + ρ ^ (2 * j) * (r ^ j * R - 1))
    have hlim : 0 ≤ F 1 := by
      have hcont : ContinuousAt F 1 := by
        have hzpow : ContinuousAt (fun ρ : ℝ ↦ ρ ^ (-(j : ℤ) - 1)) 1 :=
          continuousAt_zpow₀ _ _ (Or.inl one_ne_zero)
        have hpow : ContinuousAt (fun ρ : ℝ ↦ ρ ^ (2 * j)) 1 := continuousAt_id.pow _
        exact (((continuousAt_const.mul hzpow).div_const _).mul
          (continuousAt_const.add (hpow.mul continuousAt_const)))
      have h_ev : ∀ᶠ ρ in 𝓝[>] (1 : ℝ), 0 ≤ F ρ := by
        filter_upwards [Ioo_mem_nhdsGT hr] with ρ hρ; exact hnonneg ρ hρ
      exact ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) h_ev
    have hr2_gt : 1 < r ^ (2 * j) := one_lt_pow₀ hr (by omega)
    have hpref_pos : 0 < (j : ℝ) * (1 : ℝ) ^ (-(j : ℤ) - 1) / (r ^ (2 * j) - 1) :=
      div_pos (mul_pos (Nat.cast_pos.mpr hj) (zpow_pos zero_lt_one _)) (sub_pos.mpr hr2_gt)
    have hquad := nonneg_of_mul_nonneg_right hlim hpref_pos
    exact (forall_mem_Icc_stationaryRadialProfile_deriv_num_iff_generalNitscheBound
      hj hr hR).mp (fun ρ hρ ↦ by
        have h1 : 0 ≤ r ^ j * (R - r ^ j) + (r ^ j * R - 1) := by
          simpa only [one_pow, one_mul] using hquad
        have hlead := nitsche_lead_pos hj hr hR
        have hρ2 : 1 ≤ ρ ^ (2 * j) := one_le_pow₀ hρ.1
        nlinarith)
  · intro hnb
    refine strictMonoOn_of_deriv_pos (convex_Icc 1 r)
      (continuousOn_stationaryRadialProfile.mono fun ρ hρ ↦ zero_lt_one.trans_le hρ.1) ?_
    intro ρ hρ
    rw [interior_Icc] at hρ
    rw [(hasDerivAt_stationaryRadialProfile (zero_lt_one.trans hρ.1)).deriv]
    exact hasDerivAt_stationaryRadialProfile_pos_of_gt_one hj hr hR hnb hρ.1

/-- Monotonicity equivalence for `stationaryRadialProfile j r R` on `[1, r]`: for $0 < j$, $1 < r$,
and $1 < R$, `StrictMonoOn (stationaryRadialProfile j r R) (Icc 1 r)` holds if and only if
$\forall \rho \in [1, r],\, 0 \le r^j(R - r^j) + \rho^{2j}(r^j R - 1)$, which is equivalent to
`generalNitscheBound j r R`. -/
theorem strictMonoOn_stationaryRadialProfile_iff {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) :
    StrictMonoOn (stationaryRadialProfile j r R) (Icc 1 r) ↔
      (∀ ρ ∈ Icc 1 r, 0 ≤ r ^ j * (R - r ^ j) + ρ ^ (2 * j) * (r ^ j * R - 1)) ∧
        (StrictMonoOn (stationaryRadialProfile j r R) (Icc 1 r) ↔ generalNitscheBound j r R) := by
  have h1 := strictMonoOn_stationaryRadialProfile_iff_generalNitscheBound hj hr hR
  have h2 := forall_mem_Icc_stationaryRadialProfile_deriv_num_iff_generalNitscheBound hj hr hR
  exact ⟨fun hs ↦ ⟨h2.mpr (h1.mp hs), h1⟩, fun ⟨hp, _⟩ ↦ h1.mpr (h2.mp hp)⟩

/-- Bijectivity of `stationaryRadialProfile j r R` from `[1, r]` onto `[1, R]` under
`generalNitscheBound j r R`. -/
theorem stationaryRadialProfile_bijOn_Icc {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : generalNitscheBound j r R) :
    BijOn (stationaryRadialProfile j r R) (Icc 1 r) (Icc 1 R) := by
  have hsm : StrictMonoOn (stationaryRadialProfile j r R) (Icc 1 r) :=
    (strictMonoOn_stationaryRadialProfile_iff_generalNitscheBound hj hr hR).mpr hnb
  have hcont : ContinuousOn (stationaryRadialProfile j r R) (Icc 1 r) :=
    continuousOn_stationaryRadialProfile.mono fun ρ hρ ↦ zero_lt_one.trans_le hρ.1
  have himg : stationaryRadialProfile j r R '' Icc 1 r = Icc 1 R := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨(stationaryRadialProfile_one hj hr).symm.trans_le
        (hsm.monotoneOn (left_mem_Icc.mpr hr.le) ht ht.1),
        (hsm.monotoneOn ht (right_mem_Icc.mpr hr.le) ht.2).trans_eq
          (stationaryRadialProfile_self hj hr)⟩
    · have h_iv := intermediate_value_Icc hr.le hcont
      rwa [stationaryRadialProfile_one hj hr, stationaryRadialProfile_self hj hr] at h_iv
  exact ⟨fun t ht ↦ himg ▸ mem_image_of_mem _ ht, hsm.injOn, himg ▸ subset_rfl⟩

/-- Bijectivity of `stationaryRadialProfile j r R` from `(1, r)` onto `(1, R)` under
`generalNitscheBound j r R`. -/
theorem stationaryRadialProfile_bijOn_Ioo {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : generalNitscheBound j r R) :
    BijOn (stationaryRadialProfile j r R) (Ioo 1 r) (Ioo 1 R) := by
  have hsm : StrictMonoOn (stationaryRadialProfile j r R) (Icc 1 r) :=
    (strictMonoOn_stationaryRadialProfile_iff_generalNitscheBound hj hr hR).mpr hnb
  have hbij := stationaryRadialProfile_bijOn_Icc hj hr hR hnb
  refine ⟨fun t ht ↦ ?_, hsm.injOn.mono Ioo_subset_Icc_self, fun s hs ↦ ?_⟩
  · exact ⟨(stationaryRadialProfile_one hj hr).symm.trans_lt
      (hsm (left_mem_Icc.mpr hr.le) (Ioo_subset_Icc_self ht) ht.1),
      lt_of_lt_of_eq (hsm (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hr.le) ht.2)
        (stationaryRadialProfile_self hj hr)⟩
  · obtain ⟨t, ht, rfl⟩ := hbij.surjOn (Ioo_subset_Icc_self hs)
    refine ⟨t, ⟨?_, ?_⟩, rfl⟩
    · by_contra hle; push Not at hle
      have hteq : t = 1 := le_antisymm hle ht.1
      subst hteq; rw [stationaryRadialProfile_one hj hr] at hs; exact lt_irrefl 1 hs.1
    · by_contra hge; push Not at hge
      have hteq : t = r := le_antisymm ht.2 hge
      subst hteq; rw [stationaryRadialProfile_self hj hr] at hs; exact lt_irrefl R hs.2

/-- Image of `openAnnulus 1 r` under `stationaryHarmonicMap j r R` under `generalNitscheBound j r R`
is `openAnnulus 1 R`. -/
theorem image_stationaryHarmonicMap_openAnnulus {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : generalNitscheBound j r R) :
    stationaryHarmonicMap j r R '' openAnnulus 1 r = openAnnulus 1 R := by
  have hbij := stationaryRadialProfile_bijOn_Ioo hj hr hR hnb
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz_ne : z ≠ 0 := ne_zero_of_mem_openAnnulus zero_le_one hz
    have hG := hbij.mapsTo (mem_openAnnulus.mp hz)
    rw [mem_openAnnulus, stationaryHarmonicMap_eq_radialDegreeJMap j r R hz_ne,
      norm_radialDegreeJMap_of_nonneg j hz_ne (zero_lt_one.trans hG.1).le]
    exact hG
  · intro hw
    have hw_mem : ‖w‖ ∈ Ioo 1 R := mem_openAnnulus.mp hw
    obtain ⟨t, ht, hGt⟩ := hbij.surjOn hw_mem
    have ht0 : 0 < t := zero_lt_one.trans ht.1
    let θ : ℝ := Complex.arg w / (j : ℝ)
    let z : ℂ := (t : ℂ) * Complex.exp ((θ : ℂ) * I)
    have hz_mem : z ∈ openAnnulus 1 r := by
      rw [mem_openAnnulus, norm_mul, norm_real, Real.norm_of_nonneg ht0.le,
        norm_exp_ofReal_mul_I, mul_one]
      exact ht
    have hz_ne : z ≠ 0 := ne_zero_of_mem_openAnnulus zero_le_one hz_mem
    refine ⟨z, hz_mem, ?_⟩
    rw [stationaryHarmonicMap_eq_radialDegreeJMap j r R hz_ne,
      radialDegreeJMap_polar j (stationaryRadialProfile j r R) ht0 θ, hGt]
    have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
    have hmul : ((j : ℕ) : ℝ) * θ = Complex.arg w := by dsimp [θ]; field_simp [hj_ne]
    change (‖w‖ : ℂ) * Complex.exp ((((j : ℤ) : ℝ) * θ : ℝ) * I) = w
    rw [show (((j : ℤ) : ℝ) * θ) = Complex.arg w from hmul, Complex.norm_mul_exp_arg_mul_I]

/-- Planar Wirtinger derivatives of `stationaryHarmonicMap j r R` at $z \ne 0$. -/
theorem planarWirtinger_stationaryHarmonicMap {j : ℕ} {r R : ℝ} {z : ℂ} (hz : z ≠ 0) :
    planarWirtingerDeriv (stationaryHarmonicMap j r R) z =
      (((1 - r ^ j * R) / (1 - r ^ (2 * j)) : ℝ) : ℂ) * (j : ℂ) * z ^ (j - 1) ∧
    planarWirtingerDerivBar (stationaryHarmonicMap j r R) z =
      (((r ^ j * R - r ^ (2 * j)) / (1 - r ^ (2 * j)) : ℝ) : ℂ) *
        (-(j : ℂ)) * (conj z) ^ (-(j : ℤ) - 1) := by
  set A : ℝ := (r ^ j * R - r ^ (2 * j)) / (1 - r ^ (2 * j))
  set B : ℝ := (1 - r ^ j * R) / (1 - r ^ (2 * j))
  have hcd_hol : DifferentiableAt ℂ (fun w : ℂ ↦ (B : ℂ) * w ^ j) z := by fun_prop
  have hcd_anti : DifferentiableAt ℂ (fun w : ℂ ↦ (A : ℂ) * w ^ (-(j : ℤ))) (conj z) := by
    simp only [zpow_neg, zpow_natCast]
    have hc : (conj z) ^ j ≠ 0 := pow_ne_zero j ((map_ne_zero_iff (starRingEnd ℂ)
      (RingHom.injective _)).mpr hz)
    fun_prop (disch := exact hc)
  have hd_hol : deriv (fun w : ℂ ↦ (B : ℂ) * w ^ j) z = (B : ℂ) * (j : ℂ) * z ^ (j - 1) :=
    ((hasDerivAt_pow j z).const_mul (B : ℂ)).deriv.trans (by ring)
  have hd_anti : deriv (fun w : ℂ ↦ (A : ℂ) * w ^ (-(j : ℤ))) (conj z) =
      (A : ℂ) * (-(j : ℂ)) * (conj z) ^ (-(j : ℤ) - 1) :=
    ((hasDerivAt_zpow (-(j : ℤ)) (conj z) (Or.inl ((map_ne_zero_iff (starRingEnd ℂ)
      (RingHom.injective _)).mpr hz))).const_mul (A : ℂ)).deriv.trans (by push_cast; ring)
  constructor
  · change planarWirtingerDeriv
        (fun w ↦ ((fun w ↦ (A : ℂ) * w ^ (-(j : ℤ))) ∘ conj) w + (B : ℂ) * w ^ j) z = _
    rw [planarWirtingerDeriv_add ((hcd_anti.restrictScalars ℝ).comp z conjCLE.differentiableAt)
      (hcd_hol.restrictScalars ℝ), planarWirtingerDeriv_of_differentiableAt hcd_hol, hd_hol,
      planarWirtingerDeriv_comp (hcd_anti.restrictScalars ℝ) conjCLE.differentiableAt,
      planarWirtingerDeriv_conj, planarWirtingerDerivBar_conj,
      planarWirtingerDerivBar_of_differentiableAt hcd_anti]
    simp only [mul_zero, zero_mul, add_zero, zero_add]
  · change planarWirtingerDerivBar
        (fun w ↦ ((fun w ↦ (A : ℂ) * w ^ (-(j : ℤ))) ∘ conj) w + (B : ℂ) * w ^ j) z = _
    rw [planarWirtingerDerivBar_add ((hcd_anti.restrictScalars ℝ).comp z conjCLE.differentiableAt)
      (hcd_hol.restrictScalars ℝ), planarWirtingerDerivBar_of_differentiableAt hcd_hol, add_zero,
      planarWirtingerDerivBar_comp (hcd_anti.restrictScalars ℝ) conjCLE.differentiableAt,
      planarWirtingerDerivBar_conj, planarWirtingerDeriv_of_differentiableAt hcd_anti,
      planarWirtingerDerivBar_of_differentiableAt hcd_anti, hd_anti]
    simp only [zero_mul, add_zero, mul_one]

private lemma det_fderiv_eq_complexJacobian_local (f : ℂ → ℂ) (z : ℂ) :
    (fderiv ℝ f z).det = complexJacobian f z := by
  change (fderiv ℝ f z).toLinearMap.det = complexJacobian f z
  rw [LinearMap.det_complex]
  simp only [ContinuousLinearMap.coe_coe]
  rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar f z 1,
    fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar f z I,
    complexJacobian_apply, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [map_one, mul_one, conj_I, mul_neg, add_re, add_im, mul_re, mul_im, neg_re, neg_im,
    I_re, I_im, mul_zero]
  ring

/-- Coefficient decomposition of `deriv (stationaryRadialProfile j r R) t` and
`stationaryRadialProfile j r R t / t` for $0 < j$, $1 < r$, $0 < t$. -/
theorem stationary_coeff_deriv_rel {j : ℕ} {r R t : ℝ}
    (hj : 0 < j) (hr : 1 < r) (ht : 0 < t) :
    deriv (stationaryRadialProfile j r R) t =
      (j : ℝ) * ((1 - r ^ j * R) / (1 - r ^ (2 * j)) * t ^ (j - 1) -
        (r ^ j * R - r ^ (2 * j)) / (1 - r ^ (2 * j)) * t ^ (-(j : ℤ) - 1)) ∧
    stationaryRadialProfile j r R t / t =
      (1 - r ^ j * R) / (1 - r ^ (2 * j)) * t ^ (j - 1) +
        (r ^ j * R - r ^ (2 * j)) / (1 - r ^ (2 * j)) * t ^ (-(j : ℤ) - 1) := by
  have h1r : 1 - r ^ (2 * j) ≠ 0 := by
    have : 1 < r ^ (2 * j) := one_lt_pow₀ hr (by omega)
    linarith
  have hpow_rel := zpow_neg_sub_one_mul_pow_two_mul ht.ne' hj
  have hpow_p1 : t ^ (j - 1) * t = t ^ j := pow_pred_mul_self hj
  have hpow_n1 : t ^ (-(j : ℤ) - 1) * t = t ^ (-(j : ℤ)) := by
    rw [sub_eq_add_neg, zpow_add₀ ht.ne', zpow_neg_one, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]
  constructor
  · rw [(hasDerivAt_stationaryRadialProfile (j := j) (r := r) (R := R) ht).deriv]
    have h_neg1 : r ^ (2 * j) - 1 = -(1 - r ^ (2 * j)) := by ring
    have hr2 : r ^ (2 * j) = r ^ j * r ^ j := by rw [← pow_add, two_mul]
    rw [h_neg1]
    field_simp [h1r]
    rw [← hpow_rel]
    linear_combination (-((j : ℝ) * t ^ (-(j : ℤ) - 1))) * hr2
  · rw [stationaryRadialProfile_apply]
    field_simp [ht.ne', h1r]
    rw [← hpow_p1, ← hpow_n1]; ring

/-- Positive Jacobian determinant of `stationaryHarmonicMap j r R` on `openAnnulus 1 r` under
`generalNitscheBound j r R`. -/
theorem det_fderiv_stationaryHarmonicMap_pos {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : generalNitscheBound j r R)
    {z : ℂ} (hz : z ∈ openAnnulus 1 r) :
    0 < (fderiv ℝ (stationaryHarmonicMap j r R) z).det := by
  have hz_ne : z ≠ 0 := ne_zero_of_mem_openAnnulus zero_le_one hz
  have hz_mem : ‖z‖ ∈ Ioo 1 r := mem_openAnnulus.mp hz
  have hn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  set A : ℝ := (r ^ j * R - r ^ (2 * j)) / (1 - r ^ (2 * j))
  set B : ℝ := (1 - r ^ j * R) / (1 - r ^ (2 * j))
  obtain ⟨hp_w, hp_b⟩ := planarWirtinger_stationaryHarmonicMap (j := j) (r := r) (R := R) hz_ne
  rw [det_fderiv_eq_complexJacobian_local, complexJacobian_apply, hp_w, hp_b]
  have hn_w : ‖(B : ℂ) * (j : ℂ) * z ^ (j - 1)‖ = |B| * (j : ℝ) * ‖z‖ ^ (j - 1) := by
    rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, Complex.norm_natCast, norm_pow]
  have hn_b : ‖(A : ℂ) * (-(j : ℂ)) * (conj z) ^ (-(j : ℤ) - 1)‖ =
      |A| * (j : ℝ) * ‖z‖ ^ (-(j : ℤ) - 1) := by
    rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, norm_neg, Complex.norm_natCast,
      norm_zpow, norm_conj]
  rw [hn_w, hn_b]
  obtain ⟨hder_rel, hprof_rel⟩ := stationary_coeff_deriv_rel (R := R) hj hr hn_pos
  have hG_pos : 0 < stationaryRadialProfile j r R ‖z‖ :=
    zero_lt_one.trans ((stationaryRadialProfile_bijOn_Ioo hj hr hR hnb).mapsTo hz_mem).1
  have hsum_pos : 0 < B * ‖z‖ ^ (j - 1) + A * ‖z‖ ^ (-(j : ℤ) - 1) := by
    rw [← hprof_rel]; exact div_pos hG_pos hn_pos
  have hdiff_pos : 0 < B * ‖z‖ ^ (j - 1) - A * ‖z‖ ^ (-(j : ℤ) - 1) := by
    have hderiv := hasDerivAt_stationaryRadialProfile_pos_of_gt_one hj hr hR hnb hz_mem.1
    rw [← (hasDerivAt_stationaryRadialProfile (j := j) (r := r) (R := R) hn_pos).deriv,
      hder_rel] at hderiv
    exact pos_of_mul_pos_right hderiv (Nat.cast_nonneg j)
  have hsq : (|B| * (j : ℝ) * ‖z‖ ^ (j - 1)) ^ 2 -
      (|A| * (j : ℝ) * ‖z‖ ^ (-(j : ℤ) - 1)) ^ 2 =
      (j : ℝ) ^ 2 * ((B * ‖z‖ ^ (j - 1) - A * ‖z‖ ^ (-(j : ℤ) - 1)) *
        (B * ‖z‖ ^ (j - 1) + A * ‖z‖ ^ (-(j : ℤ) - 1))) := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]; ring
  rw [hsq]
  exact mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr hj)) (mul_pos hdiff_pos hsum_pos)

/-- Every point in `openAnnulus 1 R` has exact fiber cardinality $j$ in `openAnnulus 1 r` under
`stationaryHarmonicMap j r R` when `generalNitscheBound j r R` holds ($0 < j$, $1 < r$, $1 < R$). -/
theorem ncard_fiber_stationaryHarmonicMap_openAnnulus {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : generalNitscheBound j r R)
    {w : ℂ} (hw : w ∈ openAnnulus 1 R) :
    (openAnnulus 1 r ∩ stationaryHarmonicMap j r R ⁻¹' {w}).ncard = j := by
  have hbij := stationaryRadialProfile_bijOn_Ioo hj hr hR hnb
  have hw_mem : ‖w‖ ∈ Ioo 1 R := mem_openAnnulus.mp hw
  obtain ⟨t, ht, hGt⟩ := hbij.surjOn hw_mem
  have ht0 : 0 < t := zero_lt_one.trans ht.1
  have hGt_pos : 0 < stationaryRadialProfile j r R t := zero_lt_one.trans (hGt ▸ hw_mem.1)
  have hfib : openAnnulus 1 r ∩ stationaryHarmonicMap j r R ⁻¹' {w} =
      (fun k : Fin j ↦
        (t : ℂ) * Complex.exp (((Complex.arg w + 2 * π * (k : ℝ)) / (j : ℝ) : ℝ) * I)) ''
        Set.univ := by
    ext z
    constructor
    · rintro ⟨hz_ann, hz_eq⟩
      simp only [mem_preimage, mem_singleton_iff] at hz_eq
      have hz_ne : z ≠ 0 := ne_zero_of_mem_openAnnulus zero_le_one hz_ann
      have hz_norm_mem : ‖z‖ ∈ Ioo 1 r := mem_openAnnulus.mp hz_ann
      have hzG_pos : 0 ≤ stationaryRadialProfile j r R ‖z‖ :=
        (zero_lt_one.trans (hbij.mapsTo hz_norm_mem).1).le
      have hnorm_eq : stationaryRadialProfile j r R ‖z‖ = stationaryRadialProfile j r R t := by
        rw [← norm_radialDegreeJMap_of_nonneg j hz_ne hzG_pos,
          ← stationaryHarmonicMap_eq_radialDegreeJMap j r R hz_ne, hz_eq, hGt]
      have htz : ‖z‖ = t := hbij.injOn hz_norm_mem ht hnorm_eq
      have hpolar : z = (t : ℂ) * Complex.exp ((Complex.arg z : ℂ) * I) := by
        rw [← htz, norm_mul_exp_arg_mul_I]
      have hpow : Complex.exp (((j : ℝ) * Complex.arg z : ℝ) * I) =
          Complex.exp ((Complex.arg w : ℂ) * I) := by
        have h1 := radialDegreeJMap_polar j (stationaryRadialProfile j r R) ht0 (Complex.arg z)
        rw [← hpolar, ← stationaryHarmonicMap_eq_radialDegreeJMap j r R hz_ne, hz_eq] at h1
        have hGt_c : (stationaryRadialProfile j r R t : ℂ) ≠ 0 := ofReal_ne_zero.mpr hGt_pos.ne'
        have h2 : (stationaryRadialProfile j r R t : ℂ) *
            Complex.exp (((j : ℝ) * Complex.arg z : ℝ) * I) =
            (stationaryRadialProfile j r R t : ℂ) * Complex.exp ((Complex.arg w : ℂ) * I) := by
          calc
            (stationaryRadialProfile j r R t : ℂ) *
                Complex.exp (((j : ℝ) * Complex.arg z : ℝ) * I)
                = w := by simpa using h1.symm
            _ = (‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * I) :=
                (Complex.norm_mul_exp_arg_mul_I w).symm
            _ = (stationaryRadialProfile j r R t : ℂ) * Complex.exp ((Complex.arg w : ℂ) * I) := by
                rw [hGt]
        exact mul_left_cancel₀ hGt_c h2
      rw [Complex.exp_eq_exp_iff_exists_int] at hpow
      obtain ⟨m, hm⟩ := hpow
      have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
      have hm_real : (j : ℝ) * Complex.arg z = Complex.arg w + (m : ℝ) * (2 * π) := by
        have hI : (((j : ℝ) * Complex.arg z : ℝ) : ℂ) * I =
            ((Complex.arg w + (m : ℝ) * (2 * π) : ℝ) : ℂ) * I := by
          calc
            (((j : ℝ) * Complex.arg z : ℝ) : ℂ) * I
                = (Complex.arg w : ℂ) * I + (m : ℂ) * (2 * π * I) := hm
            _ = ((Complex.arg w + (m : ℝ) * (2 * π) : ℝ) : ℂ) * I := by push_cast; ring
        exact ofReal_inj.mp (mul_right_cancel₀ I_ne_zero hI)
      let kNat : ℕ := (m % (j : ℤ)).toNat
      have hk_nn : 0 ≤ m % (j : ℤ) := Int.emod_nonneg m (by positivity)
      have hk_lt : kNat < j := by
        have hlt := Int.emod_lt_of_pos m (by positivity : (0 : ℤ) < j)
        omega
      let k : Fin j := ⟨kNat, hk_lt⟩
      refine ⟨k, trivial, ?_⟩
      dsimp only
      have hk_eq : (k : ℤ) = m % (j : ℤ) := Int.toNat_of_nonneg hk_nn
      let q : ℤ := m / (j : ℤ)
      have hm_div : m = (j : ℤ) * q + (k : ℤ) := by
        have := Int.mul_ediv_add_emod m (j : ℤ); linarith
      have harg_eq : Complex.arg z =
          (Complex.arg w + 2 * π * (k : ℝ)) / (j : ℝ) + (q : ℝ) * (2 * π) := by
        have hm_r : (m : ℝ) = (j : ℝ) * (q : ℝ) + (k : ℝ) := by exact_mod_cast hm_div
        rw [hm_r] at hm_real
        field_simp [hj_ne]; linarith
      rw [hpolar, harg_eq]
      congr 1
      have harg_c : (((Complex.arg w + 2 * π * (k : ℝ)) / (j : ℝ) + (q : ℝ) * (2 * π) : ℝ) : ℂ) *
            I =
          (((Complex.arg w + 2 * π * (k : ℝ)) / (j : ℝ) : ℝ) : ℂ) * I +
            (q : ℂ) * (2 * π * I) := by
        push_cast; ring
      rw [harg_c, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · rintro ⟨k, -, rfl⟩
      have hz_mem : (t : ℂ) * Complex.exp (((Complex.arg w + 2 * π * (k : ℝ)) / (j : ℝ) : ℝ) * I) ∈
          openAnnulus 1 r := by
        rw [mem_openAnnulus, norm_mul, norm_real, Real.norm_of_nonneg ht0.le,
          norm_exp_ofReal_mul_I, mul_one]
        exact ht
      have hz_ne : (t : ℂ) * Complex.exp (((Complex.arg w + 2 * π * (k : ℝ)) / (j : ℝ) : ℝ) * I) ≠
          0 := ne_zero_of_mem_openAnnulus zero_le_one hz_mem
      refine ⟨hz_mem, ?_⟩
      simp only [mem_preimage, mem_singleton_iff]
      rw [stationaryHarmonicMap_eq_radialDegreeJMap j r R hz_ne,
        radialDegreeJMap_polar j (stationaryRadialProfile j r R) ht0 _]
      have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
      have hmul : (((j : ℤ) : ℝ) * ((Complex.arg w + 2 * π * (k : ℝ)) / (j : ℝ)) : ℝ) =
          Complex.arg w + (k : ℝ) * (2 * π) := by
        have : ((j : ℤ) : ℝ) = (j : ℝ) := rfl
        rw [this]; field_simp [hj_ne]
      rw [hmul]
      have harg_c : ((Complex.arg w + (k : ℝ) * (2 * π) : ℝ) : ℂ) * I =
          (Complex.arg w : ℂ) * I + ((k : ℤ) : ℂ) * (2 * π * I) := by push_cast; ring
      rw [harg_c, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hGt]
      exact Complex.norm_mul_exp_arg_mul_I w
  rw [hfib]
  have hinj : Injective fun k : Fin j ↦
      (t : ℂ) * Complex.exp (((Complex.arg w + 2 * π * (k : ℝ)) / (j : ℝ) : ℝ) * I) := by
    intro k₁ k₂ heq
    have ht_c : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0.ne'
    have hexp := mul_left_cancel₀ ht_c heq
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨m, hm⟩ := hexp
    have hm_r : (Complex.arg w + 2 * π * (k₁ : ℝ)) / (j : ℝ) =
        (Complex.arg w + 2 * π * (k₂ : ℝ)) / (j : ℝ) + (m : ℝ) * (2 * π) := by
      have hI : (((Complex.arg w + 2 * π * (k₁ : ℝ)) / (j : ℝ) : ℝ) : ℂ) * I =
          (((Complex.arg w + 2 * π * (k₂ : ℝ)) / (j : ℝ) + (m : ℝ) * (2 * π) : ℝ) : ℂ) * I := by
        calc
          (((Complex.arg w + 2 * π * (k₁ : ℝ)) / (j : ℝ) : ℝ) : ℂ) * I
              = (((Complex.arg w + 2 * π * (k₂ : ℝ)) / (j : ℝ) : ℝ) : ℂ) * I +
                  (m : ℂ) * (2 * π * I) := hm
          _ = (((Complex.arg w + 2 * π * (k₂ : ℝ)) / (j : ℝ) + (m : ℝ) * (2 * π) : ℝ) : ℂ) * I := by
              push_cast; ring
      exact ofReal_inj.mp (mul_right_cancel₀ I_ne_zero hI)
    have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
    have hdiff : ((k₁ : ℝ) - (k₂ : ℝ)) * (2 * π) = (m : ℝ) * (j : ℝ) * (2 * π) := by
      have : Complex.arg w + 2 * π * (k₁ : ℝ) =
          Complex.arg w + 2 * π * (k₂ : ℝ) + (m : ℝ) * (2 * π) * (j : ℝ) := by
        field_simp [hj_ne] at hm_r; linarith
      linarith
    have hpi : 2 * π ≠ 0 := Real.two_pi_pos.ne'
    have hk_eq : (k₁ : ℝ) - (k₂ : ℝ) = (m : ℝ) * (j : ℝ) := mul_right_cancel₀ hpi hdiff
    have hk_int : (k₁ : ℤ) - (k₂ : ℤ) = m * (j : ℤ) := by exact_mod_cast hk_eq
    have hk1_lt : (k₁ : ℤ) < (j : ℤ) := Int.ofNat_lt.mpr k₁.isLt
    have hk2_lt : (k₂ : ℤ) < (j : ℤ) := Int.ofNat_lt.mpr k₂.isLt
    have hm_zero : m = 0 := by nlinarith
    have hk_val : (k₁ : ℕ) = (k₂ : ℕ) := by
      have : (k₁ : ℤ) = (k₂ : ℤ) := by rw [hm_zero, zero_mul] at hk_int; linarith
      omega
    exact Fin.ext hk_val
  rw [Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]

/-- Uniqueness of the radial profile: if $0 < j$, $1 < r$, $G$ is continuous on $[1, r]$ with
$G(1) = 1$, $G(r) = R$, and `radialDegreeJMap j G` is harmonic on `openAnnulus 1 r`, then
$G$ equals `stationaryRadialProfile j r R` on $[1, r]$. -/
theorem eqOn_stationaryRadialProfile_of_harmonicOnNhd {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) {G : ℝ → ℝ} (hG_cont : ContinuousOn G (Icc 1 r))
    (hG1 : G 1 = 1) (hGr : G r = R)
    (hharm : HarmonicOnNhd (radialDegreeJMap j G) (openAnnulus 1 r)) :
    EqOn G (stationaryRadialProfile j r R) (Icc 1 r) := by
  have hrad_harm : HarmonicOnNhd (fun z : ℂ ↦ (radialDegreeJMap j G z).re) (openAnnulus 1 r) :=
    hharm.comp_CLM Complex.reCLM
  have hG_eq_re : ∀ t ∈ Ioo 1 r, G t = (radialDegreeJMap j G (t : ℂ)).re := fun t ht ↦ by
    have ht0 : 0 < t := zero_lt_one.trans ht.1
    have hpol := radialDegreeJMap_polar j G ht0 0
    simp only [ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hpol
    rw [hpol, mul_re, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, mul_zero, Real.cos_zero, mul_one, Real.sin_zero, mul_zero,
      sub_zero]
  have hG_cd : ContDiffOn ℝ 2 G (Ioo 1 r) := by
    have hre_cd : ContDiffOn ℝ 2 (fun t : ℝ ↦ (radialDegreeJMap j G (t : ℂ)).re) (Ioo 1 r) := by
      have hcd := hrad_harm.contDiffOn
      have hsub : MapsTo (fun t : ℝ ↦ (t : ℂ)) (Ioo 1 r) (openAnnulus 1 r) := fun t ht ↦ by
        rw [mem_openAnnulus, norm_real, Real.norm_of_nonneg (zero_lt_one.trans ht.1).le]
        exact ht
      exact hcd.comp Complex.ofRealCLM.contDiff.contDiffOn hsub
    exact hre_cd.congr hG_eq_re
  have hODE : ∀ t ∈ Ioo 1 r, IsRadialDegreeJODE j G t :=
    (harmonicOnNhd_radialDegreeJMap_iff (j := j) zero_le_one hG_cd).mp hharm
  have hj_ne : (j : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hj.ne'
  obtain ⟨a, b, hab⟩ := exists_eq_radialCoshSinhProfile_of_isRadialDegreeJODE zero_lt_one hr hj_ne
    hG_cd hODE
  have hcont_cs : ContinuousOn (radialCoshSinhProfile j a b) (Icc 1 r) := by
    have hlog : ContinuousOn Real.log (Icc 1 r) :=
      continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr fun t ↦
        (Real.continuousAt_log (zero_lt_one.trans_le t.2.1).ne').comp
          continuous_subtype_val.continuousAt)
    have hc : ContinuousOn (fun t ↦ a * Real.cosh ((j : ℝ) * Real.log t)) (Icc 1 r) :=
      continuousOn_const.mul (Real.continuous_cosh.comp_continuousOn (continuousOn_const.mul hlog))
    have hs : ContinuousOn (fun t ↦ b * Real.sinh ((j : ℝ) * Real.log t)) (Icc 1 r) :=
      continuousOn_const.mul (Real.continuous_sinh.comp_continuousOn (continuousOn_const.mul hlog))
    exact hc.add hs
  have heq_Icc : EqOn G (radialCoshSinhProfile j a b) (Icc 1 r) := by
    have hcl : Icc (1 : ℝ) r ⊆ closure (Ioo 1 r) := by rw [closure_Ioo hr.ne]
    exact Set.EqOn.of_subset_closure hab hG_cont hcont_cs Ioo_subset_Icc_self hcl
  have ha : a = 1 := by
    have h1 := heq_Icc (left_mem_Icc.mpr hr.le)
    rw [hG1, radialCoshSinhProfile_one] at h1; exact h1.symm
  have hr_eq : radialCoshSinhProfile j a b r = R := by
    rw [← hGr]; exact (heq_Icc (right_mem_Icc.mpr hr.le)).symm
  have hr0 : 0 < r := zero_lt_one.trans hr
  have h1r : 1 - r ^ (2 * j) ≠ 0 := by
    have : 1 < r ^ (2 * j) := one_lt_pow₀ hr (by omega)
    linarith
  have hcosh_val : Real.cosh (((j : ℤ) : ℝ) * Real.log r) = (r ^ j + r ^ (-(j : ℤ))) / 2 := by
    change Real.cosh ((j : ℝ) * Real.log r) = _
    rw [Real.cosh_eq, Real.exp_nat_mul, Real.exp_log hr0, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log hr0, zpow_neg, zpow_natCast]
  have hsinh_val : Real.sinh (((j : ℤ) : ℝ) * Real.log r) = (r ^ j - r ^ (-(j : ℤ))) / 2 := by
    change Real.sinh ((j : ℝ) * Real.log r) = _
    rw [Real.sinh_eq, Real.exp_nat_mul, Real.exp_log hr0, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log hr0, zpow_neg, zpow_natCast]
  have hsinh_ne : Real.sinh (((j : ℤ) : ℝ) * Real.log r) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_ne_zero (Int.cast_ne_zero.mpr hj_ne) (Real.log_pos hr).ne')
  have hb : b = (2 * R - (r ^ j + r ^ (-(j : ℤ)))) / (r ^ j - r ^ (-(j : ℤ))) := by
    rw [radialCoshSinhProfile_def, ha, one_mul, hcosh_val, hsinh_val] at hr_eq
    have hden_ne : r ^ j - r ^ (-(j : ℤ)) ≠ 0 := by
      rw [hsinh_val] at hsinh_ne
      exact fun h ↦ hsinh_ne (by rw [h, zero_div])
    field_simp [hden_ne] at hr_eq ⊢; linarith
  intro t ht
  rw [heq_Icc ht, radialCoshSinhProfile_def, ha, one_mul, hb, stationaryRadialProfile_apply]
  have ht0 : 0 < t := zero_lt_one.trans_le ht.1
  have hcosh_t : Real.cosh (((j : ℤ) : ℝ) * Real.log t) = (t ^ j + t ^ (-(j : ℤ))) / 2 := by
    change Real.cosh ((j : ℝ) * Real.log t) = _
    rw [Real.cosh_eq, Real.exp_nat_mul, Real.exp_log ht0, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log ht0, zpow_neg, zpow_natCast]
  have hsinh_t : Real.sinh (((j : ℤ) : ℝ) * Real.log t) = (t ^ j - t ^ (-(j : ℤ))) / 2 := by
    change Real.sinh ((j : ℝ) * Real.log t) = _
    rw [Real.sinh_eq, Real.exp_nat_mul, Real.exp_log ht0, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log ht0, zpow_neg, zpow_natCast]
  rw [hcosh_t, hsinh_t]
  have hr2 : r ^ (2 * j) = r ^ j * r ^ j := by rw [← pow_add, two_mul]
  have hrz : r ^ (-(j : ℤ)) = (r ^ j)⁻¹ := by rw [zpow_neg, zpow_natCast]
  have hden_ne : r ^ j - (r ^ j)⁻¹ ≠ 0 := by
    have : 1 < r ^ j := one_lt_pow₀ hr hj.ne'
    have hinv : (r ^ j)⁻¹ < 1 := inv_lt_one_of_one_lt₀ this
    linarith
  have h1r'' : 1 - r ^ j * r ^ j ≠ 0 := hr2 ▸ h1r
  have hrj_ne : r ^ j ≠ 0 := (pow_pos hr0 j).ne'
  have h_eq_rat :
      (t ^ j + t ^ (-(j : ℤ))) / 2 +
        (2 * R - (r ^ j + (r ^ j)⁻¹)) / (r ^ j - (r ^ j)⁻¹) * ((t ^ j - t ^ (-(j : ℤ))) / 2) =
      (r ^ j * R - r ^ j * r ^ j) / (1 - r ^ j * r ^ j) * t ^ (-(j : ℤ)) +
        (1 - r ^ j * R) / (1 - r ^ j * r ^ j) * t ^ j := by
    generalize r ^ j = s at hrj_ne h1r'' hden_ne ⊢
    generalize t ^ j = u
    generalize t ^ (-(j : ℤ)) = v
    have hs2 : s * s - 1 ≠ 0 := fun h ↦ h1r'' (by linarith)
    have hmul_den : s - s⁻¹ = (s * s - 1) / s := by field_simp [hrj_ne]
    rw [hmul_den, div_div_eq_mul_div, mul_comm _ s]
    have h1 : s * (2 * R - (s + s⁻¹)) = 2 * s * R - s * s - 1 := by
      rw [mul_sub, mul_add, mul_inv_cancel₀ hrj_ne]; ring
    rw [h1]
    have h_l : (u + v) / 2 + (2 * s * R - s * s - 1) / (s * s - 1) * ((u - v) / 2) =
        ((s * s - 1) * (u + v) + (2 * s * R - s * s - 1) * (u - v)) / (2 * (s * s - 1)) := by
      have h2 : 2 * (s * s - 1) ≠ 0 := mul_ne_zero two_ne_zero hs2
      apply eq_div_of_mul_eq h2
      have h_a : (u + v) / 2 * (2 * (s * s - 1)) = (s * s - 1) * (u + v) := by ring
      have h_b : (2 * s * R - s * s - 1) / (s * s - 1) * ((u - v) / 2 * (2 * (s * s - 1))) =
          (2 * s * R - s * s - 1) * (u - v) := by
        rw [show (u - v) / 2 * (2 * (s * s - 1)) = (u - v) * (s * s - 1) by ring,
          mul_left_comm, div_mul_cancel₀ _ hs2, mul_comm]
      rw [add_mul, mul_assoc, h_a, h_b]
    have h_r : (s * R - s * s) / (1 - s * s) * v + (1 - s * R) / (1 - s * s) * u =
        ((s * s - 1) * (u + v) + (2 * s * R - s * s - 1) * (u - v)) / (2 * (s * s - 1)) := by
      have h2 : 2 * (s * s - 1) ≠ 0 := mul_ne_zero two_ne_zero hs2
      apply eq_div_of_mul_eq h2
      have h_neg : (1 - s * s : ℝ) = -(s * s - 1) := by ring
      have h_a : (s * R - s * s) / (1 - s * s) * v * (2 * (s * s - 1)) =
          -(2 * (s * R - s * s) * v) := by
        rw [h_neg, div_neg, neg_mul, neg_mul, mul_right_comm _ v]
        rw [show (s * R - s * s) / (s * s - 1) * (2 * (s * s - 1)) = 2 * (s * R - s * s) by
          rw [mul_left_comm, div_mul_cancel₀ _ hs2, mul_comm]]
      have h_b : (1 - s * R) / (1 - s * s) * u * (2 * (s * s - 1)) =
          -(2 * (1 - s * R) * u) := by
        rw [h_neg, div_neg, neg_mul, neg_mul, mul_right_comm _ u]
        rw [show (1 - s * R) / (s * s - 1) * (2 * (s * s - 1)) = 2 * (1 - s * R) by
          rw [mul_left_comm, div_mul_cancel₀ _ hs2, mul_comm]]
      rw [add_mul, h_a, h_b]; ring
    rw [h_l, h_r]
  rw [hrz, hr2]
  exact h_eq_rat

/-- **Radial Harmonic Existence Theorem** (`\label{theoj}`, part 1): for $0 < j$, $1 < r$, and
$1 < R$, there exists a continuous profile $G$ on $[1, r]$ with $G(1) = 1$, $G(r) = R$, such that
`radialDegreeJMap j G` is harmonic on `openAnnulus 1 r` and maps `openAnnulus 1 r` into
`openAnnulus 1 R` if and only if `generalNitscheBound j r R` holds. -/
theorem exists_radialDegreeJMap_harmonicOnNhd_iff_generalNitscheBound {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) :
    (∃ G : ℝ → ℝ, ContinuousOn G (Icc 1 r) ∧ G 1 = 1 ∧ G r = R ∧
      HarmonicOnNhd (radialDegreeJMap j G) (openAnnulus 1 r) ∧
      MapsTo (radialDegreeJMap j G) (openAnnulus 1 r) (openAnnulus 1 R)) ↔
      generalNitscheBound j r R := by
  constructor
  · rintro ⟨G, hG_cont, hG1, hGr, hharm, hmaps⟩
    have heq := eqOn_stationaryRadialProfile_of_harmonicOnNhd hj hr hG_cont hG1 hGr hharm
    have hG_ge : ∀ t ∈ Ioo 1 r, 1 < stationaryRadialProfile j r R t := fun t ht ↦ by
      have hz_ann : (t : ℂ) ∈ openAnnulus 1 r := by
        rw [mem_openAnnulus, norm_real, Real.norm_of_nonneg (zero_lt_one.trans ht.1).le]; exact ht
      have hmap_mem := (mem_openAnnulus.mp (hmaps hz_ann)).1
      have hpol := radialDegreeJMap_polar j G (zero_lt_one.trans ht.1) 0
      simp only [ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hpol
      rw [hpol, norm_mul, norm_real, Real.norm_eq_abs, norm_exp_ofReal_mul_I, mul_one] at hmap_mem
      have hG_pos : ∀ s ∈ Icc 1 r, 0 < stationaryRadialProfile j r R s := by
        intro s hs
        by_cases hs1 : s = 1
        · rw [hs1, stationaryRadialProfile_one hj hr]; exact one_pos
        · by_cases hsr : s = r
          · rw [hsr, stationaryRadialProfile_self hj hr]; exact zero_lt_one.trans hR
          · have hs_ioo : s ∈ Ioo 1 r :=
              ⟨lt_of_le_of_ne hs.1 (Ne.symm hs1), lt_of_le_of_ne hs.2 hsr⟩
            by_contra hle; push Not at hle
            have hGs_le : G s ≤ 0 := by rwa [heq (Ioo_subset_Icc_self hs_ioo)]
            have h_ivt := intermediate_value_Icc' hs.1 (hG_cont.mono (Icc_subset_Icc_right hs.2))
            obtain ⟨u, hu, hu0⟩ := h_ivt ⟨hGs_le, hG1.symm ▸ zero_le_one⟩
            have hu_ne1 : u ≠ 1 := by intro h; rw [h, hG1] at hu0; norm_num at hu0
            have hu_ne_r : u ≠ r := by
              intro h; have : s = r := le_antisymm hs.2 (h ▸ hu.2); exact hsr this
            have hu_ioo : u ∈ Ioo 1 r :=
              ⟨lt_of_le_of_ne hu.1 (Ne.symm hu_ne1), lt_of_le_of_ne (hu.2.trans hs.2) hu_ne_r⟩
            have hu_ann : (u : ℂ) ∈ openAnnulus 1 r := by
              rw [mem_openAnnulus, norm_real, Real.norm_of_nonneg (zero_lt_one.trans hu_ioo.1).le]
              exact hu_ioo
            have hu_pol := radialDegreeJMap_polar j G (zero_lt_one.trans hu_ioo.1) 0
            simp only [ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hu_pol
            have h1u := (mem_openAnnulus.mp (hmaps hu_ann)).1
            rw [hu_pol, hu0, ofReal_zero, zero_mul, norm_zero] at h1u
            linarith
      have ht_pos := hG_pos t (Ioo_subset_Icc_self ht)
      rw [← heq (Ioo_subset_Icc_self ht)] at ht_pos
      rw [abs_of_pos ht_pos] at hmap_mem
      rwa [← heq (Ioo_subset_Icc_self ht)]
    have h1_val : stationaryRadialProfile j r R 1 = 1 := stationaryRadialProfile_one hj hr
    have hslope_nn : ∀ t ∈ Ioo 1 r, 0 ≤ (t - 1)⁻¹ •
        (stationaryRadialProfile j r R t - stationaryRadialProfile j r R 1) := fun t ht ↦ by
      rw [smul_eq_mul, inv_mul_eq_div, h1_val]
      exact div_nonneg (sub_nonneg.mpr (hG_ge t ht).le) (sub_pos.mpr ht.1).le
    have hd1 :=
      (hasDerivAt_stationaryRadialProfile (j := j) (r := r) (R := R)
        one_pos).tendsto_slope_zero_right
    have hd_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        0 ≤ t⁻¹ • (stationaryRadialProfile j r R (1 + t) - stationaryRadialProfile j r R 1) := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hr)] with t ht
      have ht' : 1 + t ∈ Ioo 1 r := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simpa [add_sub_cancel_left] using hslope_nn (1 + t) ht'
    have hderiv_nn : 0 ≤ (j : ℝ) * (1 : ℝ) ^ (-(j : ℤ) - 1) / (r ^ (2 * j) - 1) *
        (r ^ j * (R - r ^ j) + (1 : ℝ) ^ (2 * j) * (r ^ j * R - 1)) :=
      ge_of_tendsto hd1 hd_ev
    have hr2_gt : 1 < r ^ (2 * j) := one_lt_pow₀ hr (by omega)
    have hpref_pos : 0 < (j : ℝ) * (1 : ℝ) ^ (-(j : ℤ) - 1) / (r ^ (2 * j) - 1) :=
      div_pos (mul_pos (Nat.cast_pos.mpr hj) (zpow_pos zero_lt_one _)) (sub_pos.mpr hr2_gt)
    have hquad := nonneg_of_mul_nonneg_right hderiv_nn hpref_pos
    rw [one_pow, one_mul] at hquad
    have hrj_pos : 0 < r ^ j := pow_pos (zero_lt_one.trans hr) j
    rw [generalNitscheBound_iff, zpow_neg, zpow_natCast]
    field_simp [hrj_pos.ne']
    have hpow2 : r ^ (2 * j) = r ^ j * r ^ j := by rw [← pow_add, two_mul]
    linarith
  · intro hnb
    refine ⟨stationaryRadialProfile j r R,
      continuousOn_stationaryRadialProfile.mono (fun t ht ↦ zero_lt_one.trans_le ht.1),
      stationaryRadialProfile_one hj hr, stationaryRadialProfile_self hj hr, ?_, ?_⟩
    · have hharm_st := harmonicOnNhd_stationaryHarmonicMap_openAnnulus j r R
      intro z hz
      have hev : radialDegreeJMap j (stationaryRadialProfile j r R) =ᶠ[𝓝 z]
          stationaryHarmonicMap j r R := by
        filter_upwards [(isOpen_openAnnulus 1 r).mem_nhds hz] with w hw
        exact (stationaryHarmonicMap_eq_radialDegreeJMap j r R
          (ne_zero_of_mem_openAnnulus zero_le_one hw)).symm
      exact (harmonicAt_congr_nhds hev).2 (hharm_st z hz)
    · intro z hz
      have hz_ne : z ≠ 0 := ne_zero_of_mem_openAnnulus zero_le_one hz
      have hG_mem := (stationaryRadialProfile_bijOn_Ioo hj hr hR hnb).mapsTo (mem_openAnnulus.mp hz)
      rw [mem_openAnnulus, norm_radialDegreeJMap_of_nonneg j hz_ne (zero_lt_one.trans hG_mem.1).le]
      exact hG_mem

end StationaryHarmonicMap

end Papers.arxiv_2405_08902
