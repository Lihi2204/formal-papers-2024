/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raju Biswas, Rajib Mandal, "The Bohr's
   Phenomenon for the class of K-quasiconformal harmonic mappings", arXiv:2411.03352,
   https://arxiv.org/abs/2411.03352v1, DOI: https://doi.org/10.1007/s10473-026-0215-1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.Bohr.Area
public import PaperLib.Analysis.Complex.Bohr.RefinedCoeff
public import PaperLib.Analysis.Complex.Bohr.SchwarzPick
public import PaperLib.Analysis.HarmonicMapping.Basic
public import PaperLib.Analysis.HarmonicMapping.Bloch
public import PaperLib.Analysis.HarmonicMapping.BoundaryDisc
public import PaperLib.Analysis.HarmonicMapping.Colonna
public import PaperLib.Analysis.HarmonicMapping.Elliptic
public import PaperLib.Analysis.HarmonicMapping.PartykaSakan
public import PaperLib.Analysis.HarmonicMapping.Quasiconformal

import PaperLib.Analysis.Complex.BoundarySchwarz.Interior
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue

/-!
# Improved Bohr Inequalities for Sense-Preserving $K$-Quasiconformal Harmonic Mappings

This module formalizes the improved area-augmented Bohr inequality for sense-preserving
$K$-quasiconformal planar harmonic mappings $f = h + \overline{g}$ on the open unit disk
`Metric.ball (0 : ℂ) 1` with bounded analytic part $h$, together with the shared extremal Blaschke
harmonic family:

* **Improved Bohr inequality with the planar subdisk area integral $S_\rho(h)$**:
  for $K$-quasiconformal harmonic mappings $f = h + \overline{g}$ with $\|h\|_\infty \le 1$ and
  $0 \le \rho \le \rho_0(K) = \frac{K + 1}{5 K + 1}$,
  $$\sum_{n=0}^{\infty} \|a_n\| \rho^n + \sum_{n=1}^{\infty} \|b_n\| \rho^n
    + \lambda_0(K) \frac{S_\rho(h)}{\pi} \le 1,$$
  where $\lambda_0(K) = \frac{8 K^2 (3 K + 1)^2}{(5 K + 1)^2 (K + 1)^2}$, together with its
  scale-invariant $H^\infty(B(0, 1))$ form with $M = \|h\|_{H^\infty(B(0, 1))}$ and sharpness of
  the radius $\rho_0(K)$. We also record the strictly larger valid area coefficient
  `Papers.arxiv_2411_03352.strengthenedAreaCoeff K` (recovering the sharp Kayumov–Ponnusamy
  constant $16/9$ at $K = 1$).

## Main declarations

- `Papers.arxiv_2411_03352.blaschkeHarmonicCoanalytic`: extremal co-analytic companion
  $g_{K,a}(z) = \frac{K - 1}{K + 1} (h_a(z) - a)$ of `Complex.blaschkeInvol a`.
- `Papers.arxiv_2411_03352.improvedAreaCoeff`, `Papers.arxiv_2411_03352.kqcBohrRadius`,
  `Papers.arxiv_2411_03352.strengthenedAreaCoeff`,
  `Papers.arxiv_2411_03352.improved_bohr_area_strengthened_le_one`,
  `Papers.arxiv_2411_03352.improved_bohr_area_le_one`,
  `Papers.arxiv_2411_03352.improved_bohr_area_le_supNorm`,
  `Papers.arxiv_2411_03352.exists_improved_bohr_area_gt_one`.

## Source correspondence

In `Biswas-Mandal.tex` (`arXiv:2411.03352v1`):

- `\label{T1}`: `Papers.arxiv_2411_03352.improvedAreaCoeff`,
  `Papers.arxiv_2411_03352.kqcBohrRadius`,
  `Papers.arxiv_2411_03352.improved_bohr_area_le_one`,
  `Papers.arxiv_2411_03352.improved_bohr_area_le_supNorm`,
  `Papers.arxiv_2411_03352.exists_improved_bohr_area_gt_one`.

## Formalization Notes

Two statement discrepancies affect `\label{T1}` in
`Biswas-Mandal.tex`:
1. The unnormalized display omits the factor `‖h‖_∞` in the denominator of `S_ρ(h) / π`, even
   though `S_ρ(h)` scales quadratically in `h` while the other terms scale linearly (the proof
   immediately normalizes to `‖h‖_∞ ≤ 1`). `Papers.arxiv_2411_03352.improved_bohr_area_le_one`
   states the normalized `‖h‖_∞ ≤ 1` theorem and
   `Papers.arxiv_2411_03352.improved_bohr_area_le_supNorm` states the homogeneous scale-invariant
   `H^∞` version with `S_ρ(h) / (π * M)`.
2. The claim that `improvedAreaCoeff K = 8 K^2 (3K + 1)^2 / ((5K + 1)^2 (K + 1)^2)` cannot be
   replaced by a larger value does not hold: for every `K ≥ 1`, `strengthenedAreaCoeff K` is
   strictly larger than `improvedAreaCoeff K` and still satisfies the inequality on
   `[0, kqcBohrRadius K]` (at `K = 1`, `improvedAreaCoeff 1 = 8 / 9`, whereas
   `strengthenedAreaCoeff 1 = 16 / 9`, matching Kayumov–Ponnusamy's sharp bound). Here we prove
   both the strengthened bound (`Papers.arxiv_2411_03352.improved_bohr_area_strengthened_le_one`)
   and sharpness of the radius `kqcBohrRadius K`.
-/

@[expose] public section

namespace Papers.arxiv_2411_03352

open Complex Filter Metric Real Set Topology
open scoped ComplexConjugate

/-! ### 1. Extremal Blaschke harmonic mapping family and shared helpers -/

section BlaschkeHarmonicFamily

/-- The extremal co-analytic companion $g_{K,a}(z) = \frac{K - 1}{K + 1} (h_a(z) - a)$ paired with
the real Blaschke involution `Complex.blaschkeInvol a` in sharpness constructions for
$K$-quasiconformal harmonic Bohr inequalities. -/
noncomputable def blaschkeHarmonicCoanalytic (K a : ℝ) (z : ℂ) : ℂ :=
  ((beltramiEccentricity K : ℝ) : ℂ) * (blaschkeInvol a z - (a : ℂ))

/-- Definitional expansion of `Papers.arxiv_2411_03352.blaschkeHarmonicCoanalytic`. -/
theorem blaschkeHarmonicCoanalytic_def (K a : ℝ) :
    blaschkeHarmonicCoanalytic K a =
      fun z : ℂ ↦ ((beltramiEccentricity K : ℝ) : ℂ) * (blaschkeInvol a z - (a : ℂ)) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2411_03352.blaschkeHarmonicCoanalytic`. -/
@[simp, grind =]
theorem blaschkeHarmonicCoanalytic_apply (K a : ℝ) (z : ℂ) :
    blaschkeHarmonicCoanalytic K a z =
      ((beltramiEccentricity K : ℝ) : ℂ) * (blaschkeInvol a z - (a : ℂ)) := rfl

/-- `Papers.arxiv_2411_03352.blaschkeHarmonicCoanalytic K a` vanishes at the origin. -/
theorem blaschkeHarmonicCoanalytic_zero (K a : ℝ) : blaschkeHarmonicCoanalytic K a 0 = 0 := by
  simp [blaschkeHarmonicCoanalytic_apply]

/-- For $|a| < 1$, `Papers.arxiv_2411_03352.blaschkeHarmonicCoanalytic K a` is holomorphic on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_blaschkeHarmonicCoanalytic (K : ℝ) {a : ℝ} (ha : |a| < 1) :
    DifferentiableOn ℂ (blaschkeHarmonicCoanalytic K a) (ball (0 : ℂ) 1) :=
  ((differentiableOn_blaschkeInvol ha).sub (differentiableOn_const _)).const_mul _

/-- Exact derivative of `Papers.arxiv_2411_03352.blaschkeHarmonicCoanalytic K a` on `Metric.ball
(0 : ℂ) 1`. -/
theorem deriv_blaschkeHarmonicCoanalytic (K : ℝ) {a : ℝ} (ha : |a| < 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (blaschkeHarmonicCoanalytic K a) z =
      ((beltramiEccentricity K : ℝ) : ℂ) * deriv (blaschkeInvol a) z := by
  have hhd := (differentiableOn_blaschkeInvol ha).differentiableAt (isOpen_ball.mem_nhds hz)
  have h1 : HasDerivAt (fun w : ℂ ↦ blaschkeInvol a w - (a : ℂ)) (deriv (blaschkeInvol a) z) z := by
    simpa using hhd.hasDerivAt.sub_const (a : ℂ)
  exact (h1.const_mul ((beltramiEccentricity K : ℝ) : ℂ)).deriv

/-- Positive-order Taylor coefficients of `Papers.arxiv_2411_03352.blaschkeHarmonicCoanalytic K
a`:
`taylorCoeffZero (blaschkeHarmonicCoanalytic K a) (n + 1) =
  beltramiEccentricity K * taylorCoeffZero (blaschkeInvol a) (n + 1)`. -/
theorem taylorCoeffZero_blaschkeHarmonicCoanalytic_succ (K : ℝ) {a : ℝ} (ha : |a| < 1) (n : ℕ) :
    taylorCoeffZero (blaschkeHarmonicCoanalytic K a) (n + 1) =
      ((beltramiEccentricity K : ℝ) : ℂ) * taylorCoeffZero (blaschkeInvol a) (n + 1) := by
  have hfun : blaschkeHarmonicCoanalytic K a =
      (fun z : ℂ ↦ ((beltramiEccentricity K : ℝ) : ℂ) * blaschkeInvol a z) -
        fun _ : ℂ ↦ ((beltramiEccentricity K : ℝ) : ℂ) * (a : ℂ) := by
    ext z; simp [blaschkeHarmonicCoanalytic_apply, mul_sub]
  rw [hfun, taylorCoeffZero_sub ((differentiableOn_blaschkeInvol ha).const_mul _)
    (differentiableOn_const _), taylorCoeffZero_const_mul,
    taylorCoeffZero_const_of_ne_zero _ (Nat.succ_ne_zero n), sub_zero]

/-- For `1 ≤ K` and `|a| < 1`, the harmonic mapping
`z ↦ blaschkeInvol a z + conj (blaschkeHarmonicCoanalytic K a z)` is sense-preserving and
`K`-quasiconformal on `Metric.ball (0 : ℂ) 1`. -/
theorem isKQuasiconformalHarmonicOn_blaschkeHarmonic {K a : ℝ} (hK : 1 ≤ K) (ha : |a| < 1) :
    IsKQuasiconformalHarmonicOn K
      (fun z ↦ blaschkeInvol a z + conj (blaschkeHarmonicCoanalytic K a z)) (ball (0 : ℂ) 1) := by
  refine isKQuasiconformalHarmonicOn_add_conj_of_deriv_ne_zero
    ((differentiableOn_blaschkeInvol ha).analyticOnNhd isOpen_ball)
    ((differentiableOn_blaschkeHarmonicCoanalytic K ha).analyticOnNhd isOpen_ball) hK ?_ ?_
  · intro z hz
    have hnorm := norm_deriv_blaschkeInvol_eq_schwarzPick ha hz
    have hhz : ‖blaschkeInvol a z‖ < 1 := mem_ball_zero_iff.mp (mapsTo_ball_blaschkeInvol ha hz)
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hpos : 0 < (1 - ‖blaschkeInvol a z‖ ^ 2) / (1 - ‖z‖ ^ 2) :=
      div_pos (by nlinarith [norm_nonneg (blaschkeInvol a z)]) (by nlinarith [norm_nonneg z])
    exact norm_pos_iff.mp (hnorm ▸ hpos)
  · intro z hz
    rw [deriv_blaschkeHarmonicCoanalytic K ha hz, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (isBeltramiCoeff_beltramiEccentricity hK).nonneg]

/-- Exact sum of the positive-order Taylor-coefficient moduli of `Complex.blaschkeInvol a`
weighted by `ρ ^ n` (`n ≥ m`). -/
lemma tsum_norm_taylorCoeffZero_blaschkeInvol_shift {a ρ : ℝ}
    (m : ℕ) (hm : 1 ≤ m) (ha0 : 0 ≤ a) (ha1 : a < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑' n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) (n + m)‖ * ρ ^ (n + m) =
      (1 - a ^ 2) * a ^ (m - 1) * ρ ^ m / (1 - a * ρ) := by
  have haρ0 : 0 ≤ a * ρ := mul_nonneg ha0 hρ0
  have haρ1 : a * ρ < 1 := by nlinarith
  have hterm : ∀ n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) (n + m)‖ * ρ ^ (n + m) =
      ((1 - a ^ 2) * a ^ (m - 1) * ρ ^ m) * (a * ρ) ^ n := fun n ↦ by
    rw [taylorCoeffZero_blaschkeInvol a (by omega), norm_neg, norm_mul, norm_pow,
      Complex.norm_of_nonneg ha0,
      show (1 : ℂ) - (a : ℂ) ^ 2 = ((1 - a ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg (by nlinarith : 0 ≤ 1 - a ^ 2),
      show n + m - 1 = n + (m - 1) by omega, pow_add, pow_add, mul_pow]
    ring
  simp_rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one haρ0 haρ1, div_eq_mul_inv]

private lemma tsum_norm_taylorCoeffZero_blaschkeInvol {a ρ : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑' n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) n‖ * ρ ^ n =
      a + (1 - a ^ 2) * ρ / (1 - a * ρ) := by
  have hha : |a| < 1 := abs_lt.mpr ⟨by linarith, ha1⟩
  rw [(summable_norm_taylorCoeffZero_mul_pow_of_nonneg (differentiableOn_blaschkeInvol hha) hρ0
    hρ1).tsum_eq_zero_add, pow_zero, mul_one, taylorCoeffZero_zero, blaschkeInvol_zero_right,
    Complex.norm_of_nonneg ha0,
    tsum_norm_taylorCoeffZero_blaschkeInvol_shift 1 le_rfl ha0 ha1 hρ0 hρ1]
  simp

/-- Exact sum of the positive-order Taylor-coefficient moduli of
`Papers.arxiv_2411_03352.blaschkeHarmonicCoanalytic K a` weighted by `ρ ^ (n + 1)`. -/
lemma tsum_norm_taylorCoeffZero_blaschkeHarmonicCoanalytic_succ {K a ρ : ℝ}
    (hK : 1 ≤ K) (ha0 : 0 ≤ a) (ha1 : a < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑' n : ℕ, ‖taylorCoeffZero (blaschkeHarmonicCoanalytic K a) (n + 1)‖ * ρ ^ (n + 1) =
      beltramiEccentricity K * ((1 - a ^ 2) * ρ / (1 - a * ρ)) := by
  have ha : |a| < 1 := abs_lt.mpr ⟨by linarith, ha1⟩
  have hk_nn : 0 ≤ beltramiEccentricity K := (isBeltramiCoeff_beltramiEccentricity hK).nonneg
  have hterm : ∀ n : ℕ,
      ‖taylorCoeffZero (blaschkeHarmonicCoanalytic K a) (n + 1)‖ * ρ ^ (n + 1) =
        beltramiEccentricity K * (‖taylorCoeffZero (blaschkeInvol a) (n + 1)‖ * ρ ^ (n + 1)) :=
    fun n ↦ by
      rw [taylorCoeffZero_blaschkeHarmonicCoanalytic_succ K ha, norm_mul,
        Complex.norm_of_nonneg hk_nn, mul_assoc]
  simp_rw [hterm, tsum_mul_left,
    tsum_norm_taylorCoeffZero_blaschkeInvol_shift 1 le_rfl ha0 ha1 hρ0 hρ1]
  simp

private lemma eventually_mem_Ioo_zero_one_nhdsWithin :
    ∀ᶠ a in 𝓝[<] (1 : ℝ), a ∈ Ioo (0 : ℝ) 1 :=
  mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Ioi 0, isOpen_Ioi.mem_nhds zero_lt_one, fun _ hx ↦ ⟨hx.1, hx.2⟩⟩

end BlaschkeHarmonicFamily

/-! ### 2. Improved Bohr inequality with the planar area integral $S_\rho(h)$ -/

section ImprovedAreaBohr

/-- The area coefficient
$\lambda_0(K) = \frac{8 K^2 (3 K + 1)^2}{(5 K + 1)^2 (K + 1)^2}$
in the improved $K$-quasiconformal harmonic Bohr inequality with $S_\rho(h) / \pi$. -/
noncomputable def improvedAreaCoeff (K : ℝ) : ℝ :=
  8 * K ^ 2 * (3 * K + 1) ^ 2 / ((5 * K + 1) ^ 2 * (K + 1) ^ 2)

/-- Function-level unfolding of `Papers.arxiv_2411_03352.improvedAreaCoeff`. -/
theorem improvedAreaCoeff_def :
    improvedAreaCoeff =
      fun K : ℝ ↦ 8 * K ^ 2 * (3 * K + 1) ^ 2 / ((5 * K + 1) ^ 2 * (K + 1) ^ 2) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2411_03352.improvedAreaCoeff`. -/
@[simp, grind =]
theorem improvedAreaCoeff_apply (K : ℝ) :
    improvedAreaCoeff K =
      8 * K ^ 2 * (3 * K + 1) ^ 2 / ((5 * K + 1) ^ 2 * (K + 1) ^ 2) := rfl

/-- The sharp Bohr radius $\rho_0(K) = \frac{K + 1}{5 K + 1}$ for sense-preserving
$K$-quasiconformal harmonic mappings with bounded analytic part. -/
noncomputable def kqcBohrRadius (K : ℝ) : ℝ := (K + 1) / (5 * K + 1)

/-- Function-level unfolding of `Papers.arxiv_2411_03352.kqcBohrRadius`. -/
theorem kqcBohrRadius_def : kqcBohrRadius = fun K : ℝ ↦ (K + 1) / (5 * K + 1) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2411_03352.kqcBohrRadius`. -/
@[simp, grind =]
theorem kqcBohrRadius_apply (K : ℝ) : kqcBohrRadius K = (K + 1) / (5 * K + 1) := rfl

/-- Strictly larger valid area coefficient
$\lambda_*(K) = \frac{8 K^2 (3 K + 1)^2}{(5 K + 1)^2 (K + 1)^2}
  + \frac{2 (3 K + 1)^2}{(5 K + 1)^2}$
that still satisfies the improved $K$-quasiconformal harmonic Bohr inequality on
$[0, \rho_0(K)]$, recovering Kayumov–Ponnusamy's sharp constant $16 / 9$ at $K = 1$. -/
noncomputable def strengthenedAreaCoeff (K : ℝ) : ℝ :=
  8 * K ^ 2 * (3 * K + 1) ^ 2 / ((5 * K + 1) ^ 2 * (K + 1) ^ 2) +
    2 * (3 * K + 1) ^ 2 / (5 * K + 1) ^ 2

/-- Function-level unfolding of `Papers.arxiv_2411_03352.strengthenedAreaCoeff`. -/
theorem strengthenedAreaCoeff_def :
    strengthenedAreaCoeff = fun K : ℝ ↦
      8 * K ^ 2 * (3 * K + 1) ^ 2 / ((5 * K + 1) ^ 2 * (K + 1) ^ 2) +
        2 * (3 * K + 1) ^ 2 / (5 * K + 1) ^ 2 := rfl

/-- Pointwise evaluation of `Papers.arxiv_2411_03352.strengthenedAreaCoeff`. -/
@[simp, grind =]
theorem strengthenedAreaCoeff_apply (K : ℝ) :
    strengthenedAreaCoeff K =
      8 * K ^ 2 * (3 * K + 1) ^ 2 / ((5 * K + 1) ^ 2 * (K + 1) ^ 2) +
        2 * (3 * K + 1) ^ 2 / (5 * K + 1) ^ 2 := rfl

/-- `kqcBohrRadius K` is strictly positive for `1 ≤ K`. -/
theorem kqcBohrRadius_pos {K : ℝ} (hK : 1 ≤ K) : 0 < kqcBohrRadius K :=
  div_pos (by linarith) (by linarith)

/-- `kqcBohrRadius K < 1` for `1 ≤ K`. -/
theorem kqcBohrRadius_lt_one {K : ℝ} (hK : 1 ≤ K) : kqcBohrRadius K < 1 := by
  rw [kqcBohrRadius_apply, div_lt_one (by linarith)]; linarith

/-- `improvedAreaCoeff K` is strictly positive for `1 ≤ K`. -/
theorem improvedAreaCoeff_pos {K : ℝ} (hK : 1 ≤ K) : 0 < improvedAreaCoeff K := by
  rw [improvedAreaCoeff_apply]; positivity

/-- For every `1 ≤ K`, `improvedAreaCoeff K < strengthenedAreaCoeff K`. -/
theorem improvedAreaCoeff_lt_strengthenedAreaCoeff {K : ℝ} (hK : 1 ≤ K) :
    improvedAreaCoeff K < strengthenedAreaCoeff K := by
  rw [improvedAreaCoeff_apply, strengthenedAreaCoeff_apply]
  have : 0 < 2 * (3 * K + 1) ^ 2 / (5 * K + 1) ^ 2 := by positivity
  linarith

/-- At `K = 1`, `strengthenedAreaCoeff 1 = 16 / 9` (the sharp Kayumov–Ponnusamy constant). -/
theorem strengthenedAreaCoeff_one : strengthenedAreaCoeff 1 = 16 / 9 := by
  rw [strengthenedAreaCoeff_apply]; norm_num

private lemma strengthened_area_scalar_le_one {K a : ℝ} (hK : 1 ≤ K) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    let ρ₀ := kqcBohrRadius K
    a + (1 + beltramiEccentricity K) * (1 - a ^ 2) * (ρ₀ / (1 - ρ₀)) +
      (strengthenedAreaCoeff K * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2) ^ 2) -
        (1 / 2 + ρ₀ / (1 - ρ₀)) * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2))) * (1 - a ^ 2) ^ 2 ≤ 1 := by
  intro ρ₀
  have h1pK : (K + 1 : ℝ) ≠ 0 := by linarith
  have h5K1 : (5 * K + 1 : ℝ) ≠ 0 := by linarith
  have h3K1 : (3 * K + 1 : ℝ) ≠ 0 := by linarith
  have hK0 : (K : ℝ) ≠ 0 := by linarith
  have h1mρ₀ : 1 - ρ₀ = 4 * K / (5 * K + 1) := by
    dsimp only [ρ₀, kqcBohrRadius]; field_simp [h5K1]; ring
  have h1mρ₀2 : 1 - ρ₀ ^ 2 = 8 * K * (3 * K + 1) / (5 * K + 1) ^ 2 := by
    dsimp only [ρ₀, kqcBohrRadius]; field_simp [h5K1]; ring
  have hterm1 : (1 + beltramiEccentricity K) * (ρ₀ / (1 - ρ₀)) = 1 / 2 := by
    rw [beltramiEccentricity_def, h1mρ₀]; dsimp only [ρ₀, kqcBohrRadius]
    field_simp [h1pK, h5K1, hK0]; ring
  have hterm2 :
      strengthenedAreaCoeff K * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2) ^ 2) -
        (1 / 2 + ρ₀ / (1 - ρ₀)) * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2)) = 1 / 8 := by
    rw [h1mρ₀, h1mρ₀2]; dsimp only [strengthenedAreaCoeff, ρ₀, kqcBohrRadius]
    field_simp [h1pK, h5K1, h3K1, hK0]; ring
  have hrew : a + (1 + beltramiEccentricity K) * (1 - a ^ 2) * (ρ₀ / (1 - ρ₀)) +
      (strengthenedAreaCoeff K * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2) ^ 2) -
        (1 / 2 + ρ₀ / (1 - ρ₀)) * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2))) * (1 - a ^ 2) ^ 2 =
      a + (1 - a ^ 2) * ((1 + beltramiEccentricity K) * (ρ₀ / (1 - ρ₀))) +
      (strengthenedAreaCoeff K * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2) ^ 2) -
        (1 / 2 + ρ₀ / (1 - ρ₀)) * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2))) * (1 - a ^ 2) ^ 2 := by ring
  rw [hrew, hterm1, hterm2]
  have hfact : 1 - (a + (1 - a ^ 2) * (1 / 2) + (1 / 8) * (1 - a ^ 2) ^ 2) =
      (1 - a) ^ 2 * (3 - 2 * a - a ^ 2) / 8 := by ring
  have hnn : 0 ≤ (1 - a) ^ 2 * (3 - 2 * a - a ^ 2) / 8 := by
    have : 0 ≤ 3 - 2 * a - a ^ 2 := by nlinarith
    positivity
  linarith

private lemma subdiskAreaIntegral_div_pi_mono {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 ≤ ρ₁) (hle : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ < 1) :
    subdiskAreaIntegral h ρ₁ / Real.pi ≤ subdiskAreaIntegral h ρ₂ / Real.pi :=
  hasSum_le (fun n ↦ by gcongr) (hasSum_subdiskAreaIntegral_div_pi hh hρ₁ (hle.trans_lt hρ₂))
    (hasSum_subdiskAreaIntegral_div_pi hh (hρ₁.trans hle) hρ₂)

private lemma tsum_norm_taylorCoeffZero_mono {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 ≤ ρ₁) (hle : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ < 1) :
    ∑' n : ℕ, ‖taylorCoeffZero f n‖ * ρ₁ ^ n ≤ ∑' n : ℕ, ‖taylorCoeffZero f n‖ * ρ₂ ^ n :=
  (summable_norm_taylorCoeffZero_mul_pow_of_nonneg hf hρ₁ (hle.trans_lt hρ₂)).tsum_le_tsum
    (fun n ↦ by gcongr) (summable_norm_taylorCoeffZero_mul_pow_of_nonneg hf (hρ₁.trans hle) hρ₂)

private lemma tsum_norm_taylorCoeffZero_succ_mono {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 ≤ ρ₁) (hle : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ < 1) :
    ∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ * ρ₁ ^ (n + 1) ≤
      ∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ * ρ₂ ^ (n + 1) :=
  ((summable_norm_taylorCoeffZero_mul_pow_of_nonneg hf hρ₁ (hle.trans_lt hρ₂)).comp_injective
    (add_left_injective 1)).tsum_le_tsum (fun n ↦ by gcongr)
    ((summable_norm_taylorCoeffZero_mul_pow_of_nonneg hf (hρ₁.trans hle) hρ₂).comp_injective
      (add_left_injective 1))

/-- Strengthened normalized improved Bohr inequality with the planar area integral $S_\rho(h)$:
holds with the strictly larger coefficient `Papers.arxiv_2411_03352.strengthenedAreaCoeff K` on
`[0, Papers.arxiv_2411_03352.kqcBohrRadius K]` (recovering Kayumov–Ponnusamy's sharp constant `16
/ 9` at
`K = 1`). -/
theorem improved_bohr_area_strengthened_le_one {K : ℝ} {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ kqcBohrRadius K) :
    (∑' n : ℕ, ‖taylorCoeffZero h n‖ * ρ ^ n) +
      (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ ^ (n + 1)) +
      strengthenedAreaCoeff K * (subdiskAreaIntegral h ρ / Real.pi) ≤ 1 := by
  have hK : 1 ≤ K := hqc.one_le
  set ρ₀ : ℝ := kqcBohrRadius K
  have hρ₀_pos : 0 < ρ₀ := kqcBohrRadius_pos hK
  have hρ₀_lt : ρ₀ < 1 := kqcBohrRadius_lt_one hK
  have hstr_nn : 0 ≤ strengthenedAreaCoeff K :=
    (improvedAreaCoeff_pos hK).le.trans (improvedAreaCoeff_lt_strengthenedAreaCoeff hK).le
  have hmono_lhs :
      (∑' n : ℕ, ‖taylorCoeffZero h n‖ * ρ ^ n) +
        (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ ^ (n + 1)) +
        strengthenedAreaCoeff K * (subdiskAreaIntegral h ρ / Real.pi) ≤
      (∑' n : ℕ, ‖taylorCoeffZero h n‖ * ρ₀ ^ n) +
        (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ₀ ^ (n + 1)) +
        strengthenedAreaCoeff K * (subdiskAreaIntegral h ρ₀ / Real.pi) := by
    have h1 := tsum_norm_taylorCoeffZero_mono hh hρ0 hρ hρ₀_lt
    have h2 := tsum_norm_taylorCoeffZero_succ_mono hg hρ0 hρ hρ₀_lt
    have h3 := mul_le_mul_of_nonneg_left (subdiskAreaIntegral_div_pi_mono hh hρ0 hρ hρ₀_lt) hstr_nn
    linarith
  refine hmono_lhs.trans ?_
  have hk_nn : 0 ≤ beltramiEccentricity K := (isBeltramiCoeff_beltramiEccentricity hK).nonneg
  have ha0 : 0 ≤ ‖h 0‖ := norm_nonneg _
  have ha1 : ‖h 0‖ ≤ 1 := mem_closedBall_zero_iff.mp (hmaps (mem_ball_self one_pos))
  set B : ℝ := 1 / 2 + ρ₀ / (1 - ρ₀)
  have href := refined_bohr_tail_one_le hh hmaps hρ₀_pos.le hρ₀_lt
  have hB_le : B ≤ 1 / (1 + ‖h 0‖) + ρ₀ / (1 - ρ₀) :=
    add_le_add_left (one_div_le_one_div_of_le (by linarith) (by linarith)) _
  have hhs_area := hasSum_subdiskAreaIntegral_div_pi hh hρ₀_pos.le hρ₀_lt
  have hsumm_sq :
      Summable (fun n : ℕ ↦ ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ₀ ^ (2 * (n + 1))) :=
    hhs_area.summable.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
      have h1n : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hnn : 0 ≤ ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ₀ ^ (2 * (n + 1)) := by positivity
      nlinarith
  have hB_le_lam : B ≤ strengthenedAreaCoeff K := by
    have h1pK : (K + 1 : ℝ) ≠ 0 := by linarith
    have h5K1 : (5 * K + 1 : ℝ) ≠ 0 := by linarith
    have h4K : (4 * K : ℝ) ≠ 0 := by linarith
    have hB_val : B = (3 * K + 1) / (4 * K) := by
      dsimp only [B, ρ₀, kqcBohrRadius]
      rw [show 1 - (K + 1) / (5 * K + 1) = 4 * K / (5 * K + 1) by field_simp [h5K1]; ring]
      field_simp [h5K1, h4K]; ring
    have hdiff : strengthenedAreaCoeff K - B =
        (3 * K + 1) * (95 * K ^ 4 + 28 * K ^ 3 - 6 * K ^ 2 - 4 * K - 1) /
          (4 * K * (5 * K + 1) ^ 2 * (K + 1) ^ 2) := by
      rw [hB_val]; dsimp only [strengthenedAreaCoeff]; field_simp [h1pK, h5K1, h4K]; ring
    have hnum : 0 ≤ 95 * K ^ 4 + 28 * K ^ 3 - 6 * K ^ 2 - 4 * K - 1 := by nlinarith
    have hnn : 0 ≤ (3 * K + 1) * (95 * K ^ 4 + 28 * K ^ 3 - 6 * K ^ 2 - 4 * K - 1) /
        (4 * K * (5 * K + 1) ^ 2 * (K + 1) ^ 2) := div_nonneg (by positivity) (by positivity)
    linarith
  have hrem_area :
      strengthenedAreaCoeff K * (subdiskAreaIntegral h ρ₀ / Real.pi) -
        B * (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ₀ ^ (2 * (n + 1))) ≤
      (strengthenedAreaCoeff K * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2) ^ 2) -
        B * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2))) * (1 - ‖h 0‖ ^ 2) ^ 2 := by
    have hhs_B := hsumm_sq.hasSum.mul_left B
    have hhs_S := hhs_area.mul_left (strengthenedAreaCoeff K)
    rw [← hhs_S.tsum_eq, ← hhs_B.tsum_eq, ← hhs_S.summable.tsum_sub hhs_B.summable]
    have hρ2_lt : ρ₀ ^ 2 < 1 := by nlinarith
    have hρ2_norm : ‖ρ₀ ^ 2‖ < 1 := by rwa [Real.norm_of_nonneg (sq_nonneg ρ₀)]
    have h1ρ2 : 1 - ρ₀ ^ 2 ≠ 0 := by nlinarith
    have hsum_n : HasSum (fun n : ℕ ↦ (n + 1 : ℝ) * (ρ₀ ^ 2) ^ n) ((1 - ρ₀ ^ 2) ^ 2)⁻¹ := by
      have hval : ρ₀ ^ 2 / (1 - ρ₀ ^ 2) ^ 2 + (1 - ρ₀ ^ 2)⁻¹ = ((1 - ρ₀ ^ 2) ^ 2)⁻¹ := by
        field_simp [h1ρ2]; ring
      rw [← hval]
      exact ((hasSum_coe_mul_geometric_of_norm_lt_one hρ2_norm).add
        (hasSum_geometric_of_lt_one (sq_nonneg ρ₀) hρ2_lt)).congr_fun fun n ↦ by ring
    have hsum_1 : HasSum (fun n : ℕ ↦ (ρ₀ ^ 2) ^ n) (1 - ρ₀ ^ 2)⁻¹ :=
      hasSum_geometric_of_lt_one (sq_nonneg ρ₀) hρ2_lt
    have hhs_rhs :
        HasSum (fun n : ℕ ↦ (strengthenedAreaCoeff K * (n + 1 : ℝ) - B) *
            ((1 - ‖h 0‖ ^ 2) ^ 2 * ρ₀ ^ (2 * (n + 1))))
          ((strengthenedAreaCoeff K * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2) ^ 2) -
            B * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2))) * (1 - ‖h 0‖ ^ 2) ^ 2) := by
      have hA := hsum_n.mul_left (strengthenedAreaCoeff K * (ρ₀ ^ 2 * (1 - ‖h 0‖ ^ 2) ^ 2))
      have hC := hsum_1.mul_left (B * (ρ₀ ^ 2 * (1 - ‖h 0‖ ^ 2) ^ 2))
      refine (hA.sub hC).congr_fun (fun n ↦ ?_) |>.trans_eq ?_
      · rw [show ρ₀ ^ (2 * (n + 1)) = ρ₀ ^ 2 * (ρ₀ ^ 2) ^ n by rw [pow_mul, pow_succ']]; ring
      · field_simp [h1ρ2]
    rw [← hhs_rhs.tsum_eq]
    refine (hhs_S.sub hhs_B).summable.tsum_le_tsum (fun n ↦ ?_) hhs_rhs.summable
    have hcoeff_le : ‖taylorCoeffZero h (n + 1)‖ ^ 2 ≤ (1 - ‖h 0‖ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (norm_taylorCoeffZero_le_one_sub_norm_sq hh hmaps (Nat.succ_pos n)) 2
    have hwt_nn : 0 ≤ strengthenedAreaCoeff K * (n + 1 : ℝ) - B := by
      have : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    rw [show strengthenedAreaCoeff K * ((n + 1 : ℝ) * ‖taylorCoeffZero h (n + 1)‖ ^ 2 *
        ρ₀ ^ (2 * (n + 1))) - B * (‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ₀ ^ (2 * (n + 1))) =
      (strengthenedAreaCoeff K * (n + 1 : ℝ) - B) *
        (‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ₀ ^ (2 * (n + 1))) by ring]
    gcongr
  have hsum_h :
      (∑' n : ℕ, ‖taylorCoeffZero h n‖ * ρ₀ ^ n) +
        B * (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ₀ ^ (2 * (n + 1))) ≤
        ‖h 0‖ + (1 - ‖h 0‖ ^ 2) * (ρ₀ / (1 - ρ₀)) := by
    rw [(summable_norm_taylorCoeffZero_mul_pow_of_nonneg hh hρ₀_pos.le hρ₀_lt).tsum_eq_zero_add,
      pow_zero, mul_one, taylorCoeffZero_zero]
    have hmul := mul_le_mul_of_nonneg_right hB_le (tsum_nonneg fun _ ↦ by positivity :
      0 ≤ ∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ₀ ^ (2 * (n + 1)))
    linarith [show (1 - ‖h 0‖ ^ 2) * ρ₀ / (1 - ρ₀) = (1 - ‖h 0‖ ^ 2) * (ρ₀ / (1 - ρ₀)) by ring]
  have hsum_g := tsum_norm_taylorCoeffZero_mul_pow_le_of_norm_deriv_le hh hmaps hg hk_nn
    ((isKQuasiconformalHarmonicOn_add_conj_iff (hh.analyticOnNhd isOpen_ball)
      (hg.analyticOnNhd isOpen_ball)).mp hqc).2.2 hρ₀_pos.le hρ₀_lt
  have hcomb :
      (∑' n : ℕ, ‖taylorCoeffZero h n‖ * ρ₀ ^ n) +
        (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ₀ ^ (n + 1)) +
        strengthenedAreaCoeff K * (subdiskAreaIntegral h ρ₀ / Real.pi) ≤
      ‖h 0‖ + (1 + beltramiEccentricity K) * (1 - ‖h 0‖ ^ 2) * (ρ₀ / (1 - ρ₀)) +
        (strengthenedAreaCoeff K * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2) ^ 2) -
          B * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2))) * (1 - ‖h 0‖ ^ 2) ^ 2 := by
    linarith
  exact hcomb.trans (strengthened_area_scalar_le_one hK ha0 ha1)

/-- **Normalized improved Bohr inequality with the planar subdisk area integral $S_\rho(h)$**:
if $f = h + \overline{g}$ is a sense-preserving $K$-quasiconformal harmonic mapping on
`Metric.ball (0 : ℂ) 1` with $h$ mapping `Metric.ball (0 : ℂ) 1` into `Metric.closedBall (0 : ℂ) 1`,
then for every $0 \le \rho \le \frac{K + 1}{5 K + 1}$,
$$\sum_{n=0}^{\infty} \|a_n\| \rho^n + \sum_{n=1}^{\infty} \|b_n\| \rho^n
  + \frac{8 K^2 (3 K + 1)^2}{(5 K + 1)^2 (K + 1)^2} \frac{S_\rho(h)}{\pi} \le 1.$$ -/
theorem improved_bohr_area_le_one {K : ℝ} {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ kqcBohrRadius K) :
    (∑' n : ℕ, ‖taylorCoeffZero h n‖ * ρ ^ n) +
      (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ ^ (n + 1)) +
      improvedAreaCoeff K * (subdiskAreaIntegral h ρ / Real.pi) ≤ 1 := by
  have hle := (improvedAreaCoeff_lt_strengthenedAreaCoeff hqc.one_le).le
  have harea_nn : 0 ≤ subdiskAreaIntegral h ρ / Real.pi :=
    div_nonneg (subdiskAreaIntegral_nonneg h ρ) Real.pi_pos.le
  have := mul_le_mul_of_nonneg_right hle harea_nn
  linarith [improved_bohr_area_strengthened_le_one hh hg hqc hmaps hρ0 hρ]

/-- **Scale-invariant $H^\infty(B(0, 1))$ improved Bohr inequality with $S_\rho(h)$**:
if $f = h + \overline{g}$ is a sense-preserving $K$-quasiconformal harmonic mapping on
`Metric.ball (0 : ℂ) 1` with $h \in H^\infty(B(0, 1))$ and $M = \|h\|_{H^\infty(B(0, 1))}$, then
for every $0 \le \rho \le \frac{K + 1}{5 K + 1}$,
$$\sum_{n=0}^{\infty} \|a_n\| \rho^n + \sum_{n=1}^{\infty} \|b_n\| \rho^n
  + \frac{8 K^2 (3 K + 1)^2}{(5 K + 1)^2 (K + 1)^2} \frac{S_\rho(h)}{\pi M} \le M.$$ -/
theorem improved_bohr_area_le_supNorm {K : ℝ} {h g : ℂ → ℂ}
    (hh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) h) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ kqcBohrRadius K) :
    (∑' n : ℕ, ‖taylorCoeffZero h n‖ * ρ ^ n) +
      (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ ^ (n + 1)) +
      improvedAreaCoeff K *
        (subdiskAreaIntegral h ρ / (Real.pi * BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h)) ≤
      BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h := by
  set M : ℝ := BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h
  have hM_nn : 0 ≤ M := BoundedHolomorphicAlg.supNorm_nonneg (ball (0 : ℂ) 1) h
  have hqc_orig := (isKQuasiconformalHarmonicOn_add_conj_iff
    (hh.differentiableOn.analyticOnNhd isOpen_ball) (hg.analyticOnNhd isOpen_ball)).mp hqc
  have hM_pos : 0 < M := by
    rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
    · exfalso
      have hnhds : h =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (0 : ℂ) :=
        (hh.eqOn_zero_of_supNorm_ball_eq_zero hM0.symm).eventuallyEq_of_mem
          (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      have hsp := hqc_orig.2.1 0 (mem_ball_self one_pos)
      rw [hnhds.deriv_eq, deriv_const, norm_zero] at hsp
      linarith [norm_nonneg (deriv g 0)]
    · exact hMpos
  let h₁ : ℂ → ℂ := fun z ↦ h z / (M : ℂ)
  let g₁ : ℂ → ℂ := fun z ↦ g z / (M : ℂ)
  have hh₁ : DifferentiableOn ℂ h₁ (ball (0 : ℂ) 1) := hh.differentiableOn_div_supNorm
  have hg₁ : DifferentiableOn ℂ g₁ (ball (0 : ℂ) 1) := hg.div_const (M : ℂ)
  have hqc₁ : IsKQuasiconformalHarmonicOn K (fun z ↦ h₁ z + conj (g₁ z)) (ball (0 : ℂ) 1) := by
    rw [isKQuasiconformalHarmonicOn_add_conj_iff (hh₁.analyticOnNhd isOpen_ball)
      (hg₁.analyticOnNhd isOpen_ball)]
    refine ⟨hqc_orig.1, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [show deriv h₁ z = deriv h z / (M : ℂ) from deriv_div_const (M : ℂ),
        show deriv g₁ z = deriv g z / (M : ℂ) from deriv_div_const (M : ℂ),
        norm_div, norm_div, Complex.norm_of_nonneg hM_nn]
      exact div_lt_div_of_pos_right (hqc_orig.2.1 z hz) hM_pos
    · rw [show deriv h₁ z = deriv h z / (M : ℂ) from deriv_div_const (M : ℂ),
        show deriv g₁ z = deriv g z / (M : ℂ) from deriv_div_const (M : ℂ),
        norm_div, norm_div, Complex.norm_of_nonneg hM_nn, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hqc_orig.2.2 z hz) hM_nn
  have hmul := mul_le_mul_of_nonneg_left
    (improved_bohr_area_le_one hh₁ hg₁ hqc₁ hh.mapsTo_closedBall_div_supNorm hρ0 hρ) hM_nn
  have hsum_h₁ :
      M * ∑' n : ℕ, ‖taylorCoeffZero h₁ n‖ * ρ ^ n = ∑' n : ℕ, ‖taylorCoeffZero h n‖ * ρ ^ n := by
    rw [← tsum_mul_left]; congr 1 with n; dsimp only [h₁]
    rw [taylorCoeffZero_div_const, norm_div, Complex.norm_of_nonneg hM_nn]; field_simp [hM_pos.ne']
  have hsum_g₁ :
      M * ∑' n : ℕ, ‖taylorCoeffZero g₁ (n + 1)‖ * ρ ^ (n + 1) =
        ∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ ^ (n + 1) := by
    rw [← tsum_mul_left]; congr 1 with n; dsimp only [g₁]
    rw [taylorCoeffZero_div_const, norm_div, Complex.norm_of_nonneg hM_nn]; field_simp [hM_pos.ne']
  have harea₁ : M * (improvedAreaCoeff K * (subdiskAreaIntegral h₁ ρ / Real.pi)) =
      improvedAreaCoeff K * (subdiskAreaIntegral h ρ / (Real.pi * M)) := by
    dsimp only [h₁]; rw [subdiskAreaIntegral_div_const, Complex.norm_of_nonneg hM_nn]
    field_simp [hM_pos.ne', Real.pi_pos.ne']
  calc
    (∑' n : ℕ, ‖taylorCoeffZero h n‖ * ρ ^ n) +
        (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ ^ (n + 1)) +
        improvedAreaCoeff K * (subdiskAreaIntegral h ρ / (Real.pi * M))
        = M * ((∑' n : ℕ, ‖taylorCoeffZero h₁ n‖ * ρ ^ n) +
            (∑' n : ℕ, ‖taylorCoeffZero g₁ (n + 1)‖ * ρ ^ (n + 1)) +
            improvedAreaCoeff K * (subdiskAreaIntegral h₁ ρ / Real.pi)) := by
          rw [mul_add, mul_add, hsum_h₁, hsum_g₁, harea₁]
    _ ≤ M := by simpa using hmul

/-- **Sharpness of the Bohr radius `Papers.arxiv_2411_03352.kqcBohrRadius K = (K + 1) / (5 K +
1)`**:
for every `K ≥ 1` and `ρ ∈ Ioo (kqcBohrRadius K) 1`, there exist holomorphic `h, g` on
`Metric.ball (0 : ℂ) 1` with `IsKQuasiconformalHarmonicOn K (h + conj g) (ball 0 1)`,
`MapsTo h (ball 0 1) (closedBall 0 1)`, `BoundedHolomorphicAlg.supNorm (ball 0 1) h = 1`, and
`g 0 = 0`, whose improved Bohr–area sum strictly exceeds `1`. -/
theorem exists_improved_bohr_area_gt_one {K ρ : ℝ} (hK : 1 ≤ K)
    (hρ : ρ ∈ Ioo (kqcBohrRadius K) 1) :
    ∃ h g : ℂ → ℂ,
      DifferentiableOn ℂ h (ball (0 : ℂ) 1) ∧ DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ∧
      MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧
      BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h = 1 ∧ g 0 = 0 ∧
      1 < (∑' n : ℕ, ‖taylorCoeffZero h n‖ * ρ ^ n) +
        (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ ^ (n + 1)) +
        improvedAreaCoeff K * (subdiskAreaIntegral h ρ / Real.pi) := by
  have hρ_pos : 0 < ρ := (kqcBohrRadius_pos hK).trans hρ.1
  have hlim_val : 0 < (1 + beltramiEccentricity K) * 2 * ρ / (1 - ρ) - 1 := by
    have h1k : 1 + beltramiEccentricity K = 2 * K / (K + 1) := by
      rw [beltramiEccentricity_def]; field_simp [show (K + 1 : ℝ) ≠ 0 by linarith]; ring
    rw [h1k, sub_pos, lt_div_iff₀ (by linarith [hρ.2] : 0 < 1 - ρ), one_mul]
    have hρ_gt := (div_lt_iff₀ (by linarith : (0 : ℝ) < 5 * K + 1)).mp hρ.1
    rw [mul_assoc, div_mul_eq_mul_div, lt_div_iff₀ (by linarith : (0 : ℝ) < K + 1)]
    nlinarith
  let F : ℝ → ℝ := fun a ↦ (1 + beltramiEccentricity K) * (1 + a) * ρ / (1 - a * ρ) - 1
  have hF_lim :
      Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 ((1 + beltramiEccentricity K) * 2 * ρ / (1 - ρ) - 1)) := by
    have hc : ContinuousAt F 1 := by
      dsimp only [F]
      refine (((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).mul
        continuousAt_const).div (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))
        (by linarith [hρ.2] : (1 : ℝ) - 1 * ρ ≠ 0)).sub continuousAt_const
    simpa [F, show (1 : ℝ) + 1 = 2 by norm_num] using (hc.continuousWithinAt (s := Iio 1)).tendsto
  obtain ⟨a, ha_Ioo, hFa_pos⟩ :=
    (eventually_mem_Ioo_zero_one_nhdsWithin.and (hF_lim.eventually (Ioi_mem_nhds hlim_val))).exists
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith [ha_Ioo.1], ha_Ioo.2⟩
  refine ⟨blaschkeInvol a, blaschkeHarmonicCoanalytic K a,
    differentiableOn_blaschkeInvol ha_abs, differentiableOn_blaschkeHarmonicCoanalytic K ha_abs,
    isKQuasiconformalHarmonicOn_blaschkeHarmonic hK ha_abs, mapsTo_closedBall_blaschkeInvol ha_abs,
    supNorm_blaschkeInvol_eq_one ha_abs, blaschkeHarmonicCoanalytic_zero K a, ?_⟩
  rw [tsum_norm_taylorCoeffZero_blaschkeInvol ha_Ioo.1.le ha_Ioo.2 hρ_pos.le hρ.2,
    tsum_norm_taylorCoeffZero_blaschkeHarmonicCoanalytic_succ hK ha_Ioo.1.le ha_Ioo.2 hρ_pos.le
      hρ.2]
  have harea_nn : 0 ≤ improvedAreaCoeff K * (subdiskAreaIntegral (blaschkeInvol a) ρ / Real.pi) :=
    mul_nonneg (improvedAreaCoeff_pos hK).le
      (div_nonneg (subdiskAreaIntegral_nonneg _ _) Real.pi_pos.le)
  have h1aρ_ne : 1 - a * ρ ≠ 0 := by nlinarith [ha_Ioo.1, ha_Ioo.2, hρ.2]
  have hident : a + (1 - a ^ 2) * ρ / (1 - a * ρ) +
      beltramiEccentricity K * ((1 - a ^ 2) * ρ / (1 - a * ρ)) = 1 + (1 - a) * F a := by
    dsimp only [F]; field_simp [h1aρ_ne]; ring
  rw [hident]
  have h1a_pos : 0 < 1 - a := by linarith [ha_Ioo.2]
  nlinarith

end ImprovedAreaBohr

end Papers.arxiv_2411_03352
