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

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sharp Half-Plane Bohr–Rogosinski Inequalities for $K$-Quasiconformal Harmonic Mappings

This module formalizes the half-plane Bohr–Rogosinski inequalities for sense-preserving
$K$-quasiconformal harmonic mappings $f = h + \overline{g}$ on the open unit disk
`Metric.ball (0 : ℂ) 1` whose analytic part $h$ satisfies $\mathrm{Re}\,h(z) < 1$ and
$h(0) = a_0 > 0$:

* For every `1 ≤ K` and `1 ≤ p`, the characteristic function
  $$F_{K,p}(\rho) = \left(\frac{2\rho}{1 - \rho}\right)^p + \frac{4 K \rho}{(K + 1)(1 - \rho)} - 1$$
  (`Papers.arxiv_2411_03352.halfPlaneBohrEq`) is strictly increasing on `[0, 1)` and has a unique
  root
  `Papers.arxiv_2411_03352.halfPlaneBohrRadius K p ∈ Set.Ioo (0 : ℝ) 1`, with explicit closed form
  `(K + 1) / (7 * K + 3)` at `p = 1`.
* For every `z ∈ Metric.ball (0 : ℂ) 1` with `‖z‖ ≤ Papers.arxiv_2411_03352.halfPlaneBohrRadius K
  p`, both
  $$a_0 + \|h(z) - a_0\|^p + \sum_{n=1}^\infty \|a_n\|\,\|z\|^n
    + \sum_{n=1}^\infty \|b_n\|\,\|z\|^n \le 1$$
  (`Papers.arxiv_2411_03352.half_plane_bohr_rogosinski_le_one`) and
  $$a_0^2 + \|h(z) - a_0\|^p + \sum_{n=1}^\infty \|a_n\|\,\|z\|^n
    + \sum_{n=1}^\infty \|b_n\|\,\|z\|^n \le 1$$
  (`Papers.arxiv_2411_03352.half_plane_bohr_rogosinski_sq_le_one`) hold.
* Both radii are sharp (`Papers.arxiv_2411_03352.exists_half_plane_bohr_rogosinski_gt_one`,
  `Papers.arxiv_2411_03352.exists_half_plane_bohr_rogosinski_sq_gt_one`), witnessed by the
  extremal half-plane map
  `Complex.halfPlaneExtremal a` paired with `Papers.arxiv_2411_03352.halfPlaneExtremalCoanalytic K
  a` as `a → 0⁺`.

## Main declarations

* `Papers.arxiv_2411_03352.halfPlaneBohrEq`, `Papers.arxiv_2411_03352.halfPlaneBohrEq_def`,
  `Papers.arxiv_2411_03352.halfPlaneBohrEq_apply`,
  `Papers.arxiv_2411_03352.halfPlaneBohrEq_zero`,
  `Papers.arxiv_2411_03352.strictMonoOn_halfPlaneBohrEq`,
  `Papers.arxiv_2411_03352.existsUnique_root_halfPlaneBohrEq`: characteristic function and unique
  root in `(0, 1)`.
* `Papers.arxiv_2411_03352.halfPlaneBohrRadius`,
  `Papers.arxiv_2411_03352.halfPlaneBohrRadius_mem_Ioo`,
  `Papers.arxiv_2411_03352.halfPlaneBohrEq_halfPlaneBohrRadius`,
  `Papers.arxiv_2411_03352.halfPlaneBohrRadius_unique`,
  `Papers.arxiv_2411_03352.halfPlaneBohrEq_nonpos_of_le`,
  `Papers.arxiv_2411_03352.halfPlaneBohrEq_pos_of_gt`,
  `Papers.arxiv_2411_03352.halfPlaneBohrRadius_one`: sharp half-plane Bohr–Rogosinski radius API.
* `Papers.arxiv_2411_03352.halfPlaneExtremalCoanalytic`,
  `Papers.arxiv_2411_03352.halfPlaneExtremalCoanalytic_def`,
  `Papers.arxiv_2411_03352.halfPlaneExtremalCoanalytic_apply`,
  `Papers.arxiv_2411_03352.halfPlaneExtremalCoanalytic_zero`,
  `Papers.arxiv_2411_03352.differentiableOn_halfPlaneExtremalCoanalytic`,
  `Papers.arxiv_2411_03352.taylorCoeffZero_halfPlaneExtremalCoanalytic`,
  `Papers.arxiv_2411_03352.norm_taylorCoeffZero_halfPlaneExtremalCoanalytic`,
  `Papers.arxiv_2411_03352.isKQuasiconformalHarmonicOn_halfPlaneExtremal`: extremal half-plane
  $K$-quasiconformal
  harmonic family witnessing both joint non-vacuity and sharpness.
* `Papers.arxiv_2411_03352.half_plane_bohr_rogosinski_le_one`,
  `Papers.arxiv_2411_03352.exists_half_plane_bohr_rogosinski_gt_one`:
  sharp half-plane Bohr–Rogosinski inequality with leading term $a_0$.
* `Papers.arxiv_2411_03352.half_plane_bohr_rogosinski_sq_le_one`,
  `Papers.arxiv_2411_03352.exists_half_plane_bohr_rogosinski_sq_gt_one`: sharp half-plane
  Bohr–Rogosinski
  inequality with leading term $a_0^2$.

## Source correspondence

In `Biswas-Mandal.tex`:

* `\label{T2}` (Theorem 3.4, lines 367–403): `Papers.arxiv_2411_03352.halfPlaneBohrEq`,
  `Papers.arxiv_2411_03352.existsUnique_root_halfPlaneBohrEq`,
  `Papers.arxiv_2411_03352.halfPlaneBohrRadius`,
  `Papers.arxiv_2411_03352.half_plane_bohr_rogosinski_le_one`,
  `Papers.arxiv_2411_03352.exists_half_plane_bohr_rogosinski_gt_one`.
* Theorem 3.5 (unlabelled, lines 404–410):
  `Papers.arxiv_2411_03352.half_plane_bohr_rogosinski_sq_le_one`,
  `Papers.arxiv_2411_03352.exists_half_plane_bohr_rogosinski_sq_gt_one`.

## Formalization Notes

In the sharpness proof of `\label{T2}` (`Biswas-Mandal.tex`, line 394), the source writes
$h_4(z) = a - 2(1 - a)\frac{z}{1 + z}$, which violates $\mathrm{Re}\,h_4(z) < 1$ on
`Metric.ball (0 : ℂ) 1` (for instance at $z = -1/2$, $\mathrm{Re}\,h_4(-1/2) = 2 - a > 1$ for
$a \in (0, 1)$). Replacing the sign yields the valid extremal map
`Complex.halfPlaneExtremal a z = a + 2(1 - a) z / (1 + z)`, which satisfies
$\mathrm{Re}\,h_a(z) < 1$ throughout `Metric.ball (0 : ℂ) 1` and yields the exact same moduli
`|a_n(h_a)| = 2(1 - a)` and `|h_a(-ρ) - a| = 2(1 - a) ρ / (1 - ρ)` needed for sharpness.
-/

@[expose] public section

namespace Papers.arxiv_2411_03352

open Complex Filter Metric Real Set Topology
open scoped ComplexConjugate

/-! ### 1. Characteristic function and unique root in `(0, 1)` -/

section HalfPlaneBohrRadius

/-- Characteristic function for the sharp half-plane Bohr–Rogosinski radius of sense-preserving
$K$-quasiconformal harmonic mappings with exponent `p`:
$$F_{K,p}(\rho) = \left(\frac{2\rho}{1 - \rho}\right)^p
  + \frac{4 K \rho}{(K + 1)(1 - \rho)} - 1.$$ -/
noncomputable def halfPlaneBohrEq (K : ℝ) (p : ℕ) (ρ : ℝ) : ℝ :=
  (2 * ρ / (1 - ρ)) ^ p + 4 * K * ρ / ((K + 1) * (1 - ρ)) - 1

/-- Function-level unfolding of `Papers.arxiv_2411_03352.halfPlaneBohrEq`. -/
theorem halfPlaneBohrEq_def (K : ℝ) (p : ℕ) :
    halfPlaneBohrEq K p =
      fun ρ : ℝ ↦ (2 * ρ / (1 - ρ)) ^ p + 4 * K * ρ / ((K + 1) * (1 - ρ)) - 1 :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2411_03352.halfPlaneBohrEq`. -/
@[simp, grind =]
theorem halfPlaneBohrEq_apply (K : ℝ) (p : ℕ) (ρ : ℝ) :
    halfPlaneBohrEq K p ρ = (2 * ρ / (1 - ρ)) ^ p + 4 * K * ρ / ((K + 1) * (1 - ρ)) - 1 :=
  rfl

/-- At `ρ = 0` with `1 ≤ p`, `Papers.arxiv_2411_03352.halfPlaneBohrEq K p 0 = -1`. -/
theorem halfPlaneBohrEq_zero (K : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    halfPlaneBohrEq K p 0 = -1 := by
  have hp0 : p ≠ 0 := by omega
  simp [halfPlaneBohrEq_apply, zero_pow hp0]

private lemma strictMonoOn_div_one_sub :
    StrictMonoOn (fun ρ : ℝ ↦ ρ / (1 - ρ)) (Ico 0 1) := by
  intro x hx y hy hxy
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have h1y : 0 < 1 - y := sub_pos.mpr hy.2
  rw [div_lt_div_iff₀ h1x h1y]
  nlinarith

/-- For `1 ≤ K` and `1 ≤ p`, `Papers.arxiv_2411_03352.halfPlaneBohrEq K p` is strictly increasing
on `[0, 1)`. -/
theorem strictMonoOn_halfPlaneBohrEq {K : ℝ} (hK : 1 ≤ K) {p : ℕ} (hp : 1 ≤ p) :
    StrictMonoOn (halfPlaneBohrEq K p) (Ico 0 1) := by
  intro x hx y hy hxy
  have hp0 : p ≠ 0 := by omega
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have h1y : 0 < 1 - y := sub_pos.mpr hy.2
  have hfrac : x / (1 - x) < y / (1 - y) := strictMonoOn_div_one_sub hx hy hxy
  have h2x_nn : 0 ≤ 2 * x / (1 - x) := div_nonneg (by linarith [hx.1]) h1x.le
  have h2frac : 2 * x / (1 - x) < 2 * y / (1 - y) := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_lt_mul_of_pos_left hfrac two_pos
  have hpow : (2 * x / (1 - x)) ^ p < (2 * y / (1 - y)) ^ p :=
    pow_lt_pow_left₀ h2frac h2x_nn hp0
  have hKcoeff : 0 < 4 * K / (K + 1) := by positivity
  have hlin : 4 * K * x / ((K + 1) * (1 - x)) < 4 * K * y / ((K + 1) * (1 - y)) := by
    rw [← div_mul_div_comm, ← div_mul_div_comm]
    exact mul_lt_mul_of_pos_left hfrac hKcoeff
  simp only [halfPlaneBohrEq_apply]
  linarith

private lemma continuousOn_halfPlaneBohrEq (K : ℝ) (p : ℕ) {r : ℝ} (hr : r < 1) :
    ContinuousOn (halfPlaneBohrEq K p) (Icc 0 r) := by
  rw [halfPlaneBohrEq_def]
  have h1sub_ne : ∀ ρ ∈ Icc (0 : ℝ) r, 1 - ρ ≠ 0 := fun ρ hρ ↦ by linarith [hρ.2]
  have h1 : ContinuousOn (fun ρ : ℝ ↦ (2 * ρ / (1 - ρ)) ^ p) (Icc 0 r) :=
    ((continuousOn_const.mul continuousOn_id).div (continuousOn_const.sub continuousOn_id)
      h1sub_ne).pow p
  have h2 : ContinuousOn (fun ρ : ℝ ↦ 4 * K * ρ / ((K + 1) * (1 - ρ))) (Icc 0 r) := by
    by_cases hK1 : K + 1 = 0
    · simp only [hK1, zero_mul, div_zero]
      exact continuousOn_const
    · exact (continuousOn_const.mul continuousOn_id).div
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        fun ρ hρ ↦ mul_ne_zero hK1 (h1sub_ne ρ hρ)
  exact (h1.add h2).sub continuousOn_const

/-- For every `1 ≤ K` and `1 ≤ p`, `Papers.arxiv_2411_03352.halfPlaneBohrEq K p` has a unique root
in `(0, 1)`. -/
theorem existsUnique_root_halfPlaneBohrEq {K : ℝ} (hK : 1 ≤ K) {p : ℕ} (hp : 1 ≤ p) :
    ∃! ρ₀ : ℝ, ρ₀ ∈ Ioo (0 : ℝ) 1 ∧ halfPlaneBohrEq K p ρ₀ = 0 := by
  have hstrict := strictMonoOn_halfPlaneBohrEq hK hp
  have h0 : halfPlaneBohrEq K p 0 = -1 := halfPlaneBohrEq_zero K hp
  have h12_pos : 0 < halfPlaneBohrEq K p (1 / 2) := by
    have hKpos : 0 < 4 * K / (K + 1) := by positivity
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
    have hval : halfPlaneBohrEq K p (1 / 2) = (2 : ℝ) ^ p + 4 * K / (K + 1) - 1 := by
      have hK1 : K + 1 ≠ 0 := by linarith
      simp only [halfPlaneBohrEq_apply]
      field_simp [hK1]
      ring
    linarith
  have hcont : ContinuousOn (halfPlaneBohrEq K p) (Icc 0 (1 / 2)) :=
    continuousOn_halfPlaneBohrEq K p (by norm_num)
  have hmem : (0 : ℝ) ∈ Icc (halfPlaneBohrEq K p 0) (halfPlaneBohrEq K p (1 / 2)) := by
    constructor <;> linarith
  obtain ⟨ρ₀, hρ₀_Icc, hρ₀_eq⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont hmem
  have hρ₀_pos : 0 < ρ₀ := by
    rcases hρ₀_Icc.1.eq_or_lt with rfl | hlt
    · linarith
    · exact hlt
  have hρ₀_lt : ρ₀ < 1 := lt_of_le_of_lt hρ₀_Icc.2 (by norm_num)
  refine ⟨ρ₀, ⟨⟨hρ₀_pos, hρ₀_lt⟩, hρ₀_eq⟩, ?_⟩
  rintro ρ ⟨hρ_Ioo, hρ_eq⟩
  exact hstrict.injOn ⟨hρ_Ioo.1.le, hρ_Ioo.2⟩ ⟨hρ₀_pos.le, hρ₀_lt⟩ (hρ_eq.trans hρ₀_eq.symm)

/-- The sharp half-plane Bohr–Rogosinski radius `ρ₀ ∈ (0, 1)` for `1 ≤ K` and `1 ≤ p`, defined as
the unique root of `Papers.arxiv_2411_03352.halfPlaneBohrEq K p ρ = 0` in `(0, 1)` (and `0`
outside the valid
parameter range). -/
noncomputable def halfPlaneBohrRadius (K : ℝ) (p : ℕ) : ℝ := by
  classical
  exact if h : 1 ≤ K ∧ 1 ≤ p then (existsUnique_root_halfPlaneBohrEq h.1 h.2).exists.choose else 0

/-- For `1 ≤ K` and `1 ≤ p`, `Papers.arxiv_2411_03352.halfPlaneBohrRadius K p ∈ Set.Ioo (0 : ℝ)
1`. -/
theorem halfPlaneBohrRadius_mem_Ioo {K : ℝ} (hK : 1 ≤ K) {p : ℕ} (hp : 1 ≤ p) :
    halfPlaneBohrRadius K p ∈ Ioo (0 : ℝ) 1 := by
  classical
  have h : 1 ≤ K ∧ 1 ≤ p := ⟨hK, hp⟩
  rw [halfPlaneBohrRadius, dite_eq_left h]
  exact ((existsUnique_root_halfPlaneBohrEq h.1 h.2).exists.choose_spec).1

/-- For `1 ≤ K` and `1 ≤ p`, `Papers.arxiv_2411_03352.halfPlaneBohrRadius K p` is a root of
`Papers.arxiv_2411_03352.halfPlaneBohrEq K p`. -/
theorem halfPlaneBohrEq_halfPlaneBohrRadius {K : ℝ} (hK : 1 ≤ K) {p : ℕ} (hp : 1 ≤ p) :
    halfPlaneBohrEq K p (halfPlaneBohrRadius K p) = 0 := by
  classical
  have h : 1 ≤ K ∧ 1 ≤ p := ⟨hK, hp⟩
  rw [halfPlaneBohrRadius, dite_eq_left h]
  exact ((existsUnique_root_halfPlaneBohrEq h.1 h.2).exists.choose_spec).2

/-- Uniqueness characterization of `Papers.arxiv_2411_03352.halfPlaneBohrRadius K p`: any root of
`Papers.arxiv_2411_03352.halfPlaneBohrEq K p` in `(0, 1)` equals
`Papers.arxiv_2411_03352.halfPlaneBohrRadius K p`. -/
theorem halfPlaneBohrRadius_unique {K ρ : ℝ} (hK : 1 ≤ K) {p : ℕ} (hp : 1 ≤ p)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (heq : halfPlaneBohrEq K p ρ = 0) :
    ρ = halfPlaneBohrRadius K p := by
  have huniq := existsUnique_root_halfPlaneBohrEq hK hp
  exact huniq.unique ⟨hρ, heq⟩
    ⟨halfPlaneBohrRadius_mem_Ioo hK hp, halfPlaneBohrEq_halfPlaneBohrRadius hK hp⟩

/-- For `1 ≤ K`, `1 ≤ p`, and `0 ≤ ρ ≤ halfPlaneBohrRadius K p`,
`Papers.arxiv_2411_03352.halfPlaneBohrEq K p ρ ≤ 0`. -/
theorem halfPlaneBohrEq_nonpos_of_le {K ρ : ℝ} (hK : 1 ≤ K) {p : ℕ} (hp : 1 ≤ p)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ halfPlaneBohrRadius K p) :
    halfPlaneBohrEq K p ρ ≤ 0 := by
  have hrad := halfPlaneBohrRadius_mem_Ioo hK hp
  rw [← halfPlaneBohrEq_halfPlaneBohrRadius hK hp]
  exact (strictMonoOn_halfPlaneBohrEq hK hp).monotoneOn
    ⟨hρ0, lt_of_le_of_lt hρ hrad.2⟩ ⟨hrad.1.le, hrad.2⟩ hρ

/-- For `1 ≤ K`, `1 ≤ p`, and `halfPlaneBohrRadius K p < ρ < 1`,
`0 < Papers.arxiv_2411_03352.halfPlaneBohrEq K p ρ`. -/
theorem halfPlaneBohrEq_pos_of_gt {K ρ : ℝ} (hK : 1 ≤ K) {p : ℕ} (hp : 1 ≤ p)
    (hρ_gt : halfPlaneBohrRadius K p < ρ) (hρ1 : ρ < 1) :
    0 < halfPlaneBohrEq K p ρ := by
  have hrad := halfPlaneBohrRadius_mem_Ioo hK hp
  rw [← halfPlaneBohrEq_halfPlaneBohrRadius hK hp]
  exact strictMonoOn_halfPlaneBohrEq hK hp ⟨hrad.1.le, hrad.2⟩
    ⟨(hrad.1.trans hρ_gt).le, hρ1⟩ hρ_gt

/-- Closed-form evaluation at `p = 1`: for every `1 ≤ K`,
`Papers.arxiv_2411_03352.halfPlaneBohrRadius K 1 = (K + 1) / (7 * K + 3)`. -/
theorem halfPlaneBohrRadius_one {K : ℝ} (hK : 1 ≤ K) :
    halfPlaneBohrRadius K 1 = (K + 1) / (7 * K + 3) := by
  have hden_pos : 0 < 7 * K + 3 := by linarith
  have hK1_pos : 0 < K + 1 := by linarith
  have hmem : (K + 1) / (7 * K + 3) ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos hK1_pos hden_pos, ?_⟩
    rw [div_lt_one hden_pos]
    linarith
  have hroot : halfPlaneBohrEq K 1 ((K + 1) / (7 * K + 3)) = 0 := by
    have h1sub : 1 - (K + 1) / (7 * K + 3) = (6 * K + 2) / (7 * K + 3) := by
      field_simp [hden_pos.ne']
      ring
    have h6K2 : 6 * K + 2 ≠ 0 := by linarith
    simp only [halfPlaneBohrEq_apply, pow_one, h1sub]
    field_simp [hden_pos.ne', hK1_pos.ne', h6K2]
    ring
  exact (halfPlaneBohrRadius_unique hK le_rfl hmem hroot).symm

end HalfPlaneBohrRadius

/-! ### 2. Extremal half-plane $K$-quasiconformal harmonic family -/

section HalfPlaneExtremalFamily

/-- The coanalytic partner `g_{K,a}(z) = beltramiEccentricity K * (halfPlaneExtremal a z - a)`
paired with `Complex.halfPlaneExtremal a` to form a sense-preserving $K$-quasiconformal harmonic
mapping on `Metric.ball (0 : ℂ) 1` vanishing at `0`. -/
noncomputable def halfPlaneExtremalCoanalytic (K a : ℝ) (z : ℂ) : ℂ :=
  ((beltramiEccentricity K : ℝ) : ℂ) * (halfPlaneExtremal a z - (a : ℂ))

/-- Function-level unfolding of `Papers.arxiv_2411_03352.halfPlaneExtremalCoanalytic`. -/
theorem halfPlaneExtremalCoanalytic_def (K a : ℝ) :
    halfPlaneExtremalCoanalytic K a =
      fun z : ℂ ↦ ((beltramiEccentricity K : ℝ) : ℂ) * (halfPlaneExtremal a z - (a : ℂ)) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2411_03352.halfPlaneExtremalCoanalytic`. -/
@[simp, grind =]
theorem halfPlaneExtremalCoanalytic_apply (K a : ℝ) (z : ℂ) :
    halfPlaneExtremalCoanalytic K a z =
      ((beltramiEccentricity K : ℝ) : ℂ) * (halfPlaneExtremal a z - (a : ℂ)) :=
  rfl

/-- Normalization at the origin: `halfPlaneExtremalCoanalytic K a 0 = 0`. -/
theorem halfPlaneExtremalCoanalytic_zero (K a : ℝ) :
    halfPlaneExtremalCoanalytic K a 0 = 0 := by
  simp

/-- For every `K a : ℝ`, `Papers.arxiv_2411_03352.halfPlaneExtremalCoanalytic K a` is holomorphic
on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_halfPlaneExtremalCoanalytic (K a : ℝ) :
    DifferentiableOn ℂ (halfPlaneExtremalCoanalytic K a) (ball (0 : ℂ) 1) := by
  rw [halfPlaneExtremalCoanalytic_def]
  exact (differentiableOn_const _).mul
    ((differentiableOn_halfPlaneExtremal a).sub (differentiableOn_const (a : ℂ)))

/-- Positive-order Taylor coefficients (`1 ≤ n`) of
`Papers.arxiv_2411_03352.halfPlaneExtremalCoanalytic K a`:
`b_n = beltramiEccentricity K * taylorCoeffZero (halfPlaneExtremal a) n`. -/
theorem taylorCoeffZero_halfPlaneExtremalCoanalytic (K a : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    taylorCoeffZero (halfPlaneExtremalCoanalytic K a) n =
      ((beltramiEccentricity K : ℝ) : ℂ) * taylorCoeffZero (halfPlaneExtremal a) n := by
  rw [halfPlaneExtremalCoanalytic_def, taylorCoeffZero_const_mul]
  change ((beltramiEccentricity K : ℝ) : ℂ) *
      taylorCoeffZero (halfPlaneExtremal a - fun _ ↦ (a : ℂ)) n = _
  rw [taylorCoeffZero_sub (differentiableOn_halfPlaneExtremal a) (differentiableOn_const (a : ℂ)) n,
    taylorCoeffZero_const_of_ne_zero (a : ℂ) (Nat.pos_iff_ne_zero.mp hn), sub_zero]

/-- Modulus of every positive-order Taylor coefficient (`1 ≤ n`) of
`Papers.arxiv_2411_03352.halfPlaneExtremalCoanalytic K a` for `1 ≤ K` and `a ≤ 1`:
`‖b_n‖ = beltramiEccentricity K * (2 * (1 - a))`. -/
theorem norm_taylorCoeffZero_halfPlaneExtremalCoanalytic {K a : ℝ} (hK : 1 ≤ K) (ha : a ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero (halfPlaneExtremalCoanalytic K a) n‖ =
      beltramiEccentricity K * (2 * (1 - a)) := by
  have hk_nn : 0 ≤ beltramiEccentricity K := (isBeltramiCoeff_beltramiEccentricity hK).nonneg
  rw [taylorCoeffZero_halfPlaneExtremalCoanalytic K a hn, norm_mul,
    Complex.norm_of_nonneg hk_nn, norm_taylorCoeffZero_halfPlaneExtremal ha hn]

/-- Joint non-vacuity and extremal membership: for every `1 ≤ K` and `a ≠ 1`, the harmonic mapping
`z ↦ halfPlaneExtremal a z + conj (halfPlaneExtremalCoanalytic K a z)` is a sense-preserving
`K`-quasiconformal harmonic mapping on `Metric.ball (0 : ℂ) 1`. Together with
`re_halfPlaneExtremal_lt_one`, `halfPlaneExtremal_zero`, and
`halfPlaneExtremalCoanalytic_zero`, this jointly inhabits all hypotheses of the half-plane
Bohr–Rogosinski theorems for every `a ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem isKQuasiconformalHarmonicOn_halfPlaneExtremal {K a : ℝ} (hK : 1 ≤ K) (ha : a ≠ 1) :
    IsKQuasiconformalHarmonicOn K
      (fun z ↦ halfPlaneExtremal a z + conj (halfPlaneExtremalCoanalytic K a z))
      (ball (0 : ℂ) 1) := by
  have hh_an : AnalyticOnNhd ℂ (halfPlaneExtremal a) (ball (0 : ℂ) 1) :=
    (differentiableOn_halfPlaneExtremal a).analyticOnNhd isOpen_ball
  have hg_an : AnalyticOnNhd ℂ (halfPlaneExtremalCoanalytic K a) (ball (0 : ℂ) 1) :=
    (differentiableOn_halfPlaneExtremalCoanalytic K a).analyticOnNhd isOpen_ball
  have hk_nn : 0 ≤ beltramiEccentricity K := (isBeltramiCoeff_beltramiEccentricity hK).nonneg
  refine isKQuasiconformalHarmonicOn_add_conj_of_deriv_ne_zero hh_an hg_an hK
    (fun z hz ↦ deriv_halfPlaneExtremal_ne_zero ha hz) (fun z hz ↦ ?_)
  have hdiff : DifferentiableAt ℂ (halfPlaneExtremal a) z := (hh_an z hz).differentiableAt
  have hd : deriv (halfPlaneExtremalCoanalytic K a) z =
      ((beltramiEccentricity K : ℝ) : ℂ) * deriv (halfPlaneExtremal a) z := by
    rw [halfPlaneExtremalCoanalytic_def, deriv_const_mul_field]
    have hsub : deriv (fun w : ℂ ↦ halfPlaneExtremal a w - (a : ℂ)) z =
        deriv (halfPlaneExtremal a) z := by
      simpa using (hdiff.hasDerivAt.sub_const (a : ℂ)).deriv
    rw [hsub]
  rw [hd, norm_mul, Complex.norm_of_nonneg hk_nn]

end HalfPlaneExtremalFamily

/-! ### 3. Half-plane Bohr–Rogosinski inequalities and sharpness -/

section HalfPlaneBohrRogosinski

private lemma two_mul_one_add_beltramiEccentricity {K : ℝ} (hK : 1 ≤ K) :
    2 * (1 + beltramiEccentricity K) = 4 * K / (K + 1) := by
  have hK1 : K + 1 ≠ 0 := by linarith
  rw [beltramiEccentricity_def]
  field_simp [hK1]
  ring

private lemma tsum_const_mul_pow_succ {C ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑' n : ℕ, C * ρ ^ (n + 1) = C * (ρ / (1 - ρ)) := by
  have hgeom : HasSum (fun n : ℕ ↦ (C * ρ) * ρ ^ n) ((C * ρ) * (1 - ρ)⁻¹) :=
    (hasSum_geometric_of_lt_one hρ0 hρ1).mul_left (C * ρ)
  have hfun : (fun n : ℕ ↦ C * ρ ^ (n + 1)) = fun n : ℕ ↦ (C * ρ) * ρ ^ n := by
    ext n
    rw [pow_succ', mul_assoc]
  rw [hfun, hgeom.tsum_eq]
  ring

private lemma tsum_norm_taylorCoeffZero_le_two_mul_one_sub {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hre : ∀ z ∈ ball (0 : ℂ) 1, (h z).re ≤ 1)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ * ρ ^ (n + 1) ≤
      2 * (1 - (h 0).re) * (ρ / (1 - ρ)) := by
  have hsum_h : Summable (fun n : ℕ ↦ ‖taylorCoeffZero h (n + 1)‖ * ρ ^ (n + 1)) :=
    (summable_norm_taylorCoeffZero_mul_pow_of_nonneg hh hρ0 hρ1).comp_injective
      (add_left_injective 1)
  have hsum_bd : Summable (fun n : ℕ ↦ (2 * (1 - (h 0).re)) * ρ ^ (n + 1)) :=
    ((summable_geometric_of_lt_one hρ0 hρ1).comp_injective
      (add_left_injective 1)).mul_left (2 * (1 - (h 0).re))
  calc
    ∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ * ρ ^ (n + 1)
        ≤ ∑' n : ℕ, (2 * (1 - (h 0).re)) * ρ ^ (n + 1) :=
          hsum_h.tsum_le_tsum
            (fun n ↦ mul_le_mul_of_nonneg_right
              (norm_taylorCoeffZero_le_two_mul_one_sub_re_zero_of_re_le_one hh hre
                (Nat.succ_pos n))
              (pow_nonneg hρ0 _))
            hsum_bd
    _ = 2 * (1 - (h 0).re) * (ρ / (1 - ρ)) := tsum_const_mul_pow_succ hρ0 hρ1

private lemma extremal_sum_eval {K a ρ : ℝ} (hK : 1 ≤ K) (ha : a ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (p : ℕ) :
    ‖halfPlaneExtremal a (-(ρ : ℂ)) - (a : ℂ)‖ ^ p +
        (∑' n : ℕ, ‖taylorCoeffZero (halfPlaneExtremal a) (n + 1)‖ *
          ‖(-(ρ : ℂ))‖ ^ (n + 1)) +
        (∑' n : ℕ, ‖taylorCoeffZero (halfPlaneExtremalCoanalytic K a) (n + 1)‖ *
          ‖(-(ρ : ℂ))‖ ^ (n + 1)) =
      (2 * (1 - a) * (ρ / (1 - ρ))) ^ p +
        (1 - a) * (4 * K * ρ / ((K + 1) * (1 - ρ))) := by
  have hnorm_z : ‖(-(ρ : ℂ))‖ = ρ := by
    rw [norm_neg, Complex.norm_of_nonneg hρ0]
  rw [norm_halfPlaneExtremal_neg_ofReal_sub ha hρ0 hρ1, hnorm_z]
  have hsum_h :
      (∑' n : ℕ, ‖taylorCoeffZero (halfPlaneExtremal a) (n + 1)‖ * ρ ^ (n + 1)) =
        2 * (1 - a) * (ρ / (1 - ρ)) := by
    simp_rw [norm_taylorCoeffZero_halfPlaneExtremal ha (Nat.succ_pos _)]
    exact tsum_const_mul_pow_succ hρ0 hρ1
  have hsum_g :
      (∑' n : ℕ, ‖taylorCoeffZero (halfPlaneExtremalCoanalytic K a) (n + 1)‖ * ρ ^ (n + 1)) =
        beltramiEccentricity K * (2 * (1 - a)) * (ρ / (1 - ρ)) := by
    simp_rw [norm_taylorCoeffZero_halfPlaneExtremalCoanalytic hK ha (Nat.succ_pos _)]
    exact tsum_const_mul_pow_succ hρ0 hρ1
  rw [hsum_h, hsum_g]
  have hk_eq := two_mul_one_add_beltramiEccentricity hK
  have hcomb :
      2 * (1 - a) * (ρ / (1 - ρ)) +
        beltramiEccentricity K * (2 * (1 - a)) * (ρ / (1 - ρ)) =
      (1 - a) * ((2 * (1 + beltramiEccentricity K)) * (ρ / (1 - ρ))) := by
    ring
  rw [add_assoc, hcomb, hk_eq, div_mul_div_comm]

/-- **Half-plane Bohr–Rogosinski inequality with leading term $a_0$**: if `h, g` are holomorphic
on `Metric.ball (0 : ℂ) 1` such that `f(z) = h(z) + conj (g z)` is a sense-preserving
`K`-quasiconformal harmonic mapping on `Metric.ball (0 : ℂ) 1`, `(h z).re < 1` throughout
`Metric.ball (0 : ℂ) 1`, and `h 0 = a₀` with `0 < a₀`, then for every `1 ≤ p` and every
`z ∈ Metric.ball (0 : ℂ) 1` with `‖z‖ ≤ Papers.arxiv_2411_03352.halfPlaneBohrRadius K p`,
$$a_0 + \|h(z) - a_0\|^p + \sum_{n=1}^\infty \|a_n\|\,\|z\|^n
  + \sum_{n=1}^\infty \|b_n\|\,\|z\|^n \le 1.$$ -/
theorem half_plane_bohr_rogosinski_le_one {K : ℝ} {p : ℕ} (hp : 1 ≤ p)
    {h g : ℂ → ℂ} {a₀ : ℝ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1))
    (hre : ∀ w ∈ ball (0 : ℂ) 1, (h w).re < 1)
    (ha₀ : 0 < a₀) (hh0 : h 0 = (a₀ : ℂ))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hρ : ‖z‖ ≤ halfPlaneBohrRadius K p) :
    a₀ + ‖h z - (a₀ : ℂ)‖ ^ p +
      (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ * ‖z‖ ^ (n + 1)) +
      (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ‖z‖ ^ (n + 1)) ≤ 1 := by
  have hK : 1 ≤ K := hqc.one_le
  have hk_nn : 0 ≤ beltramiEccentricity K := (isBeltramiCoeff_beltramiEccentricity hK).nonneg
  have hdom : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv g w‖ ≤ beltramiEccentricity K * ‖deriv h w‖ :=
    ((isKQuasiconformalHarmonicOn_add_conj_iff
      (hh.analyticOnNhd isOpen_ball) (hg.analyticOnNhd isOpen_ball)).mp hqc).2.2
  have hre_le : ∀ w ∈ ball (0 : ℂ) 1, (h w).re ≤ 1 := fun w hw ↦ (hre w hw).le
  have hh0_re : (h 0).re = a₀ := by rw [hh0, Complex.ofReal_re]
  have ha₀_lt : a₀ < 1 := by
    rw [← hh0_re]
    exact hre 0 (mem_ball_self one_pos)
  have h1a_pos : 0 < 1 - a₀ := sub_pos.mpr ha₀_lt
  have h1a_le : 1 - a₀ ≤ 1 := by linarith
  have hz_nn : 0 ≤ ‖z‖ := norm_nonneg z
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
  have hgrowth : ‖h z - (a₀ : ℂ)‖ ≤ 2 * (1 - a₀) * (‖z‖ / (1 - ‖z‖)) := by
    rw [← hh0, ← hh0_re]
    exact norm_sub_zero_le_two_mul_one_sub_re_zero_of_re_le_one hh hre_le hz
  have hpow : ‖h z - (a₀ : ℂ)‖ ^ p ≤ (1 - a₀) * (2 * ‖z‖ / (1 - ‖z‖)) ^ p := by
    have h1 : ‖h z - (a₀ : ℂ)‖ ^ p ≤ (2 * (1 - a₀) * (‖z‖ / (1 - ‖z‖))) ^ p :=
      pow_le_pow_left₀ (norm_nonneg _) hgrowth p
    have h2 : (2 * (1 - a₀) * (‖z‖ / (1 - ‖z‖))) ^ p =
        (1 - a₀) ^ p * (2 * ‖z‖ / (1 - ‖z‖)) ^ p := by
      rw [show 2 * (1 - a₀) * (‖z‖ / (1 - ‖z‖)) = (1 - a₀) * (2 * ‖z‖ / (1 - ‖z‖)) by ring,
        mul_pow]
    have hpow_a : (1 - a₀) ^ p ≤ 1 - a₀ := by
      have hle1 : (1 - a₀) ^ (p - 1) ≤ 1 := pow_le_one₀ h1a_pos.le h1a_le
      calc
        (1 - a₀) ^ p = (1 - a₀) * (1 - a₀) ^ (p - 1) := by
              conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
        _ ≤ (1 - a₀) * 1 := mul_le_mul_of_nonneg_left hle1 h1a_pos.le
        _ = 1 - a₀ := mul_one _
    have hbase_nn : 0 ≤ (2 * ‖z‖ / (1 - ‖z‖)) ^ p := by positivity
    exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_right hpow_a hbase_nn))
  have hsum_h :
      (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ * ‖z‖ ^ (n + 1)) ≤
        2 * (1 - a₀) * (‖z‖ / (1 - ‖z‖)) := by
    rw [← hh0_re]
    exact tsum_norm_taylorCoeffZero_le_two_mul_one_sub hh hre_le hz_nn hz_lt
  have hsum_g :
      (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ‖z‖ ^ (n + 1)) ≤
        beltramiEccentricity K * (2 * (1 - a₀)) * (‖z‖ / (1 - ‖z‖)) := by
    refine tsum_norm_taylorCoeffZero_mul_pow_le_of_norm_deriv_le_of_coeff_le hh hg hk_nn
      (by linarith) hdom (fun n ↦ ?_) hz_nn hz_lt
    rw [← hh0_re]
    exact norm_taylorCoeffZero_le_two_mul_one_sub_re_zero_of_re_le_one hh hre_le (Nat.succ_pos n)
  have heq_nonpos : halfPlaneBohrEq K p ‖z‖ ≤ 0 :=
    halfPlaneBohrEq_nonpos_of_le hK hp hz_nn hρ
  have hfactor :
      a₀ + (1 - a₀) * (2 * ‖z‖ / (1 - ‖z‖)) ^ p +
          2 * (1 - a₀) * (‖z‖ / (1 - ‖z‖)) +
          beltramiEccentricity K * (2 * (1 - a₀)) * (‖z‖ / (1 - ‖z‖)) =
        1 + (1 - a₀) * halfPlaneBohrEq K p ‖z‖ := by
    have hk_eq := two_mul_one_add_beltramiEccentricity hK
    have hstep :
        2 * (1 - a₀) * (‖z‖ / (1 - ‖z‖)) +
          beltramiEccentricity K * (2 * (1 - a₀)) * (‖z‖ / (1 - ‖z‖)) =
        (1 - a₀) * ((2 * (1 + beltramiEccentricity K)) * (‖z‖ / (1 - ‖z‖))) := by
      ring
    simp only [halfPlaneBohrEq_apply]
    have hlin :
        a₀ + (1 - a₀) * (2 * ‖z‖ / (1 - ‖z‖)) ^ p +
          (2 * (1 - a₀) * (‖z‖ / (1 - ‖z‖)) +
            beltramiEccentricity K * (2 * (1 - a₀)) * (‖z‖ / (1 - ‖z‖))) =
        1 + (1 - a₀) *
          ((2 * ‖z‖ / (1 - ‖z‖)) ^ p + 4 * K * ‖z‖ / ((K + 1) * (1 - ‖z‖)) - 1) := by
      rw [hstep, hk_eq, div_mul_div_comm]
      ring
    linarith
  have hprod_nonpos : (1 - a₀) * halfPlaneBohrEq K p ‖z‖ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h1a_pos.le heq_nonpos
  linarith

/-- **Half-plane Bohr–Rogosinski inequality with leading term $a_0^2$**: under the same hypotheses
as `Papers.arxiv_2411_03352.half_plane_bohr_rogosinski_le_one`, for every `1 ≤ p` and every
`z ∈ Metric.ball (0 : ℂ) 1` with `‖z‖ ≤ Papers.arxiv_2411_03352.halfPlaneBohrRadius K p`,
$$a_0^2 + \|h(z) - a_0\|^p + \sum_{n=1}^\infty \|a_n\|\,\|z\|^n
  + \sum_{n=1}^\infty \|b_n\|\,\|z\|^n \le 1.$$ -/
theorem half_plane_bohr_rogosinski_sq_le_one {K : ℝ} {p : ℕ} (hp : 1 ≤ p)
    {h g : ℂ → ℂ} {a₀ : ℝ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1))
    (hre : ∀ w ∈ ball (0 : ℂ) 1, (h w).re < 1)
    (ha₀ : 0 < a₀) (hh0 : h 0 = (a₀ : ℂ))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hρ : ‖z‖ ≤ halfPlaneBohrRadius K p) :
    a₀ ^ 2 + ‖h z - (a₀ : ℂ)‖ ^ p +
      (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ * ‖z‖ ^ (n + 1)) +
      (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ‖z‖ ^ (n + 1)) ≤ 1 := by
  have ha₀_lt : a₀ < 1 := by
    have h0 := hre 0 (mem_ball_self one_pos)
    rwa [hh0, Complex.ofReal_re] at h0
  have hsq : a₀ ^ 2 ≤ a₀ := by nlinarith
  have hlin := half_plane_bohr_rogosinski_le_one hp hh hg hqc hre ha₀ hh0 hz hρ
  linarith

/-- **Sharpness of `Papers.arxiv_2411_03352.half_plane_bohr_rogosinski_sq_le_one`**: for every `1
≤ K`, `1 ≤ p`,
and `ρ ∈ Set.Ioo (Papers.arxiv_2411_03352.halfPlaneBohrRadius K p) 1`, there exist holomorphic `h,
g` on
`Metric.ball (0 : ℂ) 1`, `a₀ > 0`, and `z ∈ Metric.ball (0 : ℂ) 1` with `‖z‖ = ρ` satisfying all
hypotheses (`IsKQuasiconformalHarmonicOn K (h + conj g) (ball 0 1)`, `∀ w ∈ ball 0 1, (h w).re < 1`,
`h 0 = a₀`, `g 0 = 0`) for which the $a_0^2$ Bohr–Rogosinski sum strictly exceeds `1`. -/
theorem exists_half_plane_bohr_rogosinski_sq_gt_one {K ρ : ℝ} (hK : 1 ≤ K) {p : ℕ} (hp : 1 ≤ p)
    (hρ : ρ ∈ Ioo (halfPlaneBohrRadius K p) 1) :
    ∃ (h g : ℂ → ℂ) (a₀ : ℝ) (z : ℂ),
      DifferentiableOn ℂ h (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, (h w).re < 1) ∧
      0 < a₀ ∧ h 0 = (a₀ : ℂ) ∧ g 0 = 0 ∧
      z ∈ ball (0 : ℂ) 1 ∧ ‖z‖ = ρ ∧
      1 < a₀ ^ 2 + ‖h z - (a₀ : ℂ)‖ ^ p +
        (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ * ‖z‖ ^ (n + 1)) +
        (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ‖z‖ ^ (n + 1)) := by
  have hrad := halfPlaneBohrRadius_mem_Ioo hK hp
  have hρ_pos : 0 < ρ := hrad.1.trans hρ.1
  have hpos : 0 < halfPlaneBohrEq K p ρ := halfPlaneBohrEq_pos_of_gt hK hp hρ.1 hρ.2
  let F : ℝ → ℝ := fun a ↦
    (1 - a) ^ (p - 1) * (2 * ρ / (1 - ρ)) ^ p + 4 * K * ρ / ((K + 1) * (1 - ρ)) - (1 + a)
  have hF_cont : Continuous F := by
    dsimp only [F]
    fun_prop
  have hF0 : F 0 = halfPlaneBohrEq K p ρ := by
    simp [F, halfPlaneBohrEq_apply]
  have hnhds : ∀ᶠ a in 𝓝 (0 : ℝ), 0 < F a :=
    hF_cont.continuousAt.eventually (lt_mem_nhds (by rwa [hF0]))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hnhds
  let a₀ : ℝ := min (δ / 2) (1 / 2)
  have ha₀_pos : 0 < a₀ := lt_min (half_pos hδ_pos) (by norm_num)
  have ha₀_lt_one : a₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have ha₀_dist : dist a₀ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ha₀_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hFa₀ : 0 < F a₀ := hδ_ball ha₀_dist
  refine ⟨halfPlaneExtremal a₀, halfPlaneExtremalCoanalytic K a₀, a₀, -(ρ : ℂ),
    differentiableOn_halfPlaneExtremal a₀,
    differentiableOn_halfPlaneExtremalCoanalytic K a₀,
    isKQuasiconformalHarmonicOn_halfPlaneExtremal hK ha₀_lt_one.ne,
    fun _ hw ↦ re_halfPlaneExtremal_lt_one ha₀_lt_one hw,
    ha₀_pos, halfPlaneExtremal_zero a₀, halfPlaneExtremalCoanalytic_zero K a₀, ?_, ?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_neg, Complex.norm_of_nonneg hρ_pos.le]
    exact hρ.2
  · rw [norm_neg, Complex.norm_of_nonneg hρ_pos.le]
  · have heval := extremal_sum_eval hK ha₀_lt_one.le hρ_pos.le hρ.2 p
    have hpow_a : (1 - a₀) ^ p = (1 - a₀) * (1 - a₀) ^ (p - 1) := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
    have hpow_split :
        (2 * (1 - a₀) * (ρ / (1 - ρ))) ^ p =
          (1 - a₀) * ((1 - a₀) ^ (p - 1) * (2 * ρ / (1 - ρ)) ^ p) := by
      rw [show 2 * (1 - a₀) * (ρ / (1 - ρ)) = (1 - a₀) * (2 * ρ / (1 - ρ)) by ring,
        mul_pow, hpow_a]
      ring
    have hident :
        a₀ ^ 2 +
            (‖halfPlaneExtremal a₀ (-(ρ : ℂ)) - (a₀ : ℂ)‖ ^ p +
              (∑' n : ℕ, ‖taylorCoeffZero (halfPlaneExtremal a₀) (n + 1)‖ *
                ‖(-(ρ : ℂ))‖ ^ (n + 1)) +
              (∑' n : ℕ, ‖taylorCoeffZero (halfPlaneExtremalCoanalytic K a₀) (n + 1)‖ *
                ‖(-(ρ : ℂ))‖ ^ (n + 1))) =
          1 + (1 - a₀) * F a₀ := by
      rw [heval, hpow_split]
      dsimp only [F]
      ring
    have hprod_pos : 0 < (1 - a₀) * F a₀ := mul_pos (sub_pos.mpr ha₀_lt_one) hFa₀
    linarith

/-- **Sharpness of `Papers.arxiv_2411_03352.half_plane_bohr_rogosinski_le_one`**: for every `1 ≤
K`, `1 ≤ p`, and
`ρ ∈ Set.Ioo (Papers.arxiv_2411_03352.halfPlaneBohrRadius K p) 1`, there exist holomorphic `h, g`
on
`Metric.ball (0 : ℂ) 1`, `a₀ > 0`, and `z ∈ Metric.ball (0 : ℂ) 1` with `‖z‖ = ρ` satisfying all
hypotheses (`IsKQuasiconformalHarmonicOn K (h + conj g) (ball 0 1)`, `∀ w ∈ ball 0 1, (h w).re < 1`,
`h 0 = a₀`, `g 0 = 0`) for which the $a_0$ Bohr–Rogosinski sum strictly exceeds `1`. -/
theorem exists_half_plane_bohr_rogosinski_gt_one {K ρ : ℝ} (hK : 1 ≤ K) {p : ℕ} (hp : 1 ≤ p)
    (hρ : ρ ∈ Ioo (halfPlaneBohrRadius K p) 1) :
    ∃ (h g : ℂ → ℂ) (a₀ : ℝ) (z : ℂ),
      DifferentiableOn ℂ h (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      IsKQuasiconformalHarmonicOn K (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, (h w).re < 1) ∧
      0 < a₀ ∧ h 0 = (a₀ : ℂ) ∧ g 0 = 0 ∧
      z ∈ ball (0 : ℂ) 1 ∧ ‖z‖ = ρ ∧
      1 < a₀ + ‖h z - (a₀ : ℂ)‖ ^ p +
        (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ * ‖z‖ ^ (n + 1)) +
        (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ‖z‖ ^ (n + 1)) := by
  obtain ⟨h, g, a₀, z, hh, hg, hqc, hre, ha₀, hh0, hg0, hz, hzn, hgt⟩ :=
    exists_half_plane_bohr_rogosinski_sq_gt_one hK hp hρ
  have ha₀_lt : a₀ < 1 := by
    have h0 := hre 0 (mem_ball_self one_pos)
    rwa [hh0, Complex.ofReal_re] at h0
  have hsq : a₀ ^ 2 ≤ a₀ := by nlinarith
  exact ⟨h, g, a₀, z, hh, hg, hqc, hre, ha₀, hh0, hg0, hz, hzn, by linarith⟩

end HalfPlaneBohrRogosinski

end Papers.arxiv_2411_03352
