module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contador, Pedro Pérez-Aros, Emilio
   Vilches, "Differentiability and Approximation of Probability Functions under Gaussian Mixture
   Models", arXiv:2411.02721, https://arxiv.org/abs/2411.02721. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02721.Model

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Radial Boundary Function, Direction Dichotomy, and First-Order Calculus

Formalizes the sets of finite and infinite radial directions `F(x)` and `I(x)`, the extended
radial function `ρ_c(x, v) ∈ [0, ∞]`, Lemma 1 (`\label{firstderivative}`), Proposition 2
(`\label{lower_ineq}`), and the corrected implicit-function gradient formula
`\label{formula_gradient_rho}` from Appendix B of `arXiv:2411.02721` (2026-07-08).

## Main declarations

* `Papers.«arxiv-2411.02721».finDirSet`, `Papers.«arxiv-2411.02721».infDirSet`: finite and
  infinite direction sets `F(x)` and `I(x)` in `S^{m-1} × C`.
* `Papers.«arxiv-2411.02721».radialRadius`: extended radial boundary `ρ_c(x, v) : ℝ≥0∞`.
* `Papers.«arxiv-2411.02721».setOf_nonneg_ray_le_zero_eq`,
  `Papers.«arxiv-2411.02721».radialProb_eq_intervalIntegral_of_finDirSet`,
  `Papers.«arxiv-2411.02721».radialProb_eq_one_of_infDirSet`,
  `Papers.«arxiv-2411.02721».measurable_radialRadius_subtype`,
  `Papers.«arxiv-2411.02721».continuousAt_radialRadius`: interval representation,
  joint measurability on `U × S^{m-1} × C̃`, and joint `(x, v)`-continuity of `ρ_c`.
* `Papers.«arxiv-2411.02721».inner_gradient_radial_ge_of_finDirSet`: Proposition 2
  (`\label{lower_ineq}`), strict positivity of `⟨∇_z g(x, z(c) + ρ_c L(c) v), L(c) v⟩`.
* `Papers.«arxiv-2411.02721».hasStrictFDerivAt_radialRadius_toReal`,
  `Papers.«arxiv-2411.02721».hasGradientAt_radialRadius_toReal`,
  `Papers.«arxiv-2411.02721».contDiffAt_radialRadius_toReal`: `C¹` regularity and corrected
  gradient formula `\label{formula_gradient_rho}` (with the minus sign restored).

## Source correspondence

`Differentiability_Gaussian_Mixture_Models.tex` (`arXiv:2411.02721`,
2026-07-08), Appendix B:

* `\label{radius_function}`: `finDirSet`, `infDirSet`, `radialRadius`.
* `\label{firstderivative}` (Lemma 1): `setOf_nonneg_ray_le_zero_eq`,
  `radialProb_eq_intervalIntegral_of_finDirSet`, `radialProb_eq_one_of_infDirSet`,
  `measurable_radialRadius_subtype`, `continuousAt_radialRadius`,
  `hasGradientAt_radialRadius_toReal`, `contDiffAt_radialRadius_toReal`.
* Proposition 2 (`\label{lower_ineq}`): `inner_gradient_radial_ge_of_finDirSet`.

## Formalization notes

* `\label{firstderivative}` (`\label{formula_gradient_rho}`): the display formula omits the
  minus sign (`-∇_x g / ⟨∇_z g, L v⟩`), writes `\mathbb{B}_ε(\bar{x})` instead of `U` in
  `\eqref{repr_e}`, quantifies over all `c ∈ C` even though `\eqref{assumption1}` holds only
  `m`-almost everywhere, and writes `\eqref{lower_ineq}` without restricting to `(v, c) ∈ F(x)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Real Set Filter
open scoped Topology InnerProductSpace ENNReal NNReal ContDiff

namespace Papers.arxiv_2411_02721

/-! ### 1. Finite and Infinite Direction Sets and the Extended Radial Function -/

section DirectionSets

variable {n m : ℕ} {C : Type*}

/-- Set of finite radial directions at `x`:
`F(x) = {(v, c) ∈ S^{m-1} × C : ∃ r > 0, g(x, z(c) + r L(c) v) > 0}`. -/
def finDirSet (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × C) :=
  {p | ∃ r > (0 : ℝ), 0 < g x (z p.2 + r • (L p.2).toEuclideanLin (p.1 : _))}

/-- Definitional unfolding of `finDirSet`. -/
theorem finDirSet_def (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    finDirSet z L g x =
      {p | ∃ r > (0 : ℝ), 0 < g x (z p.2 + r • (L p.2).toEuclideanLin (p.1 : _))} := by
  rw [finDirSet]

/-- Membership characterization for `finDirSet`. -/
@[simp, grind =]
theorem mem_finDirSet_iff {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {p : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × C} :
    p ∈ finDirSet z L g x ↔
      ∃ r > (0 : ℝ), 0 < g x (z p.2 + r • (L p.2).toEuclideanLin (p.1 : _)) := by
  rw [finDirSet]
  rfl

/-- Set of infinite radial directions at `x`:
`I(x) = {(v, c) ∈ S^{m-1} × C : ∀ r > 0, g(x, z(c) + r L(c) v) < 0}`. -/
def infDirSet (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × C) :=
  {p | ∀ r > (0 : ℝ), g x (z p.2 + r • (L p.2).toEuclideanLin (p.1 : _)) < 0}

/-- Definitional unfolding of `infDirSet`. -/
theorem infDirSet_def (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    infDirSet z L g x =
      {p | ∀ r > (0 : ℝ), g x (z p.2 + r • (L p.2).toEuclideanLin (p.1 : _)) < 0} := by
  rw [infDirSet]

/-- Membership characterization for `infDirSet`. -/
@[simp, grind =]
theorem mem_infDirSet_iff {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {p : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × C} :
    p ∈ infDirSet z L g x ↔
      ∀ r > (0 : ℝ), g x (z p.2 + r • (L p.2).toEuclideanLin (p.1 : _)) < 0 := by
  rw [infDirSet]
  rfl

/-- The sets `F(x)` and `I(x)` are disjoint. -/
theorem disjoint_finDirSet_infDirSet (z : C → EuclideanSpace ℝ (Fin m))
    (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Disjoint (finDirSet z L g x) (infDirSet z L g x) := by
  rw [Set.disjoint_left]
  intro p hpF hpI
  obtain ⟨r, hr, hpos⟩ := (mem_finDirSet_iff).mp hpF
  have hneg := (mem_infDirSet_iff).mp hpI r hr
  linarith

/-- Whenever `g(x, ·)` is convex and `g(x, z(c)) < 0`, every direction `(v, c)` belongs to
either `F(x)` or `I(x)`. -/
theorem mem_finDirSet_or_mem_infDirSet_of_neg {z : C → EuclideanSpace ℝ (Fin m)}
    {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {c : C}
    (hg_cvx : ConvexOn ℝ Set.univ (g x)) (hneg : g x (z c) < 0)
    (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    (v, c) ∈ finDirSet z L g x ∨ (v, c) ∈ infDirSet z L g x := by
  by_cases hI : (v, c) ∈ infDirSet z L g x
  · exact Or.inr hI
  · left
    rw [mem_infDirSet_iff] at hI
    push Not at hI
    obtain ⟨r₀, hr₀, hr₀_nonneg⟩ := hI
    rw [mem_finDirSet_iff]
    refine ⟨2 * r₀, by positivity, ?_⟩
    let Lv := (L c).toEuclideanLin (v : _)
    have hmid : z c + r₀ • Lv = (1 / 2 : ℝ) • z c + (1 / 2 : ℝ) • (z c + (2 * r₀) • Lv) := by
      rw [smul_add, ← add_assoc, ← add_smul]
      norm_num
      rw [smul_smul]
      ring_nf
    have hcvx := hg_cvx.2 (Set.mem_univ (z c)) (Set.mem_univ (z c + (2 * r₀) • Lv))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [← hmid, smul_eq_mul, smul_eq_mul] at hcvx
    linarith

/-- If `g(·, ξ)` is continuous for each `ξ`, then `{x | (v, c) ∈ F(x)}` is open. -/
theorem isOpen_finDirSet_preimage {z : C → EuclideanSpace ℝ (Fin m)}
    {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hg_cont : ∀ ξ, Continuous (fun x ↦ g x ξ)) (c : C)
    (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    IsOpen {x : EuclideanSpace ℝ (Fin n) | (v, c) ∈ finDirSet z L g x} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨r, hr, hpos⟩ := (mem_finDirSet_iff).mp hx
  filter_upwards [(hg_cont (z c + r • (L c).toEuclideanLin (v : _))).continuousAt.eventually
    (Ioi_mem_nhds hpos)] with y hy
  exact (mem_finDirSet_iff).mpr ⟨r, hr, hy⟩

/-- Extended radial boundary function
`ρ_c(x, v) = sup {r ≥ 0 : g(x, z(c) + r L(c) v) ≤ 0} ∈ [0, ∞]`. -/
def radialRadius (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (c : C) (x : EuclideanSpace ℝ (Fin n))
    (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' {r : ℝ | 0 ≤ r ∧ g x (z c + r • (L c).toEuclideanLin (v : _)) ≤ 0})

/-- Definitional unfolding of `radialRadius`. -/
theorem radialRadius_def (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (c : C) (x : EuclideanSpace ℝ (Fin n))
    (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    radialRadius z L g c x v =
      sSup (ENNReal.ofReal ''
        {r : ℝ | 0 ≤ r ∧ g x (z c + r • (L c).toEuclideanLin (v : _)) ≤ 0}) := by
  rw [radialRadius]

/-- Evaluation formula for `radialRadius`. -/
@[simp, grind =]
theorem radialRadius_apply (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (c : C) (x : EuclideanSpace ℝ (Fin n))
    (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    radialRadius z L g c x v =
      sSup (ENNReal.ofReal ''
        {r : ℝ | 0 ≤ r ∧ g x (z c + r • (L c).toEuclideanLin (v : _)) ≤ 0}) := by
  rw [radialRadius]

end DirectionSets

/-! ### 2. Lemma 1: Interval Representation, Measurability, and Continuity of `ρ_c` -/

section LemmaOne

variable {n m : ℕ} {C : Type*}

private lemma ray_neg_of_lt_nonpos {g₀ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hcvx : ConvexOn ℝ Set.univ g₀) {z₀ dir : EuclideanSpace ℝ (Fin m)}
    (h0 : g₀ z₀ < 0) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hR : g₀ (z₀ + R • dir) ≤ 0) :
    g₀ (z₀ + r • dir) < 0 := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simpa using h0
  · have hR_pos : 0 < R := hr_pos.trans hrR
    let t : ℝ := r / R
    have ht0 : 0 ≤ t := div_nonneg hr hR_pos.le
    have ht1 : t < 1 := (div_lt_one hR_pos).mpr hrR
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have htr : t * R = r := div_mul_cancel₀ r hR_pos.ne'
    have hpt : (1 - t) • z₀ + t • (z₀ + R • dir) = z₀ + r • dir := by
      rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul, htr]
    have hineq := hcvx.2 (Set.mem_univ z₀) (Set.mem_univ (z₀ + R • dir)) h1t.le ht0
      (sub_add_cancel 1 t)
    rw [hpt, smul_eq_mul, smul_eq_mul] at hineq
    have hneg1 : (1 - t) * g₀ z₀ < 0 := mul_neg_of_pos_of_neg h1t h0
    have hnonpos : t * g₀ (z₀ + R • dir) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hR
    linarith

private lemma ray_pos_of_pos_le {g₀ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hcvx : ConvexOn ℝ Set.univ g₀) {z₀ dir : EuclideanSpace ℝ (Fin m)}
    (h0 : g₀ z₀ < 0) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) (hpos : 0 < g₀ (z₀ + r • dir)) :
    0 < g₀ (z₀ + R • dir) := by
  rcases eq_or_lt_of_le hrR with rfl | hlt
  · exact hpos
  · by_contra hle
    exact absurd (ray_neg_of_lt_nonpos hcvx h0 hr hlt (not_lt.mp hle)) (not_lt.mpr hpos.le)

private lemma ray_pos_of_zero_lt {g₀ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hcvx : ConvexOn ℝ Set.univ g₀) {z₀ dir : EuclideanSpace ℝ (Fin m)}
    (h0 : g₀ z₀ < 0) {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hz : g₀ (z₀ + r • dir) = 0) :
    0 < g₀ (z₀ + R • dir) := by
  by_contra hle
  exact absurd (ray_neg_of_lt_nonpos hcvx h0 hr.le hrR (not_lt.mp hle)) (by linarith)

private lemma ennreal_sSup_eq_top_of_forall_nat {S : Set ℝ≥0∞}
    (h : ∀ k : ℕ, (k : ℝ≥0∞) ≤ sSup S) : sSup S = ⊤ := by
  by_contra hne
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hne
  exact absurd (h k) (not_le_of_gt hk)

/-- Under `g(x, z(c)) < 0` and convexity in `ξ`, `ρ_c(x, v) = ∞` iff `(v, c) ∈ I(x)`. -/
theorem radialRadius_eq_top_iff {z : C → EuclideanSpace ℝ (Fin m)}
    {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {c : C}
    (hg_cvx : ConvexOn ℝ Set.univ (g x)) (hneg : g x (z c) < 0)
    (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    radialRadius z L g c x v = ⊤ ↔ (v, c) ∈ infDirSet z L g x := by
  rw [mem_infDirSet_iff]
  constructor
  · intro htop
    by_contra hnot
    push Not at hnot
    obtain ⟨r₀, hr₀, hr₀_nonneg⟩ := hnot
    have h2 : 0 < g x (z c + (2 * r₀) • (L c).toEuclideanLin (v : _)) := by
      rcases eq_or_lt_of_le hr₀_nonneg with h0 | hpos
      · exact ray_pos_of_zero_lt hg_cvx hneg hr₀ (by linarith) h0.symm
      · exact ray_pos_of_pos_le hg_cvx hneg hr₀.le (by linarith) hpos
    have hbdd : radialRadius z L g c x v ≤ ENNReal.ofReal (2 * r₀) := by
      rw [radialRadius_apply]
      refine sSup_le ?_
      rintro a ⟨r, ⟨hr, hr_le⟩, rfl⟩
      refine ENNReal.ofReal_le_ofReal (by
        by_contra hgt
        have hlt : 2 * r₀ < r := not_le.mp hgt
        have hneg' := ray_neg_of_lt_nonpos hg_cvx hneg (by positivity : (0 : ℝ) ≤ 2 * r₀) hlt hr_le
        linarith)
    rw [htop] at hbdd
    exact absurd hbdd (not_le_of_gt ENNReal.ofReal_lt_top)
  · intro hI
    rw [radialRadius_apply]
    refine ennreal_sSup_eq_top_of_forall_nat fun k ↦ ?_
    rcases k with _ | k
    · simp
    · refine le_sSup ⟨((k + 1 : ℕ) : ℝ), ⟨Nat.cast_nonneg _,
        (hI ((k + 1 : ℕ) : ℝ) (Nat.cast_pos.mpr (Nat.succ_pos k))).le⟩, ?_⟩
      exact ENNReal.ofReal_natCast (k + 1)

/-- Under `g(x, z(c)) < 0` and convexity in `ξ`, `ρ_c(x, v) < ∞` iff `(v, c) ∈ F(x)`. -/
theorem radialRadius_lt_top_iff {z : C → EuclideanSpace ℝ (Fin m)}
    {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {c : C}
    (hg_cvx : ConvexOn ℝ Set.univ (g x)) (hneg : g x (z c) < 0)
    (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    radialRadius z L g c x v < ⊤ ↔ (v, c) ∈ finDirSet z L g x := by
  rw [lt_top_iff_ne_top, ne_eq, radialRadius_eq_top_iff hg_cvx hneg]
  constructor
  · intro hnot
    exact (mem_finDirSet_or_mem_infDirSet_of_neg hg_cvx hneg v).resolve_right hnot
  · intro hF hI
    exact (Set.disjoint_left.mp (disjoint_finDirSet_infDirSet z L g x) hF hI)

/-- For `r ≥ 0`, under convexity and continuity of `g(x, ·)` and `g(x, z(c)) < 0`,
`ENNReal.ofReal r < ρ_c(x, v) ↔ g(x, z(c) + r L(c) v) < 0`. -/
theorem ofReal_lt_radialRadius_iff {z : C → EuclideanSpace ℝ (Fin m)}
    {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {c : C}
    (hg_cont : Continuous (g x)) (hg_cvx : ConvexOn ℝ Set.univ (g x)) (hneg : g x (z c) < 0)
    (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1) {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal r < radialRadius z L g c x v ↔
      g x (z c + r • (L c).toEuclideanLin (v : _)) < 0 := by
  constructor
  · intro hlt
    rw [radialRadius_apply, lt_sSup_iff] at hlt
    obtain ⟨a, ⟨s, ⟨hs, hs_le⟩, rfl⟩, hrs⟩ := hlt
    have hr_lt_s : r < s := by
      by_contra hle
      exact absurd hrs (not_lt_of_ge (ENNReal.ofReal_le_ofReal (not_lt.mp hle)))
    exact ray_neg_of_lt_nonpos hg_cvx hneg hr hr_lt_s hs_le
  · intro hg_lt
    let hray : ℝ → ℝ := fun t ↦ g x (z c + t • (L c).toEuclideanLin (v : _))
    have hray_cont : Continuous hray :=
      hg_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      (hray_cont.continuousAt.eventually (Iio_mem_nhds hg_lt))
    have ht_lt : hray (r + δ / 2) < 0 := hδ (by
      rw [Real.dist_eq, show r + δ / 2 - r = δ / 2 by ring, abs_of_pos (half_pos hδ_pos)]
      exact half_lt_self hδ_pos)
    have hmem : ENNReal.ofReal (r + δ / 2) ∈ ENNReal.ofReal ''
        {t : ℝ | 0 ≤ t ∧ g x (z c + t • (L c).toEuclideanLin (v : _)) ≤ 0} :=
      ⟨r + δ / 2, ⟨by linarith, ht_lt.le⟩, rfl⟩
    have hlt_enn : ENNReal.ofReal r < ENNReal.ofReal (r + δ / 2) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    rw [radialRadius_apply]
    exact lt_of_lt_of_le hlt_enn (le_sSup hmem)

/-- Under continuity and convexity of `g(x, ·)` and `g(x, z(c)) < 0`, `ρ_c(x, v) > 0`. -/
theorem radialRadius_pos {z : C → EuclideanSpace ℝ (Fin m)}
    {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {c : C}
    (hg_cont : Continuous (g x)) (hg_cvx : ConvexOn ℝ Set.univ (g x)) (hneg : g x (z c) < 0)
    (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    0 < radialRadius z L g c x v := by
  simpa using (ofReal_lt_radialRadius_iff hg_cont hg_cvx hneg v le_rfl).mpr (by simpa using hneg)

/-- When `(v, c) ∈ F(x)`, `(ρ_c(x, v)).toReal > 0`. -/
theorem radialRadius_toReal_pos {z : C → EuclideanSpace ℝ (Fin m)}
    {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {c : C}
    (hg_cont : Continuous (g x)) (hg_cvx : ConvexOn ℝ Set.univ (g x)) (hneg : g x (z c) < 0)
    {v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1} (hfin : (v, c) ∈ finDirSet z L g x) :
    0 < (radialRadius z L g c x v).toReal :=
  ENNReal.toReal_pos (radialRadius_pos hg_cont hg_cvx hneg v).ne'
    ((radialRadius_lt_top_iff hg_cvx hneg v).mpr hfin).ne

/-- When `(v, c) ∈ F(x)`, `g(x, z(c) + ρ_c(x, v) L(c) v) = 0`. -/
theorem g_radialRadius_toReal_eq_zero {z : C → EuclideanSpace ℝ (Fin m)}
    {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {c : C}
    (hg_cont : Continuous (g x)) (hg_cvx : ConvexOn ℝ Set.univ (g x)) (hneg : g x (z c) < 0)
    {v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1} (hfin : (v, c) ∈ finDirSet z L g x) :
    g x (z c + (radialRadius z L g c x v).toReal • (L c).toEuclideanLin (v : _)) = 0 := by
  let r₀ := (radialRadius z L g c x v).toReal
  have hr₀_pos : 0 < r₀ := radialRadius_toReal_pos hg_cont hg_cvx hneg hfin
  have hlt_top : radialRadius z L g c x v < ⊤ := (radialRadius_lt_top_iff hg_cvx hneg v).mpr hfin
  have hnot_lt : ¬ g x (z c + r₀ • (L c).toEuclideanLin (v : _)) < 0 := by
    intro hlt
    have h1 := (ofReal_lt_radialRadius_iff hg_cont hg_cvx hneg v hr₀_pos.le).mpr hlt
    rw [ENNReal.ofReal_toReal hlt_top.ne] at h1
    exact lt_irrefl _ h1
  have hle : g x (z c + r₀ • (L c).toEuclideanLin (v : _)) ≤ 0 := by
    let hray : ℝ → ℝ := fun t ↦ g x (z c + t • (L c).toEuclideanLin (v : _))
    have hray_cont : Continuous hray :=
      hg_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hseq : Tendsto (fun k : ℕ ↦ r₀ - r₀ / (k + 2 : ℝ)) atTop (𝓝 r₀) := by
      have h0 : Tendsto (fun k : ℕ ↦ r₀ / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    have hneg_ev : ∀ k : ℕ, hray (r₀ - r₀ / (k + 2 : ℝ)) ≤ 0 := fun k ↦ by
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hk_ge : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have ht_nonneg : 0 ≤ r₀ - r₀ / (k + 2 : ℝ) := by
        have : r₀ / ((k : ℝ) + 2) ≤ r₀ := div_le_self hr₀_pos.le hk_ge.le
        linarith
      have ht_lt : r₀ - r₀ / (k + 2 : ℝ) < r₀ := by
        have : 0 < r₀ / ((k : ℝ) + 2) := div_pos hr₀_pos hk_pos
        linarith
      have h_enn : ENNReal.ofReal (r₀ - r₀ / (k + 2 : ℝ)) < radialRadius z L g c x v := by
        rw [← ENNReal.ofReal_toReal hlt_top.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mpr ht_lt
      exact ((ofReal_lt_radialRadius_iff hg_cont hg_cvx hneg v ht_nonneg).mp h_enn).le
    exact le_of_tendsto (hray_cont.continuousAt.tendsto.comp hseq)
      (Filter.Eventually.of_forall hneg_ev)
  exact le_antisymm hle (not_lt.mp hnot_lt)

/-- **Lemma 1 (Interval representation)**: for `(x, v, c)` with `g(x, z(c)) < 0` and continuous
convex `g(x, ·)`, `{r ≥ 0 : g(x, z(c) + r L(c) v) ≤ 0} = {r ≥ 0 : ENNReal.ofReal r ≤ ρ_c(x, v)}`. -/
theorem setOf_nonneg_ray_le_zero_eq {z : C → EuclideanSpace ℝ (Fin m)}
    {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {c : C}
    (hg_cont : Continuous (g x)) (hg_cvx : ConvexOn ℝ Set.univ (g x)) (hneg : g x (z c) < 0)
    (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    {r : ℝ | 0 ≤ r ∧ g x (z c + r • (L c).toEuclideanLin (v : _)) ≤ 0} =
      {r : ℝ | 0 ≤ r ∧ ENNReal.ofReal r ≤ radialRadius z L g c x v} := by
  ext r
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun hr ↦ ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · rw [radialRadius_apply]
    exact le_sSup ⟨r, ⟨hr, hle⟩, rfl⟩
  · rcases eq_or_lt_of_le hle with heq | hlt
    · rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simpa using hneg.le
      · have hfin_enn : radialRadius z L g c x v < ⊤ := heq ▸ ENNReal.ofReal_lt_top
        have hfin : (v, c) ∈ finDirSet z L g x :=
          (radialRadius_lt_top_iff hg_cvx hneg v).mp hfin_enn
        have hr_eq : r = (radialRadius z L g c x v).toReal := by
          rw [← heq, ENNReal.toReal_ofReal hr]
        rw [hr_eq, g_radialRadius_toReal_eq_zero hg_cont hg_cvx hneg hfin]
    · exact ((ofReal_lt_radialRadius_iff hg_cont hg_cvx hneg v hr).mp hlt).le

/-- Specialization of `setOf_nonneg_ray_le_zero_eq` on `F(x)` to `[0, ρ_c(x, v)]`. -/
theorem setOf_nonneg_ray_le_zero_eq_Icc {z : C → EuclideanSpace ℝ (Fin m)}
    {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {c : C}
    (hg_cont : Continuous (g x)) (hg_cvx : ConvexOn ℝ Set.univ (g x)) (hneg : g x (z c) < 0)
    {v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1} (hfin : (v, c) ∈ finDirSet z L g x) :
    {r : ℝ | 0 ≤ r ∧ g x (z c + r • (L c).toEuclideanLin (v : _)) ≤ 0} =
      Icc (0 : ℝ) (radialRadius z L g c x v).toReal := by
  rw [setOf_nonneg_ray_le_zero_eq hg_cont hg_cvx hneg v]
  have hlt_top : radialRadius z L g c x v < ⊤ := (radialRadius_lt_top_iff hg_cvx hneg v).mpr hfin
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  refine and_congr_right fun hr ↦ ?_
  have hiff := ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg (a := radialRadius z L g c x v))
    (p := r)
  rw [ENNReal.ofReal_toReal hlt_top.ne] at hiff
  exact hiff

/-- Representation `\eqref{repr_e}` of `e_c(x, v)` when `(v, c) ∈ F(x)`:
`e_c(x, v) = ∫ r in 0..ρ_c(x, v).toReal, χ_m(r)`. -/
theorem radialProb_eq_intervalIntegral_of_finDirSet
    {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {c : C}
    (hg_cont : Continuous (g x)) (hg_cvx : ConvexOn ℝ Set.univ (g x)) (hneg : g x (z c) < 0)
    {v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1} (hfin : (v, c) ∈ finDirSet z L g x) :
    radialProb z L g c x v =
      ∫ r in (0 : ℝ)..(radialRadius z L g c x v).toReal, TauCeti.Probability.chiPDFReal m 1 r := by
  have hr₀ : 0 ≤ (radialRadius z L g c x v).toReal := ENNReal.toReal_nonneg
  have hset : Ioi (0 : ℝ) ∩ {r : ℝ | g x (z c + r • (L c).toEuclideanLin (v : _)) ≤ 0} =
      Ioc (0 : ℝ) (radialRadius z L g c x v).toReal := by
    ext r
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_ofPred_eq, Set.mem_Ioc]
    constructor
    · rintro ⟨hr_pos, hle⟩
      have hmem : r ∈ {r : ℝ | 0 ≤ r ∧ g x (z c + r • (L c).toEuclideanLin (v : _)) ≤ 0} :=
        ⟨hr_pos.le, hle⟩
      rw [setOf_nonneg_ray_le_zero_eq_Icc hg_cont hg_cvx hneg hfin] at hmem
      exact ⟨hr_pos, hmem.2⟩
    · rintro ⟨hr_pos, hr_le⟩
      have hmem : r ∈ Icc (0 : ℝ) (radialRadius z L g c x v).toReal := ⟨hr_pos.le, hr_le⟩
      rw [← setOf_nonneg_ray_le_zero_eq_Icc hg_cont hg_cvx hneg hfin] at hmem
      exact ⟨hr_pos, hmem.2⟩
  rw [radialProb_apply, hset, intervalIntegral.integral_of_le hr₀]

/-- Representation `\eqref{repr_e}` of `e_c(x, v)` when `(v, c) ∈ I(x)`: `e_c(x, v) = 1`. -/
theorem radialProb_eq_one_of_infDirSet [NeZero m]
    {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {c : C}
    {v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1} (hinf : (v, c) ∈ infDirSet z L g x) :
    radialProb z L g c x v = 1 := by
  have hset : Ioi (0 : ℝ) ∩ {r : ℝ | g x (z c + r • (L c).toEuclideanLin (v : _)) ≤ 0} =
      Ioi (0 : ℝ) := by
    ext r
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro hr
    exact ((mem_infDirSet_iff).mp hinf r hr).le
  rw [radialProb_apply, hset, integral_chiPDFReal_Ioi]

private lemma measurable_apply_euclideanLin_rad {α : Type*} [MeasurableSpace α]
    {L : α → Matrix (Fin m) (Fin m) ℝ} {v : α → EuclideanSpace ℝ (Fin m)}
    (hL : Measurable L) (hv : Measurable v) :
    Measurable fun a ↦ (L a).toEuclideanLin (v a) := by
  have hcoord : ∀ i : Fin m, Measurable fun a : α ↦ (L a).toEuclideanLin (v a) i := fun i ↦ by
    have heq : (fun a : α ↦ (L a).toEuclideanLin (v a) i) =
        fun a ↦ ∑ j : Fin m, L a i j * v a j := by
      ext a
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.mul ?_ ?_
    · exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hL)
    · exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hv
  have htoLp : Measurable (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) := by fun_prop
  have heq_all :
      (fun a : α ↦ (L a).toEuclideanLin (v a)) =
        fun a ↦ WithLp.toLp 2 (fun i ↦ (L a).toEuclideanLin (v a) i) := by
    ext a i; rfl
  rw [heq_all]
  exact htoLp.comp (measurable_pi_iff.mpr hcoord)

/-- **Lemma 1 (Joint measurability of `ρ`)**: on `U × S^{m-1} × C̃` where `g(x, z(c)) < 0`,
`(x, v, c) ↦ ρ_c(x, v)` is jointly Borel measurable into `[0, ∞]`. -/
theorem measurable_radialRadius_subtype [MeasurableSpace C]
    {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hz : Measurable z) (hL : Measurable L) (hg_cont : Continuous (Function.uncurry g))
    (hg_cvx : ∀ x, ConvexOn ℝ Set.univ (g x))
    (U : Set (EuclideanSpace ℝ (Fin n))) (C_sl : Set C)
    (hsl : ∀ x ∈ U, ∀ c ∈ C_sl, g x (z c) < 0) :
    Measurable (fun p : (U × sphere (0 : EuclideanSpace ℝ (Fin m)) 1) × C_sl ↦
      radialRadius z L g p.2.1 p.1.1.1 p.1.2) := by
  refine measurable_of_Ioi fun a ↦ ?_
  induction a using ENNReal.recTopCoe with
  | top => simp
  | coe r =>
    have hpre :
        (fun p : (U × sphere (0 : EuclideanSpace ℝ (Fin m)) 1) × C_sl ↦
            radialRadius z L g p.2.1 p.1.1.1 p.1.2) ⁻¹' Ioi (r : ℝ≥0∞) =
          {p | g p.1.1.1 (z p.2.1 + (r : ℝ) • (L p.2.1).toEuclideanLin (p.1.2.1 : _)) < 0} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq]
      have hgx : Continuous (g p.1.1.1) :=
        hg_cont.comp (continuous_const.prodMk continuous_id)
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ofReal_lt_radialRadius_iff hgx (hg_cvx p.1.1.1) (hsl p.1.1.1 p.1.1.2 p.2.1 p.2.2)
        p.1.2 r.2
    rw [hpre]
    have hLv : Measurable (fun p : (U × sphere (0 : EuclideanSpace ℝ (Fin m)) 1) × C_sl ↦
        (L p.2.1).toEuclideanLin (p.1.2.1 : _)) :=
      measurable_apply_euclideanLin_rad
        (hL.comp (measurable_subtype_coe.comp measurable_snd))
        (continuous_subtype_val.measurable.comp
          (measurable_snd.comp measurable_fst))
    have harg : Measurable (fun p : (U × sphere (0 : EuclideanSpace ℝ (Fin m)) 1) × C_sl ↦
        (p.1.1.1, z p.2.1 + (r : ℝ) • (L p.2.1).toEuclideanLin (p.1.2.1 : _))) := by
      refine (continuous_subtype_val.measurable.comp (measurable_fst.comp measurable_fst)).prodMk ?_
      exact (hz.comp (measurable_subtype_coe.comp measurable_snd)).add
        (hLv.const_smul (r : ℝ))
    exact (hg_cont.measurable.comp harg) measurableSet_Iio

private lemma continuous_rayShift (z : C → EuclideanSpace ℝ (Fin m))
    (L : C → Matrix (Fin m) (Fin m) ℝ)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hg_cont : Continuous (Function.uncurry g)) (c : C) (r : ℝ) :
    Continuous fun p : EuclideanSpace ℝ (Fin n) × sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
      g p.1 (z c + r • (L c).toEuclideanLin (p.2 : _)) := by
  have hlin : Continuous fun p : EuclideanSpace ℝ (Fin n) ×
      sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦ (L c).toEuclideanLin (p.2 : _) :=
    ((L c).toEuclideanLin.continuous_of_finiteDimensional).comp
      (continuous_subtype_val.comp continuous_snd)
  have hsmul : Continuous fun p : EuclideanSpace ℝ (Fin n) ×
      sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦ r • (L c).toEuclideanLin (p.2 : _) :=
    hlin.const_smul r
  exact hg_cont.comp (continuous_fst.prodMk (continuous_const.add hsmul))

/-- **Lemma 1 (Joint `(x, v)`-continuity of `ρ_c`)**: at any `(x, v)` with `x ∈ U` where
`g(y, z(c)) < 0` on open `U`, `(x', v') ↦ ρ_c(x', v')` is continuous into `[0, ∞]`. -/
theorem continuousAt_radialRadius {z : C → EuclideanSpace ℝ (Fin m)}
    {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hg_cont : Continuous (Function.uncurry g))
    (hg_cvx : ∀ x, ConvexOn ℝ Set.univ (g x))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {c : C}
    (hsl : ∀ y ∈ U, g y (z c) < 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
      radialRadius z L g c p.1 p.2) (x, v) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · induction a using ENNReal.recTopCoe with
    | top => exact absurd ha not_top_lt
    | coe r =>
      have hgx : Continuous (g x) := hg_cont.comp (continuous_const.prodMk continuous_id)
      have hlt : g x (z c + (r : ℝ) • (L c).toEuclideanLin (v : _)) < 0 := by
        dsimp only at ha
        rw [← ENNReal.ofReal_coe_nnreal] at ha
        exact (ofReal_lt_radialRadius_iff hgx (hg_cvx x) (hsl x hx) v r.2).mp ha
      have hcont_p := continuous_rayShift z L hg_cont c (r : ℝ)
      have hU_nhds : ∀ᶠ p : EuclideanSpace ℝ (Fin n) × sphere (0 : EuclideanSpace ℝ (Fin m)) 1
          in 𝓝 (x, v), p.1 ∈ U :=
        continuousAt_fst.preimage_mem_nhds (hU.mem_nhds hx)
      filter_upwards [hU_nhds, hcont_p.continuousAt.eventually (Iio_mem_nhds hlt)] with p hp1 hp2
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ofReal_lt_radialRadius_iff (hg_cont.comp (continuous_const.prodMk continuous_id))
        (hg_cvx p.1) (hsl p.1 hp1) p.2 r.2).mpr hp2
  · induction b using ENNReal.recTopCoe with
    | top =>
      have hfin : (v, c) ∈ finDirSet z L g x :=
        (radialRadius_lt_top_iff (hg_cvx x) (hsl x hx) v).mp hb
      obtain ⟨r, hr_pos, hg_pos⟩ := (mem_finDirSet_iff).mp hfin
      have hcont_p := continuous_rayShift z L hg_cont c r
      have hU_nhds : ∀ᶠ p : EuclideanSpace ℝ (Fin n) × sphere (0 : EuclideanSpace ℝ (Fin m)) 1
          in 𝓝 (x, v), p.1 ∈ U :=
        continuousAt_fst.preimage_mem_nhds (hU.mem_nhds hx)
      filter_upwards [hU_nhds, hcont_p.continuousAt.eventually (Ioi_mem_nhds hg_pos)] with p hp1 hp2
      exact (radialRadius_lt_top_iff (hg_cvx p.1) (hsl p.1 hp1) p.2).mpr
        ((mem_finDirSet_iff).mpr ⟨r, hr_pos, hp2⟩)
    | coe r =>
      have hgx : Continuous (g x) := hg_cont.comp (continuous_const.prodMk continuous_id)
      have hlt_top : radialRadius z L g c x v < ⊤ := lt_of_lt_of_le hb le_top
      have hfin : (v, c) ∈ finDirSet z L g x :=
        (radialRadius_lt_top_iff (hg_cvx x) (hsl x hx) v).mp hlt_top
      let r₀ : ℝ := (radialRadius z L g c x v).toReal
      have hr₀_lt : r₀ < (r : ℝ) := by
        have h1 : ENNReal.ofReal r₀ < ENNReal.ofReal (r : ℝ) := by
          simpa only [r₀, ENNReal.ofReal_toReal hlt_top.ne, ENNReal.ofReal_coe_nnreal] using hb
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mp h1
      let r' : ℝ := (r₀ + (r : ℝ)) / 2
      have hr₀_nn : 0 ≤ r₀ := ENNReal.toReal_nonneg
      have hr_nn : 0 ≤ (r : ℝ) := r.2
      have hr'_nonneg : 0 ≤ r' := by dsimp only [r']; linarith
      have hr'_gt : r₀ < r' := by dsimp only [r']; linarith
      have hr'_lt : r' < (r : ℝ) := by dsimp only [r']; linarith
      have hg_pos : 0 < g x (z c + r' • (L c).toEuclideanLin (v : _)) := by
        by_contra hle
        push Not at hle
        have hmem : r' ∈ {t : ℝ | 0 ≤ t ∧ g x (z c + t • (L c).toEuclideanLin (v : _)) ≤ 0} :=
          ⟨hr'_nonneg, hle⟩
        rw [setOf_nonneg_ray_le_zero_eq_Icc hgx (hg_cvx x) (hsl x hx) hfin] at hmem
        exact not_le_of_gt hr'_gt hmem.2
      have hcont_p := continuous_rayShift z L hg_cont c r'
      have hU_nhds : ∀ᶠ p : EuclideanSpace ℝ (Fin n) × sphere (0 : EuclideanSpace ℝ (Fin m)) 1
          in 𝓝 (x, v), p.1 ∈ U :=
        continuousAt_fst.preimage_mem_nhds (hU.mem_nhds hx)
      filter_upwards [hU_nhds, hcont_p.continuousAt.eventually (Ioi_mem_nhds hg_pos)] with p hp1 hp2
      have hnot_lt : ¬ (ENNReal.ofReal r' < radialRadius z L g c p.1 p.2) := by
        intro hlt'
        have hneg' := (ofReal_lt_radialRadius_iff
          (hg_cont.comp (continuous_const.prodMk continuous_id)) (hg_cvx p.1) (hsl p.1 hp1)
          p.2 hr'_nonneg).mp hlt'
        linarith
      have hle_enn : radialRadius z L g c p.1 p.2 ≤ ENNReal.ofReal r' := not_lt.mp hnot_lt
      have hlt_enn : ENNReal.ofReal r' < (r : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hr'_nonneg hr'_lt)).mpr hr'_lt
      exact lt_of_le_of_lt hle_enn hlt_enn

end LemmaOne

/-! ### 3. Proposition 2 (`\label{lower_ineq}`) and `C¹` Gradient Formula -/

section ImplicitCalculus

variable {n m : ℕ} {C : Type*}

/-- **Proposition 2 (`\label{lower_ineq}`)**: When `g(x, z(c)) < 0`, `g(x, ·)` is convex and
differentiable at `z(c) + ρ_c(x, v) L(c) v`, and `(v, c) ∈ F(x)`, the directional derivative of `g`
along `L(c) v` at the radial boundary satisfies
`⟨∇_z g(x, z(c) + ρ_c(x, v) L(c) v), L(c) v⟩ ≥ - g(x, z(c)) / ρ_c(x, v) > 0`. -/
theorem inner_gradient_radial_ge_of_finDirSet {z : C → EuclideanSpace ℝ (Fin m)}
    {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {c : C} {v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1}
    (hg_cont : Continuous (g x)) (hg_cvx : ConvexOn ℝ Set.univ (g x))
    (hg_diff : DifferentiableAt ℝ (g x)
      (z c + (radialRadius z L g c x v).toReal • (L c).toEuclideanLin (v : _)))
    (hneg : g x (z c) < 0) (hfin : (v, c) ∈ finDirSet z L g x) :
    0 < -g x (z c) / (radialRadius z L g c x v).toReal ∧
      -g x (z c) / (radialRadius z L g c x v).toReal ≤
        inner ℝ (gradient (g x)
          (z c + (radialRadius z L g c x v).toReal • (L c).toEuclideanLin (v : _)))
          ((L c).toEuclideanLin (v : _)) := by
  let r₀ : ℝ := (radialRadius z L g c x v).toReal
  let Lv : EuclideanSpace ℝ (Fin m) := (L c).toEuclideanLin (v : _)
  have hr₀_pos : 0 < r₀ := radialRadius_toReal_pos hg_cont hg_cvx hneg hfin
  have hg_zero : g x (z c + r₀ • Lv) = 0 := g_radialRadius_toReal_eq_zero hg_cont hg_cvx hneg hfin
  have hpos_div : 0 < -g x (z c) / r₀ := div_pos (neg_pos.mpr hneg) hr₀_pos
  refine ⟨hpos_div, ?_⟩
  let hray : ℝ → ℝ := fun t ↦ g x (z c + t • Lv)
  have hray_cvx : ConvexOn ℝ Set.univ hray := by
    refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    have hpt : z c + (a • t₁ + b • t₂) • Lv =
        a • (z c + t₁ • Lv) + b • (z c + t₂ • Lv) := by
      simp only [smul_eq_mul]
      calc z c + (a * t₁ + b * t₂) • Lv
          = (1 : ℝ) • z c + (a * t₁) • Lv + (b * t₂) • Lv := by
              rw [one_smul, add_smul, add_assoc]
        _ = (a + b) • z c + a • (t₁ • Lv) + b • (t₂ • Lv) := by
              rw [hab, mul_smul, mul_smul]
        _ = a • (z c + t₁ • Lv) + b • (z c + t₂ • Lv) := by
              rw [add_smul, smul_add, smul_add]
              abel
    dsimp only [hray]
    rw [hpt]
    exact hg_cvx.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hline : HasDerivAt (fun t : ℝ ↦ z c + t • Lv) Lv r₀ := by
    simpa using ((hasDerivAt_id r₀).smul_const Lv).const_add (z c)
  have hray_deriv : HasDerivAt hray
      (inner ℝ (gradient (g x) (z c + r₀ • Lv)) Lv) r₀ := by
    have hcomp := hg_diff.hasGradientAt.hasFDerivAt.comp_hasDerivAt r₀ hline
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
  have hsl := hray_cvx.slope_le_of_hasDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ r₀)
    hr₀_pos hray_deriv
  rw [slope_def_field] at hsl
  dsimp only [hray] at hsl
  rw [zero_smul, add_zero, sub_zero, hg_zero, zero_sub] at hsl
  exact hsl

/-- **Proposition 2 (Interval-set formulation `\label{lower_ineq}`)**: if
`{r ≥ 0 : g(x, z(c) + r L(c) v) ≤ 0} = Icc 0 r₀` on `(v, c) ∈ F(x)`, then `r₀ > 0` and
`⟨∇_z g(x, z(c) + r₀ L(c) v), L(c) v⟩ ≥ - r₀⁻¹ * g(x, z(c)) > 0`. -/
theorem inner_gradient_ge_of_setOf_nonneg_ray_eq_Icc {z : C → EuclideanSpace ℝ (Fin m)}
    {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {c : C}
    (hg_cont : Continuous (g x)) (hg_cvx : ConvexOn ℝ Set.univ (g x))
    (hneg : g x (z c) < 0) {v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1}
    (hfin : (v, c) ∈ finDirSet z L g x) {r₀ : ℝ}
    (hset : {r : ℝ | 0 ≤ r ∧ g x (z c + r • (L c).toEuclideanLin (v : _)) ≤ 0} = Icc 0 r₀)
    (hg_diff : DifferentiableAt ℝ (g x) (z c + r₀ • (L c).toEuclideanLin (v : _))) :
    0 < -r₀⁻¹ * g x (z c) ∧
      -r₀⁻¹ * g x (z c) ≤
        inner ℝ (gradient (g x) (z c + r₀ • (L c).toEuclideanLin (v : _)))
          ((L c).toEuclideanLin (v : _)) := by
  have hr₀_eq : r₀ = (radialRadius z L g c x v).toReal := by
    have hset2 := setOf_nonneg_ray_le_zero_eq_Icc hg_cont hg_cvx hneg hfin
    rw [hset] at hset2
    have hmem1 : (radialRadius z L g c x v).toReal ∈ Icc 0 r₀ := by
      rw [hset2]
      exact ⟨ENNReal.toReal_nonneg, le_rfl⟩
    have hr₀_nonneg : 0 ≤ r₀ := by
      have h0 : (0 : ℝ) ∈ Icc 0 r₀ := by
        rw [hset2]
        exact ⟨le_rfl, ENNReal.toReal_nonneg⟩
      exact h0.2
    have hmem2 : r₀ ∈ Icc 0 (radialRadius z L g c x v).toReal := by
      rw [← hset2]
      exact ⟨hr₀_nonneg, le_rfl⟩
    exact le_antisymm hmem2.2 hmem1.2
  rw [hr₀_eq] at hg_diff ⊢
  have hmain := inner_gradient_radial_ge_of_finDirSet hg_cont hg_cvx hg_diff hneg hfin
  refine ⟨?_, ?_⟩ <;> linarith [hmain.1, hmain.2,
    show -g x (z c) / (radialRadius z L g c x v).toReal =
      -(radialRadius z L g c x v).toReal⁻¹ * g x (z c) by ring]

private noncomputable def rayEval (z : C → EuclideanSpace ℝ (Fin m))
    (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (c : C) (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  g p.1 (z c + p.2 • (L c).toEuclideanLin (v : _))

private lemma contDiff_rayEval (z : C → EuclideanSpace ℝ (Fin m))
    (L : C → Matrix (Fin m) (Fin m) ℝ)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    (c : C) (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    ContDiff ℝ 1 (rayEval z L g c v) := by
  have hmap : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (p.1, z c + p.2 • (L c).toEuclideanLin (v : _))) := by
    refine contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.smul contDiff_const))
  exact hg.comp hmap

private lemma hasFDerivAt_rayEval (z : C → EuclideanSpace ℝ (Fin m))
    (L : C → Matrix (Fin m) (Fin m) ℝ)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    (c : C) (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1)
    (x₀ : EuclideanSpace ℝ (Fin n)) (r₀ : ℝ) :
    HasFDerivAt (rayEval z L g c v)
      (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
          (gradient (fun y ↦ g y (z c + r₀ • (L c).toEuclideanLin (v : _))) x₀)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ) +
       ((inner ℝ (gradient (g x₀) (z c + r₀ • (L c).toEuclideanLin (v : _)))
          ((L c).toEuclideanLin (v : _))) •
        ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) (x₀, r₀) := by
  let ξ₀ : EuclideanSpace ℝ (Fin m) := z c + r₀ • (L c).toEuclideanLin (v : _)
  let Lv : EuclideanSpace ℝ (Fin m) := (L c).toEuclideanLin (v : _)
  have hg_diff : DifferentiableAt ℝ (Function.uncurry g) (x₀, ξ₀) :=
    (hg.differentiable one_ne_zero).differentiableAt
  have hd_x : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ g y ξ₀) x₀ :=
    hg_diff.comp (g := Function.uncurry g) (f := fun y : EuclideanSpace ℝ (Fin n) ↦ (y, ξ₀)) x₀
      (differentiableAt_id.prodMk (differentiableAt_const ξ₀))
  have hd_z : DifferentiableAt ℝ (g x₀) ξ₀ :=
    hg_diff.comp (g := Function.uncurry g) (f := fun ξ : EuclideanSpace ℝ (Fin m) ↦ (x₀, ξ)) ξ₀
      ((differentiableAt_const x₀).prodMk differentiableAt_id)
  have hg_x : HasFDerivAt (fun y ↦ g y ξ₀)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
        (gradient (fun y ↦ g y ξ₀) x₀)) x₀ := hd_x.hasGradientAt.hasFDerivAt
  have hg_z : HasFDerivAt (g x₀)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)))
        (gradient (g x₀) ξ₀)) ξ₀ := hd_z.hasGradientAt.hasFDerivAt
  have h_inl : HasFDerivAt (fun y ↦ g y ξ₀)
      ((fderiv ℝ (Function.uncurry g) (x₀, ξ₀)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod 0)) x₀ :=
    hg_diff.hasFDerivAt.comp (g := Function.uncurry g)
      (f := fun y : EuclideanSpace ℝ (Fin n) ↦ (y, ξ₀)) x₀
      ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const ξ₀ x₀))
  have h_inr : HasFDerivAt (g x₀)
      ((fderiv ℝ (Function.uncurry g) (x₀, ξ₀)).comp
        ((0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))))) ξ₀ :=
    hg_diff.hasFDerivAt.comp (g := Function.uncurry g)
      (f := fun ξ : EuclideanSpace ℝ (Fin m) ↦ (x₀, ξ)) ξ₀
      ((hasFDerivAt_const x₀ ξ₀).prodMk (hasFDerivAt_id ξ₀))
  have h1 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.1, z c + p.2 • Lv))
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).prod
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).smulRight Lv)) (x₀, r₀) := by
    refine (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).hasFDerivAt.prodMk ?_
    simpa using ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).hasFDerivAt.smul_const
      Lv).const_add (z c)
  have hcomp := hg_diff.hasFDerivAt.comp (x₀, r₀) h1
  have hderiv_eq :
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
          (gradient (fun y ↦ g y (z c + r₀ • (L c).toEuclideanLin (v : _))) x₀) ∘L
          ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ +
        inner ℝ (gradient (g x₀) (z c + r₀ • (L c).toEuclideanLin (v : _)))
          ((L c).toEuclideanLin (v : _)) •
          ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ) =
      (fderiv ℝ (Function.uncurry g) (x₀, ξ₀) ∘L
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).prod
          ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).smulRight Lv)) := by
    refine ContinuousLinearMap.ext fun ⟨dx, dr⟩ ↦ ?_
    have hsplit : (dx, dr • Lv) =
        (((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod 0) dx) +
        (((0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))) (dr • Lv)) := by
      ext <;> simp
    have h1eq := DFunLike.congr_fun (hg_x.unique h_inl) dx
    have h2eq := DFunLike.congr_fun (hg_z.unique h_inr) (dr • Lv)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_snd', add_apply, smul_apply, smul_eq_mul]
    simp only [ContinuousLinearMap.comp_apply] at h1eq h2eq
    rw [hsplit, map_add, ← h1eq, ← h2eq]
    simp [Lv, mul_comm]
    ring
  rw [hderiv_eq]
  exact hcomp

/-- **Lemma 1 (`C¹` regularity and gradient formula `\label{formula_gradient_rho}`)**:
When `g` is `C¹` on `ℝ^n × ℝ^m`, convex in `ξ`, `g(x₀, z(c)) < 0`, and `(v, c) ∈ F(x₀)`,
`x ↦ (ρ_c(x, v)).toReal` is `C¹` at `x₀` (`ContDiffAt ℝ 1`) and satisfies the implicit-function
gradient formula (with the corrected minus sign):
`∇_x ρ_c(x₀, v) = - ∇_x g(x₀, z(c) + ρ_c(x₀, v) L(c) v) /`
`⟨∇_z g(x₀, z(c) + ρ_c(x₀, v) L(c) v), L(c) v⟩`. -/
theorem hasStrictFDerivAt_and_contDiffAt_radialRadius_toReal
    {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    (hg_cvx : ∀ x, ConvexOn ℝ Set.univ (g x))
    {x₀ : EuclideanSpace ℝ (Fin n)} {c : C} (hneg : g x₀ (z c) < 0)
    {v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1} (hfin : (v, c) ∈ finDirSet z L g x₀) :
    let r₀ := (radialRadius z L g c x₀ v).toReal
    let denom := inner ℝ (gradient (g x₀) (z c + r₀ • (L c).toEuclideanLin (v : _)))
      ((L c).toEuclideanLin (v : _))
    let grad_x := gradient (fun y ↦ g y (z c + r₀ • (L c).toEuclideanLin (v : _))) x₀
    HasStrictFDerivAt (fun x ↦ (radialRadius z L g c x v).toReal)
      ((-denom⁻¹) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) grad_x) x₀ ∧
      ContDiffAt ℝ 1 (fun x ↦ (radialRadius z L g c x v).toReal) x₀ ∧
      gradient (fun x ↦ (radialRadius z L g c x v).toReal) x₀ = (-denom⁻¹) • grad_x := by
  intro r₀ denom grad_x
  have hg_cont : Continuous (Function.uncurry g) := hg.continuous
  have hgx₀_cont : Continuous (g x₀) := hg_cont.comp (continuous_const.prodMk continuous_id)
  have hgx₀_diff : DifferentiableAt ℝ (g x₀) (z c + r₀ • (L c).toEuclideanLin (v : _)) :=
    (hg.differentiable one_ne_zero).differentiableAt.comp _
      ((differentiableAt_const x₀).prodMk differentiableAt_id)
  have hdenom_pos : 0 < denom := by
    have hlow := inner_gradient_radial_ge_of_finDirSet hgx₀_cont (hg_cvx x₀) hgx₀_diff hneg hfin
    exact lt_of_lt_of_le hlow.1 hlow.2
  have hdenom_ne : denom ≠ 0 := hdenom_pos.ne'
  have cdf : ContDiffAt ℝ 1 (rayEval z L g c v) (x₀, r₀) :=
    (contDiff_rayEval z L hg c v).contDiffAt
  have hfd := hasFDerivAt_rayEval z L hg c v x₀ r₀
  have h_inr : fderiv ℝ (rayEval z L g c v) (x₀, r₀) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) denom := by
    rw [hfd.fderiv]
    ext
    simp [denom, mul_comm]
  have if₂ : (fderiv ℝ (rayEval z L g c v) (x₀, r₀) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.equivOfInverse
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) denom)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) denom⁻¹)
      (fun t ↦ by
        simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
          mul_assoc, mul_inv_cancel₀ hdenom_ne, mul_one])
      (fun t ↦ by
        simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
          mul_assoc, inv_mul_cancel₀ hdenom_ne, mul_one]), ?_⟩
    rw [h_inr]
    rfl
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := cdf.implicitFunction one_ne_zero if₂
  have hφ_self : φ x₀ = r₀ := cdf.implicitFunction_apply_self one_ne_zero if₂
  have hφ_ev : ∀ᶠ x in 𝓝 x₀, rayEval z L g c v (x, φ x) = rayEval z L g c v (x₀, r₀) :=
    cdf.eventually_apply_implicitFunction one_ne_zero if₂
  have hr₀_pos : 0 < r₀ := radialRadius_toReal_pos hgx₀_cont (hg_cvx x₀) hneg hfin
  have hφ_cont : ContinuousAt φ x₀ :=
    (cdf.contDiffAt_implicitFunction one_ne_zero if₂).continuousAt
  have hφ_pos : ∀ᶠ x in 𝓝 x₀, 0 < φ x :=
    hφ_cont.eventually (by rw [hφ_self]; exact Ioi_mem_nhds hr₀_pos)
  have hneg_ev : ∀ᶠ x in 𝓝 x₀, g x (z c) < 0 := by
    have hcont_z : Continuous fun x ↦ g x (z c) :=
      hg_cont.comp (continuous_id.prodMk continuous_const)
    exact hcont_z.continuousAt.eventually (Iio_mem_nhds hneg)
  have heq_ev : (fun x ↦ (radialRadius z L g c x v).toReal) =ᶠ[𝓝 x₀] φ := by
    filter_upwards [hφ_ev, hφ_pos, hneg_ev] with x hx_eq hx_pos hx_neg
    have hgx_cont : Continuous (g x) := hg_cont.comp (continuous_const.prodMk continuous_id)
    have hval : g x (z c + φ x • (L c).toEuclideanLin (v : _)) = 0 := by
      have h0 : rayEval z L g c v (x₀, r₀) = 0 :=
        g_radialRadius_toReal_eq_zero hgx₀_cont (hg_cvx x₀) hneg hfin
      dsimp only [rayEval] at hx_eq h0
      rw [h0] at hx_eq
      exact hx_eq
    have hnot_lt : ¬ (ENNReal.ofReal (φ x) < radialRadius z L g c x v) := by
      intro hlt
      have hlt0 := (ofReal_lt_radialRadius_iff hgx_cont (hg_cvx x) hx_neg v hx_pos.le).mp hlt
      linarith
    have hle : radialRadius z L g c x v ≤ ENNReal.ofReal (φ x) := not_lt.mp hnot_lt
    have hge : ENNReal.ofReal (φ x) ≤ radialRadius z L g c x v := by
      rw [radialRadius_apply]
      exact le_sSup ⟨φ x, ⟨hx_pos.le, hval.le⟩, rfl⟩
    have henn : radialRadius z L g c x v = ENNReal.ofReal (φ x) := le_antisymm hle hge
    rw [henn, ENNReal.toReal_ofReal hx_pos.le]
  have hstrict_φ := cdf.hasStrictFDerivAt_implicitFunction one_ne_zero if₂
  have hderiv_eq :
      -(fderiv ℝ (rayEval z L g c v) (x₀, r₀) ∘L
          ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ).inverse ∘L
        (fderiv ℝ (rayEval z L g c v) (x₀, r₀) ∘L
          ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) =
      (-denom⁻¹) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) grad_x := by
    have hinv : (fderiv ℝ (rayEval z L g c v) (x₀, r₀) ∘L
        ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ).inverse =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) denom⁻¹ := by
      have if2' : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) denom).IsInvertible := by
        simpa only [h_inr] using if₂
      rw [h_inr, ContinuousLinearMap.inverse]
      split_ifs with h_unused
      · ext
        simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul, one_mul]
        refine (if2'.choose).symm_apply_eq.mpr ?_
        have hch := DFunLike.congr_fun if2'.choose_spec denom⁻¹
        simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.smulRight_apply,
          one_apply_eq_self, smul_eq_mul] at hch
        rw [hch, inv_mul_cancel₀ hdenom_ne]
      · exact absurd if2' h_unused
    rw [hinv, hfd.fderiv]
    ext dx
    simp [grad_x, mul_comm]
  rw [hderiv_eq] at hstrict_φ
  have hstrict_rho : HasStrictFDerivAt (fun x ↦ (radialRadius z L g c x v).toReal)
      ((-denom⁻¹) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) grad_x) x₀ :=
    hstrict_φ.congr_of_eventuallyEq heq_ev.symm
  have hcd_rho : ContDiffAt ℝ 1 (fun x ↦ (radialRadius z L g c x v).toReal) x₀ :=
    (cdf.contDiffAt_implicitFunction one_ne_zero if₂).congr_of_eventuallyEq heq_ev
  have hgrad_rho : gradient (fun x ↦ (radialRadius z L g c x v).toReal) x₀ =
      (-denom⁻¹) • grad_x := by
    have hfd_rho := hstrict_rho.hasFDerivAt
    rw [gradient, hfd_rho.fderiv, map_smul, LinearIsometryEquiv.symm_apply_apply]
  exact ⟨hstrict_rho, hcd_rho, hgrad_rho⟩

/-- Gradient formula `\eqref{formula_gradient_rho}` for `x ↦ (ρ_c(x, v)).toReal` on `F(x₀)`. -/
theorem gradient_radialRadius_toReal_eq {z : C → EuclideanSpace ℝ (Fin m)}
    {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    (hg_cvx : ∀ x, ConvexOn ℝ Set.univ (g x))
    {x₀ : EuclideanSpace ℝ (Fin n)} {c : C} (hneg : g x₀ (z c) < 0)
    {v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1} (hfin : (v, c) ∈ finDirSet z L g x₀) :
    let r₀ := (radialRadius z L g c x₀ v).toReal
    gradient (fun x ↦ (radialRadius z L g c x v).toReal) x₀ =
      (-(inner ℝ (gradient (g x₀) (z c + r₀ • (L c).toEuclideanLin (v : _)))
        ((L c).toEuclideanLin (v : _)))⁻¹) •
        gradient (fun y ↦ g y (z c + r₀ • (L c).toEuclideanLin (v : _))) x₀ :=
  (hasStrictFDerivAt_and_contDiffAt_radialRadius_toReal hg hg_cvx hneg hfin).2.2

end ImplicitCalculus

end Papers.arxiv_2411_02721
