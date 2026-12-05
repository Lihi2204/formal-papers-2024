module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Olimov Umrbek, "Description of fixed points of an infinite dimensional operator",
arXiv:2412.06443 (v1), https://arxiv.org/abs/2412.06443. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2412_06443.Reduction

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic

/-!
# Invariant Sets and Diagonal Fixed Points (`arXiv:2412.06443`)

Formalization of Sections 3.1 (Invariant sets) and 3.2 (On the invariant set `M₀`) and the
diagonal fixed-point analysis in Olimov Umrbek, *Description of fixed points of an infinite
dimensional operator* (`arXiv:2412.06443`).

For the symmetric case `L₁ = L₂ = L`, we prove:
- Lemma 3: invariance of `M₋ = {(x, y) ∈ ℝ²₊ | x < y}`, `M₀ = {(x, y) ∈ ℝ²₊ | x = y}`, and
  `M₊ = {(x, y) ∈ ℝ²₊ | x > y}` under `W`.
- Complete, self-contained proof of the diagonal fixed-point classification for
  `f(x) = L * ((1 + x) / (1 + θ + 2x))²` on `(0, ∞)` (cited from Olimov–Rozikov 2023 in
  Section 3.2): defining the exact bifurcation thresholds `lHat₁ θ` and `lHat₂ θ` for `θ > 17`,
  we prove that `f` has:
  1. a unique positive fixed point when `0 < θ ≤ 17` and `L > 0`, or `θ > 17` and
     `L < lHat₁ θ` or `L > lHat₂ θ`;
  2. two distinct positive fixed points when `θ > 17` and `L = lHat₁ θ` or `L = lHat₂ θ`;
  3. three distinct positive fixed points when `θ > 17` and `lHat₁ θ < L < lHat₂ θ`.
- Equivalence between diagonal fixed points `f(x) = x` (`x > 0`) and positive real roots `u = √x`
  of the cubic `2u³ - √L u² + (θ + 1) u - √L = 0`.
- Algebraic verification of the Cardano root formulas `u₁, u₂, u₃` over `ℂ` whenever `N ≠ 0`.

## Main declarations

- `setMNeg`, `setMZero`, `setMPos`: invariant sets `M₋`, `M₀`, `M₊`.
- `twoDimOperator_mapsTo_MNeg`, `twoDimOperator_mapsTo_MZero`, `twoDimOperator_mapsTo_MPos`:
  Lemma 3.
- `diagMap`: the 1D restriction `f(x) = L * ((1 + x) / (1 + θ + 2x))²`.
- `lHat₁`, `lHat₂`, `lHat₁_def`, `lHat₂_def`: the bifurcation curves `L̂₁(θ)` and `L̂₂(θ)` and
  their defining equations.
- `diagCubic`, `diagAux`: the cubic `2u³ - √L u² + (θ + 1)u - √L` and rational level-set
  function `g(u) = u (2u² + θ + 1) / (u² + 1)`.
- `diagMap_fixed_iff_diagCubic_eq_zero`: `f(x) = x ↔ diagCubic θ L (√x) = 0` for `x > 0`.
- `diagFixSet`: the set `{x > 0 | diagMap θ L x = x}` of positive diagonal fixed points.
- `diagFixSet_eq_singleton`, `diagFixSet_eq_pair`, `diagFixSet_eq_triple_of_mem_Ioo`: exact
  cardinality and ordered element characterization of positive fixed points of `f`
  (Section 3.2, items 1–3).
- `cardanoRadicand`, `cardanoU₁`, `cardanoU₂`, `cardanoU₃`, `cardanoU₁_def`, `cardanoU₂_def`,
  `cardanoU₃_def`, `cardanoU₁_is_root`, `cardanoU₂_is_root`, `cardanoU₃_is_root`: verification
  that the Cardano formulas satisfy `2u³ - s u² + (θ + 1)u - s = 0` in `ℂ` whenever `s² = L` and
  `N ≠ 0`.

## Source correspondence

- Section 3.1, Lemma 3: `setMNeg`, `setMZero`, `setMPos`, `twoDimOperator_fst_sub_snd`,
  `twoDimOperator_mapsTo_MNeg`, `twoDimOperator_mapsTo_MZero`, `twoDimOperator_mapsTo_MPos`.
- Section 3.2, Equation `(9)`: `diagMap`, `lHat₁`, `lHat₂`,
  `diagFixSet_eq_singleton`, `diagFixSet_eq_pair`, `diagFixSet_eq_triple_of_mem_Ioo`.
- Section 3 (diagonal case `x = y`, Cardano formulas): `diagCubic`,
  `diagMap_fixed_iff_diagCubic_eq_zero`, `cardanoRadicand`, `cardanoU₁`, `cardanoU₂`,
  `cardanoU₃`, `cardanoU₁_is_root`, `cardanoU₂_is_root`, `cardanoU₃_is_root`.

## Formalization Notes

In Section 3.2 item 1), the printed text writes `L ∉ (L̂₁, L̂₂)`, which overlaps with item 2) at
the endpoints `L = L̂₁` and `L = L̂₂`; the sharp condition is `L < L̂₁` or `L > L̂₂` (i.e.,
`L ∉ [L̂₁, L̂₂]`). See `README.md#formalization-notes`.
-/

open Filter Set Topology

namespace Papers.arxiv_2412_06443

public section

/-- The set `M₋ = {(x, y) ∈ ℝ²₊ | x < y}`. -/
def setMNeg : Set (ℝ × ℝ) :=
  { z | z ∈ PosQuad ∧ z.1 < z.2 }

/-- The diagonal set `M₀ = {(x, y) ∈ ℝ²₊ | x = y}`. -/
def setMZero : Set (ℝ × ℝ) :=
  { z | z ∈ PosQuad ∧ z.1 = z.2 }

/-- The set `M₊ = {(x, y) ∈ ℝ²₊ | x > y}`. -/
def setMPos : Set (ℝ × ℝ) :=
  { z | z ∈ PosQuad ∧ z.2 < z.1 }

@[simp, grind =]
theorem mem_setMNeg_iff {z : ℝ × ℝ} : z ∈ setMNeg ↔ z ∈ PosQuad ∧ z.1 < z.2 := by
  rfl

@[simp, grind =]
theorem mem_setMZero_iff {z : ℝ × ℝ} : z ∈ setMZero ↔ z ∈ PosQuad ∧ z.1 = z.2 := by
  rfl

@[simp, grind =]
theorem mem_setMPos_iff {z : ℝ × ℝ} : z ∈ setMPos ↔ z ∈ PosQuad ∧ z.2 < z.1 := by
  rfl

/-- Difference identity for the symmetric two-dimensional operator:
`(W z).1 - (W z).2 = L * ((z.1 - z.2) * (2 + z.1 + z.2) / (1 + θ + z.1 + z.2)²)`. -/
theorem twoDimOperator_fst_sub_snd (θ L : ℝ) (z : ℝ × ℝ) :
    (twoDimOperator θ L L z).1 - (twoDimOperator θ L L z).2 =
      L * (((z.1 - z.2) * (2 + z.1 + z.2)) / (1 + θ + z.1 + z.2) ^ 2) := by
  simp only [twoDimOperator_fst, twoDimOperator_snd, div_pow]
  ring

/-- Invariance of `M₋`: `twoDimOperator θ L L` maps `setMNeg` into itself when `θ > 0` and
`L > 0`. -/
theorem twoDimOperator_mapsTo_MNeg {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) :
    MapsTo (twoDimOperator θ L L) setMNeg setMNeg := by
  intro z hz
  have hpos := (mem_posQuad_iff).mp hz.1
  refine ⟨twoDimOperator_mem_posQuad hθ hL hL hz.1, ?_⟩
  have hdiff := twoDimOperator_fst_sub_snd θ L z
  have hden : 0 < (1 + θ + z.1 + z.2) ^ 2 := sq_pos_of_pos (by linarith [hpos.1, hpos.2])
  have hnum : (z.1 - z.2) * (2 + z.1 + z.2) < 0 :=
    mul_neg_of_neg_of_pos (by linarith [hz.2]) (by linarith [hpos.1, hpos.2])
  have hneg : (twoDimOperator θ L L z).1 - (twoDimOperator θ L L z).2 < 0 := by
    rw [hdiff]
    exact mul_neg_of_pos_of_neg hL (div_neg_of_neg_of_pos hnum hden)
  linarith

/-- Invariance of `M₀`: `twoDimOperator θ L L` maps `setMZero` into itself when `θ > 0` and
`L > 0`. -/
theorem twoDimOperator_mapsTo_MZero {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) :
    MapsTo (twoDimOperator θ L L) setMZero setMZero := by
  intro z hz
  refine ⟨twoDimOperator_mem_posQuad hθ hL hL hz.1, ?_⟩
  have hdiff := twoDimOperator_fst_sub_snd θ L z
  rw [hz.2, sub_self, zero_mul, zero_div, mul_zero] at hdiff
  linarith

/-- Invariance of `M₊`: `twoDimOperator θ L L` maps `setMPos` into itself when `θ > 0` and
`L > 0`. -/
theorem twoDimOperator_mapsTo_MPos {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) :
    MapsTo (twoDimOperator θ L L) setMPos setMPos := by
  intro z hz
  have hpos := (mem_posQuad_iff).mp hz.1
  refine ⟨twoDimOperator_mem_posQuad hθ hL hL hz.1, ?_⟩
  have hdiff := twoDimOperator_fst_sub_snd θ L z
  have hden : 0 < (1 + θ + z.1 + z.2) ^ 2 := sq_pos_of_pos (by linarith [hpos.1, hpos.2])
  have hnum : 0 < (z.1 - z.2) * (2 + z.1 + z.2) :=
    mul_pos (by linarith [hz.2]) (by linarith [hpos.1, hpos.2])
  have hpos' : 0 < (twoDimOperator θ L L z).1 - (twoDimOperator θ L L z).2 := by
    rw [hdiff]
    exact mul_pos hL (div_pos hnum hden)
  linarith

/-- The one-dimensional diagonal restriction `f(x) = L * ((1 + x) / (1 + θ + 2x))²`. -/
noncomputable def diagMap (θ L x : ℝ) : ℝ :=
  L * ((1 + x) / (1 + θ + 2 * x)) ^ 2

theorem diagMap_def (θ L x : ℝ) :
    diagMap θ L x = L * ((1 + x) / (1 + θ + 2 * x)) ^ 2 := by
  rfl

/-- On the diagonal `z = (x, x)`, `W(x, x) = (f(x), f(x))`. -/
@[simp, grind =]
theorem twoDimOperator_diag (θ L x : ℝ) :
    twoDimOperator θ L L (x, x) = (diagMap θ L x, diagMap θ L x) := by
  ext <;> simp only [twoDimOperator_fst, twoDimOperator_snd, diagMap_def] <;> ring_nf

/-- When `θ = 1`, `f(x) = L / 4` identically for `x > 0`. -/
theorem diagMap_one (L : ℝ) {x : ℝ} (hx : 0 < x) : diagMap 1 L x = L / 4 := by
  rw [diagMap_def]
  have hne : 1 + x ≠ 0 := by linarith
  have hfrac : (1 + x) / (1 + 1 + 2 * x) = 1 / 2 := by
    field_simp [hne]
    ring
  rw [hfrac]
  ring

/-- Lower diagonal bifurcation threshold
`L̂₁(θ) = (2θ² + 76θ - 142 - (2θ - 34) √(θ² - 18θ + 17)) / 16`. -/
noncomputable def lHat₁ (θ : ℝ) : ℝ :=
  (2 * θ ^ 2 + 76 * θ - 142 - (2 * θ - 34) * Real.sqrt (θ ^ 2 - 18 * θ + 17)) / 16

/-- Upper diagonal bifurcation threshold
`L̂₂(θ) = (2θ² + 76θ - 142 + (2θ - 34) √(θ² - 18θ + 17)) / 16`. -/
noncomputable def lHat₂ (θ : ℝ) : ℝ :=
  (2 * θ ^ 2 + 76 * θ - 142 + (2 * θ - 34) * Real.sqrt (θ ^ 2 - 18 * θ + 17)) / 16

theorem lHat₁_def (θ : ℝ) :
    lHat₁ θ =
      (2 * θ ^ 2 + 76 * θ - 142 - (2 * θ - 34) * Real.sqrt (θ ^ 2 - 18 * θ + 17)) / 16 := by
  rfl

theorem lHat₂_def (θ : ℝ) :
    lHat₂ θ =
      (2 * θ ^ 2 + 76 * θ - 142 + (2 * θ - 34) * Real.sqrt (θ ^ 2 - 18 * θ + 17)) / 16 := by
  rfl

/-- For `θ > 17`, `θ² - 18θ + 17 > 0`. -/
theorem disc_theta_pos {θ : ℝ} (hθ : 17 < θ) : 0 < θ ^ 2 - 18 * θ + 17 := by
  have h : θ ^ 2 - 18 * θ + 17 = (θ - 1) * (θ - 17) := by ring
  rw [h]
  exact mul_pos (by linarith) (by linarith)

/-- For `θ > 17`, `lHat₁ θ < lHat₂ θ`. -/
theorem lHat₁_lt_lHat₂ {θ : ℝ} (hθ : 17 < θ) : lHat₁ θ < lHat₂ θ := by
  rw [lHat₁_def, lHat₂_def]
  have hsqrt : 0 < Real.sqrt (θ ^ 2 - 18 * θ + 17) := Real.sqrt_pos.mpr (disc_theta_pos hθ)
  have hcoef : 0 < 2 * θ - 34 := by linarith
  have hmul : 0 < (2 * θ - 34) * Real.sqrt (θ ^ 2 - 18 * θ + 17) := mul_pos hcoef hsqrt
  linarith

theorem lHat₁_add_lHat₂ (θ : ℝ) : lHat₁ θ + lHat₂ θ = (θ ^ 2 + 38 * θ - 71) / 4 := by
  rw [lHat₁_def, lHat₂_def]
  ring

theorem lHat₁_mul_lHat₂ {θ : ℝ} (hθ : 17 ≤ θ) : lHat₁ θ * lHat₂ θ = 2 * (θ + 1) ^ 3 := by
  rw [lHat₁_def, lHat₂_def]
  have hnn : 0 ≤ θ ^ 2 - 18 * θ + 17 := by nlinarith
  have hsq : Real.sqrt (θ ^ 2 - 18 * θ + 17) ^ 2 = θ ^ 2 - 18 * θ + 17 := Real.sq_sqrt hnn
  have h1 :
      ((2 * θ ^ 2 + 76 * θ - 142 - (2 * θ - 34) * Real.sqrt (θ ^ 2 - 18 * θ + 17)) / 16) *
      ((2 * θ ^ 2 + 76 * θ - 142 + (2 * θ - 34) * Real.sqrt (θ ^ 2 - 18 * θ + 17)) / 16) =
      ((2 * θ ^ 2 + 76 * θ - 142) ^ 2 -
        (2 * θ - 34) ^ 2 * Real.sqrt (θ ^ 2 - 18 * θ + 17) ^ 2) / 256 := by ring
  rw [h1, hsq]
  ring

/-- For `θ > 17`, `0 < lHat₁ θ`. -/
theorem lHat₁_pos {θ : ℝ} (hθ : 17 < θ) : 0 < lHat₁ θ := by
  have hsum : 0 < lHat₁ θ + lHat₂ θ := by
    rw [lHat₁_add_lHat₂]
    nlinarith
  have hprod : 0 < lHat₁ θ * lHat₂ θ := by
    rw [lHat₁_mul_lHat₂ (le_of_lt hθ)]
    positivity
  have hlt : lHat₁ θ < lHat₂ θ := lHat₁_lt_lHat₂ hθ
  nlinarith

/-- The diagonal cubic function `u ↦ 2u³ - √L u² + (θ + 1)u - √L`. -/
noncomputable def diagCubic (θ L u : ℝ) : ℝ :=
  2 * u ^ 3 - Real.sqrt L * u ^ 2 + (θ + 1) * u - Real.sqrt L

theorem diagCubic_def (θ L u : ℝ) :
    diagCubic θ L u = 2 * u ^ 3 - Real.sqrt L * u ^ 2 + (θ + 1) * u - Real.sqrt L := by
  rfl

/-- The auxiliary rational function `g(u) = u (2u² + θ + 1) / (u² + 1)`, whose level sets
`g(u) = √L` are precisely the roots of `diagCubic θ L u = 0`. -/
noncomputable def diagAux (θ u : ℝ) : ℝ :=
  u * (2 * u ^ 2 + θ + 1) / (u ^ 2 + 1)

theorem diagAux_def (θ u : ℝ) : diagAux θ u = u * (2 * u ^ 2 + θ + 1) / (u ^ 2 + 1) := by
  rfl

/-- `diagCubic θ L u = 0` if and only if `diagAux θ u = √L`. -/
theorem diagCubic_eq_zero_iff_diagAux {θ L u : ℝ} :
    diagCubic θ L u = 0 ↔ diagAux θ u = Real.sqrt L := by
  have hpos : 0 < u ^ 2 + 1 := by positivity
  rw [diagCubic_def, diagAux_def, div_eq_iff (ne_of_gt hpos)]
  constructor <;> intro h <;> linarith

/-- Equivalence between positive diagonal fixed points `f(x) = x` and positive roots `u = √x`
of `diagCubic θ L u = 0`. -/
theorem diagMap_fixed_iff_diagCubic_eq_zero {θ L x : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hx : 0 < x) :
    diagMap θ L x = x ↔ diagCubic θ L (Real.sqrt x) = 0 := by
  have hden : 0 < 1 + θ + 2 * x := by linarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
  have hsqL : Real.sqrt L ^ 2 = L := Real.sq_sqrt (le_of_lt hL)
  rw [diagMap_def, diagCubic_def]
  constructor
  · intro h
    have h1 : (Real.sqrt L * ((1 + x) / (1 + θ + 2 * x))) ^ 2 = Real.sqrt x ^ 2 := by
      rw [mul_pow, hsqL, hsqx, h]
    have hpos1 : 0 ≤ Real.sqrt L * ((1 + x) / (1 + θ + 2 * x)) := by positivity
    have h2 : Real.sqrt L * ((1 + x) / (1 + θ + 2 * x)) = Real.sqrt x := by
      nlinarith
    have h3 : Real.sqrt L * (1 + x) = Real.sqrt x * (1 + θ + 2 * x) := by
      rwa [mul_div_assoc', div_eq_iff (ne_of_gt hden)] at h2
    have hcube : Real.sqrt x ^ 3 = x * Real.sqrt x := by
      calc Real.sqrt x ^ 3 = Real.sqrt x ^ 2 * Real.sqrt x := by ring
        _ = x * Real.sqrt x := by rw [hsqx]
    rw [hcube, hsqx]
    linarith
  · intro h
    have hcube : Real.sqrt x ^ 3 = x * Real.sqrt x := by
      calc Real.sqrt x ^ 3 = Real.sqrt x ^ 2 * Real.sqrt x := by ring
        _ = x * Real.sqrt x := by rw [hsqx]
    rw [hcube, hsqx] at h
    have h3 : Real.sqrt L * (1 + x) = Real.sqrt x * (1 + θ + 2 * x) := by linarith
    have h2 : Real.sqrt L * ((1 + x) / (1 + θ + 2 * x)) = Real.sqrt x := by
      rw [mul_div_assoc', div_eq_iff (ne_of_gt hden)]
      exact h3
    have h1 : (Real.sqrt L * ((1 + x) / (1 + θ + 2 * x))) ^ 2 = Real.sqrt x ^ 2 := by
      rw [h2]
    rw [mul_pow, hsqL, hsqx] at h1
    exact h1

/-- Every real root of `diagCubic θ L u = 0` is strictly positive when `θ > 0` and `L > 0`. -/
theorem pos_of_diagCubic_eq_zero {θ L u : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hu : diagCubic θ L u = 0) : 0 < u := by
  by_contra hle
  push Not at hle
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have h1 : 2 * u ^ 3 ≤ 0 := by nlinarith [sq_nonneg u]
  have h2 : 0 ≤ Real.sqrt L * u ^ 2 := by positivity
  have h3 : (θ + 1) * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hle
  rw [diagCubic_def] at hu
  linarith

/-- Derivative of `diagAux θ` at `u`. -/
theorem hasDerivAt_diagAux (θ u : ℝ) :
    HasDerivAt (diagAux θ)
      ((2 * u ^ 4 + (5 - θ) * u ^ 2 + (θ + 1)) / (u ^ 2 + 1) ^ 2) u := by
  have hden : u ^ 2 + 1 ≠ 0 := by positivity
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
    simpa using hasDerivAt_pow 2 u
  have hnum : HasDerivAt (fun t : ℝ ↦ t * (2 * t ^ 2 + θ + 1))
      (1 * (2 * u ^ 2 + θ + 1) + u * (2 * (2 * u))) u :=
    (hasDerivAt_id u).mul (((hp.const_mul 2).add_const θ).add_const 1)
  have hbot : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * u) u := hp.add_const 1
  have hq := hnum.div hbot hden
  have hfn : ((fun t : ℝ ↦ t * (2 * t ^ 2 + θ + 1)) / fun t : ℝ ↦ t ^ 2 + 1) = diagAux θ := rfl
  rw [hfn] at hq
  convert hq using 1
  ring

/-- `diagAux θ` is continuous on `ℝ`. -/
theorem continuous_diagAux (θ : ℝ) : Continuous (diagAux θ) := by
  unfold diagAux
  fun_prop (disch := intro u; positivity)

/-- Lower critical point `u₁(θ)` of `diagAux θ` for `θ > 17`:
`u₁² = ((θ - 5) - √(θ² - 18θ + 17)) / 4`. -/
noncomputable def critU₁ (θ : ℝ) : ℝ :=
  Real.sqrt (((θ - 5) - Real.sqrt (θ ^ 2 - 18 * θ + 17)) / 4)

/-- Upper critical point `u₂(θ)` of `diagAux θ` for `θ > 17`:
`u₂² = ((θ - 5) + √(θ² - 18θ + 17)) / 4`. -/
noncomputable def critU₂ (θ : ℝ) : ℝ :=
  Real.sqrt (((θ - 5) + Real.sqrt (θ ^ 2 - 18 * θ + 17)) / 4)

private theorem critT₁_pos {θ : ℝ} (hθ : 17 < θ) :
    0 < ((θ - 5) - Real.sqrt (θ ^ 2 - 18 * θ + 17)) / 4 := by
  have h1 : 0 < θ - 5 := by linarith
  have h2 : θ ^ 2 - 18 * θ + 17 < (θ - 5) ^ 2 := by nlinarith
  have h3 : Real.sqrt (θ ^ 2 - 18 * θ + 17) < θ - 5 := by
    rw [Real.sqrt_lt' h1]
    exact h2
  linarith

private theorem critT₂_pos {θ : ℝ} (hθ : 17 < θ) :
    0 < ((θ - 5) + Real.sqrt (θ ^ 2 - 18 * θ + 17)) / 4 := by
  have h1 : 0 < θ - 5 := by linarith
  have h2 : 0 ≤ Real.sqrt (θ ^ 2 - 18 * θ + 17) := Real.sqrt_nonneg _
  linarith

private theorem critU₁_pos {θ : ℝ} (hθ : 17 < θ) : 0 < critU₁ θ :=
  Real.sqrt_pos.mpr (critT₁_pos hθ)

theorem critU₁_lt_critU₂ {θ : ℝ} (hθ : 17 < θ) : critU₁ θ < critU₂ θ := by
  rw [critU₁, critU₂]
  apply Real.sqrt_lt_sqrt (le_of_lt (critT₁_pos hθ))
  have hsqrt : 0 < Real.sqrt (θ ^ 2 - 18 * θ + 17) := Real.sqrt_pos.mpr (disc_theta_pos hθ)
  linarith

private theorem critU₂_pos {θ : ℝ} (hθ : 17 < θ) : 0 < critU₂ θ :=
  lt_trans (critU₁_pos hθ) (critU₁_lt_critU₂ hθ)

/-- Key algebraic identity linking the critical values of `diagAux θ` to `lHat₁ θ` and `lHat₂ θ`. -/
private theorem critVal_sq_eq {θ s t : ℝ} (hs : s ^ 2 = θ ^ 2 - 18 * θ + 17)
    (ht : 4 * t = θ - 5 + s) (htpos : 0 < t) :
    t * (2 * t + θ + 1) ^ 2 / (t + 1) ^ 2 =
      (2 * θ ^ 2 + 76 * θ - 142 - (2 * θ - 34) * s) / 16 := by
  have hquad : 2 * t ^ 2 + (5 - θ) * t + (θ + 1) = 0 := by nlinarith [hs, ht]
  have htp1 : t + 1 ≠ 0 := by linarith
  rw [div_eq_iff (pow_ne_zero 2 htp1)]
  have hs_eq : s = 4 * t - (θ - 5) := by linarith
  rw [hs_eq]
  have hid :
      16 * (t * (2 * t + θ + 1) ^ 2) -
        (2 * θ ^ 2 + 76 * θ - 142 - (2 * θ - 34) * (4 * t - (θ - 5))) * (t + 1) ^ 2 =
      (2 * t ^ 2 + (5 - θ) * t + (θ + 1)) * (4 * (θ - 9) * t - 4 * (θ + 7)) := by
    ring
  rw [hquad, zero_mul] at hid
  linarith

/-- Local maximum value of `diagAux θ` at `critU₁ θ` equals `√(lHat₂ θ)`. -/
theorem diagAux_critU₁ {θ : ℝ} (hθ : 17 < θ) :
    diagAux θ (critU₁ θ) = Real.sqrt (lHat₂ θ) := by
  have hu : 0 < critU₁ θ := critU₁_pos hθ
  have hval_pos : 0 < diagAux θ (critU₁ θ) := by
    rw [diagAux_def]
    positivity
  have hL2_pos : 0 < lHat₂ θ := lt_trans (lHat₁_pos hθ) (lHat₁_lt_lHat₂ hθ)
  rw [eq_comm, Real.sqrt_eq_iff_eq_sq (le_of_lt hL2_pos) (le_of_lt hval_pos)]
  set r := Real.sqrt (θ ^ 2 - 18 * θ + 17)
  have hr : (-r) ^ 2 = θ ^ 2 - 18 * θ + 17 := by
    rw [neg_sq]
    exact Real.sq_sqrt (le_of_lt (disc_theta_pos hθ))
  set t := ((θ - 5) - r) / 4
  have htpos : 0 < t := critT₁_pos hθ
  have hsq : critU₁ θ ^ 2 = t := Real.sq_sqrt (le_of_lt htpos)
  have hg : diagAux θ (critU₁ θ) ^ 2 = t * (2 * t + θ + 1) ^ 2 / (t + 1) ^ 2 := by
    rw [diagAux_def, div_pow, mul_pow, hsq]
  rw [hg, critVal_sq_eq hr (by dsimp [t]; ring) htpos, lHat₂_def]
  ring

/-- Local minimum value of `diagAux θ` at `critU₂ θ` equals `√(lHat₁ θ)`. -/
theorem diagAux_critU₂ {θ : ℝ} (hθ : 17 < θ) :
    diagAux θ (critU₂ θ) = Real.sqrt (lHat₁ θ) := by
  have hu : 0 < critU₂ θ := critU₂_pos hθ
  have hval_pos : 0 < diagAux θ (critU₂ θ) := by
    rw [diagAux_def]
    positivity
  have hL1_pos : 0 < lHat₁ θ := lHat₁_pos hθ
  rw [eq_comm, Real.sqrt_eq_iff_eq_sq (le_of_lt hL1_pos) (le_of_lt hval_pos)]
  set r := Real.sqrt (θ ^ 2 - 18 * θ + 17)
  have hr : r ^ 2 = θ ^ 2 - 18 * θ + 17 := Real.sq_sqrt (le_of_lt (disc_theta_pos hθ))
  set t := ((θ - 5) + r) / 4
  have htpos : 0 < t := critT₂_pos hθ
  have hsq : critU₂ θ ^ 2 = t := Real.sq_sqrt (le_of_lt htpos)
  have hg : diagAux θ (critU₂ θ) ^ 2 = t * (2 * t + θ + 1) ^ 2 / (t + 1) ^ 2 := by
    rw [diagAux_def, div_pow, mul_pow, hsq]
  rw [hg, critVal_sq_eq hr (by dsimp [t]; ring) htpos, lHat₁_def]

/-- `diagAux θ 0 = 0`. -/
@[simp, grind =]
theorem diagAux_zero (θ : ℝ) : diagAux θ 0 = 0 := by
  simp [diagAux]

/-- Lower linear growth bound: for `θ > 0` and `1 ≤ u`, `u ≤ diagAux θ u`. -/
theorem diagAux_ge_of_large {θ u : ℝ} (hθ : 0 < θ) (hu : 1 ≤ u) : u ≤ diagAux θ u := by
  rw [diagAux_def]
  have hden : 0 < u ^ 2 + 1 := by positivity
  rw [le_div_iff₀ hden]
  nlinarith

/-- For `0 < θ ≤ 17`, `diagAux θ` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_diagAux_of_le_seventeen {θ : ℝ} (hθ0 : 0 < θ) (hθ17 : θ ≤ 17) :
    StrictMonoOn (diagAux θ) (Ici 0) := by
  have hpos_or_single : ∀ u ∈ Ici (0 : ℝ), 0 ≤ (2 * u ^ 4 + (5 - θ) * u ^ 2 + (θ + 1)) := by
    intro u _
    have hcomp :
        8 * (2 * u ^ 4 + (5 - θ) * u ^ 2 + (θ + 1)) =
          (4 * u ^ 2 + (5 - θ)) ^ 2 + (17 - θ) * (θ - 1) := by ring
    by_cases h1 : 1 ≤ θ
    · nlinarith [sq_nonneg (4 * u ^ 2 + (5 - θ))]
    · have h5 : 0 < 5 - θ := by linarith
      nlinarith [sq_nonneg u]
  -- Check strict monotonicity directly via strict positivity except possibly at `u = √3, θ = 17`
  intro a ha b hb hab
  have hmono : MonotoneOn (diagAux θ) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_diagAux θ).continuousOn
    · exact fun u _ ↦ (hasDerivAt_diagAux θ u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hasDerivAt_diagAux θ u).deriv]
      exact div_nonneg (hpos_or_single u (interior_subset hu)) (sq_nonneg _)
  have hle : diagAux θ a ≤ diagAux θ b := hmono ha hb (le_of_lt hab)
  refine lt_of_le_of_ne hle ?_
  intro heq
  -- If `diagAux θ a = diagAux θ b`, then by monotonicity `diagAux θ` is constant on `[a, b]`,
  -- so its derivative vanishes identically on `(a, b)`, impossible since the numerator polynomial
  -- has degree 4 and cannot vanish at two distinct points `c₁ < c₂` in `(a, b)` when `θ ≤ 17`.
  have hconst : ∀ c ∈ Ioo a b, deriv (diagAux θ) c = 0 := by
    intro c hc
    have hflat : ∀ x ∈ Icc a b, diagAux θ x = diagAux θ a := by
      intro x hx
      have h1 := hmono ha (le_trans ha hx.1) hx.1
      have h2 := hmono (le_trans ha hx.1) hb hx.2
      linarith
    have hloc : diagAux θ =ᶠ[𝓝 c] fun _ ↦ diagAux θ a := by
      filter_upwards [Ioo_mem_nhds hc.1 hc.2] with x hx
      exact hflat x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    simpa using hloc.deriv_eq
  -- Pick two distinct points in `(a, b)`
  let c₁ := (2 * a + b) / 3
  let c₂ := (a + 2 * b) / 3
  have hc₁ : c₁ ∈ Ioo a b := ⟨by dsimp [c₁]; linarith, by dsimp [c₁]; linarith⟩
  have hc₂ : c₂ ∈ Ioo a b := ⟨by dsimp [c₂]; linarith, by dsimp [c₂]; linarith⟩
  have hc_lt : c₁ < c₂ := by dsimp [c₁, c₂]; linarith
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; linarith [show 0 ≤ a from ha]
  have hd₁ : 2 * c₁ ^ 4 + (5 - θ) * c₁ ^ 2 + (θ + 1) = 0 := by
    have h0 := hconst c₁ hc₁
    rw [(hasDerivAt_diagAux θ c₁).deriv, div_eq_zero_iff] at h0
    have hden : (c₁ ^ 2 + 1) ^ 2 ≠ 0 := by positivity
    exact h0.resolve_right hden
  have hd₂ : 2 * c₂ ^ 4 + (5 - θ) * c₂ ^ 2 + (θ + 1) = 0 := by
    have h0 := hconst c₂ hc₂
    rw [(hasDerivAt_diagAux θ c₂).deriv, div_eq_zero_iff] at h0
    have hden : (c₂ ^ 2 + 1) ^ 2 ≠ 0 := by positivity
    exact h0.resolve_right hden
  have hsq_lt : c₁ ^ 2 < c₂ ^ 2 := by nlinarith
  have hcomp₁ :
      8 * (2 * c₁ ^ 4 + (5 - θ) * c₁ ^ 2 + (θ + 1)) =
        (4 * c₁ ^ 2 + (5 - θ)) ^ 2 + (17 - θ) * (θ - 1) := by ring
  have hcomp₂ :
      8 * (2 * c₂ ^ 4 + (5 - θ) * c₂ ^ 2 + (θ + 1)) =
        (4 * c₂ ^ 2 + (5 - θ)) ^ 2 + (17 - θ) * (θ - 1) := by ring
  by_cases h1 : 1 ≤ θ
  · have hnn : 0 ≤ (17 - θ) * (θ - 1) := mul_nonneg (by linarith) (by linarith)
    have hsq1 : (4 * c₁ ^ 2 + (5 - θ)) ^ 2 = 0 := by nlinarith
    have hsq2 : (4 * c₂ ^ 2 + (5 - θ)) ^ 2 = 0 := by nlinarith
    have hz1 : 4 * c₁ ^ 2 + (5 - θ) = 0 := sq_eq_zero_iff.mp hsq1
    have hz2 : 4 * c₂ ^ 2 + (5 - θ) = 0 := sq_eq_zero_iff.mp hsq2
    linarith
  · have h5 : 0 < 5 - θ := by linarith
    nlinarith [sq_nonneg c₁]

/-- For `θ > 17`, the derivative numerator `2u⁴ + (5 - θ)u² + (θ + 1)` factors as
`2 (u² - critU₁(θ)²) (u² - critU₂(θ)²)`. -/
private theorem diagAux_deriv_num_factor {θ : ℝ} (hθ : 17 < θ) (u : ℝ) :
    2 * u ^ 4 + (5 - θ) * u ^ 2 + (θ + 1) =
      2 * (u ^ 2 - critU₁ θ ^ 2) * (u ^ 2 - critU₂ θ ^ 2) := by
  have h1 : critU₁ θ ^ 2 = ((θ - 5) - Real.sqrt (θ ^ 2 - 18 * θ + 17)) / 4 :=
    Real.sq_sqrt (le_of_lt (critT₁_pos hθ))
  have h2 : critU₂ θ ^ 2 = ((θ - 5) + Real.sqrt (θ ^ 2 - 18 * θ + 17)) / 4 :=
    Real.sq_sqrt (le_of_lt (critT₂_pos hθ))
  have hsq : Real.sqrt (θ ^ 2 - 18 * θ + 17) ^ 2 = θ ^ 2 - 18 * θ + 17 :=
    Real.sq_sqrt (le_of_lt (disc_theta_pos hθ))
  rw [h1, h2]
  nlinarith [hsq]

/-- For `θ > 17`, `diagAux θ` is strictly increasing on `[0, critU₁ θ]`. -/
theorem strictMonoOn_diagAux_left {θ : ℝ} (hθ : 17 < θ) :
    StrictMonoOn (diagAux θ) (Icc 0 (critU₁ θ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 (critU₁ θ))
  · exact (continuous_diagAux θ).continuousOn
  · intro u hu
    rw [interior_Icc] at hu
    rw [(hasDerivAt_diagAux θ u).deriv, diagAux_deriv_num_factor hθ u]
    have hlt1 : u ^ 2 < critU₁ θ ^ 2 := by nlinarith [hu.1, hu.2]
    have hlt2 : u ^ 2 < critU₂ θ ^ 2 := by
      have := critU₁_lt_critU₂ hθ
      nlinarith [hu.1, hu.2, critU₁_pos hθ]
    have hnum : 0 < 2 * (u ^ 2 - critU₁ θ ^ 2) * (u ^ 2 - critU₂ θ ^ 2) := by nlinarith
    exact div_pos hnum (by positivity)

/-- For `θ > 17`, `diagAux θ` is strictly decreasing on `[critU₁ θ, critU₂ θ]`. -/
theorem strictAntiOn_diagAux_mid {θ : ℝ} (hθ : 17 < θ) :
    StrictAntiOn (diagAux θ) (Icc (critU₁ θ) (critU₂ θ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (critU₁ θ) (critU₂ θ))
  · exact (continuous_diagAux θ).continuousOn
  · intro u hu
    rw [interior_Icc] at hu
    rw [(hasDerivAt_diagAux θ u).deriv, diagAux_deriv_num_factor hθ u]
    have hgt1 : critU₁ θ ^ 2 < u ^ 2 := by nlinarith [hu.1, critU₁_pos hθ]
    have hlt2 : u ^ 2 < critU₂ θ ^ 2 := by nlinarith [hu.2, critU₁_pos hθ, hu.1]
    have hnum : 2 * (u ^ 2 - critU₁ θ ^ 2) * (u ^ 2 - critU₂ θ ^ 2) < 0 := by nlinarith
    exact div_neg_of_neg_of_pos hnum (by positivity)

/-- For `θ > 17`, `diagAux θ` is strictly increasing on `[critU₂ θ, ∞)`. -/
theorem strictMonoOn_diagAux_right {θ : ℝ} (hθ : 17 < θ) :
    StrictMonoOn (diagAux θ) (Ici (critU₂ θ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici (critU₂ θ))
  · exact (continuous_diagAux θ).continuousOn
  · intro u hu
    rw [interior_Ici] at hu
    have hu' : critU₂ θ < u := hu
    rw [(hasDerivAt_diagAux θ u).deriv, diagAux_deriv_num_factor hθ u]
    have hgt2 : critU₂ θ ^ 2 < u ^ 2 := by nlinarith [hu', critU₂_pos hθ]
    have hgt1 : critU₁ θ ^ 2 < u ^ 2 := by
      have := critU₁_lt_critU₂ hθ
      nlinarith [critU₁_pos hθ, hgt2]
    have hnum : 0 < 2 * (u ^ 2 - critU₁ θ ^ 2) * (u ^ 2 - critU₂ θ ^ 2) := by nlinarith
    exact div_pos hnum (by positivity)

/-- The set of positive diagonal fixed points `{x > 0 | f(x) = x}` of `diagMap θ L`. -/
def diagFixSet (θ L : ℝ) : Set ℝ :=
  { x : ℝ | 0 < x ∧ diagMap θ L x = x }

@[simp, grind =]
theorem mem_diagFixSet_iff {θ L x : ℝ} :
    x ∈ diagFixSet θ L ↔ 0 < x ∧ diagMap θ L x = x := by
  rfl

/-- Bijection between positive solutions of `diagAux θ u = √L` and `diagFixSet θ L` via `u ↦ u²`. -/
theorem sq_mem_diagFixSet_iff {θ L u : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hu : 0 < u) :
    u ^ 2 ∈ diagFixSet θ L ↔ diagAux θ u = Real.sqrt L := by
  rw [mem_diagFixSet_iff, and_iff_right (sq_pos_of_pos hu),
    diagMap_fixed_iff_diagCubic_eq_zero hθ hL (sq_pos_of_pos hu),
    Real.sqrt_sq (le_of_lt hu), diagCubic_eq_zero_iff_diagAux]

/-- Existence of a unique solution of `diagAux θ u = y` on `(0, ∞)` when `0 < θ ≤ 17`
and `y > 0`. -/
private theorem existsUnique_diagAux_of_le_seventeen {θ y : ℝ} (hθ0 : 0 < θ) (hθ17 : θ ≤ 17)
    (hy : 0 < y) : ∃! u : ℝ, 0 < u ∧ diagAux θ u = y := by
  have hmono := strictMonoOn_diagAux_of_le_seventeen hθ0 hθ17
  let M : ℝ := max 1 (y + 1)
  have hM0 : 0 ≤ M := le_trans (by norm_num) (le_max_left 1 (y + 1))
  have hM1 : 1 ≤ M := le_max_left 1 (y + 1)
  have hMy : y ≤ diagAux θ M := le_trans (le_trans (by linarith) (le_max_right 1 (y + 1)))
    (diagAux_ge_of_large hθ0 hM1)
  have h0 : diagAux θ 0 ≤ y := by rw [diagAux_zero]; exact le_of_lt hy
  have ⟨u, huI, hu_eq⟩ := intermediate_value_Icc hM0 (continuous_diagAux θ).continuousOn ⟨h0, hMy⟩
  have hupos : 0 < u := lt_of_le_of_ne huI.1 (by
    rintro rfl
    rw [diagAux_zero] at hu_eq
    linarith)
  refine ⟨u, ⟨hupos, hu_eq⟩, ?_⟩
  rintro v ⟨hvpos, hveq⟩
  exact hmono.injOn (le_of_lt hvpos) (le_of_lt hupos) (hveq.trans hu_eq.symm)

/-- Existence of a unique solution of `diagAux θ u = y` in `(0, critU₁ θ)` when
`0 < y < √(lHat₂ θ)` and `θ > 17`. -/
private theorem existsUnique_diagAux_left {θ y : ℝ} (hθ : 17 < θ)
    (hy0 : 0 < y) (hy2 : y < Real.sqrt (lHat₂ θ)) :
    ∃! u : ℝ, u ∈ Ioo 0 (critU₁ θ) ∧ diagAux θ u = y := by
  have hmono := strictMonoOn_diagAux_left hθ
  have hle : (0 : ℝ) ≤ critU₁ θ := le_of_lt (critU₁_pos hθ)
  have h0 : diagAux θ 0 ≤ y := by rw [diagAux_zero]; exact le_of_lt hy0
  have h1 : y ≤ diagAux θ (critU₁ θ) := by rw [diagAux_critU₁ hθ]; exact le_of_lt hy2
  have ⟨u, huI, hu_eq⟩ := intermediate_value_Icc hle (continuous_diagAux θ).continuousOn ⟨h0, h1⟩
  have hupos : 0 < u := lt_of_le_of_ne huI.1 (by
    rintro rfl; rw [diagAux_zero] at hu_eq; linarith)
  have hult : u < critU₁ θ := lt_of_le_of_ne huI.2 (by
    rintro rfl; rw [diagAux_critU₁ hθ] at hu_eq; linarith)
  refine ⟨u, ⟨⟨hupos, hult⟩, hu_eq⟩, ?_⟩
  rintro v ⟨hvI, hveq⟩
  exact hmono.injOn ⟨le_of_lt hvI.1, le_of_lt hvI.2⟩ ⟨le_of_lt hupos, le_of_lt hult⟩
    (hveq.trans hu_eq.symm)

/-- Existence of a unique solution of `diagAux θ u = y` in `(critU₁ θ, critU₂ θ)` when
`√(lHat₁ θ) < y < √(lHat₂ θ)` and `θ > 17`. -/
private theorem existsUnique_diagAux_mid {θ y : ℝ} (hθ : 17 < θ)
    (hy1 : Real.sqrt (lHat₁ θ) < y) (hy2 : y < Real.sqrt (lHat₂ θ)) :
    ∃! u : ℝ, u ∈ Ioo (critU₁ θ) (critU₂ θ) ∧ diagAux θ u = y := by
  have hanti := strictAntiOn_diagAux_mid hθ
  have hle : critU₁ θ ≤ critU₂ θ := le_of_lt (critU₁_lt_critU₂ hθ)
  have h1 : diagAux θ (critU₂ θ) ≤ y := by rw [diagAux_critU₂ hθ]; exact le_of_lt hy1
  have h2 : y ≤ diagAux θ (critU₁ θ) := by rw [diagAux_critU₁ hθ]; exact le_of_lt hy2
  have ⟨u, huI, hu_eq⟩ := intermediate_value_Icc' hle (continuous_diagAux θ).continuousOn ⟨h1, h2⟩
  have hugt : critU₁ θ < u := lt_of_le_of_ne huI.1 (by
    rintro rfl; rw [diagAux_critU₁ hθ] at hu_eq; linarith)
  have hult : u < critU₂ θ := lt_of_le_of_ne huI.2 (by
    rintro rfl; rw [diagAux_critU₂ hθ] at hu_eq; linarith)
  refine ⟨u, ⟨⟨hugt, hult⟩, hu_eq⟩, ?_⟩
  rintro v ⟨hvI, hveq⟩
  exact hanti.injOn ⟨le_of_lt hvI.1, le_of_lt hvI.2⟩ ⟨le_of_lt hugt, le_of_lt hult⟩
    (hveq.trans hu_eq.symm)

/-- Existence of a unique solution of `diagAux θ u = y` in `(critU₂ θ, ∞)` when
`√(lHat₁ θ) < y` and `θ > 17`. -/
private theorem existsUnique_diagAux_right {θ y : ℝ} (hθ : 17 < θ)
    (hy1 : Real.sqrt (lHat₁ θ) < y) :
    ∃! u : ℝ, critU₂ θ < u ∧ diagAux θ u = y := by
  have hmono := strictMonoOn_diagAux_right hθ
  let M : ℝ := max (max 1 (critU₂ θ + 1)) (y + 1)
  have hM1 : 1 ≤ M := le_trans (le_max_left 1 _) (le_max_left _ _)
  have hM2 : critU₂ θ ≤ M := le_trans (by linarith) (le_trans (le_max_right 1 _) (le_max_left _ _))
  have hMy : y ≤ diagAux θ M := le_trans (le_trans (by linarith) (le_max_right _ _))
    (diagAux_ge_of_large (by linarith) hM1)
  have hlow : diagAux θ (critU₂ θ) ≤ y := by rw [diagAux_critU₂ hθ]; exact le_of_lt hy1
  have ⟨u, huI, hu_eq⟩ := intermediate_value_Icc hM2 (continuous_diagAux θ).continuousOn ⟨hlow, hMy⟩
  have hugt : critU₂ θ < u := lt_of_le_of_ne huI.1 (by
    rintro rfl; rw [diagAux_critU₂ hθ] at hu_eq; linarith)
  refine ⟨u, ⟨hugt, hu_eq⟩, ?_⟩
  rintro v ⟨hvgt, hveq⟩
  exact hmono.injOn (le_of_lt hvgt) (le_of_lt hugt) (hveq.trans hu_eq.symm)

/-- When `0 < θ ≤ 17` and `L > 0`, `diagMap θ L` has a unique positive fixed point. -/
theorem existsUnique_diagFix_of_le_seventeen {θ L : ℝ} (hθ0 : 0 < θ) (hθ17 : θ ≤ 17) (hL : 0 < L) :
    ∃! x : ℝ, x ∈ diagFixSet θ L := by
  obtain ⟨u, ⟨hupos, hueq⟩, huniq⟩ :=
    existsUnique_diagAux_of_le_seventeen hθ0 hθ17 (Real.sqrt_pos.mpr hL)
  refine ⟨u ^ 2, (sq_mem_diagFixSet_iff hθ0 hL hupos).mpr hueq, ?_⟩
  rintro x hx
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
  have haux : diagAux θ (Real.sqrt x) = Real.sqrt L :=
    diagCubic_eq_zero_iff_diagAux.mp ((diagMap_fixed_iff_diagCubic_eq_zero hθ0 hL hx.1).mp hx.2)
  have hu : Real.sqrt x = u := huniq (Real.sqrt x) ⟨hsx, haux⟩
  rw [← Real.sq_sqrt (le_of_lt hx.1), hu]

/-- When `θ > 17` and `0 < L < lHat₁ θ`, `diagMap θ L` has a unique positive fixed point
(lying in `(0, critU₁(θ)²)`). -/
theorem existsUnique_diagFix_of_lt_lHat₁ {θ L : ℝ} (hθ : 17 < θ) (hL : 0 < L)
    (hL1 : L < lHat₁ θ) : ∃! x : ℝ, x ∈ diagFixSet θ L := by
  have hθ0 : 0 < θ := by linarith
  have hsL_lt1 : Real.sqrt L < Real.sqrt (lHat₁ θ) := Real.sqrt_lt_sqrt (le_of_lt hL) hL1
  have hsL_lt2 : Real.sqrt L < Real.sqrt (lHat₂ θ) :=
    lt_trans hsL_lt1 (Real.sqrt_lt_sqrt (le_of_lt (lHat₁_pos hθ)) (lHat₁_lt_lHat₂ hθ))
  obtain ⟨u, ⟨huI, hueq⟩, huniq⟩ :=
    existsUnique_diagAux_left hθ (Real.sqrt_pos.mpr hL) hsL_lt2
  refine ⟨u ^ 2, (sq_mem_diagFixSet_iff hθ0 hL huI.1).mpr hueq, ?_⟩
  rintro x hx
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
  have haux : diagAux θ (Real.sqrt x) = Real.sqrt L :=
    diagCubic_eq_zero_iff_diagAux.mp ((diagMap_fixed_iff_diagCubic_eq_zero hθ0 hL hx.1).mp hx.2)
  have hlt1 : Real.sqrt x < critU₁ θ := by
    by_contra hge
    push Not at hge
    by_cases hle2 : Real.sqrt x ≤ critU₂ θ
    · have hge_val : diagAux θ (critU₂ θ) ≤ diagAux θ (Real.sqrt x) :=
        (strictAntiOn_diagAux_mid hθ).antitoneOn ⟨hge, hle2⟩
          ⟨le_of_lt (critU₁_lt_critU₂ hθ), le_rfl⟩ hle2
      rw [diagAux_critU₂ hθ, haux] at hge_val
      linarith
    · push Not at hle2
      have hgt_val : diagAux θ (critU₂ θ) < diagAux θ (Real.sqrt x) :=
        strictMonoOn_diagAux_right hθ le_rfl (le_of_lt hle2) hle2
      rw [diagAux_critU₂ hθ, haux] at hgt_val
      linarith
  have hu : Real.sqrt x = u := huniq (Real.sqrt x) ⟨⟨hsx, hlt1⟩, haux⟩
  rw [← Real.sq_sqrt (le_of_lt hx.1), hu]

/-- When `θ > 17` and `lHat₂ θ < L`, `diagMap θ L` has a unique positive fixed point
(lying in `(critU₂(θ)², ∞)`). -/
theorem existsUnique_diagFix_of_gt_lHat₂ {θ L : ℝ} (hθ : 17 < θ) (hL2 : lHat₂ θ < L) :
    ∃! x : ℝ, x ∈ diagFixSet θ L := by
  have hθ0 : 0 < θ := by linarith
  have hL1_lt_L2 : lHat₁ θ < lHat₂ θ := lHat₁_lt_lHat₂ hθ
  have hL : 0 < L := lt_trans (lt_trans (lHat₁_pos hθ) hL1_lt_L2) hL2
  have hsL_gt2 : Real.sqrt (lHat₂ θ) < Real.sqrt L :=
    Real.sqrt_lt_sqrt (le_of_lt (lt_trans (lHat₁_pos hθ) hL1_lt_L2)) hL2
  have hsL_gt1 : Real.sqrt (lHat₁ θ) < Real.sqrt L :=
    lt_trans (Real.sqrt_lt_sqrt (le_of_lt (lHat₁_pos hθ)) hL1_lt_L2) hsL_gt2
  obtain ⟨u, ⟨hugt, hueq⟩, huniq⟩ := existsUnique_diagAux_right hθ hsL_gt1
  refine ⟨u ^ 2, (sq_mem_diagFixSet_iff hθ0 hL (lt_trans (critU₂_pos hθ) hugt)).mpr hueq, ?_⟩
  rintro x hx
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
  have haux : diagAux θ (Real.sqrt x) = Real.sqrt L :=
    diagCubic_eq_zero_iff_diagAux.mp ((diagMap_fixed_iff_diagCubic_eq_zero hθ0 hL hx.1).mp hx.2)
  have hgt2 : critU₂ θ < Real.sqrt x := by
    by_contra hle
    push Not at hle
    by_cases hle1 : Real.sqrt x ≤ critU₁ θ
    · have hle_val : diagAux θ (Real.sqrt x) ≤ diagAux θ (critU₁ θ) :=
        (strictMonoOn_diagAux_left hθ).monotoneOn ⟨le_of_lt hsx, hle1⟩
          ⟨le_of_lt (critU₁_pos hθ), le_rfl⟩ hle1
      rw [diagAux_critU₁ hθ, haux] at hle_val
      linarith
    · push Not at hle1
      have hle_val : diagAux θ (Real.sqrt x) ≤ diagAux θ (critU₁ θ) :=
        (strictAntiOn_diagAux_mid hθ).antitoneOn ⟨le_rfl, le_of_lt (critU₁_lt_critU₂ hθ)⟩
          ⟨le_of_lt hle1, hle⟩ (le_of_lt hle1)
      rw [diagAux_critU₁ hθ, haux] at hle_val
      linarith
  have hu : Real.sqrt x = u := huniq (Real.sqrt x) ⟨hgt2, haux⟩
  rw [← Real.sq_sqrt (le_of_lt hx.1), hu]

/-- When `θ > 17` and `L = lHat₁ θ`, `diagMap θ L` has exactly two positive fixed points `x₁ < x₂`
(with `x₂ = critU₂(θ)²`). -/
theorem diagFixSet_eq_pair_of_eq_lHat₁ {θ : ℝ} (hθ : 17 < θ) :
    ∃ x₁ x₂ : ℝ, x₁ < x₂ ∧ diagFixSet θ (lHat₁ θ) = {x₁, x₂} := by
  have hθ0 : 0 < θ := by linarith
  have hL : 0 < lHat₁ θ := lHat₁_pos hθ
  have hs12 : Real.sqrt (lHat₁ θ) < Real.sqrt (lHat₂ θ) :=
    Real.sqrt_lt_sqrt (le_of_lt hL) (lHat₁_lt_lHat₂ hθ)
  obtain ⟨u₁, ⟨hu₁I, hu₁eq⟩, huniq₁⟩ :=
    existsUnique_diagAux_left hθ (Real.sqrt_pos.mpr hL) hs12
  refine ⟨u₁ ^ 2, critU₂ θ ^ 2, ?_, ?_⟩
  · have hlt : u₁ < critU₂ θ := lt_trans hu₁I.2 (critU₁_lt_critU₂ hθ)
    nlinarith [hu₁I.1]
  · ext x
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · intro hx
      have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
      have haux : diagAux θ (Real.sqrt x) = Real.sqrt (lHat₁ θ) :=
        diagCubic_eq_zero_iff_diagAux.mp ((diagMap_fixed_iff_diagCubic_eq_zero hθ0 hL hx.1).mp hx.2)
      by_cases hlt1 : Real.sqrt x < critU₁ θ
      · left
        have hu : Real.sqrt x = u₁ := huniq₁ (Real.sqrt x) ⟨⟨hsx, hlt1⟩, haux⟩
        rw [← Real.sq_sqrt (le_of_lt hx.1), hu]
      · push Not at hlt1
        right
        have heq2 : Real.sqrt x = critU₂ θ := by
          rcases lt_trichotomy (Real.sqrt x) (critU₂ θ) with hlt2 | heq | hgt2
          · exfalso
            have hgt_val : diagAux θ (critU₂ θ) < diagAux θ (Real.sqrt x) :=
              strictAntiOn_diagAux_mid hθ ⟨hlt1, le_of_lt hlt2⟩
                ⟨le_of_lt (critU₁_lt_critU₂ hθ), le_rfl⟩ hlt2
            rw [diagAux_critU₂ hθ, haux] at hgt_val
            linarith
          · exact heq
          · exfalso
            have hgt_val : diagAux θ (critU₂ θ) < diagAux θ (Real.sqrt x) :=
              strictMonoOn_diagAux_right hθ le_rfl (le_of_lt hgt2) hgt2
            rw [diagAux_critU₂ hθ, haux] at hgt_val
            linarith
        rw [← Real.sq_sqrt (le_of_lt hx.1), heq2]
    · rintro (rfl | rfl)
      · exact (sq_mem_diagFixSet_iff hθ0 hL hu₁I.1).mpr hu₁eq
      · exact (sq_mem_diagFixSet_iff hθ0 hL (critU₂_pos hθ)).mpr (diagAux_critU₂ hθ)

/-- When `θ > 17` and `L = lHat₂ θ`, `diagMap θ L` has exactly two positive fixed points `x₁ < x₂`
(with `x₁ = critU₁(θ)²`). -/
theorem diagFixSet_eq_pair_of_eq_lHat₂ {θ : ℝ} (hθ : 17 < θ) :
    ∃ x₁ x₂ : ℝ, x₁ < x₂ ∧ diagFixSet θ (lHat₂ θ) = {x₁, x₂} := by
  have hθ0 : 0 < θ := by linarith
  have hL : 0 < lHat₂ θ := lt_trans (lHat₁_pos hθ) (lHat₁_lt_lHat₂ hθ)
  have hs12 : Real.sqrt (lHat₁ θ) < Real.sqrt (lHat₂ θ) :=
    Real.sqrt_lt_sqrt (le_of_lt (lHat₁_pos hθ)) (lHat₁_lt_lHat₂ hθ)
  obtain ⟨u₂, ⟨hu₂gt, hu₂eq⟩, huniq₂⟩ := existsUnique_diagAux_right hθ hs12
  refine ⟨critU₁ θ ^ 2, u₂ ^ 2, ?_, ?_⟩
  · have hlt : critU₁ θ < u₂ := lt_trans (critU₁_lt_critU₂ hθ) hu₂gt
    nlinarith [critU₁_pos hθ]
  · ext x
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · intro hx
      have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
      have haux : diagAux θ (Real.sqrt x) = Real.sqrt (lHat₂ θ) :=
        diagCubic_eq_zero_iff_diagAux.mp ((diagMap_fixed_iff_diagCubic_eq_zero hθ0 hL hx.1).mp hx.2)
      by_cases hgt2 : critU₂ θ < Real.sqrt x
      · right
        have hu : Real.sqrt x = u₂ := huniq₂ (Real.sqrt x) ⟨hgt2, haux⟩
        rw [← Real.sq_sqrt (le_of_lt hx.1), hu]
      · push Not at hgt2
        left
        have heq1 : Real.sqrt x = critU₁ θ := by
          rcases lt_trichotomy (Real.sqrt x) (critU₁ θ) with hlt1 | heq | hgt1
          · exfalso
            have hlt_val : diagAux θ (Real.sqrt x) < diagAux θ (critU₁ θ) :=
              strictMonoOn_diagAux_left hθ ⟨le_of_lt hsx, le_of_lt hlt1⟩
                ⟨le_of_lt (critU₁_pos hθ), le_rfl⟩ hlt1
            rw [diagAux_critU₁ hθ, haux] at hlt_val
            linarith
          · exact heq
          · exfalso
            have hlt_val : diagAux θ (Real.sqrt x) < diagAux θ (critU₁ θ) :=
              strictAntiOn_diagAux_mid hθ ⟨le_rfl, le_of_lt (critU₁_lt_critU₂ hθ)⟩
                ⟨le_of_lt hgt1, hgt2⟩ hgt1
            rw [diagAux_critU₁ hθ, haux] at hlt_val
            linarith
        rw [← Real.sq_sqrt (le_of_lt hx.1), heq1]
    · rintro (rfl | rfl)
      · exact (sq_mem_diagFixSet_iff hθ0 hL (critU₁_pos hθ)).mpr (diagAux_critU₁ hθ)
      · exact (sq_mem_diagFixSet_iff hθ0 hL (lt_trans (critU₂_pos hθ) hu₂gt)).mpr hu₂eq

/-- When `θ > 17` and `lHat₁ θ < L < lHat₂ θ`, `diagMap θ L` has exactly three positive fixed
points `x₁ < x₂ < x₃`. -/
theorem diagFixSet_eq_triple_of_mem_Ioo {θ L : ℝ} (hθ : 17 < θ)
    (hL1 : lHat₁ θ < L) (hL2 : L < lHat₂ θ) :
    ∃ x₁ x₂ x₃ : ℝ, x₁ < x₂ ∧ x₂ < x₃ ∧ diagFixSet θ L = {x₁, x₂, x₃} := by
  have hθ0 : 0 < θ := by linarith
  have hL : 0 < L := lt_trans (lHat₁_pos hθ) hL1
  have hs1 : Real.sqrt (lHat₁ θ) < Real.sqrt L := Real.sqrt_lt_sqrt (le_of_lt (lHat₁_pos hθ)) hL1
  have hs2 : Real.sqrt L < Real.sqrt (lHat₂ θ) := Real.sqrt_lt_sqrt (le_of_lt hL) hL2
  obtain ⟨u₁, ⟨hu₁I, hu₁eq⟩, huniq₁⟩ :=
    existsUnique_diagAux_left hθ (Real.sqrt_pos.mpr hL) hs2
  obtain ⟨u₂, ⟨hu₂I, hu₂eq⟩, huniq₂⟩ := existsUnique_diagAux_mid hθ hs1 hs2
  obtain ⟨u₃, ⟨hu₃gt, hu₃eq⟩, huniq₃⟩ := existsUnique_diagAux_right hθ hs1
  have hu₁₂ : u₁ < u₂ := lt_trans hu₁I.2 hu₂I.1
  have hu₂₃ : u₂ < u₃ := lt_trans hu₂I.2 hu₃gt
  have hu₂pos : 0 < u₂ := lt_trans hu₁I.1 hu₁₂
  have hu₃pos : 0 < u₃ := lt_trans hu₂pos hu₂₃
  refine ⟨u₁ ^ 2, u₂ ^ 2, u₃ ^ 2, by nlinarith [hu₁I.1], by nlinarith [hu₂pos], ?_⟩
  ext x
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hx
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
    have haux : diagAux θ (Real.sqrt x) = Real.sqrt L :=
      diagCubic_eq_zero_iff_diagAux.mp ((diagMap_fixed_iff_diagCubic_eq_zero hθ0 hL hx.1).mp hx.2)
    have hne1 : Real.sqrt x ≠ critU₁ θ := by
      intro h; rw [h, diagAux_critU₁ hθ] at haux; linarith
    have hne2 : Real.sqrt x ≠ critU₂ θ := by
      intro h; rw [h, diagAux_critU₂ hθ] at haux; linarith
    by_cases h1 : Real.sqrt x < critU₁ θ
    · left
      have hu := huniq₁ (Real.sqrt x) ⟨⟨hsx, h1⟩, haux⟩
      rw [← Real.sq_sqrt (le_of_lt hx.1), hu]
    · push Not at h1
      have hgt1 : critU₁ θ < Real.sqrt x := lt_of_le_of_ne h1 hne1.symm
      by_cases h2 : Real.sqrt x < critU₂ θ
      · right; left
        have hu := huniq₂ (Real.sqrt x) ⟨⟨hgt1, h2⟩, haux⟩
        rw [← Real.sq_sqrt (le_of_lt hx.1), hu]
      · push Not at h2
        have hgt2 : critU₂ θ < Real.sqrt x := lt_of_le_of_ne h2 hne2.symm
        right; right
        have hu := huniq₃ (Real.sqrt x) ⟨hgt2, haux⟩
        rw [← Real.sq_sqrt (le_of_lt hx.1), hu]
  · rintro (rfl | rfl | rfl)
    · exact (sq_mem_diagFixSet_iff hθ0 hL hu₁I.1).mpr hu₁eq
    · exact (sq_mem_diagFixSet_iff hθ0 hL hu₂pos).mpr hu₂eq
    · exact (sq_mem_diagFixSet_iff hθ0 hL hu₃pos).mpr hu₃eq

/-- When `0 < θ ≤ 17` and `L > 0`, or when `θ > 17` and `L > 0` with `L < lHat₁ θ ∨ lHat₂ θ < L`,
`diagFixSet θ L` is a singleton `{x₁}`. -/
theorem diagFixSet_eq_singleton {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hcase : θ ≤ 17 ∨ (17 < θ ∧ (L < lHat₁ θ ∨ lHat₂ θ < L))) :
    ∃ x₁ : ℝ, diagFixSet θ L = {x₁} := by
  rcases hcase with hle17 | ⟨hgt17, hlt1 | hgt2⟩
  · obtain ⟨x₁, hx₁, huniq⟩ := existsUnique_diagFix_of_le_seventeen hθ hle17 hL
    exact ⟨x₁, by ext x; exact ⟨huniq x, fun h ↦ h ▸ hx₁⟩⟩
  · obtain ⟨x₁, hx₁, huniq⟩ := existsUnique_diagFix_of_lt_lHat₁ hgt17 hL hlt1
    exact ⟨x₁, by ext x; exact ⟨huniq x, fun h ↦ h ▸ hx₁⟩⟩
  · obtain ⟨x₁, hx₁, huniq⟩ := existsUnique_diagFix_of_gt_lHat₂ hgt17 hgt2
    exact ⟨x₁, by ext x; exact ⟨huniq x, fun h ↦ h ▸ hx₁⟩⟩

/-- When `θ > 17` and `L = lHat₁ θ` or `L = lHat₂ θ`, `diagFixSet θ L = {x₁, x₂}` with
`x₁ < x₂`. -/
theorem diagFixSet_eq_pair {θ L : ℝ} (hθ : 17 < θ) (hL : L = lHat₁ θ ∨ L = lHat₂ θ) :
    ∃ x₁ x₂ : ℝ, x₁ < x₂ ∧ diagFixSet θ L = {x₁, x₂} := by
  rcases hL with rfl | rfl
  · exact diagFixSet_eq_pair_of_eq_lHat₁ hθ
  · exact diagFixSet_eq_pair_of_eq_lHat₂ hθ

/-! ### Algebraic verification of Cardano's cubic formulas -/

/-- The complex inner radicand in Cardano's formula for `2u³ - s u² + (θ + 1)u - s = 0` (`s² = L`):
`R = 216 + 648θ + 648θ² + 216θ³ + (1917 - 1026θ - 27θ² + 108L) L`. -/
def cardanoRadicand (θ L : ℂ) : ℂ :=
  216 + 648 * θ + 648 * θ ^ 2 + 216 * θ ^ 3 +
    (1917 - 1026 * θ - 27 * θ ^ 2 + 108 * L) * L

theorem cardanoRadicand_def (θ L : ℂ) :
    cardanoRadicand θ L =
      216 + 648 * θ + 648 * θ ^ 2 + 216 * θ ^ 3 +
        (1917 - 1026 * θ - 27 * θ ^ 2 + 108 * L) * L := by
  rfl

/-- Fundamental algebraic identity for the Cardano radicand:
`cardanoRadicand θ L = ((45 - 9θ + L) * s)² - (L - 6 - 6θ)³` whenever `s² = L`. -/
theorem cardanoRadicand_eq {θ L s : ℂ} (hs : s ^ 2 = L) :
    cardanoRadicand θ L = ((45 - 9 * θ + L) * s) ^ 2 - (L - 6 - 6 * θ) ^ 3 := by
  unfold cardanoRadicand
  have h1 : ((45 - 9 * θ + L) * s) ^ 2 = (45 - 9 * θ + L) ^ 2 * s ^ 2 := by ring
  rw [h1, hs]
  ring

/-- Cardano's first root formula `u₁ = s/6 - (6 + 6θ - L)/(6N) + N/6`. -/
noncomputable def cardanoU₁ (θ L s N : ℂ) : ℂ :=
  s / 6 - (6 + 6 * θ - L) / (6 * N) + N / 6

/-- Cardano's second root formula `u₂ = s/6 + (1 + i r₃)(6 + 6θ - L)/(12N) - (1 - i r₃)N/12`. -/
noncomputable def cardanoU₂ (θ L s N r₃ : ℂ) : ℂ :=
  s / 6 + (1 + Complex.I * r₃) * (6 + 6 * θ - L) / (12 * N) - (1 - Complex.I * r₃) * N / 12

/-- Cardano's third root formula `u₃ = s/6 + (1 - i r₃)(6 + 6θ - L)/(12N) - (1 + i r₃)N/12`. -/
noncomputable def cardanoU₃ (θ L s N r₃ : ℂ) : ℂ :=
  s / 6 + (1 - Complex.I * r₃) * (6 + 6 * θ - L) / (12 * N) - (1 + Complex.I * r₃) * N / 12

theorem cardanoU₁_def (θ L s N : ℂ) :
    cardanoU₁ θ L s N = s / 6 - (6 + 6 * θ - L) / (6 * N) + N / 6 := by
  rfl

theorem cardanoU₂_def (θ L s N r₃ : ℂ) :
    cardanoU₂ θ L s N r₃ =
      s / 6 + (1 + Complex.I * r₃) * (6 + 6 * θ - L) / (12 * N) -
        (1 - Complex.I * r₃) * N / 12 := by
  rfl

theorem cardanoU₃_def (θ L s N r₃ : ℂ) :
    cardanoU₃ θ L s N r₃ =
      s / 6 + (1 - Complex.I * r₃) * (6 + 6 * θ - L) / (12 * N) -
        (1 + Complex.I * r₃) * N / 12 := by
  rfl

/-- For any `s, r, N ∈ ℂ` with `s² = L`, `r² = cardanoRadicand θ L`, `N³ = (45 - 9θ + L)s + r`,
and `N ≠ 0`, `cardanoU₁ θ L s N` is a root of `2u³ - s u² + (θ + 1)u - s = 0`. -/
theorem cardanoU₁_is_root {θ L s r N : ℂ} (hs : s ^ 2 = L) (hr : r ^ 2 = cardanoRadicand θ L)
    (hN3 : N ^ 3 = (45 - 9 * θ + L) * s + r) (hN : N ≠ 0) :
    2 * cardanoU₁ θ L s N ^ 3 - s * cardanoU₁ θ L s N ^ 2 +
      (θ + 1) * cardanoU₁ θ L s N - s = 0 := by
  have hrad := cardanoRadicand_eq (θ := θ) hs
  have hrel : N ^ 6 - 2 * (45 - 9 * θ + L) * s * N ^ 3 + (L - 6 - 6 * θ) ^ 3 = 0 := by
    have hdiff : (N ^ 3 - (45 - 9 * θ + L) * s) ^ 2 = r ^ 2 := by
      rw [hN3]; ring
    rw [hr, hrad] at hdiff
    linear_combination hdiff
  unfold cardanoU₁
  field_simp [hN]
  linear_combination 2 * hrel +
    (-4 * s * N ^ 3 + 36 * N ^ 2 + 36 * θ * N ^ 2 - 6 * L * N ^ 2 - 6 * N ^ 4) * hs

/-- For any `s, r, N, r₃ ∈ ℂ` with `s² = L`, `r² = cardanoRadicand θ L`,
`N³ = (45 - 9θ + L)s + r`, `N ≠ 0`, and `r₃² = 3`, `cardanoU₂ θ L s N r₃` is a root of
`2u³ - s u² + (θ + 1)u - s = 0`. -/
theorem cardanoU₂_is_root {θ L s r N r₃ : ℂ} (hs : s ^ 2 = L) (hr : r ^ 2 = cardanoRadicand θ L)
    (hN3 : N ^ 3 = (45 - 9 * θ + L) * s + r) (hN : N ≠ 0) (hr₃ : r₃ ^ 2 = 3) :
    2 * cardanoU₂ θ L s N r₃ ^ 3 - s * cardanoU₂ θ L s N r₃ ^ 2 +
      (θ + 1) * cardanoU₂ θ L s N r₃ - s = 0 := by
  let ω : ℂ := -(1 - Complex.I * r₃) / 2
  have hω3 : ω ^ 3 = 1 := by
    dsimp [ω]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    calc (-(1 - Complex.I * r₃) / 2) ^ 3
        = (-1 + 3 * Complex.I * r₃ - 3 * Complex.I ^ 2 * r₃ ^ 2 +
            Complex.I ^ 2 * Complex.I * r₃ ^ 2 * r₃) / 8 := by ring
      _ = (-1 + 3 * Complex.I * r₃ - 3 * (-1) * 3 + (-1) * Complex.I * 3 * r₃) / 8 := by
            rw [hI, hr₃]
      _ = 1 := by ring
  have hωne : ω ≠ 0 := by
    intro h
    rw [h] at hω3
    norm_num at hω3
  have hωmul : ω * (-(1 + Complex.I * r₃) / 2) = 1 := by
    dsimp [ω]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (-(1 / 4) * Complex.I ^ 2) * hr₃ - (3 / 4) * hI
  have hωinv : ω⁻¹ = -(1 + Complex.I * r₃) / 2 :=
    inv_eq_of_mul_eq_one_right hωmul
  have hN'3 : (ω * N) ^ 3 = (45 - 9 * θ + L) * s + r := by
    rw [mul_pow, hω3, one_mul, hN3]
  have hN'ne : ω * N ≠ 0 := mul_ne_zero hωne hN
  have heq : cardanoU₂ θ L s N r₃ = cardanoU₁ θ L s (ω * N) := by
    unfold cardanoU₂ cardanoU₁
    have h1 : (6 + 6 * θ - L) / (6 * (ω * N)) = ω⁻¹ * ((6 + 6 * θ - L) / (6 * N)) := by
      field_simp [hωne, hN]
    rw [h1, hωinv]
    dsimp [ω]
    ring
  rw [heq]
  exact cardanoU₁_is_root hs hr hN'3 hN'ne

/-- For any `s, r, N, r₃ ∈ ℂ` with `s² = L`, `r² = cardanoRadicand θ L`,
`N³ = (45 - 9θ + L)s + r`, `N ≠ 0`, and `r₃² = 3`, `cardanoU₃ θ L s N r₃` is a root of
`2u³ - s u² + (θ + 1)u - s = 0`. -/
theorem cardanoU₃_is_root {θ L s r N r₃ : ℂ} (hs : s ^ 2 = L) (hr : r ^ 2 = cardanoRadicand θ L)
    (hN3 : N ^ 3 = (45 - 9 * θ + L) * s + r) (hN : N ≠ 0) (hr₃ : r₃ ^ 2 = 3) :
    2 * cardanoU₃ θ L s N r₃ ^ 3 - s * cardanoU₃ θ L s N r₃ ^ 2 +
      (θ + 1) * cardanoU₃ θ L s N r₃ - s = 0 := by
  have hr₃' : (-r₃) ^ 2 = 3 := by rw [neg_sq, hr₃]
  have heq : cardanoU₃ θ L s N r₃ = cardanoU₂ θ L s N (-r₃) := by
    unfold cardanoU₃ cardanoU₂
    ring
  rw [heq]
  exact cardanoU₂_is_root hs hr hN3 hN hr₃'

end

end Papers.arxiv_2412_06443
