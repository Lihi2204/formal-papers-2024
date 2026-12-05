module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshuai Chu, Alexander Kurganov, Ruixiao
   Xin, "New Low-Dissipation Central-Upwind Schemes. Part II", arXiv:2405.07620 (v1),
   https://arxiv.org/abs/2405.07620, DOI: https://doi.org/10.1007/s10915-025-02845-w.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07620.Projection1D

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Fully Discrete LDCU Step and Line 1 Drift-Sign Analysis

Formalization of Section 2.2.1 (Eqs. (2.11) and (2.12)) of S. Chu, A. Kurganov,
and R. Xin, *New Low-Dissipation Central-Upwind Schemes. Part II*
(`CKX_Ustar.tex`):

1. **Fully discrete 1-D projection-evolution step (Eqs. (2.11)–(2.12))**:
   piecewise direction switch `alphaInt1D` (with continuity across $u^* = 0$), characteristic jump
   vector `deltaVec1D`, exact Bochner `cellAverageInt` evaluation of `globalInterp1D` yielding the
   repaired Line 1 formula, exact algebraic equivalence with Line 2 `fullyDiscreteLine2RHS1D` via
   subcell difference identities `subcellStateL1D_sub_eq_deltaVec1D` and
   `subcellStateR1D_sub_eq_deltaVec1D`, combined Eq. (2.11) update theorem, and exact discrete
   global conservation (`sum_Icc_fullyDiscreteUpdate1D`).
2. **Line 1 drift-term sign discrepancy (Eq. (2.11), Line 1, `L339`)**:
   proof that printed `- \max(u_{j+1/2}^{\mathrm{int}}, 0)` in Line 1 differs from repaired
   `+ \min(u_{j+1/2}^{\mathrm{int}}, 0)` by `-u_{j+1/2}^{\mathrm{int}} (U^L - U^R)`, breaking
   both exact cell-average integration and Line 2 equivalence, with concrete $\gamma = 7/5$ air
   counterexamples (`erratum1_air_printed_line1_counterexample`).

## Main declarations

- `Papers.arxiv_2405_07620`: `alphaInt1D`, `alphaInt1D_def`, `alphaInt1D_of_neg`,
  `alphaInt1D_of_nonneg`, `alphaInt1D_zero`, `alphaInt1D_continuousAt`, `deltaVec1D`,
  `deltaVec1D_def`, `deltaVec1D_fst`, `deltaVec1D_momentum_apply`, `deltaVec1D_energy`,
  `fullyDiscreteRepairedRHS1D`, `fullyDiscreteRepairedRHS1D_def`, `fullyDiscretePrintedRHS1D`,
  `fullyDiscretePrintedRHS1D_def`, `fullyDiscreteLine2RHS1D`, `fullyDiscreteLine2RHS1D_def`,
  `fullyDiscreteUpdate1D`, `fullyDiscreteUpdate1D_def`,
  `cellAverageInt_globalInterp1D_eq_repaired`, `subcellStateL1D_sub_eq_deltaVec1D`,
  `subcellStateR1D_sub_eq_deltaVec1D`, `fullyDiscreteRepairedRHS1D_eq_line2`,
  `cellAverageInt_globalInterp1D_eq_fullyDiscreteUpdate1D`,
  `fullyDiscretePrintedRHS1D_sub_repaired`, `fullyDiscretePrintedRHS1D_ne_repaired`,
  `erratum1_air_printed_line1_counterexample`, `sum_Icc_fullyDiscreteUpdate1D`.

## Source correspondence

- `CKX_Ustar.tex`:
  - Eqs. (2.11)–(2.12): `alphaInt1D`, `deltaVec1D`, `fullyDiscreteRepairedRHS1D`,
    `fullyDiscretePrintedRHS1D`, `fullyDiscreteLine2RHS1D`, `fullyDiscreteUpdate1D`,
    `cellAverageInt_globalInterp1D_eq_repaired`, `fullyDiscreteRepairedRHS1D_eq_line2`,
    `cellAverageInt_globalInterp1D_eq_fullyDiscreteUpdate1D`, `sum_Icc_fullyDiscreteUpdate1D`.

## Formalization notes

- **Drift-term sign in Eq. (2.11), Line 1 (`L339`)**: the source prints
  `- \max(u_{j+1/2}^{\mathrm{int}}, 0)` instead of `+ \min(u_{j+1/2}^{\mathrm{int}}, 0)`. Formal
  discrepancy identities and counterexamples are provided in
  `fullyDiscretePrintedRHS1D_sub_repaired`, `fullyDiscretePrintedRHS1D_ne_repaired`, and
  `erratum1_air_printed_line1_counterexample`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_07620

open MeasureTheory NumericalAnalysis.FiniteVolume CompressibleEuler
open scoped Topology

/-! ### Fully Discrete 1-D Step, Line 1 vs Line 2, and Erratum 1
(`\label{3.15}`, `\label{3.15a}`) -/

section FullyDiscrete1D

/-- Shifted subcell directional weight $\alpha$ (`\label{3.15a}`): equals $a^+ / (a^+ - u)$ when
$u < 0$ and $a^- / (a^- - u)$ when $0 \le u$. -/
def alphaInt1D (aMinus aPlus uInt : ℝ) : ℝ :=
  if uInt < 0 then aPlus / (aPlus - uInt) else aMinus / (aMinus - uInt)

/-- Definitional unfolding of `alphaInt1D`. -/
theorem alphaInt1D_def (aMinus aPlus uInt : ℝ) :
    alphaInt1D aMinus aPlus uInt =
      if uInt < 0 then aPlus / (aPlus - uInt) else aMinus / (aMinus - uInt) := rfl

theorem alphaInt1D_of_neg {aMinus aPlus uInt : ℝ} (hu : uInt < 0) :
    alphaInt1D aMinus aPlus uInt = aPlus / (aPlus - uInt) := ite_eq_left hu

theorem alphaInt1D_of_nonneg {aMinus aPlus uInt : ℝ} (hu : 0 ≤ uInt) :
    alphaInt1D aMinus aPlus uInt = aMinus / (aMinus - uInt) := ite_eq_right (not_lt.mpr hu)

@[simp, grind =]
theorem alphaInt1D_zero {aMinus aPlus : ℝ} (ha : aMinus ≠ 0) :
    alphaInt1D aMinus aPlus 0 = 1 := by
  rw [alphaInt1D_of_nonneg le_rfl, sub_zero, div_self ha]

/-- Continuity of `alphaInt1D aMinus aPlus` at every $u^* \in (a^-, a^+)$ when $a^- \ne 0$ and
$a^+ \ne 0$, including across $u^* = 0$ where both branches evaluate to $1$. -/
theorem alphaInt1D_continuousAt {aMinus aPlus uStar : ℝ} (haM : aMinus ≠ 0) (haP : aPlus ≠ 0)
    (huL : aMinus < uStar) (huR : uStar < aPlus) :
    ContinuousAt (alphaInt1D aMinus aPlus) uStar := by
  have hcontL : ContinuousAt (fun u ↦ aPlus / (aPlus - u)) uStar :=
    continuousAt_const.div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr huR.ne')
  have hcontR : ContinuousAt (fun u ↦ aMinus / (aMinus - u)) uStar :=
    continuousAt_const.div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr huL.ne)
  rcases lt_trichotomy uStar 0 with hlt | rfl | hgt
  · have hev : alphaInt1D aMinus aPlus =ᶠ[𝓝 uStar] fun u ↦ aPlus / (aPlus - u) := by
      filter_upwards [Iio_mem_nhds hlt] with u hu
      exact alphaInt1D_of_neg hu
    exact hcontL.congr hev.symm
  · rw [ContinuousAt, alphaInt1D_zero haM]
    have hL0 : Filter.Tendsto (fun u ↦ aPlus / (aPlus - u)) (𝓝 0) (𝓝 1) := by
      simpa [sub_zero, div_self haP] using hcontL.tendsto
    have hR0 : Filter.Tendsto (fun u ↦ aMinus / (aMinus - u)) (𝓝 0) (𝓝 1) := by
      simpa [sub_zero, div_self haM] using hcontR.tendsto
    intro s hs
    have hL0' : ∀ᶠ u in 𝓝 (0 : ℝ), aPlus / (aPlus - u) ∈ s := Filter.mem_map.mp (hL0 hs)
    have hR0' : ∀ᶠ u in 𝓝 (0 : ℝ), aMinus / (aMinus - u) ∈ s := Filter.mem_map.mp (hR0 hs)
    rw [Filter.mem_map]
    filter_upwards [hL0', hR0'] with u huL' huR'
    change alphaInt1D aMinus aPlus u ∈ s
    rw [alphaInt1D_def]
    split_ifs <;> assumption
  · have hev : alphaInt1D aMinus aPlus =ᶠ[𝓝 uStar] fun u ↦ aMinus / (aMinus - u) := by
      filter_upwards [Ioi_mem_nhds hgt] with u hu
      exact alphaInt1D_of_nonneg hu.le
    exact hcontR.congr hev.symm

/-- Characteristic subcell jump vector $\bm{\delta} = \delta\,(1, u, \frac{1}{2}u^2)^\top$
(`\label{3.15a}`). -/
def deltaVec1D (δ uInt : ℝ) : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  δ • mkEuler1D 1 uInt (uInt ^ 2 / 2)

/-- Definitional unfolding of `deltaVec1D`. -/
theorem deltaVec1D_def (δ uInt : ℝ) :
    deltaVec1D δ uInt = δ • mkEuler1D 1 uInt (uInt ^ 2 / 2) := rfl

@[simp, grind =]
theorem deltaVec1D_fst (δ uInt : ℝ) : (deltaVec1D δ uInt).1 = δ := by
  rw [deltaVec1D_def, mkEuler1D_smul, mkEuler1D_fst, mul_one]

@[simp, grind =]
theorem deltaVec1D_momentum_apply (δ uInt : ℝ) (i : Fin 1) :
    (deltaVec1D δ uInt).2.1 i = δ * uInt := by
  rw [deltaVec1D_def, mkEuler1D_smul, mkEuler1D_momentum_apply]

@[simp, grind =]
theorem deltaVec1D_energy (δ uInt : ℝ) :
    (deltaVec1D δ uInt).2.2 = δ * (uInt ^ 2 / 2) := by
  rw [deltaVec1D_def, mkEuler1D_smul, mkEuler1D_energy]

/-- Repaired Line 1 increment of `\label{3.15}` (with `+ \min(u_{j+1/2}^{\mathrm{int}}, 0)` on
the right face), matching the exact cell integral of `globalInterp1D`. -/
def fullyDiscreteRepairedRHS1D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (aMinus aPlus uInt : ℤ → ℝ) (UIntC UL UR : ℤ → E) (j : ℤ) : E :=
  aPlus (j - 1) • (UR (j - 1) - UIntC j) - aMinus j • (UL j - UIntC j) +
    max (uInt (j - 1)) 0 • (UL (j - 1) - UR (j - 1)) +
    min (uInt j) 0 • (UL j - UR j)

theorem fullyDiscreteRepairedRHS1D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (aMinus aPlus uInt : ℤ → ℝ) (UIntC UL UR : ℤ → E) (j : ℤ) :
    fullyDiscreteRepairedRHS1D aMinus aPlus uInt UIntC UL UR j =
      aPlus (j - 1) • (UR (j - 1) - UIntC j) - aMinus j • (UL j - UIntC j) +
        max (uInt (j - 1)) 0 • (UL (j - 1) - UR (j - 1)) +
        min (uInt j) 0 • (UL j - UR j) := rfl

/-- Verbatim printed Line 1 increment of `\label{3.15}` (`L339`), containing Erratum 1
(`- \max(u_{j+1/2}^{\mathrm{int}}, 0)` instead of `+ \min(u_{j+1/2}^{\mathrm{int}}, 0)`). -/
def fullyDiscretePrintedRHS1D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (aMinus aPlus uInt : ℤ → ℝ) (UIntC UL UR : ℤ → E) (j : ℤ) : E :=
  aPlus (j - 1) • (UR (j - 1) - UIntC j) - aMinus j • (UL j - UIntC j) +
    max (uInt (j - 1)) 0 • (UL (j - 1) - UR (j - 1)) -
    max (uInt j) 0 • (UL j - UR j)

theorem fullyDiscretePrintedRHS1D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (aMinus aPlus uInt : ℤ → ℝ) (UIntC UL UR : ℤ → E) (j : ℤ) :
    fullyDiscretePrintedRHS1D aMinus aPlus uInt UIntC UL UR j =
      aPlus (j - 1) • (UR (j - 1) - UIntC j) - aMinus j • (UL j - UIntC j) +
        max (uInt (j - 1)) 0 • (UL (j - 1) - UR (j - 1)) -
        max (uInt j) 0 • (UL j - UR j) := rfl

/-- Line 2 of `\label{3.15}` expressed via intermediate averages `UInt` and
`alphaInt1D`/`deltaVec1D`. -/
def fullyDiscreteLine2RHS1D (aMinus aPlus uInt : ℤ → ℝ)
    (UIntC UInt : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (δ : ℤ → ℝ) (j : ℤ) :
    ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  aPlus (j - 1) • (UInt (j - 1) - UIntC j) - aMinus j • (UInt j - UIntC j) +
    alphaInt1D (aMinus (j - 1)) (aPlus (j - 1)) (uInt (j - 1)) •
      deltaVec1D (δ (j - 1)) (uInt (j - 1)) -
    alphaInt1D (aMinus j) (aPlus j) (uInt j) • deltaVec1D (δ j) (uInt j)

theorem fullyDiscreteLine2RHS1D_def (aMinus aPlus uInt : ℤ → ℝ)
    (UIntC UInt : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (δ : ℤ → ℝ) (j : ℤ) :
    fullyDiscreteLine2RHS1D aMinus aPlus uInt UIntC UInt δ j =
      aPlus (j - 1) • (UInt (j - 1) - UIntC j) - aMinus j • (UInt j - UIntC j) +
        alphaInt1D (aMinus (j - 1)) (aPlus (j - 1)) (uInt (j - 1)) •
          deltaVec1D (δ (j - 1)) (uInt (j - 1)) -
        alphaInt1D (aMinus j) (aPlus j) (uInt j) • deltaVec1D (δ j) (uInt j) := rfl

/-- Fully discrete 1-D LDCU cell update $\bar{\bm U}_j^{n+1}$ (`\label{3.15}`, Line 2). -/
def fullyDiscreteUpdate1D (dt dx : ℝ) (aMinus aPlus uInt : ℤ → ℝ)
    (UIntC UInt : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (δ : ℤ → ℝ) (j : ℤ) :
    ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  UIntC j + (dt / dx) • fullyDiscreteLine2RHS1D aMinus aPlus uInt UIntC UInt δ j

theorem fullyDiscreteUpdate1D_def (dt dx : ℝ) (aMinus aPlus uInt : ℤ → ℝ)
    (UIntC UInt : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (δ : ℤ → ℝ) (j : ℤ) :
    fullyDiscreteUpdate1D dt dx aMinus aPlus uInt UIntC UInt δ j =
      UIntC j + (dt / dx) • fullyDiscreteLine2RHS1D aMinus aPlus uInt UIntC UInt δ j := rfl

section IntegralsAndEquivalence1D

private lemma ae_mem_Ioo_of_le_s1d {a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ x : ℝ, x ∈ Set.uIoc a b → x ∈ Set.Ioo a b := by
  have hae : ∀ᵐ x : ℝ, x ≠ b :=
    MeasureTheory.ae_iff.mpr (by simp [MeasureTheory.measure_singleton])
  filter_upwards [hae] with x hx hmem
  rw [Set.uIoc_of_le hab] at hmem
  exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩

private lemma integrable_const_Ioo_s1d {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (hab : a ≤ b) {f : ℝ → E} {c : E}
    (h : ∀ x ∈ Set.Ioo a b, f x = c) :
    IntervalIntegrable f MeasureTheory.volume a b ∧ ∫ x in a..b, f x = (b - a) • c := by
  have hcon : ∀ᵐ x : ℝ, x ∈ Set.uIoc a b → f x = c := by
    filter_upwards [ae_mem_Ioo_of_le_s1d hab] with x hx hmem
    exact h x (hx hmem)
  have hi : IntervalIntegrable f MeasureTheory.volume a b :=
    (intervalIntegrable_const (c := c) (μ := MeasureTheory.volume) (a := a) (b := b)).congr_ae
      ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
        (by filter_upwards [hcon] with x hx hm; exact (hx hm).symm))
  have hint : ∫ x in a..b, f x = (b - a) • c := by
    rw [intervalIntegral.integral_congr_ae hcon, intervalIntegral.integral_const]
  exact ⟨hi, hint⟩

private lemma integral_subcell_leftFanRightHalf {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (xL : ℝ) {uTilde aPlus dt : ℝ}
    (hdt : 0 ≤ dt) (haP : 0 ≤ aPlus) (hu : uTilde ≤ aPlus) (UL UR : E) :
    IntervalIntegrable (subcellInterp1D xL uTilde dt UL UR) MeasureTheory.volume
        xL (rightWavePt xL aPlus dt) ∧
      ∫ x in xL..rightWavePt xL aPlus dt, subcellInterp1D xL uTilde dt UL UR x =
        (dt * aPlus) • UR + (dt * max uTilde 0) • (UL - UR) := by
  have hxRp : xL ≤ rightWavePt xL aPlus dt := by rw [rightWavePt_def]; nlinarith
  rcases lt_or_ge uTilde 0 with hlt | hge
  · have hsub := integrable_const_Ioo_s1d hxRp
      (f := subcellInterp1D xL uTilde dt UL UR) (c := UR) fun x hx ↦ by
        rw [subcellInterp1D_def, ite_eq_right]
        rw [splitPt_def]
        exact not_lt.mpr (le_trans (by nlinarith) hx.1.le)
    refine ⟨hsub.1, ?_⟩
    rw [hsub.2, rightWavePt_def, max_eq_right hlt.le, mul_zero, zero_smul, add_zero]
    congr 1; ring
  · have hxLs : xL ≤ splitPt xL uTilde dt := by rw [splitPt_def]; nlinarith
    have hsRp : splitPt xL uTilde dt ≤ rightWavePt xL aPlus dt := by
      rw [splitPt_def, rightWavePt_def]; nlinarith
    have h1 := integrable_const_Ioo_s1d hxLs (f := subcellInterp1D xL uTilde dt UL UR) (c := UL)
      fun x hx ↦ by rw [subcellInterp1D_def, ite_eq_left hx.2]
    have h2 := integrable_const_Ioo_s1d hsRp (f := subcellInterp1D xL uTilde dt UL UR) (c := UR)
      fun x hx ↦ by rw [subcellInterp1D_def, ite_eq_right (not_lt.mpr hx.1.le)]
    refine ⟨h1.1.trans h2.1, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1, h1.2, h2.2,
      splitPt_def, rightWavePt_def, max_eq_left hge]
    have d1 : xL + uTilde * dt - xL = dt * uTilde := by ring
    have d2 : xL + aPlus * dt - (xL + uTilde * dt) = dt * aPlus - dt * uTilde := by ring
    rw [d1, d2]
    module

private lemma integral_subcell_rightFanLeftHalf {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (xR : ℝ) {uTilde aMinus dt : ℝ}
    (hdt : 0 ≤ dt) (haM : aMinus ≤ 0) (hu : aMinus ≤ uTilde) (UL UR : E) :
    IntervalIntegrable (subcellInterp1D xR uTilde dt UL UR) MeasureTheory.volume
        (leftWavePt xR aMinus dt) xR ∧
      ∫ x in leftWavePt xR aMinus dt..xR, subcellInterp1D xR uTilde dt UL UR x =
        -(dt * aMinus) • UL + (dt * min uTilde 0) • (UL - UR) := by
  have hxLm : leftWavePt xR aMinus dt ≤ xR := by rw [leftWavePt_def]; nlinarith
  rcases lt_or_ge uTilde 0 with hlt | hge
  · have hLs : leftWavePt xR aMinus dt ≤ splitPt xR uTilde dt := by
      rw [leftWavePt_def, splitPt_def]; nlinarith
    have hsR : splitPt xR uTilde dt ≤ xR := by rw [splitPt_def]; nlinarith
    have h1 := integrable_const_Ioo_s1d hLs (f := subcellInterp1D xR uTilde dt UL UR) (c := UL)
      fun x hx ↦ by rw [subcellInterp1D_def, ite_eq_left hx.2]
    have h2 := integrable_const_Ioo_s1d hsR (f := subcellInterp1D xR uTilde dt UL UR) (c := UR)
      fun x hx ↦ by rw [subcellInterp1D_def, ite_eq_right (not_lt.mpr hx.1.le)]
    refine ⟨h1.1.trans h2.1, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1, h1.2, h2.2,
      leftWavePt_def, splitPt_def, min_eq_left hlt.le]
    have d1 : xR + uTilde * dt - (xR + aMinus * dt) = dt * uTilde - dt * aMinus := by ring
    have d2 : xR - (xR + uTilde * dt) = -(dt * uTilde) := by ring
    rw [d1, d2]
    module
  · have hsub := integrable_const_Ioo_s1d hxLm
      (f := subcellInterp1D xR uTilde dt UL UR) (c := UL) fun x hx ↦ by
        rw [subcellInterp1D_def, ite_eq_left]
        rw [splitPt_def]
        exact hx.2.trans_le (by nlinarith)
    refine ⟨hsub.1, ?_⟩
    rw [hsub.2, leftWavePt_def, min_eq_right hge, mul_zero, zero_smul, add_zero]
    congr 1; ring

/-- Exact Bochner `cellAverageInt` evaluation of `globalInterp1D` over cell $C_j$, deriving the
repaired Line 1 update formula of `\label{3.15}` (with `+ \min(u_{j+1/2}^{\mathrm{int}}, 0)` on the
right face) under non-overlapping CFL `dt * (aPlus (j - 1) - aMinus j) ≤ dx`. -/
theorem cellAverageInt_globalInterp1D_eq_repaired {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {dx dt : ℝ} (hdx : 0 < dx) (hdt : 0 ≤ dt)
    {aMinus aPlus uInt : ℤ → ℝ} (haMinus : ∀ i : ℤ, aMinus i ≤ 0)
    (haPlus : ∀ i : ℤ, 0 ≤ aPlus i) (j : ℤ)
    (hcflL : dt * (aPlus (j - 1) - aMinus j) ≤ dx)
    (haRm : uInt (j - 1) ≤ aPlus (j - 1)) (haL : aMinus j ≤ uInt j)
    (UIntC UL UR : ℤ → E) :
    cellAverageInt dx (globalInterp1D dx dt aMinus aPlus uInt UIntC UL UR) j =
      UIntC j + (dt / dx) • fullyDiscreteRepairedRHS1D aMinus aPlus uInt UIntC UL UR j := by
  set xL := cellLeftEdge dx j
  set xR := cellRightEdge dx j
  set p1 := rightWavePt xL (aPlus (j - 1)) dt
  set p2 := leftWavePt xR (aMinus j) dt
  have hxLp1 : xL ≤ p1 := by dsimp [p1]; rw [rightWavePt_def]; nlinarith [haPlus (j - 1)]
  have hp1p2 : p1 ≤ p2 := by
    dsimp [p1, p2]; rw [rightWavePt_def, leftWavePt_def]
    have hsub := cellRightEdge_sub_cellLeftEdge dx j
    nlinarith
  have hp2xR : p2 ≤ xR := by dsimp [p2]; rw [leftWavePt_def]; nlinarith [haMinus j]
  have hLsub := integral_subcell_leftFanRightHalf xL hdt (haPlus (j - 1)) haRm
    (UL (j - 1)) (UR (j - 1))
  have hRsub := integral_subcell_rightFanLeftHalf xR hdt (haMinus j) haL (UL j) (UR j)
  have hcellIdx : ∀ x ∈ Set.Ioo xL xR, cellIndex dx x = j := fun x hx ↦
    (eq_cellIndex_of_isCellIndex hdx ((isCellIndex_iff dx x j).mpr ⟨hx.1.le, hx.2⟩)).symm
  have hconL : ∀ᵐ x : ℝ, x ∈ Set.uIoc xL p1 →
      subcellInterp1D xL (uInt (j - 1)) dt (UL (j - 1)) (UR (j - 1)) x =
        globalInterp1D dx dt aMinus aPlus uInt UIntC UL UR x := by
    filter_upwards [ae_mem_Ioo_of_le_s1d hxLp1] with x hx hmem
    have hI := hx hmem
    have hidx := hcellIdx x ⟨hI.1, hI.2.trans_le (hp1p2.trans hp2xR)⟩
    rw [globalInterp1D_def, hidx, ite_eq_left hI.2]
  have hconR : ∀ᵐ x : ℝ, x ∈ Set.uIoc p2 xR →
      subcellInterp1D xR (uInt j) dt (UL j) (UR j) x =
        globalInterp1D dx dt aMinus aPlus uInt UIntC UL UR x := by
    filter_upwards [ae_mem_Ioo_of_le_s1d hp2xR] with x hx hmem
    have hI := hx hmem
    have hidx := hcellIdx x ⟨(hxLp1.trans hp1p2).trans_lt hI.1, hI.2⟩
    have hnot1 : ¬ x < p1 := not_lt.mpr (hp1p2.trans hI.1.le)
    have hnot2 : ¬ x < p2 := not_lt.mpr hI.1.le
    rw [globalInterp1D_def, hidx, ite_eq_right hnot1, ite_eq_right hnot2]
  have hInt1 : IntervalIntegrable (globalInterp1D dx dt aMinus aPlus uInt UIntC UL UR)
        MeasureTheory.volume xL p1 ∧
      ∫ x in xL..p1, globalInterp1D dx dt aMinus aPlus uInt UIntC UL UR x =
        (dt * aPlus (j - 1)) • UR (j - 1) +
          (dt * max (uInt (j - 1)) 0) • (UL (j - 1) - UR (j - 1)) := by
    refine ⟨hLsub.1.congr_ae ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr hconL), ?_⟩
    rw [intervalIntegral.integral_congr_ae (by
      filter_upwards [hconL] with x hx hm; exact (hx hm).symm), hLsub.2]
  have hInt2 := integrable_const_Ioo_s1d hp1p2
    (f := globalInterp1D dx dt aMinus aPlus uInt UIntC UL UR) (c := UIntC j) fun x hx ↦ by
      have hidx := hcellIdx x ⟨hxLp1.trans_lt hx.1, hx.2.trans_le hp2xR⟩
      rw [globalInterp1D_def, hidx, ite_eq_right (not_lt.mpr hx.1.le), ite_eq_left hx.2]
  have hInt3 : IntervalIntegrable (globalInterp1D dx dt aMinus aPlus uInt UIntC UL UR)
        MeasureTheory.volume p2 xR ∧
      ∫ x in p2..xR, globalInterp1D dx dt aMinus aPlus uInt UIntC UL UR x =
        -(dt * aMinus j) • UL j + (dt * min (uInt j) 0) • (UL j - UR j) := by
    refine ⟨hRsub.1.congr_ae ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr hconR), ?_⟩
    rw [intervalIntegral.integral_congr_ae (by
      filter_upwards [hconR] with x hx hm; exact (hx hm).symm), hRsub.2]
  have htot := (hInt1.1.trans hInt2.1).trans hInt3.1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hInt1.1 hInt2.1
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hInt1.1.trans hInt2.1) hInt3.1
  have hp2p1 : p2 - p1 = dx - dt * (aPlus (j - 1) - aMinus j) := by
    dsimp [p1, p2]; rw [leftWavePt_def, rightWavePt_def]
    have hsub := cellRightEdge_sub_cellLeftEdge dx j
    linarith
  have hint_full :
      ∫ x in xL..xR, globalInterp1D dx dt aMinus aPlus uInt UIntC UL UR x =
        dx • UIntC j + dt • fullyDiscreteRepairedRHS1D aMinus aPlus uInt UIntC UL UR j := by
    rw [← hsplit2, ← hsplit, hInt1.2, hInt2.2, hInt3.2, hp2p1, fullyDiscreteRepairedRHS1D_def]
    module
  rw [cellAverageInt_def]
  change dx⁻¹ • ∫ x in xL..xR, globalInterp1D dx dt aMinus aPlus uInt UIntC UL UR x = _
  rw [hint_full, smul_add, smul_smul, inv_mul_cancel₀ hdx.ne', one_smul, smul_smul,
    div_eq_inv_mul]

/-- Unconditional difference formula separating `subcellStateL1D` from `UInt` via `deltaVec1D`. -/
theorem subcellStateL1D_sub_eq_deltaVec1D (aMinus aPlus ρℓ ρr : ℝ)
    (UInt : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    let uInt := UInt.2.1 0 / UInt.1
    let δ := subcellDelta1D aMinus aPlus uInt ρℓ UInt.1 ρr
    subcellStateL1D aMinus aPlus ρℓ ρr UInt - UInt = (aMinus - uInt)⁻¹ • deltaVec1D δ uInt := by
  refine eulerState1D_ext ?_ ?_ ?_
  · simp [subcellStateL1D_def, subcellRhoL1D_def, div_eq_inv_mul]
  · simp [subcellStateL1D_def, subcellMomL1D_def, div_eq_inv_mul, mul_assoc]
  · simp [subcellStateL1D_def, subcellEnergyL1D_def, div_eq_inv_mul, mul_left_comm, mul_assoc]

/-- Unconditional difference formula separating `subcellStateR1D` from `UInt` via `deltaVec1D`. -/
theorem subcellStateR1D_sub_eq_deltaVec1D (aMinus aPlus ρℓ ρr : ℝ)
    (UInt : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    let uInt := UInt.2.1 0 / UInt.1
    let δ := subcellDelta1D aMinus aPlus uInt ρℓ UInt.1 ρr
    subcellStateR1D aMinus aPlus ρℓ ρr UInt - UInt = (aPlus - uInt)⁻¹ • deltaVec1D δ uInt := by
  refine eulerState1D_ext ?_ ?_ ?_
  · simp [subcellStateR1D_def, subcellRhoR1D_def, div_eq_inv_mul]
  · simp [subcellStateR1D_def, subcellMomR1D_def, div_eq_inv_mul, mul_assoc]
  · simp [subcellStateR1D_def, subcellEnergyR1D_def, div_eq_inv_mul, mul_left_comm, mul_assoc]

private lemma alphaInt1D_left_face_coeff {aMinus aPlus uInt : ℝ} (haM : aMinus ≠ uInt)
    (haP : aPlus ≠ uInt) :
    aPlus * (aPlus - uInt)⁻¹ + max uInt 0 * ((aMinus - uInt)⁻¹ - (aPlus - uInt)⁻¹) =
      alphaInt1D aMinus aPlus uInt := by
  have hcM : aMinus - uInt ≠ 0 := sub_ne_zero.mpr haM
  have hcP : aPlus - uInt ≠ 0 := sub_ne_zero.mpr haP
  rcases lt_or_ge uInt 0 with hlt | hge
  · rw [alphaInt1D_of_neg hlt, max_eq_right hlt.le, zero_mul, add_zero, div_eq_mul_inv]
  · rw [alphaInt1D_of_nonneg hge, max_eq_left hge]
    field_simp [hcM, hcP]
    ring

private lemma alphaInt1D_right_face_coeff {aMinus aPlus uInt : ℝ} (haM : aMinus ≠ uInt)
    (haP : aPlus ≠ uInt) :
    -(aMinus * (aMinus - uInt)⁻¹) + min uInt 0 * ((aMinus - uInt)⁻¹ - (aPlus - uInt)⁻¹) =
      -alphaInt1D aMinus aPlus uInt := by
  have hcM : aMinus - uInt ≠ 0 := sub_ne_zero.mpr haM
  have hcP : aPlus - uInt ≠ 0 := sub_ne_zero.mpr haP
  rcases lt_or_ge uInt 0 with hlt | hge
  · rw [alphaInt1D_of_neg hlt, min_eq_left hlt.le]
    field_simp [hcM, hcP]
    ring
  · rw [alphaInt1D_of_nonneg hge, min_eq_right hge, zero_mul, add_zero, div_eq_mul_inv]

/-- Exact equivalence between repaired Line 1 (`fullyDiscreteRepairedRHS1D`) and Line 2
(`fullyDiscreteLine2RHS1D`) of `\label{3.15}` when substituting `subcellStateL1D` and
`subcellStateR1D` (`\label{3.14}`, `\label{3.10f}`). -/
theorem fullyDiscreteRepairedRHS1D_eq_line2 (aMinus aPlus ρℓ ρr : ℤ → ℝ)
    (UIntC UInt : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (j : ℤ)
    (haLm : aMinus (j - 1) ≠ (UInt (j - 1)).2.1 0 / (UInt (j - 1)).1)
    (haRm : aPlus (j - 1) ≠ (UInt (j - 1)).2.1 0 / (UInt (j - 1)).1)
    (haL : aMinus j ≠ (UInt j).2.1 0 / (UInt j).1)
    (haR : aPlus j ≠ (UInt j).2.1 0 / (UInt j).1) :
    let uInt i := (UInt i).2.1 0 / (UInt i).1
    let δ i := subcellDelta1D (aMinus i) (aPlus i) (uInt i) (ρℓ i) (UInt i).1 (ρr i)
    let UL i := subcellStateL1D (aMinus i) (aPlus i) (ρℓ i) (ρr i) (UInt i)
    let UR i := subcellStateR1D (aMinus i) (aPlus i) (ρℓ i) (ρr i) (UInt i)
    fullyDiscreteRepairedRHS1D aMinus aPlus uInt UIntC UL UR j =
      fullyDiscreteLine2RHS1D aMinus aPlus uInt UIntC UInt δ j := by
  dsimp only
  set uInt := fun i : ℤ ↦ (UInt i).2.1 0 / (UInt i).1
  set δ := fun i : ℤ ↦ subcellDelta1D (aMinus i) (aPlus i) (uInt i) (ρℓ i) (UInt i).1 (ρr i)
  set UL := fun i : ℤ ↦ subcellStateL1D (aMinus i) (aPlus i) (ρℓ i) (ρr i) (UInt i)
  set UR := fun i : ℤ ↦ subcellStateR1D (aMinus i) (aPlus i) (ρℓ i) (ρr i) (UInt i)
  have hLm := subcellStateL1D_sub_eq_deltaVec1D (aMinus (j - 1)) (aPlus (j - 1)) (ρℓ (j - 1))
    (ρr (j - 1)) (UInt (j - 1))
  have hRm := subcellStateR1D_sub_eq_deltaVec1D (aMinus (j - 1)) (aPlus (j - 1)) (ρℓ (j - 1))
    (ρr (j - 1)) (UInt (j - 1))
  have hLj := subcellStateL1D_sub_eq_deltaVec1D (aMinus j) (aPlus j) (ρℓ j) (ρr j) (UInt j)
  have hRj := subcellStateR1D_sub_eq_deltaVec1D (aMinus j) (aPlus j) (ρℓ j) (ρr j) (UInt j)
  dsimp only at hLm hRm hLj hRj
  have hsplitRm : UR (j - 1) - UIntC j =
      (UInt (j - 1) - UIntC j) + (UR (j - 1) - UInt (j - 1)) := by abel
  have hsplitLj : UL j - UIntC j = (UInt j - UIntC j) + (UL j - UInt j) := by abel
  have hdiffm : UL (j - 1) - UR (j - 1) =
      (UL (j - 1) - UInt (j - 1)) - (UR (j - 1) - UInt (j - 1)) := by abel
  have hdiffj : UL j - UR j = (UL j - UInt j) - (UR j - UInt j) := by abel
  rw [fullyDiscreteRepairedRHS1D_def, fullyDiscreteLine2RHS1D_def, hsplitRm, hsplitLj, hdiffm,
    hdiffj, hLm, hRm, hLj, hRj, ← sub_smul, ← sub_smul]
  simp only [smul_add, smul_sub, smul_smul]
  have hcm := (alphaInt1D_left_face_coeff haLm haRm).symm
  have hcj : alphaInt1D (aMinus j) (aPlus j) ((UInt j).2.1 0 / (UInt j).1) =
      aMinus j * (aMinus j - (UInt j).2.1 0 / (UInt j).1)⁻¹ -
      min ((UInt j).2.1 0 / (UInt j).1) 0 *
        ((aMinus j - (UInt j).2.1 0 / (UInt j).1)⁻¹ -
          (aPlus j - (UInt j).2.1 0 / (UInt j).1)⁻¹) := by
    linarith [alphaInt1D_right_face_coeff haL haR]
  dsimp only [uInt, δ]
  rw [hcm, hcj]
  module

/-- Combined `\label{3.15}` theorem: exact Bochner cell average of `globalInterp1D` (formed from
`subcellStateL1D` and `subcellStateR1D`) equals `fullyDiscreteUpdate1D`. -/
theorem cellAverageInt_globalInterp1D_eq_fullyDiscreteUpdate1D {dx dt : ℝ} (hdx : 0 < dx)
    (hdt : 0 ≤ dt) (aMinus aPlus ρℓ ρr : ℤ → ℝ)
    (haMinus : ∀ i : ℤ, aMinus i ≤ 0) (haPlus : ∀ i : ℤ, 0 ≤ aPlus i)
    (UIntC UInt : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (j : ℤ)
    (hcflL : dt * (aPlus (j - 1) - aMinus j) ≤ dx)
    (haLm : aMinus (j - 1) < (UInt (j - 1)).2.1 0 / (UInt (j - 1)).1)
    (haRm : (UInt (j - 1)).2.1 0 / (UInt (j - 1)).1 < aPlus (j - 1))
    (haL : aMinus j < (UInt j).2.1 0 / (UInt j).1)
    (haR : (UInt j).2.1 0 / (UInt j).1 < aPlus j) :
    let uInt i := (UInt i).2.1 0 / (UInt i).1
    let δ i := subcellDelta1D (aMinus i) (aPlus i) (uInt i) (ρℓ i) (UInt i).1 (ρr i)
    let UL i := subcellStateL1D (aMinus i) (aPlus i) (ρℓ i) (ρr i) (UInt i)
    let UR i := subcellStateR1D (aMinus i) (aPlus i) (ρℓ i) (ρr i) (UInt i)
    cellAverageInt dx (globalInterp1D dx dt aMinus aPlus uInt UIntC UL UR) j =
      fullyDiscreteUpdate1D dt dx aMinus aPlus uInt UIntC UInt δ j := by
  dsimp only
  rw [cellAverageInt_globalInterp1D_eq_repaired hdx hdt haMinus haPlus j hcflL haRm.le haL.le,
    fullyDiscreteRepairedRHS1D_eq_line2 aMinus aPlus ρℓ ρr UIntC UInt j haLm.ne haRm.ne' haL.ne
      haR.ne',
    fullyDiscreteUpdate1D_def]

/-- **Erratum 1 exact discrepancy** (`\label{3.15}`, Line 1, `L339`): verbatim printed Line 1
differs from repaired Line 1 by `-uInt j • (UL j - UR j)`. -/
theorem fullyDiscretePrintedRHS1D_sub_repaired {E : Type*} [AddCommGroup E] [Module ℝ E]
    (aMinus aPlus uInt : ℤ → ℝ) (UIntC UL UR : ℤ → E) (j : ℤ) :
    fullyDiscretePrintedRHS1D aMinus aPlus uInt UIntC UL UR j -
        fullyDiscreteRepairedRHS1D aMinus aPlus uInt UIntC UL UR j =
      -(uInt j) • (UL j - UR j) := by
  rw [fullyDiscretePrintedRHS1D_def, fullyDiscreteRepairedRHS1D_def]
  have hsum : max (uInt j) 0 + min (uInt j) 0 = uInt j := by
    rcases le_total (uInt j) 0 with h | h <;> simp [h]
  calc aPlus (j - 1) • (UR (j - 1) - UIntC j) - aMinus j • (UL j - UIntC j) +
        max (uInt (j - 1)) 0 • (UL (j - 1) - UR (j - 1)) - max (uInt j) 0 • (UL j - UR j) -
        (aPlus (j - 1) • (UR (j - 1) - UIntC j) - aMinus j • (UL j - UIntC j) +
          max (uInt (j - 1)) 0 • (UL (j - 1) - UR (j - 1)) + min (uInt j) 0 • (UL j - UR j))
      = -(max (uInt j) 0 + min (uInt j) 0) • (UL j - UR j) := by module
    _ = -(uInt j) • (UL j - UR j) := by rw [hsum]

/-- **Erratum 1 disproof** (`\label{3.15}`, Line 1, `L339`): whenever `uInt j ≠ 0` and
`UL j ≠ UR j`, printed Line 1 is strictly unequal to repaired Line 1. -/
theorem fullyDiscretePrintedRHS1D_ne_repaired {E : Type*} [AddCommGroup E] [Module ℝ E]
    (aMinus aPlus uInt : ℤ → ℝ) (UIntC UL UR : ℤ → E) (j : ℤ)
    (hu : uInt j ≠ 0) (hdiff : UL j ≠ UR j) :
    fullyDiscretePrintedRHS1D aMinus aPlus uInt UIntC UL UR j ≠
      fullyDiscreteRepairedRHS1D aMinus aPlus uInt UIntC UL UR j := by
  intro heq
  have h0 := fullyDiscretePrintedRHS1D_sub_repaired aMinus aPlus uInt UIntC UL UR j
  rw [heq, sub_self, eq_comm, smul_eq_zero, neg_eq_zero, sub_eq_zero] at h0
  rcases h0 with h | h
  · exact hu h
  · exact hdiff h

/-- **Concrete $\gamma = 7/5$ air counterexample to Source Erratum 1** (`\label{3.15}`, `L339`):
on admissible intermediate air states moving at velocity $u = 2$ with $(a^-, a^+) = (-1, 5)$,
repaired Line 1 matches the exact Bochner cell average of `globalInterp1D` and equals Line 2
`fullyDiscreteUpdate1D`, whereas printed Line 1 deviates by `-2 • (UL 0 - UR 0)` (density error
`2 ≠ 0`) and disagrees with both the exact cell integral and Line 2. -/
theorem erratum1_air_printed_line1_counterexample :
    let aMinus : ℤ → ℝ := fun _ ↦ -1
    let aPlus : ℤ → ℝ := fun _ ↦ 5
    let UInt : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
      fun _ ↦ mkEuler1D (3 / 2 : ℝ) 3 (11 / 2 : ℝ)
    let uInt i := (UInt i).2.1 0 / (UInt i).1
    let δ i := subcellDelta1D (aMinus i) (aPlus i) (uInt i) 1 (UInt i).1 2
    let UL i := subcellStateL1D (aMinus i) (aPlus i) 1 2 (UInt i)
    let UR i := subcellStateR1D (aMinus i) (aPlus i) 1 2 (UInt i)
    UInt 0 ∈ eulerAdmissibleSet 1 ∧
      UL 0 ∈ eulerAdmissibleSet 1 ∧
      UR 0 ∈ eulerAdmissibleSet 1 ∧
      cellAverageInt 1 (globalInterp1D 1 (1 / 12) aMinus aPlus uInt UInt UL UR) 0 =
        UInt 0 + (1 / 12 : ℝ) • fullyDiscreteRepairedRHS1D aMinus aPlus uInt UInt UL UR 0 ∧
      UInt 0 + (1 / 12 : ℝ) • fullyDiscreteRepairedRHS1D aMinus aPlus uInt UInt UL UR 0 =
        fullyDiscreteUpdate1D (1 / 12) 1 aMinus aPlus uInt UInt UInt δ 0 ∧
      fullyDiscretePrintedRHS1D aMinus aPlus uInt UInt UL UR 0 ≠
        fullyDiscreteRepairedRHS1D aMinus aPlus uInt UInt UL UR 0 ∧
      UInt 0 + (1 / 12 : ℝ) • fullyDiscretePrintedRHS1D aMinus aPlus uInt UInt UL UR 0 ≠
        cellAverageInt 1 (globalInterp1D 1 (1 / 12) aMinus aPlus uInt UInt UL UR) 0 ∧
      (fullyDiscretePrintedRHS1D aMinus aPlus uInt UInt UL UR 0 -
        fullyDiscreteRepairedRHS1D aMinus aPlus uInt UInt UL UR 0).1 = 2 := by
  dsimp only
  set aMinus : ℤ → ℝ := fun _ ↦ -1
  set aPlus : ℤ → ℝ := fun _ ↦ 5
  set UInt : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
    fun _ ↦ mkEuler1D (3 / 2 : ℝ) 3 (11 / 2 : ℝ)
  set uInt := fun i : ℤ ↦ (UInt i).2.1 0 / (UInt i).1
  set δ := fun i : ℤ ↦ subcellDelta1D (aMinus i) (aPlus i) (uInt i) 1 (UInt i).1 2
  set UL := fun i : ℤ ↦ subcellStateL1D (aMinus i) (aPlus i) 1 2 (UInt i)
  set UR := fun i : ℤ ↦ subcellStateR1D (aMinus i) (aPlus i) 1 2 (UInt i)
  have hu : ∀ i, uInt i = 2 := fun i ↦ by
    dsimp [uInt, UInt]; norm_num
  have hU : UInt 0 ∈ eulerAdmissibleSet 1 := by
    dsimp [UInt]; rw [mem_eulerAdmissibleSet_1d_iff]; norm_num
  have hadm := subcellState1D_admissible hU (aMinus := -1) (aPlus := 5) (ρℓ := 1) (ρr := 2)
    (by change -1 < uInt 0; rw [hu 0]; norm_num) (by change uInt 0 < 5; rw [hu 0]; norm_num)
    one_pos two_pos
  have hint : cellAverageInt 1 (globalInterp1D 1 (1 / 12) aMinus aPlus uInt UInt UL UR) 0 =
      UInt 0 + (1 / 12 : ℝ) • fullyDiscreteRepairedRHS1D aMinus aPlus uInt UInt UL UR 0 := by
    have hc := cellAverageInt_globalInterp1D_eq_repaired (dx := 1) (dt := 1 / 12) one_pos
      (by norm_num) (aMinus := aMinus) (aPlus := aPlus) (uInt := uInt)
      (fun _ ↦ by dsimp [aMinus]; norm_num) (fun _ ↦ by dsimp [aPlus]; norm_num) 0
      (by dsimp [aMinus, aPlus]; norm_num) (by rw [hu (-1)]; dsimp [aPlus]; norm_num)
      (by rw [hu 0]; dsimp [aMinus]; norm_num) UInt UL UR
    simpa [div_one] using hc
  have hline2 :
      UInt 0 + (1 / 12 : ℝ) • fullyDiscreteRepairedRHS1D aMinus aPlus uInt UInt UL UR 0 =
        fullyDiscreteUpdate1D (1 / 12) 1 aMinus aPlus uInt UInt UInt δ 0 := by
    rw [fullyDiscreteUpdate1D_def, div_one,
      fullyDiscreteRepairedRHS1D_eq_line2 aMinus aPlus (fun _ ↦ 1) (fun _ ↦ 2) UInt UInt 0
        (by change aMinus (-1) ≠ uInt (-1); rw [hu (-1)]; dsimp [aMinus]; norm_num)
        (by change aPlus (-1) ≠ uInt (-1); rw [hu (-1)]; dsimp [aPlus]; norm_num)
        (by change aMinus 0 ≠ uInt 0; rw [hu 0]; dsimp [aMinus]; norm_num)
        (by change aPlus 0 ≠ uInt 0; rw [hu 0]; dsimp [aPlus]; norm_num)]
  have hρL : (UL 0).1 = 1 := by
    change subcellRhoL1D (-1) 5 (uInt 0) 1 (3 / 2) 2 = 1
    rw [hu 0, subcellRhoL1D_def, subcellDelta1D_def, subcellSlopeMinus1D_def,
      subcellSlopePlus1D_def, minmod_def]
    norm_num
  have hρR : (UR 0).1 = 2 := by
    change subcellRhoR1D (-1) 5 (uInt 0) 1 (3 / 2) 2 = 2
    rw [hu 0, subcellRhoR1D_def, subcellDelta1D_def, subcellSlopeMinus1D_def,
      subcellSlopePlus1D_def, minmod_def]
    norm_num
  have hdiff : UL 0 ≠ UR 0 := fun h ↦ by
    have h1 := congrArg Prod.fst h
    linarith [hρL, hρR]
  have hne := fullyDiscretePrintedRHS1D_ne_repaired aMinus aPlus uInt UInt UL UR 0
    (by rw [hu 0]; norm_num) hdiff
  have hne_upd : UInt 0 + (1 / 12 : ℝ) •
        fullyDiscretePrintedRHS1D aMinus aPlus uInt UInt UL UR 0 ≠
      cellAverageInt 1 (globalInterp1D 1 (1 / 12) aMinus aPlus uInt UInt UL UR) 0 := by
    rw [hint]; intro heq
    exact hne (smul_right_injective _ (by norm_num : (1 / 12 : ℝ) ≠ 0)
      (add_left_cancel heq))
  have hgap : (fullyDiscretePrintedRHS1D aMinus aPlus uInt UInt UL UR 0 -
      fullyDiscreteRepairedRHS1D aMinus aPlus uInt UInt UL UR 0).1 = 2 := by
    rw [fullyDiscretePrintedRHS1D_sub_repaired, Prod.smul_fst, smul_eq_mul, neg_mul]
    change -(uInt 0 * ((UL 0).1 - (UR 0).1)) = 2
    rw [hu 0, hρL, hρR]
    norm_num
  exact ⟨hU, hadm.1, hadm.2, hint, hline2, hne, hne_upd, hgap⟩

/-- Exact discrete global conservation identity for `fullyDiscreteUpdate1D` (`\label{3.15}`,
Line 2): all interior anti-diffusion fluxes $\alpha^{\mathrm{int}}_{j+1/2} \bm{\delta}_{j+1/2}$
and wave-fan contributions cancel telescopically across cells $j \in [j_-, j_+]$. -/
theorem sum_Icc_fullyDiscreteUpdate1D (dt dx : ℝ) (aMinus aPlus uInt : ℤ → ℝ)
    (UIntC UInt : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (δ : ℤ → ℝ) {jMin jMax : ℤ}
    (h : jMin ≤ jMax) :
    ∑ j ∈ Finset.Icc jMin jMax,
        fullyDiscreteUpdate1D dt dx aMinus aPlus uInt UIntC UInt δ j =
      (∑ j ∈ Finset.Icc jMin jMax,
          (1 - (dt / dx) * (aPlus (j - 1) - aMinus j)) • UIntC j) +
        (dt / dx) • ∑ j ∈ Finset.Icc jMin (jMax - 1), (aPlus j - aMinus j) • UInt j +
        (dt / dx) • (aPlus (jMin - 1) • UInt (jMin - 1) - aMinus jMax • UInt jMax) +
        (dt / dx) • (alphaInt1D (aMinus (jMin - 1)) (aPlus (jMin - 1)) (uInt (jMin - 1)) •
            deltaVec1D (δ (jMin - 1)) (uInt (jMin - 1)) -
          alphaInt1D (aMinus jMax) (aPlus jMax) (uInt jMax) •
            deltaVec1D (δ jMax) (uInt jMax)) := by
  have hterm : ∀ j : ℤ,
      fullyDiscreteUpdate1D dt dx aMinus aPlus uInt UIntC UInt δ j =
        (1 - (dt / dx) * (aPlus (j - 1) - aMinus j)) • UIntC j +
          (dt / dx) • (aPlus (j - 1) • UInt (j - 1) - aMinus j • UInt j) +
          (-(dt / dx)) • (alphaInt1D (aMinus j) (aPlus j) (uInt j) •
              deltaVec1D (δ j) (uInt j) -
            alphaInt1D (aMinus (j - 1)) (aPlus (j - 1)) (uInt (j - 1)) •
              deltaVec1D (δ (j - 1)) (uInt (j - 1))) := fun j ↦ by
    rw [fullyDiscreteUpdate1D_def, fullyDiscreteLine2RHS1D_def]
    module
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [sum_Icc_sub_pred_int _ h]
  have hshift :
      ∑ j ∈ Finset.Icc jMin jMax, (aPlus (j - 1) • UInt (j - 1) - aMinus j • UInt j) =
        (∑ j ∈ Finset.Icc jMin (jMax - 1), (aPlus j - aMinus j) • UInt j) +
          (aPlus (jMin - 1) • UInt (jMin - 1) - aMinus jMax • UInt jMax) := by
    simp_rw [Finset.sum_sub_distrib]
    have hL : ∑ j ∈ Finset.Icc jMin jMax, aPlus (j - 1) • UInt (j - 1) =
        ∑ j ∈ Finset.Icc (jMin - 1) (jMax - 1), aPlus j • UInt j := by
      refine Finset.sum_bij (fun j _ ↦ j - 1) (fun j hj ↦ ?_) (fun _ _ _ _ he ↦ by omega)
        (fun b hb ↦ ⟨b + 1, by simp only [Finset.mem_Icc] at hb ⊢; omega, by omega⟩)
        fun _ _ ↦ rfl
      simp only [Finset.mem_Icc] at hj ⊢; omega
    have hIccL : Finset.Icc (jMin - 1) (jMax - 1) =
        insert (jMin - 1) (Finset.Icc jMin (jMax - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnmemL : jMin - 1 ∉ Finset.Icc jMin (jMax - 1) := by simp
    have hIccR : Finset.Icc jMin jMax = insert jMax (Finset.Icc jMin (jMax - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnmemR : jMax ∉ Finset.Icc jMin (jMax - 1) := by simp
    rw [hL, hIccL, Finset.sum_insert hnmemL, hIccR, Finset.sum_insert hnmemR]
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    abel
  rw [hshift]
  module

end IntegralsAndEquivalence1D

end FullyDiscrete1D

end Papers.arxiv_2405_07620
