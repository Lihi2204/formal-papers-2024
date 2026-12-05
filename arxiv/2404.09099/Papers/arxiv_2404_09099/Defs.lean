module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuo Aoki, Vincent Giovangigli, François
   Golse, Shingo Kosuge, "The Physisorbate-Layer Problem Arising in Kinetic Theory of
   Gas-Surface Interaction", arXiv:2404.09099v1, https://arxiv.org/abs/2404.09099v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Definitions for the Physisorbate-Layer Half-Space Problem

This module defines the standing assumptions on the dimensionless confinement potential `W` and
gas-phonon relaxation time `τ`, the 1D and energy-variable Maxwellians, the classical turning
points `ζa` and `ζb`, the transport integrand `μ`, the attenuation factors `θ` and `θInf`,
the global constants `ℓ`, `Kconst`, and `Lrate`, and the half-space problems (HS-2) and (HS-3)
from Aoki, Giovangigli, Golse, and Kosuge (arXiv:2404.09099, Sections 2–3).

## Main declarations

- `Potential`: dimensionless confinement potential satisfying conditions (i)–(iv) and eq. (1).
- `RelaxationTime`: dimensionless gas-phonon relaxation time satisfying (v)–(vi) and eq. (6).
- `maxwellian1D`, `energyMaxwellian`, `eqMaxwellian`: wall and equilibrium Maxwellians.
- `Potential.ζa`, `Potential.ζb`: classical turning points `W(ζ) = ε`.
- `μ`, `θ`, `θInf`: characteristic transport weight and attenuation factors.
- `ℓ`, `Kconst`, `Lrate`: contraction-rate constants from Theorem 2.
- `IsSolutionHS2`, `IsSolutionHS3`: solution predicates for (HS-2) and (HS-3) with continuity.
-/

public section

namespace Papers.arxiv_2404_09099

open MeasureTheory Set Filter Topology Real

/-- Dimensionless confinement potential `W : ℝ → ℝ` on `(0, ∞)` satisfying the dimensionless
version of eq. (1) and assumptions (i)–(iv) in Section 2.1 (restated in Section 3.4.2):
- smooth (in particular `C¹`) on `(0, ∞)` with a unique minimum `Wmin = W ζMin < 0` at `ζMin > 0`;
- strictly decreasing and convex on `(0, ζMin]` with `W(ζ) → +∞` as `ζ → 0⁺`;
- strictly increasing on `[ζMin, ∞)` with `W(ζ) → 0` as `ζ → +∞`. -/
structure Potential where
  /-- The dimensionless potential function `W(ζ)`. -/
  W : ℝ → ℝ
  /-- Location `ζ_min > 0` of the unique potential minimum. -/
  ζMin : ℝ
  /-- Positivity of `ζ_min`. -/
  ζMin_pos : 0 < ζMin
  /-- Negativity of the minimum depth `W_min = W(ζ_min)`. -/
  WMin_neg : W ζMin < 0
  /-- Continuous differentiability of `W` on `(0, ∞)`. -/
  contDiffOn_W : ContDiffOn ℝ 1 W (Ioi 0)
  /-- Infinite repulsive barrier: `W(ζ) → +∞` as `ζ → 0⁺`. -/
  tendsto_zero : Tendsto W (𝓝[>] 0) atTop
  /-- Vanishing at infinity: `W(ζ) → 0` as `ζ → +∞`. -/
  tendsto_atTop : Tendsto W atTop (𝓝 0)
  /-- Strictly decreasing in the repulsive zone `(0, ζ_min]`. -/
  strictAntiOn_left : StrictAntiOn W (Ioc 0 ζMin)
  /-- Strictly increasing in the attractive zone `[ζ_min, ∞)`. -/
  strictMonoOn_right : StrictMonoOn W (Ici ζMin)
  /-- Positive derivative in the attractive zone `(ζ_min, ∞)`. -/
  deriv_W_pos_right : ∀ ζ > ζMin, 0 < deriv W ζ
  /-- Downward convexity in the repulsive zone `(0, ζ_min]`. -/
  convexOn_left : ConvexOn ℝ (Ioc 0 ζMin) W

/-- Dimensionless gas-phonon relaxation time `τ : ℝ → ℝ` on `[0, ∞)` satisfying the dimensionless
version of eq. (6) and assumptions (v)–(vi) in Section 2.1:
- continuous and nondecreasing on `[0, ∞)` with `τ(0) > 0`;
- `τ(ζ) → +∞` as `ζ → +∞`;
- `1/τ` is integrable over `(0, ∞)`. -/
structure RelaxationTime where
  /-- The dimensionless relaxation time `τ(ζ)`. -/
  τ : ℝ → ℝ
  /-- Positivity at the wall `τ(0) > 0`. -/
  τ_zero_pos : 0 < τ 0
  /-- Continuity on `[0, ∞)`. -/
  continuousOn_τ : ContinuousOn τ (Ici 0)
  /-- Nondecreasing on `[0, ∞)`. -/
  monotoneOn_τ : MonotoneOn τ (Ici 0)
  /-- Divergence far from the wall: `τ(ζ) → +∞` as `ζ → +∞`. -/
  tendsto_atTop : Tendsto τ atTop atTop
  /-- Integrability of `1 / τ` on `(0, ∞)`. -/
  integrableOn_inv : IntegrableOn (fun s => (τ s)⁻¹) (Ioi 0)

/-! ### Basic properties of `Potential` and `RelaxationTime` -/

namespace Potential

/-- Minimum potential value `W_min = W(ζ_min)`. -/
def WMin (P : Potential) : ℝ := P.W P.ζMin

lemma WMin_def (P : Potential) : P.WMin = P.W P.ζMin := by rw [WMin]

lemma WMin_neg' (P : Potential) : P.WMin < 0 := P.WMin_neg

lemma continuousOn_W (P : Potential) : ContinuousOn P.W (Ioi 0) :=
  P.contDiffOn_W.continuousOn

lemma continuousAt_W (P : Potential) {ζ : ℝ} (hζ : 0 < ζ) : ContinuousAt P.W ζ :=
  P.continuousOn_W.continuousAt (Ioi_mem_nhds hζ)

lemma differentiableOn_W (P : Potential) : DifferentiableOn ℝ P.W (Ioi 0) :=
  P.contDiffOn_W.differentiableOn one_ne_zero

lemma differentiableAt_W (P : Potential) {ζ : ℝ} (hζ : 0 < ζ) : DifferentiableAt ℝ P.W ζ :=
  P.differentiableOn_W.differentiableAt (Ioi_mem_nhds hζ)

lemma continuousOn_deriv_W (P : Potential) : ContinuousOn (deriv P.W) (Ioi 0) :=
  P.contDiffOn_W.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl

/-- Global minimum bound `W_min ≤ W(ζ)` for every `ζ > 0`. -/
lemma WMin_le (P : Potential) {ζ : ℝ} (hζ : 0 < ζ) : P.WMin ≤ P.W ζ := by
  rw [WMin_def]
  rcases le_total ζ P.ζMin with h | h
  · exact P.strictAntiOn_left.antitoneOn ⟨hζ, h⟩ ⟨P.ζMin_pos, le_rfl⟩ h
  · exact P.strictMonoOn_right.monotoneOn le_rfl h h

/-- Strict inequality `W_min < W(ζ)` for every `ζ > 0` with `ζ ≠ ζ_min`. -/
lemma WMin_lt_of_ne (P : Potential) {ζ : ℝ} (hζ : 0 < ζ) (hne : ζ ≠ P.ζMin) : P.WMin < P.W ζ := by
  rw [WMin_def]
  rcases lt_or_gt_of_ne hne with h | h
  · exact P.strictAntiOn_left ⟨hζ, h.le⟩ ⟨P.ζMin_pos, le_rfl⟩ h
  · exact P.strictMonoOn_right le_rfl h.le h

/-- In the attractive zone `[ζ_min, ∞)`, `W(ζ) < 0`. -/
lemma W_neg_of_ge_ζMin (P : Potential) {ζ : ℝ} (hζ : P.ζMin ≤ ζ) : P.W ζ < 0 := by
  by_contra h
  push Not at h
  have h1 : P.W ζ < P.W (ζ + 1) :=
    P.strictMonoOn_right hζ (le_trans hζ (by linarith)) (by linarith)
  have hle : P.W (ζ + 1) ≤ 0 := by
    refine ge_of_tendsto P.tendsto_atTop ?_
    filter_upwards [eventually_ge_atTop (ζ + 1)] with x hx
    exact P.strictMonoOn_right.monotoneOn (le_trans hζ (by linarith))
      (le_trans hζ (by linarith)) hx
  linarith

/-- If `W(ζ) ≥ 0`, then `ζ < ζ_min`. -/
lemma lt_ζMin_of_W_nonneg (P : Potential) {ζ : ℝ} (hW : 0 ≤ P.W ζ) :
    ζ < P.ζMin := by
  by_contra h
  push Not at h
  linarith [P.W_neg_of_ge_ζMin h]

/-- Existence and uniqueness of the left turning point `ζ_a(ε) ∈ (0, ζ_min]` for `ε ≥ W_min`. -/
lemma existsUnique_ζa (P : Potential) {ε : ℝ} (hε : P.WMin ≤ ε) :
    ∃! ζ, ζ ∈ Ioc 0 P.ζMin ∧ P.W ζ = ε := by
  obtain ⟨δ, hδ_pos, hδ_lt, hWδ⟩ : ∃ δ, 0 < δ ∧ δ < P.ζMin ∧ ε < P.W δ := by
    have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), ε < P.W x :=
      P.tendsto_zero.eventually (eventually_gt_atTop ε)
    have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < P.ζMin :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds P.ζMin_pos)
    have h3 : ∀ᶠ x in 𝓝[>] (0 : ℝ), (0 : ℝ) < x := self_mem_nhdsWithin
    obtain ⟨δ, hδ1, hδ2, hδ3⟩ := (h1.and (h2.and h3)).exists
    exact ⟨δ, hδ3, hδ2, hδ1⟩
  have hcont : ContinuousOn P.W (Icc δ P.ζMin) :=
    P.continuousOn_W.mono (fun x hx => lt_of_lt_of_le hδ_pos hx.1)
  have hmem : ε ∈ Icc (P.W P.ζMin) (P.W δ) := ⟨hε, hWδ.le⟩
  obtain ⟨ζ, hζ_mem, hWζ⟩ := intermediate_value_Icc' hδ_lt.le hcont hmem
  refine ⟨ζ, ⟨⟨lt_of_lt_of_le hδ_pos hζ_mem.1, hζ_mem.2⟩, hWζ⟩, ?_⟩
  rintro ζ' ⟨hζ'_mem, hWζ'⟩
  exact P.strictAntiOn_left.injOn hζ'_mem ⟨lt_of_lt_of_le hδ_pos hζ_mem.1, hζ_mem.2⟩
    (hWζ'.trans hWζ.symm)

/-- Existence and uniqueness of the right turning point `ζ_b(ε) ∈ [ζ_min, ∞)` for
`W_min ≤ ε < 0`. -/
lemma existsUnique_ζb (P : Potential) {ε : ℝ} (hε_lo : P.WMin ≤ ε) (hε_hi : ε < 0) :
    ∃! ζ, ζ ∈ Ici P.ζMin ∧ P.W ζ = ε := by
  obtain ⟨R, hR_gt, hWR⟩ : ∃ R, P.ζMin < R ∧ ε < P.W R := by
    have h1 : ∀ᶠ x in atTop, ε < P.W x :=
      P.tendsto_atTop.eventually (Ioi_mem_nhds hε_hi)
    have h2 : ∀ᶠ x in atTop, P.ζMin < x := eventually_gt_atTop P.ζMin
    obtain ⟨R, hR1, hR2⟩ := (h1.and h2).exists
    exact ⟨R, hR2, hR1⟩
  have hcont : ContinuousOn P.W (Icc P.ζMin R) :=
    P.continuousOn_W.mono (fun x hx => lt_of_lt_of_le P.ζMin_pos hx.1)
  have hmem : ε ∈ Icc (P.W P.ζMin) (P.W R) := ⟨hε_lo, hWR.le⟩
  obtain ⟨ζ, hζ_mem, hWζ⟩ := intermediate_value_Icc hR_gt.le hcont hmem
  refine ⟨ζ, ⟨hζ_mem.1, hWζ⟩, ?_⟩
  rintro ζ' ⟨hζ'_mem, hWζ'⟩
  exact P.strictMonoOn_right.injOn hζ'_mem hζ_mem.1 (hWζ'.trans hWζ.symm)

/-- Left classical turning point `ζ_a(ε) ∈ (0, ζ_min]` solving `W(ζ_a(ε)) = ε` for `ε ≥ W_min`
(and `0` outside this domain). -/
noncomputable def ζa (P : Potential) (ε : ℝ) : ℝ :=
  if h : P.WMin ≤ ε then (P.existsUnique_ζa h).choose else 0

/-- Right classical turning point `ζ_b(ε) ∈ [ζ_min, ∞)` solving `W(ζ_b(ε)) = ε` for
`W_min ≤ ε < 0` (and `0` outside this domain). -/
noncomputable def ζb (P : Potential) (ε : ℝ) : ℝ :=
  if h : P.WMin ≤ ε ∧ ε < 0 then (P.existsUnique_ζb h.1 h.2).choose else 0

lemma ζa_mem (P : Potential) {ε : ℝ} (hε : P.WMin ≤ ε) : P.ζa ε ∈ Ioc 0 P.ζMin := by
  unfold ζa
  rw [dite_eq_left hε]
  exact (P.existsUnique_ζa hε).choose_spec.1.1

lemma ζa_pos (P : Potential) {ε : ℝ} (hε : P.WMin ≤ ε) : 0 < P.ζa ε :=
  (P.ζa_mem hε).1

lemma ζa_le_ζMin (P : Potential) {ε : ℝ} (hε : P.WMin ≤ ε) : P.ζa ε ≤ P.ζMin :=
  (P.ζa_mem hε).2

lemma W_ζa (P : Potential) {ε : ℝ} (hε : P.WMin ≤ ε) : P.W (P.ζa ε) = ε := by
  unfold ζa
  rw [dite_eq_left hε]
  exact (P.existsUnique_ζa hε).choose_spec.1.2

lemma ζa_eq_of_W_eq (P : Potential) {ζ ε : ℝ} (hζ : ζ ∈ Ioc 0 P.ζMin) (hW : P.W ζ = ε) :
    P.ζa ε = ζ := by
  have hε : P.WMin ≤ ε := hW ▸ P.WMin_le hζ.1
  unfold ζa
  rw [dite_eq_left hε]
  exact ((P.existsUnique_ζa hε).choose_spec.2 ζ ⟨hζ, hW⟩).symm

lemma ζa_lt_ζMin (P : Potential) {ε : ℝ} (hε : P.WMin < ε) : P.ζa ε < P.ζMin := by
  have hle := P.ζa_le_ζMin hε.le
  refine lt_of_le_of_ne hle fun heq => ?_
  have := P.W_ζa hε.le
  rw [heq] at this
  exact hε.ne (WMin_def P ▸ this)

lemma ζa_WMin (P : Potential) : P.ζa P.WMin = P.ζMin :=
  P.ζa_eq_of_W_eq ⟨P.ζMin_pos, le_rfl⟩ (WMin_def P).symm

lemma strictAntiOn_ζa (P : Potential) : StrictAntiOn P.ζa (Ici P.WMin) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  by_contra h
  push Not at h
  have hW := P.strictAntiOn_left.antitoneOn (P.ζa_mem hε₁) (P.ζa_mem hε₂) h
  rw [P.W_ζa hε₁, P.W_ζa hε₂] at hW
  linarith

lemma ζb_mem (P : Potential) {ε : ℝ} (hε_lo : P.WMin ≤ ε) (hε_hi : ε < 0) :
    P.ζb ε ∈ Ici P.ζMin := by
  have h : P.WMin ≤ ε ∧ ε < 0 := ⟨hε_lo, hε_hi⟩
  unfold ζb
  rw [dite_eq_left h]
  exact (P.existsUnique_ζb hε_lo hε_hi).choose_spec.1.1

lemma ζMin_le_ζb (P : Potential) {ε : ℝ} (hε_lo : P.WMin ≤ ε) (hε_hi : ε < 0) :
    P.ζMin ≤ P.ζb ε :=
  P.ζb_mem hε_lo hε_hi

lemma ζb_pos (P : Potential) {ε : ℝ} (hε_lo : P.WMin ≤ ε) (hε_hi : ε < 0) : 0 < P.ζb ε :=
  lt_of_lt_of_le P.ζMin_pos (P.ζMin_le_ζb hε_lo hε_hi)

lemma W_ζb (P : Potential) {ε : ℝ} (hε_lo : P.WMin ≤ ε) (hε_hi : ε < 0) : P.W (P.ζb ε) = ε := by
  have h : P.WMin ≤ ε ∧ ε < 0 := ⟨hε_lo, hε_hi⟩
  unfold ζb
  rw [dite_eq_left h]
  exact (P.existsUnique_ζb hε_lo hε_hi).choose_spec.1.2

lemma ζb_eq_of_W_eq (P : Potential) {ζ ε : ℝ} (hζ : P.ζMin ≤ ζ) (hW : P.W ζ = ε) :
    P.ζb ε = ζ := by
  have hε_lo : P.WMin ≤ ε := hW ▸ P.WMin_le (lt_of_lt_of_le P.ζMin_pos hζ)
  have hε_hi : ε < 0 := hW ▸ P.W_neg_of_ge_ζMin hζ
  have h : P.WMin ≤ ε ∧ ε < 0 := ⟨hε_lo, hε_hi⟩
  unfold ζb
  rw [dite_eq_left h]
  exact ((P.existsUnique_ζb hε_lo hε_hi).choose_spec.2 ζ ⟨hζ, hW⟩).symm

lemma ζMin_lt_ζb (P : Potential) {ε : ℝ} (hε_lo : P.WMin < ε) (hε_hi : ε < 0) :
    P.ζMin < P.ζb ε := by
  have hle := P.ζMin_le_ζb hε_lo.le hε_hi
  refine lt_of_le_of_ne hle fun heq => ?_
  have := P.W_ζb hε_lo.le hε_hi
  rw [← heq] at this
  exact hε_lo.ne (WMin_def P ▸ this)

lemma ζa_lt_ζb (P : Potential) {ε : ℝ} (hε_lo : P.WMin < ε) (hε_hi : ε < 0) :
    P.ζa ε < P.ζb ε :=
  lt_trans (P.ζa_lt_ζMin hε_lo) (P.ζMin_lt_ζb hε_lo hε_hi)

lemma strictMonoOn_ζb (P : Potential) : StrictMonoOn P.ζb (Ico P.WMin 0) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  by_contra h
  push Not at h
  have hW := P.strictMonoOn_right.monotoneOn (P.ζb_mem hε₂.1 hε₂.2) (P.ζb_mem hε₁.1 hε₁.2) h
  rw [P.W_ζb hε₁.1 hε₁.2, P.W_ζb hε₂.1 hε₂.2] at hW
  linarith

/-- Energy-position equivalence for `ε ≥ 0` (eq. (25a)): for `ζ > 0` and `ε ≥ 0`,
`W(ζ) < ε ↔ ζ_a(ε) < ζ`. -/
lemma W_lt_iff_ζa_lt (P : Potential) {ζ ε : ℝ} (hζ : 0 < ζ) (hε : 0 ≤ ε) :
    P.W ζ < ε ↔ P.ζa ε < ζ := by
  have hε_lo : P.WMin ≤ ε := le_trans P.WMin_neg'.le hε
  constructor
  · intro hW
    rcases le_total ζ P.ζMin with hle | hge
    · by_contra h
      push Not at h
      have h1 := P.strictAntiOn_left.antitoneOn ⟨hζ, hle⟩ (P.ζa_mem hε_lo) h
      rw [P.W_ζa hε_lo] at h1
      linarith
    · exact lt_of_lt_of_le (P.ζa_lt_ζMin (lt_of_lt_of_le P.WMin_neg' hε)) hge
  · intro hlt
    rcases le_total ζ P.ζMin with hle | hge
    · have h1 := P.strictAntiOn_left (P.ζa_mem hε_lo) ⟨hζ, hle⟩ hlt
      rwa [P.W_ζa hε_lo] at h1
    · exact lt_of_lt_of_le (P.W_neg_of_ge_ζMin hge) hε

/-- Energy-position equivalence for `W_min < ε < 0` (eq. (25b)): for `ζ > 0` and `W_min < ε < 0`,
`W(ζ) < ε ↔ ζ_a(ε) < ζ ∧ ζ < ζ_b(ε)`. -/
lemma W_lt_iff_mem_Ioo (P : Potential) {ζ ε : ℝ} (hζ : 0 < ζ)
    (hε_lo : P.WMin < ε) (hε_hi : ε < 0) :
    P.W ζ < ε ↔ P.ζa ε < ζ ∧ ζ < P.ζb ε := by
  constructor
  · intro hW
    constructor
    · rcases le_total ζ P.ζMin with hle | hge
      · by_contra h
        push Not at h
        have h1 := P.strictAntiOn_left.antitoneOn ⟨hζ, hle⟩ (P.ζa_mem hε_lo.le) h
        rw [P.W_ζa hε_lo.le] at h1
        linarith
      · exact lt_of_lt_of_le (P.ζa_lt_ζMin hε_lo) hge
    · rcases le_total ζ P.ζMin with hle | hge
      · exact lt_of_le_of_lt hle (P.ζMin_lt_ζb hε_lo hε_hi)
      · by_contra h
        push Not at h
        have h1 := P.strictMonoOn_right.monotoneOn (P.ζb_mem hε_lo.le hε_hi) hge h
        rw [P.W_ζb hε_lo.le hε_hi] at h1
        linarith
  · rintro ⟨h1, h2⟩
    rcases le_total ζ P.ζMin with hle | hge
    · have h := P.strictAntiOn_left (P.ζa_mem hε_lo.le) ⟨hζ, hle⟩ h1
      rwa [P.W_ζa hε_lo.le] at h
    · have h := P.strictMonoOn_right hge (P.ζb_mem hε_lo.le hε_hi) h2
      rwa [P.W_ζb hε_lo.le hε_hi] at h

/-- Strict convexity chord inequality on `(ζ_a(ε), ζ_min]` from Section 3.4.2:
for `ε > W_min` and `t ∈ [ζ_a(ε), ζ_min]`,
`ε - W(t) ≥ ((ε - W_min) / (ζ_min - ζ_a(ε))) * (t - ζ_a(ε))`. -/
lemma sub_W_ge_chord (P : Potential) {ε t : ℝ} (hε : P.WMin < ε)
    (ht1 : P.ζa ε ≤ t) (ht2 : t ≤ P.ζMin) :
    ((ε - P.WMin) / (P.ζMin - P.ζa ε)) * (t - P.ζa ε) ≤ ε - P.W t := by
  have hden : 0 < P.ζMin - P.ζa ε := sub_pos.mpr (P.ζa_lt_ζMin hε)
  set α : ℝ := (P.ζMin - t) / (P.ζMin - P.ζa ε)
  set β : ℝ := (t - P.ζa ε) / (P.ζMin - P.ζa ε)
  have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr ht2) hden.le
  have hβ : 0 ≤ β := div_nonneg (sub_nonneg.mpr ht1) hden.le
  have hαβ : α + β = 1 := by
    simp only [α, β]
    field_simp [hden.ne']
    ring
  have ht_eq : α * P.ζa ε + β * P.ζMin = t := by
    simp only [α, β]
    field_simp [hden.ne']
    ring
  have hconv := P.convexOn_left.2 (P.ζa_mem hε.le) ⟨P.ζMin_pos, le_rfl⟩ hα hβ hαβ
  simp only [smul_eq_mul] at hconv
  rw [ht_eq, P.W_ζa hε.le] at hconv
  have hrew : α * ε + β * P.W P.ζMin =
      ε - ((ε - P.WMin) / (P.ζMin - P.ζa ε)) * (t - P.ζa ε) := by
    simp only [α, β, WMin_def]
    field_simp [hden.ne']
    ring
  linarith

/-- Continuity of `ζa` on `[W_min, ∞)` (inverse of a continuous strictly decreasing function). -/
lemma continuousOn_ζa (P : Potential) : ContinuousOn P.ζa (Ici P.WMin) := by
  intro ε hε
  rw [Metric.continuousWithinAt_iff]
  intro δ hδ
  have hζ_mem := P.ζa_mem hε
  have h_right : ∃ η₁ > 0, ∀ ε' ∈ Ici P.WMin, ε ≤ ε' → ε' < ε + η₁ →
      P.ζa ε - δ < P.ζa ε' := by
    set z₁ : ℝ := max (P.ζa ε / 2) (P.ζa ε - δ)
    have hz₁_pos : 0 < z₁ := lt_of_lt_of_le (half_pos hζ_mem.1) (le_max_left _ _)
    have hz₁_lt : z₁ < P.ζa ε := max_lt (half_lt_self hζ_mem.1) (by linarith)
    have hWz₁ : ε < P.W z₁ := by
      have := P.strictAntiOn_left ⟨hz₁_pos, le_trans hz₁_lt.le hζ_mem.2⟩ hζ_mem hz₁_lt
      rwa [P.W_ζa hε] at this
    refine ⟨P.W z₁ - ε, sub_pos.mpr hWz₁, fun ε' hε' _ hlt => ?_⟩
    have hWlt : P.W (P.ζa ε') < P.W z₁ := by rw [P.W_ζa hε']; linarith
    have hlt_z : z₁ < P.ζa ε' := by
      by_contra hle
      push Not at hle
      have := P.strictAntiOn_left.antitoneOn (P.ζa_mem hε')
        ⟨hz₁_pos, le_trans hz₁_lt.le hζ_mem.2⟩ hle
      linarith
    exact lt_of_le_of_lt (le_max_right _ _) hlt_z
  have h_left : ∃ η₂ > 0, ∀ ε' ∈ Ici P.WMin, ε - η₂ < ε' → ε' ≤ ε →
      P.ζa ε' < P.ζa ε + δ := by
    by_cases htop : ε = P.WMin
    · refine ⟨1, zero_lt_one, fun ε' hε' _ hle => ?_⟩
      have heq : ε' = ε := le_antisymm hle (htop ▸ hε')
      rw [heq]; linarith
    · have hgt : P.WMin < ε := lt_of_le_of_ne hε (Ne.symm htop)
      have hlt_min : P.ζa ε < P.ζMin := P.ζa_lt_ζMin hgt
      set z₂ : ℝ := min P.ζMin (P.ζa ε + δ)
      have hz₂_gt : P.ζa ε < z₂ := lt_min hlt_min (by linarith)
      have hz₂_mem : z₂ ∈ Ioc 0 P.ζMin :=
        ⟨lt_trans hζ_mem.1 hz₂_gt, min_le_left _ _⟩
      have hWz₂ : P.W z₂ < ε := by
        have := P.strictAntiOn_left hζ_mem hz₂_mem hz₂_gt
        rwa [P.W_ζa hε] at this
      refine ⟨ε - P.W z₂, sub_pos.mpr hWz₂, fun ε' hε' hgt' _ => ?_⟩
      have hWgt : P.W z₂ < P.W (P.ζa ε') := by rw [P.W_ζa hε']; linarith
      have hlt_z : P.ζa ε' < z₂ := by
        by_contra hge
        push Not at hge
        have := P.strictAntiOn_left.antitoneOn hz₂_mem (P.ζa_mem hε') hge
        linarith
      exact lt_of_lt_of_le hlt_z (min_le_right _ _)
  obtain ⟨η₁, hη₁, hR⟩ := h_right
  obtain ⟨η₂, hη₂, hL⟩ := h_left
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun ε' hε' hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rw [abs_lt] at hdist ⊢
  have h1 : ε - η₂ < ε' := by linarith [min_le_right η₁ η₂]
  have h2 : ε' < ε + η₁ := by linarith [min_le_left η₁ η₂]
  rcases le_total ε ε' with hle | hle
  · have hanti := P.strictAntiOn_ζa.antitoneOn hε hε' hle
    have := hR ε' hε' hle h2
    constructor <;> linarith
  · have hanti := P.strictAntiOn_ζa.antitoneOn hε' hε hle
    have := hL ε' hε' h1 hle
    constructor <;> linarith

/-- Continuity of `ζb` on `[W_min, 0)` (inverse of a continuous strictly increasing function). -/
lemma continuousOn_ζb (P : Potential) : ContinuousOn P.ζb (Ico P.WMin 0) := by
  intro ε hε
  rw [Metric.continuousWithinAt_iff]
  intro δ hδ
  have hζ_mem := P.ζb_mem hε.1 hε.2
  have h_right : ∃ η₁ > 0, ∀ ε' ∈ Ico P.WMin 0, ε ≤ ε' → ε' < ε + η₁ →
      P.ζb ε' < P.ζb ε + δ := by
    set z₁ : ℝ := P.ζb ε + δ
    have hz₁_gt : P.ζb ε < z₁ := by linarith
    have hz₁_mem : z₁ ∈ Ici P.ζMin := le_trans hζ_mem hz₁_gt.le
    have hWz₁ : ε < P.W z₁ := by
      have := P.strictMonoOn_right hζ_mem hz₁_mem hz₁_gt
      rwa [P.W_ζb hε.1 hε.2] at this
    refine ⟨P.W z₁ - ε, sub_pos.mpr hWz₁, fun ε' hε' _ hlt => ?_⟩
    have hWlt : P.W (P.ζb ε') < P.W z₁ := by rw [P.W_ζb hε'.1 hε'.2]; linarith
    by_contra hge
    push Not at hge
    have := P.strictMonoOn_right.monotoneOn hz₁_mem (P.ζb_mem hε'.1 hε'.2) hge
    linarith
  have h_left : ∃ η₂ > 0, ∀ ε' ∈ Ico P.WMin 0, ε - η₂ < ε' → ε' ≤ ε →
      P.ζb ε - δ < P.ζb ε' := by
    by_cases hbot : ε = P.WMin
    · refine ⟨1, zero_lt_one, fun ε' hε' _ hle => ?_⟩
      have heq : ε' = ε := le_antisymm hle (hbot ▸ hε'.1)
      rw [heq]; linarith
    · have hgt : P.WMin < ε := lt_of_le_of_ne hε.1 (Ne.symm hbot)
      have hgt_min : P.ζMin < P.ζb ε := P.ζMin_lt_ζb hgt hε.2
      set z₂ : ℝ := max P.ζMin (P.ζb ε - δ)
      have hz₂_lt : z₂ < P.ζb ε := max_lt hgt_min (by linarith)
      have hz₂_mem : z₂ ∈ Ici P.ζMin := le_max_left _ _
      have hWz₂ : P.W z₂ < ε := by
        have := P.strictMonoOn_right hz₂_mem hζ_mem hz₂_lt
        rwa [P.W_ζb hε.1 hε.2] at this
      refine ⟨ε - P.W z₂, sub_pos.mpr hWz₂, fun ε' hε' hgt' _ => ?_⟩
      have hWgt : P.W z₂ < P.W (P.ζb ε') := by rw [P.W_ζb hε'.1 hε'.2]; linarith
      have hlt_z : z₂ < P.ζb ε' := by
        by_contra hle
        push Not at hle
        have := P.strictMonoOn_right.monotoneOn (P.ζb_mem hε'.1 hε'.2) hz₂_mem hle
        linarith
      exact lt_of_le_of_lt (le_max_right _ _) hlt_z
  obtain ⟨η₁, hη₁, hR⟩ := h_right
  obtain ⟨η₂, hη₂, hL⟩ := h_left
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun ε' hε' hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rw [abs_lt] at hdist ⊢
  have h1 : ε - η₂ < ε' := by linarith [min_le_right η₁ η₂]
  have h2 : ε' < ε + η₁ := by linarith [min_le_left η₁ η₂]
  rcases le_total ε ε' with hle | hle
  · have hmono := P.strictMonoOn_ζb.monotoneOn hε hε' hle
    have := hR ε' hε' hle h2
    constructor <;> linarith
  · have hmono := P.strictMonoOn_ζb.monotoneOn hε' hε hle
    have := hL ε' hε' h1 hle
    constructor <;> linarith

/-- Measurability of `ζa` on `ℝ` (continuous on `[W_min, ∞)` and `0` below `W_min`). -/
lemma measurable_ζa (P : Potential) : Measurable P.ζa := by
  classical
  intro s hs
  have h1 : P.ζa ⁻¹' s =
      ((↑) : Ici P.WMin → ℝ) '' (((Ici P.WMin).domRestrict P.ζa) ⁻¹' s) ∪
        ((Ici P.WMin)ᶜ ∩ P.ζa ⁻¹' s) := by
    ext ε
    simp only [mem_preimage, mem_union, mem_image, mem_inter_iff, mem_compl_iff, mem_Ici,
      Subtype.exists, domRestrict_apply, exists_and_right, exists_eq_right]
    by_cases h : P.WMin ≤ ε
    · simp [h]
    · simp [h]
  rw [h1]
  refine MeasurableSet.union ?_ ?_
  · have hmeas : Measurable ((Ici P.WMin).domRestrict P.ζa) :=
      (continuousOn_iff_continuous_domRestrict.mp P.continuousOn_ζa).measurable
    exact MeasurableEmbedding.subtype_coe measurableSet_Ici |>.measurableSet_image.mpr (hmeas hs)
  · have h2 : (Ici P.WMin)ᶜ ∩ P.ζa ⁻¹' s = if (0 : ℝ) ∈ s then (Ici P.WMin)ᶜ else ∅ := by
      ext ε
      by_cases h : P.WMin ≤ ε
      · split_ifs <;> simp [h]
      · have hz : P.ζa ε = 0 := by
          unfold ζa
          exact dite_eq_right h
        split_ifs with h0 <;> simp [hz, h0]
    rw [h2]
    split_ifs
    · exact measurableSet_Ici.compl
    · exact MeasurableSet.empty

/-- Measurability of `ζb` on `ℝ` (continuous on `[W_min, 0)` and `0` elsewhere). -/
lemma measurable_ζb (P : Potential) : Measurable P.ζb := by
  classical
  intro s hs
  have h1 : P.ζb ⁻¹' s =
      ((↑) : Ico P.WMin 0 → ℝ) '' (((Ico P.WMin 0).domRestrict P.ζb) ⁻¹' s) ∪
        ((Ico P.WMin 0)ᶜ ∩ P.ζb ⁻¹' s) := by
    ext ε
    simp only [mem_preimage, mem_union, mem_image, mem_inter_iff, mem_compl_iff, mem_Ico,
      Subtype.exists, domRestrict_apply, exists_and_right, exists_eq_right]
    by_cases h : P.WMin ≤ ε ∧ ε < 0
    · simp [h.1, h.2]
    · simp [h]
  rw [h1]
  refine MeasurableSet.union ?_ ?_
  · have hmeas : Measurable ((Ico P.WMin 0).domRestrict P.ζb) :=
      (continuousOn_iff_continuous_domRestrict.mp P.continuousOn_ζb).measurable
    exact MeasurableEmbedding.subtype_coe measurableSet_Ico |>.measurableSet_image.mpr (hmeas hs)
  · have h2 : (Ico P.WMin 0)ᶜ ∩ P.ζb ⁻¹' s = if (0 : ℝ) ∈ s then (Ico P.WMin 0)ᶜ else ∅ := by
      ext ε
      by_cases h : P.WMin ≤ ε ∧ ε < 0
      · split_ifs <;> simp [h.1, h.2]
      · have hz : P.ζb ε = 0 := by
          unfold ζb
          exact dite_eq_right h
        split_ifs with h0 <;> simp [hz, h0]
    rw [h2]
    split_ifs
    · exact measurableSet_Ico.compl
    · exact MeasurableSet.empty

end Potential

namespace RelaxationTime

lemma τ_pos (R : RelaxationTime) {ζ : ℝ} (hζ : 0 ≤ ζ) : 0 < R.τ ζ :=
  lt_of_lt_of_le R.τ_zero_pos (R.monotoneOn_τ le_rfl hζ hζ)

lemma τ_ge_zero (R : RelaxationTime) {ζ : ℝ} (hζ : 0 ≤ ζ) : R.τ 0 ≤ R.τ ζ :=
  R.monotoneOn_τ le_rfl hζ hζ

lemma inv_τ_pos (R : RelaxationTime) {ζ : ℝ} (hζ : 0 ≤ ζ) : 0 < (R.τ ζ)⁻¹ :=
  inv_pos.mpr (R.τ_pos hζ)

lemma inv_τ_le (R : RelaxationTime) {ζ : ℝ} (hζ : 0 ≤ ζ) : (R.τ ζ)⁻¹ ≤ (R.τ 0)⁻¹ :=
  inv_anti₀ R.τ_zero_pos (R.τ_ge_zero hζ)

lemma continuousAt_τ (R : RelaxationTime) {ζ : ℝ} (hζ : 0 < ζ) : ContinuousAt R.τ ζ :=
  R.continuousOn_τ.continuousAt (Ici_mem_nhds hζ)

/-- Total inverse relaxation integral `ℓ = ∫_0^∞ ds / τ(s)` from Section 3.1. -/
noncomputable def ℓ (R : RelaxationTime) : ℝ :=
  ∫ s in Ioi (0 : ℝ), (R.τ s)⁻¹

lemma ℓ_def (R : RelaxationTime) : R.ℓ = ∫ s in Ioi (0 : ℝ), (R.τ s)⁻¹ := by rw [ℓ]

lemma ℓ_pos (R : RelaxationTime) : 0 < R.ℓ := by
  rw [ℓ_def]
  exact setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => (R.inv_τ_pos hs.le).le)
    R.integrableOn_inv |>.mpr (by
      have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun s => (R.τ s)⁻¹) ∩ Ioi 0 := by
        intro s hs
        exact ⟨(R.inv_τ_pos hs.le).ne', hs⟩
      exact lt_of_lt_of_le (by simp) (measure_mono hsub))

end RelaxationTime

/-! ### Maxwellians, transport weight, attenuation factor, and contraction constants -/

/-- One-dimensional wall Maxwellian `𝓜(c_z) = (2π)^{-1/2} exp(-c_z²/2)` (eq. (23c)). -/
noncomputable def maxwellian1D (cz : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-cz ^ 2 / 2)

lemma maxwellian1D_def (cz : ℝ) :
    maxwellian1D cz = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-cz ^ 2 / 2) := by
  rw [maxwellian1D]

@[simp]
lemma maxwellian1D_pos (cz : ℝ) : 0 < maxwellian1D cz := by
  rw [maxwellian1D_def]
  positivity

@[simp]
lemma maxwellian1D_neg (cz : ℝ) : maxwellian1D (-cz) = maxwellian1D cz := by
  simp [maxwellian1D_def]

/-- Normalization `∫_{-∞}^∞ 𝓜(c_z) dc_z = 1`. -/
lemma integral_maxwellian1D : ∫ cz : ℝ, maxwellian1D cz = 1 := by
  have h : (fun cz : ℝ => maxwellian1D cz) =
      fun cz => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * cz ^ 2) := by
    ext cz; rw [maxwellian1D_def]; ring_nf
  rw [h, integral_const_mul, integral_gaussian]
  have hrew : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hrew]
  exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))

/-- Energy-variable Maxwellian `𝓜(ζ, ε) = (2π)^{-1/2} exp(-ε + W(ζ))` (eq. (27c)). -/
noncomputable def energyMaxwellian (P : Potential) (ζ ε : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε + P.W ζ)

lemma energyMaxwellian_def (P : Potential) (ζ ε : ℝ) :
    energyMaxwellian P ζ ε = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε + P.W ζ) := by
  rw [energyMaxwellian]

@[simp]
lemma energyMaxwellian_pos (P : Potential) (ζ ε : ℝ) : 0 < energyMaxwellian P ζ ε := by
  rw [energyMaxwellian_def]; positivity

/-- Relationship `𝓜(ζ, c_z²/2 + W(ζ)) = 𝓜(c_z)`. -/
lemma energyMaxwellian_eq_maxwellian1D (P : Potential) (ζ cz : ℝ) :
    energyMaxwellian P ζ (cz ^ 2 / 2 + P.W ζ) = maxwellian1D cz := by
  rw [energyMaxwellian_def, maxwellian1D_def]
  congr 2; ring

/-- Equilibrium modified Maxwellian `E(ζ, c_z) = e^{-W(ζ)} 𝓜(c_z)` from Section 3.2. -/
noncomputable def eqMaxwellian (P : Potential) (ζ cz : ℝ) : ℝ :=
  Real.exp (-P.W ζ) * maxwellian1D cz

lemma eqMaxwellian_def (P : Potential) (ζ cz : ℝ) :
    eqMaxwellian P ζ cz = Real.exp (-P.W ζ) * maxwellian1D cz := by
  rw [eqMaxwellian]

@[simp]
lemma eqMaxwellian_pos (P : Potential) (ζ cz : ℝ) : 0 < eqMaxwellian P ζ cz := by
  rw [eqMaxwellian_def]
  exact mul_pos (Real.exp_pos _) (maxwellian1D_pos cz)

lemma eqMaxwellian_eq_exp_energy (P : Potential) (ζ cz : ℝ) :
    eqMaxwellian P ζ cz = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(cz ^ 2 / 2 + P.W ζ)) := by
  rw [eqMaxwellian_def, maxwellian1D_def]
  have : Real.exp (-P.W ζ) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-cz ^ 2 / 2)) =
      (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-P.W ζ) * Real.exp (-cz ^ 2 / 2)) := by ring
  rw [this, ← Real.exp_add]
  congr 2; ring

/-- Transport weight `μ(s, ε) = (τ(s) √(2(ε - W(s))))⁻¹` (eq. (34)). -/
noncomputable def μ (P : Potential) (R : RelaxationTime) (s ε : ℝ) : ℝ :=
  (R.τ s * Real.sqrt (2 * (ε - P.W s)))⁻¹

lemma μ_def (P : Potential) (R : RelaxationTime) (s ε : ℝ) :
    μ P R s ε = (R.τ s * Real.sqrt (2 * (ε - P.W s)))⁻¹ := by rw [μ]

lemma μ_pos (P : Potential) (R : RelaxationTime) {s ε : ℝ} (hs : 0 ≤ s) (hW : P.W s < ε) :
    0 < μ P R s ε := by
  rw [μ_def]
  have h1 : 0 < R.τ s := R.τ_pos hs
  have h2 : 0 < Real.sqrt (2 * (ε - P.W s)) := Real.sqrt_pos.mpr (by linarith)
  positivity

lemma μ_nonneg (P : Potential) (R : RelaxationTime) {s ε : ℝ} (hs : 0 ≤ s) :
    0 ≤ μ P R s ε := by
  rw [μ_def]
  exact inv_nonneg.mpr (mul_nonneg (R.τ_pos hs).le (Real.sqrt_nonneg _))

/-- Finite-endpoint attenuation factor `θ(a, b; ε) = exp(-∫_a^b μ(s, ε) ds)` (eq. (32)). -/
noncomputable def θ (P : Potential) (R : RelaxationTime) (a b ε : ℝ) : ℝ :=
  Real.exp (-(∫ s in a..b, μ P R s ε))

lemma θ_def (P : Potential) (R : RelaxationTime) (a b ε : ℝ) :
    θ P R a b ε = Real.exp (-(∫ s in a..b, μ P R s ε)) := by rw [θ]

@[simp]
lemma θ_pos (P : Potential) (R : RelaxationTime) (a b ε : ℝ) : 0 < θ P R a b ε := by
  rw [θ_def]; positivity

@[simp]
lemma θ_self (P : Potential) (R : RelaxationTime) (a ε : ℝ) : θ P R a a ε = 1 := by
  simp [θ_def]

/-- Infinite-endpoint attenuation factor `θ(a, ∞; ε) = exp(-∫_a^∞ μ(s, ε) ds)` for `ε > 0`. -/
noncomputable def θInf (P : Potential) (R : RelaxationTime) (a ε : ℝ) : ℝ :=
  Real.exp (-(∫ s in Ioi a, μ P R s ε))

lemma θInf_def (P : Potential) (R : RelaxationTime) (a ε : ℝ) :
    θInf P R a ε = Real.exp (-(∫ s in Ioi a, μ P R s ε)) := by rw [θInf]

@[simp]
lemma θInf_pos (P : Potential) (R : RelaxationTime) (a ε : ℝ) : 0 < θInf P R a ε := by
  rw [θInf_def]; positivity

/-- Constant `K = √2 ζ_min / τ(0) + ℓ / √2` from Section 3.1 and eq. (47). -/
noncomputable def Kconst (P : Potential) (R : RelaxationTime) : ℝ :=
  Real.sqrt 2 * P.ζMin / R.τ 0 + R.ℓ / Real.sqrt 2

lemma Kconst_def (P : Potential) (R : RelaxationTime) :
    Kconst P R = Real.sqrt 2 * P.ζMin / R.τ 0 + R.ℓ / Real.sqrt 2 := by rw [Kconst]

lemma Kconst_pos (P : Potential) (R : RelaxationTime) : 0 < Kconst P R := by
  rw [Kconst_def]
  have h1 : 0 < Real.sqrt 2 * P.ζMin / R.τ 0 :=
    div_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) P.ζMin_pos) R.τ_zero_pos
  have h2 : 0 < R.ℓ / Real.sqrt 2 :=
    div_pos R.ℓ_pos (Real.sqrt_pos.mpr zero_lt_two)
  linarith

/-- Explicit contraction factor `𝓛 = 1 - (e^{-K}/√π) ∫_{|W_min|+1}^∞ e^{-u}/√u du`
from Theorem 2 (Section 3.1). -/
noncomputable def Lrate (P : Potential) (R : RelaxationTime) : ℝ :=
  1 - (Real.exp (-Kconst P R) / Real.sqrt Real.pi) *
    ∫ u in Ioi (|P.WMin| + 1), Real.exp (-u) / Real.sqrt u

lemma Lrate_def (P : Potential) (R : RelaxationTime) :
    Lrate P R = 1 - (Real.exp (-Kconst P R) / Real.sqrt Real.pi) *
      ∫ u in Ioi (|P.WMin| + 1), Real.exp (-u) / Real.sqrt u := by rw [Lrate]

/-- Elementary Gamma(1/2) integral identity: `∫_0^∞ e^{-u} / √u du = √π`. -/
lemma integral_exp_neg_div_sqrt_Ioi :
    ∫ u in Ioi (0 : ℝ), Real.exp (-u) / Real.sqrt u = Real.sqrt Real.pi := by
  have hrew : ∀ u ∈ Ioi (0 : ℝ),
      Real.exp (-u) / Real.sqrt u = u ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(1 * u)) := by
    intro u hu
    rw [one_mul, Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hu.le]
    ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi hrew]
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) one_pos, div_one, Real.one_rpow,
    one_mul, Real.Gamma_one_half_eq]

lemma integrableOn_exp_neg_div_sqrt_Ioi :
    IntegrableOn (fun u : ℝ => Real.exp (-u) / Real.sqrt u) (Ioi 0) := by
  have hrew : ∀ u ∈ Ioi (0 : ℝ),
      Real.exp (-u) / Real.sqrt u = Real.exp (-u) * u ^ ((1 / 2 : ℝ) - 1) := by
    intro u hu
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hu.le]
    ring_nf
  refine IntegrableOn.congr_fun ?_ (fun u hu => (hrew u hu).symm) measurableSet_Ioi
  simpa using Real.GammaIntegral_convergent (s := (1 / 2 : ℝ)) (by norm_num)

/-- Positivity and strict contraction bound `0 < 𝓛 < 1`. -/
lemma Lrate_pos_and_lt_one (P : Potential) (R : RelaxationTime) :
    0 < Lrate P R ∧ Lrate P R < 1 := by
  set a : ℝ := |P.WMin| + 1
  have ha_pos : 0 < a := by positivity
  have hsub : Ioi a ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi ha_pos.le
  have hint_a : IntegrableOn (fun u : ℝ => Real.exp (-u) / Real.sqrt u) (Ioi a) :=
    integrableOn_exp_neg_div_sqrt_Ioi.mono_set hsub
  have hint_pos : 0 < ∫ u in Ioi a, Real.exp (-u) / Real.sqrt u := by
    refine setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by positivity) hint_a |>.mpr ?_
    have hsupp : Ioi a ⊆ Function.support (fun u : ℝ => Real.exp (-u) / Real.sqrt u) ∩ Ioi a := by
      intro u hu
      have hu_pos : 0 < u := lt_trans ha_pos hu
      exact ⟨(div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hu_pos)).ne', hu⟩
    exact lt_of_lt_of_le (by simp) (measure_mono hsupp)
  have hint_le : ∫ u in Ioi a, Real.exp (-u) / Real.sqrt u ≤ Real.sqrt Real.pi := by
    rw [← integral_exp_neg_div_sqrt_Ioi]
    exact setIntegral_mono_set integrableOn_exp_neg_div_sqrt_Ioi
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ => by positivity)
      hsub.eventuallySubset
  have hexp_lt : Real.exp (-Kconst P R) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Kconst_pos P R))
  have hsqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [Lrate_def]
  constructor
  · have hprod : (Real.exp (-Kconst P R) / Real.sqrt Real.pi) *
        ∫ u in Ioi a, Real.exp (-u) / Real.sqrt u < 1 := by
      calc (Real.exp (-Kconst P R) / Real.sqrt Real.pi) *
            ∫ u in Ioi a, Real.exp (-u) / Real.sqrt u
          ≤ (Real.exp (-Kconst P R) / Real.sqrt Real.pi) * Real.sqrt Real.pi :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = Real.exp (-Kconst P R) := div_mul_cancel₀ _ hsqrt_pi_pos.ne'
        _ < 1 := hexp_lt
    linarith
  · have hprod_pos : 0 < (Real.exp (-Kconst P R) / Real.sqrt Real.pi) *
        ∫ u in Ioi a, Real.exp (-u) / Real.sqrt u :=
      mul_pos (div_pos (Real.exp_pos _) hsqrt_pi_pos) hint_pos
    linarith

/-! ### Solution definitions for (HS-2) and (HS-3) -/

/-- The energy-coordinate decomposition `F_+(ζ, ε) = F(ζ, √(2(ε - W(ζ))))` from eq. (26). -/
noncomputable def toEnergyPlus (P : Potential) (F : ℝ → ℝ → ℝ) (ζ ε : ℝ) : ℝ :=
  F ζ (Real.sqrt (2 * (ε - P.W ζ)))

/-- The incoming energy-coordinate branch `F_-(ζ, ε) = F(ζ, -√(2(ε - W(ζ))))` from eq. (26). -/
noncomputable def toEnergyMinus (P : Potential) (F : ℝ → ℝ → ℝ) (ζ ε : ℝ) : ℝ :=
  F ζ (-Real.sqrt (2 * (ε - P.W ζ)))

/-- Reconstruction of `F(ζ, c_z)` from energy branches `(F_+, F_-)` via `ε = c_z²/2 + W(ζ)`. -/
noncomputable def fromEnergy (P : Potential) (Fplus Fminus : ℝ → ℝ → ℝ) (ζ cz : ℝ) : ℝ :=
  if 0 ≤ cz then Fplus ζ (cz ^ 2 / 2 + P.W ζ) else Fminus ζ (cz ^ 2 / 2 + P.W ζ)

lemma toEnergyPlus_fromEnergy (P : Potential) (Fplus Fminus : ℝ → ℝ → ℝ) {ζ ε : ℝ}
    (hW : P.W ζ ≤ ε) :
    toEnergyPlus P (fromEnergy P Fplus Fminus) ζ ε = Fplus ζ ε := by
  simp only [toEnergyPlus, fromEnergy, Real.sqrt_nonneg, ↓reduceIte]
  have hsq : Real.sqrt (2 * (ε - P.W ζ)) ^ 2 = 2 * (ε - P.W ζ) :=
    Real.sq_sqrt (by linarith)
  congr 1; linarith

lemma toEnergyMinus_fromEnergy (P : Potential) (Fplus Fminus : ℝ → ℝ → ℝ) {ζ ε : ℝ}
    (hW : P.W ζ < ε) :
    toEnergyMinus P (fromEnergy P Fplus Fminus) ζ ε = Fminus ζ ε := by
  have hpos : 0 < Real.sqrt (2 * (ε - P.W ζ)) := Real.sqrt_pos.mpr (by linarith)
  have hnot : ¬ 0 ≤ -Real.sqrt (2 * (ε - P.W ζ)) := by linarith
  simp only [toEnergyMinus, fromEnergy, hnot, ↓reduceIte]
  have hsq : (-Real.sqrt (2 * (ε - P.W ζ))) ^ 2 = 2 * (ε - P.W ζ) := by
    rw [neg_sq, Real.sq_sqrt (by linarith)]
  congr 1; linarith

/-- Solution predicate for the transformed half-space problem (HS-3) together with the turning-point
continuity conditions (28a)–(28b) on the characteristic domain `ε > W(ζ)`:
- `n(ζ) = ∫_{W(ζ)}^∞ (F_-(ζ, ε) + F_+(ζ, ε)) / √(2(ε - W(ζ))) dε` (eq. (27b)),
- the characteristic transport equation (27a) in integrated mild form along every characteristic
  `ε > W_min` with `ε ≠ 0` (which is equivalent to the differential equation (27a) wherever `n`
  is continuous and coincides with eqs. (31a)–(31b) / Section 3.3.5),
- turning-point continuity `F_+(ζ_a(ε), ε) = F_-(ζ_a(ε), ε)` for `ε > W_min` (eq. (28a)) and
  `F_-(ζ_b(ε), ε) = F_+(ζ_b(ε), ε)` for `W_min < ε < 0` (eq. (28b)),
- incoming boundary condition `F_-(ζ, ε) → F_∞(-√(2ε))` as `ζ → +∞` for `ε > 0` (eq. (27d)). -/
structure IsSolutionHS3 (P : Potential) (R : RelaxationTime) (Finf : ℝ → ℝ)
    (Fplus Fminus : ℝ → ℝ → ℝ) (n : ℝ → ℝ) : Prop where
  /-- Measurability of `F_+` on `(0, ∞) × ℝ`. -/
  measurable_Fplus : Measurable (Function.uncurry Fplus)
  /-- Measurability of `F_-` on `(0, ∞) × ℝ`. -/
  measurable_Fminus : Measurable (Function.uncurry Fminus)
  /-- Measurability of the number density `n`. -/
  measurable_n : Measurable n
  /-- Density integral identity (eq. (27b)). -/
  density_eq : ∀ ζ > 0,
    n ζ = ∫ ε in Ioi (P.W ζ), (Fminus ζ ε + Fplus ζ ε) / Real.sqrt (2 * (ε - P.W ζ))
  /-- Mild characteristic transport equation for `F_+` on `ε > W_min`, `ε ≠ 0`, `ζ ≥ ζ_a(ε)`
  (and `ζ ≤ ζ_b(ε)` when `ε < 0`): eq. (31a) in Section 3.3.5. -/
  mild_plus : ∀ ε > P.WMin, ε ≠ 0 → ∀ ζ, P.ζa ε ≤ ζ → (ε < 0 → ζ ≤ P.ζb ε) →
    Fplus ζ ε = θ P R (P.ζa ε) ζ ε *
      (Fminus (P.ζa ε) ε + ∫ s in P.ζa ε..ζ,
        θ P R s (P.ζa ε) ε * μ P R s ε * n s * energyMaxwellian P s ε)
  /-- Mild characteristic transport equation for `F_-` when `ε > 0`, `ζ ≥ ζ_a(ε)`
  (eq. (31b) and eq. (36) at `ζ = ζ_a(ε)`). -/
  mild_minus_pos : ∀ ε > 0, ∀ ζ, P.ζa ε ≤ ζ →
    Fminus ζ ε = θInf P R ζ ε * Finf (-Real.sqrt (2 * ε)) +
      ∫ s in Ioi ζ, θ P R ζ s ε * μ P R s ε * n s * energyMaxwellian P s ε
  /-- Mild characteristic transport equation for `F_-` when `W_min < ε < 0`,
  `ζ ∈ [ζ_a(ε), ζ_b(ε)]` (eq. (31b) in Section 3.3.5). -/
  mild_minus_neg : ∀ ε, P.WMin < ε → ε < 0 → ∀ ζ ∈ Icc (P.ζa ε) (P.ζb ε),
    Fminus ζ ε = θ P R ζ (P.ζb ε) ε *
      (Fplus (P.ζb ε) ε + ∫ s in ζ..P.ζb ε,
        θ P R (P.ζb ε) s ε * μ P R s ε * n s * energyMaxwellian P s ε)
  /-- Continuity condition at `ζ_a(ε)` (eq. (28a)). -/
  bc_ζa : ∀ ε > P.WMin, ε ≠ 0 → Fplus (P.ζa ε) ε = Fminus (P.ζa ε) ε
  /-- Continuity condition at `ζ_b(ε)` (eq. (28b)). -/
  bc_ζb : ∀ ε, P.WMin < ε → ε < 0 → Fminus (P.ζb ε) ε = Fplus (P.ζb ε) ε
  /-- Incoming boundary condition at infinity (eq. (27d)). -/
  bc_inf : ∀ ε > 0, Tendsto (fun ζ => Fminus ζ ε) atTop (𝓝 (Finf (-Real.sqrt (2 * ε))))

/-- Solution predicate for the half-space problem (HS-2) in `(ζ, c_z)` coordinates
(eqs. (23a)–(23d)), formulated via the characteristic transformation (eq. (26)) into (HS-3) with
density `n(ζ) = ∫_{-∞}^∞ F(ζ, c_z) dc_z` and incoming boundary condition `F(ζ, c_z) → F_∞(c_z)`
for `c_z < 0` as `ζ → +∞`. -/
structure IsSolutionHS2 (P : Potential) (R : RelaxationTime) (Finf : ℝ → ℝ)
    (F : ℝ → ℝ → ℝ) : Prop where
  /-- Measurability of `F` on `(0, ∞) × ℝ`. -/
  measurable_F : Measurable (Function.uncurry F)
  /-- Characteristic solution of (HS-3) with density `n(ζ) = ∫ F(ζ, c_z) dc_z`. -/
  hs3 : IsSolutionHS3 P R Finf (toEnergyPlus P F) (toEnergyMinus P F)
    (fun ζ => ∫ cz : ℝ, F ζ cz)
  /-- Incoming boundary condition in `c_z` variables (eq. (23d)). -/
  bc_inf_cz : ∀ cz < 0, Tendsto (fun ζ => F ζ cz) atTop (𝓝 (Finf cz))

end Papers.arxiv_2404_09099

end
