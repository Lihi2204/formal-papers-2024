module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ba Khiet Le, Michel Théra, "Explicit
   Convergence Rate of The Proximal Point Algorithm under R-Continuity", arXiv:2408.09139v1,
   https://arxiv.org/abs/2408.09139v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09139.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Regularity Comparisons, Closed-Graph Stability, and Pair Monotonicity Examples

Formalization of the comparison results, closed-graph properties, and separating examples from
Sections 1 and 2 of Ba Khiet Le and Michel Théra,
*Explicit Convergence Rate of The Proximal Point Algorithm under R-Continuity*
(`arXiv:2408.09139v1`):

1. **Regularity equivalences and separations**: metric subregularity of `A` at `(x₀, 0)` versus
   calmness of `opInv A` at `(0, x₀)`; $R$-Lipschitz continuity at `0` implying calmness at
   `(0, y₀)`; invariance of $R$-continuity under negation (Remark 1); global metric regularity
   implying global $R$-Lipschitz continuity of the inverse (Proposition 1); and the
   non-metrically-regular example on `ℝ` whose inverse is $R$-Lipschitz continuous for every
   positive modulus (Example 1).
2. **Closed-graph preservation**: symmetry of closed graphs under inversion (Proposition 2),
   sum with a continuous single-valued mapping (repaired Proposition 3(a) together with a
   counterexample showing that closedness of a single-valued graph alone is insufficient), and sum
   with a locally compact closed-graph mapping (Proposition 3(b)).
3. **Coercivity and pair monotonicity**: strong monotonicity implying $\gamma$-coercivity,
   Hilbert-space inner-product characterization of Banach pair monotonicity (Equation (13)), and the
   non-monotone `ℝ²` pair with $6$-strong pair monotonicity (Example 2).

## Main declarations

- `Papers.arxiv_2408_09139.isMetricallySubregularAt_iff_isCalmAt_opInv`
- `Papers.arxiv_2408_09139.IsRLipschitzAt.isCalmAt_zero`
- `Papers.arxiv_2408_09139.opNeg`, `Papers.arxiv_2408_09139.opNeg_def`,
  `Papers.arxiv_2408_09139.mem_opNeg_iff`, `Papers.arxiv_2408_09139.isRContinuousAt_opNeg_iff`
- `Papers.arxiv_2408_09139.isGloballyRLipschitz_opInv_of_isGloballyMetricallyRegular`
- `Papers.arxiv_2408_09139.example4Op`,
  `Papers.arxiv_2408_09139.example4Op_opInv_isRLipschitzAt_zero`,
  `Papers.arxiv_2408_09139.example4Op_opInv_isGloballyRLipschitzAt_zero`,
  `Papers.arxiv_2408_09139.example4Op_opInv_isRLipschitz`,
  `Papers.arxiv_2408_09139.example4Op_not_isMetricallyRegularAt`
- `Papers.arxiv_2408_09139.hasClosedGraph_opInv_iff`,
  `Papers.arxiv_2408_09139.exists_hasClosedGraph_ofFun_not_hasClosedGraph_opAdd`,
  `Papers.arxiv_2408_09139.hasClosedGraph_opAdd_ofFun_of_continuous`,
  `Papers.arxiv_2408_09139.IsLocallyCompactOp`,
  `Papers.arxiv_2408_09139.hasClosedGraph_opAdd_of_isLocallyCompact`
- `Papers.arxiv_2408_09139.IsSetStronglyMonotone.isSetCoercive`,
  `Papers.arxiv_2408_09139.isBanachSetPairMonotone_iff_isSetPairMonotone`,
  `Papers.arxiv_2408_09139.IsBanachSetPairMonotone.norm_sub_le_norm_add`,
  `Papers.arxiv_2408_09139.IsSetMonotone.isBanachSetPairMonotone_id`
- `Papers.arxiv_2408_09139.signSet`, `Papers.arxiv_2408_09139.example10B`,
  `Papers.arxiv_2408_09139.example10C`,
  `Papers.arxiv_2408_09139.example10B_not_isSetMonotone`,
  `Papers.arxiv_2408_09139.example10C_not_isSetMonotone`,
  `Papers.arxiv_2408_09139.example10_isSetPairStronglyMonotone`

## Source correspondence

- `LT.tex`, Section 1 (p. 3, Equations (9) and (8)):
  `isMetricallySubregularAt_iff_isCalmAt_opInv`, `IsRLipschitzAt.isCalmAt_zero`.
- `LT.tex`, Section 2: Remark 1 (`opNeg`, `isRContinuousAt_opNeg_iff`),
  Proposition 1 (lines 396–409, `isGloballyRLipschitz_opInv_of_isGloballyMetricallyRegular`),
  Example 1 (`example4Op`, `example4Op_opInv_isRLipschitzAt_zero`,
  `example4Op_opInv_isGloballyRLipschitzAt_zero`, `example4Op_opInv_isRLipschitz`,
  `example4Op_not_isMetricallyRegularAt`),
  Proposition 2 (`hasClosedGraph_opInv_iff`), Proposition 3 (lines 434–442,
  `hasClosedGraph_opAdd_ofFun_of_continuous`, `hasClosedGraph_opAdd_of_isLocallyCompact`),
  Remark 2 (`isBanachSetPairMonotone_iff_isSetPairMonotone`,
  `IsBanachSetPairMonotone.norm_sub_le_norm_add`, `IsSetMonotone.isBanachSetPairMonotone_id`),
  and Example 2 (lines 514–540, `example10B`, `example10C`, `example10_isSetPairStronglyMonotone`).

## Formalization Notes

- Example 1 (`LT.tex`, lines 411–417) writes the third case as `(-∞, 0]` if `x < 0`, which
  overlaps with `{0}` on `-1 < x < 1` (whereas `A⁻¹ = Sign` corresponds to `x = -1`).
  `example4Op` resolves this via nested `else if` (`x ≤ -1` for the third branch, `∅` for
  `x > 1`), preserving both separation properties.
- Proposition 3(a) (`LT.tex`, lines 435–436 and 440) states that if `A = A₁ + A₂` where
  `A₁, A₂` have closed graphs and `A₂` is single-valued, then `A` has a closed graph, using
  `A₂(x_n) → A₂(x)` in the proof. Because a single-valued operator with a closed graph need not
  be continuous, `exists_hasClosedGraph_ofFun_not_hasClosedGraph_opAdd` provides a counterexample
  on `ℝ`, and `hasClosedGraph_opAdd_ofFun_of_continuous` proves the repaired statement under
  continuity of the single-valued summand. See `README.md#formalization-notes`.
-/

public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2408_09139

open MonotoneOperator
open PaperLib.MonotoneOperator

section RegularityRelations

private lemma infEDist_le_ofReal_iff_infDist_le {Z : Type*} [PseudoMetricSpace Z]
    {z : Z} {S : Set Z} (hS : S.Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    Metric.infEDist z S ≤ ENNReal.ofReal r ↔ Metric.infDist z S ≤ r := by
  have hfin : Metric.infEDist z S ≠ ⊤ := by
    obtain ⟨s₀, hs₀⟩ := hS
    exact ne_top_of_le_ne_top (edist_ne_top z s₀) (Metric.infEDist_le_edist_of_mem hs₀)
  simpa [Metric.infDist] using ENNReal.le_ofReal_iff_toReal_le hfin hr

/-- Metric subregularity of `A : X → Set Y` at `(x₀, 0)` is equivalent to calmness of `opInv A`
at `(0, x₀)` (Section 1, Equation (9)). -/
theorem isMetricallySubregularAt_iff_isCalmAt_opInv {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedAddCommGroup Y]
    {A : X → Set Y} {x₀ : X} :
    IsMetricallySubregularAt A x₀ ↔ IsCalmAt (opInv A) 0 x₀ := by
  constructor
  · rintro ⟨hx₀, κ, hκ, δ, hδ, hsub⟩
    refine ⟨hx₀, 2 * κ, by linarith, δ, hδ, 1, zero_lt_one, fun y _ x hx ↦ ?_⟩
    rcases hx with ⟨hyx, hxδ⟩
    have hyA : y ∈ A x := hyx
    have hnn : 0 ≤ κ * ‖y‖ := mul_nonneg hκ.le (norm_nonneg y)
    have hed0 : Metric.infEDist (0 : Y) (A x) ≤ ENNReal.ofReal ‖y‖ := by
      have hle := Metric.infEDist_le_edist_of_mem hyA (x := (0 : Y))
      simpa [edist_dist, dist_zero_left] using hle
    have hed_le : Metric.infEDist x (zeroSet A) ≤ ENNReal.ofReal (κ * ‖y‖) := by
      calc Metric.infEDist x (zeroSet A)
          ≤ ENNReal.ofReal κ * Metric.infEDist (0 : Y) (A x) := hsub x hxδ
        _ ≤ ENNReal.ofReal κ * ENNReal.ofReal ‖y‖ :=
          mul_le_mul_of_nonneg_left hed0 bot_le
        _ = ENNReal.ofReal (κ * ‖y‖) := (ENNReal.ofReal_mul hκ.le).symm
    have hinf : Metric.infDist x (zeroSet A) ≤ κ * ‖y‖ :=
      (infEDist_le_ofReal_iff_infDist_le ⟨x₀, hx₀⟩ hnn).mp hed_le
    rcases eq_or_lt_of_le (norm_nonneg y) with hzero | hpos
    · have hy0 : y = 0 := norm_eq_zero.mp hzero.symm
      subst hy0
      exact ⟨x, hyx, by simp⟩
    · have hlt : Metric.infDist x (zeroSet A) < (2 * κ) * ‖y‖ := by
        have hpos_m : 0 < κ * ‖y‖ := mul_pos hκ hpos
        linarith
      obtain ⟨x₁, hx₁, hlt_d⟩ := (Metric.infDist_lt_iff ⟨x₀, hx₀⟩).mp hlt
      exact ⟨x₁, hx₁, by simpa [sub_zero, dist_eq_norm] using hlt_d.le⟩
  · rintro ⟨hx₀, κ, hκ, ε, hε, σ, hσ, hcalm⟩
    refine ⟨hx₀, max κ (ε / σ), lt_max_of_lt_left hκ, ε, hε, fun x hxε ↦ ?_⟩
    set κ' : ℝ := max κ (ε / σ)
    have hκ' : 0 < κ' := lt_max_of_lt_left hκ
    have hne0 : ENNReal.ofReal κ' ≠ 0 := (ENNReal.ofReal_pos.mpr hκ').ne'
    by_cases hAx : (A x).Nonempty
    · rw [mul_comm, ← ENNReal.div_le_iff hne0 ENNReal.ofReal_ne_top, Metric.infEDist]
      refine le_iInf fun y ↦ le_iInf fun hy ↦ ?_
      rw [ENNReal.div_le_iff hne0 ENNReal.ofReal_ne_top, mul_comm]
      by_cases hyσ : ‖y‖ ≤ σ
      · have hy_ball : y ∈ Metric.closedBall (0 : Y) σ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hyσ
        obtain ⟨x₁, hx₁, hle⟩ := hcalm y hy_ball x ⟨hy, hxε⟩
        have hx₁' : x₁ ∈ zeroSet A := mem_zeroSet_iff.mpr (mem_opInv_iff.mp hx₁)
        have h1 : Metric.infEDist x (zeroSet A) ≤ ENNReal.ofReal ‖x - x₁‖ := by
          simpa [edist_dist, dist_eq_norm] using Metric.infEDist_le_edist_of_mem hx₁' (x := x)
        rw [sub_zero] at hle
        have h2 : ‖x - x₁‖ ≤ κ' * ‖y‖ :=
          hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg y))
        calc Metric.infEDist x (zeroSet A)
            ≤ ENNReal.ofReal ‖x - x₁‖ := h1
          _ ≤ ENNReal.ofReal (κ' * ‖y‖) := ENNReal.ofReal_le_ofReal h2
          _ = ENNReal.ofReal κ' * edist (0 : Y) y := by
            rw [ENNReal.ofReal_mul hκ'.le, edist_dist, dist_zero_left]
      · push Not at hyσ
        have h1 : Metric.infEDist x (zeroSet A) ≤ ENNReal.ofReal ε := by
          have hd : Metric.infEDist x (zeroSet A) ≤ edist x x₀ :=
            Metric.infEDist_le_edist_of_mem hx₀
          rw [edist_dist] at hd
          exact hd.trans (ENNReal.ofReal_le_ofReal (Metric.mem_closedBall.mp hxε))
        have h2 : ε ≤ κ' * ‖y‖ := by
          calc ε = (ε / σ) * σ := (div_mul_cancel₀ ε hσ.ne').symm
            _ ≤ κ' * σ := mul_le_mul_of_nonneg_right (le_max_right _ _) hσ.le
            _ ≤ κ' * ‖y‖ := mul_le_mul_of_nonneg_left hyσ.le hκ'.le
        calc Metric.infEDist x (zeroSet A)
            ≤ ENNReal.ofReal ε := h1
          _ ≤ ENNReal.ofReal (κ' * ‖y‖) := ENNReal.ofReal_le_ofReal h2
          _ = ENNReal.ofReal κ' * edist (0 : Y) y := by
            rw [ENNReal.ofReal_mul hκ'.le, edist_dist, dist_zero_left]
    · rw [Set.not_nonempty_iff_eq_empty] at hAx
      simp [hAx, hne0]

/-- Every operator that is $R$-Lipschitz continuous at `0` is calm at `(0, y₀)` for every
`y₀ ∈ A 0` (Section 1, Equation (8)). -/
theorem IsRLipschitzAt.isCalmAt_zero {X Y : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    {A : X → Set Y} {y₀ : Y} (hA : IsRLipschitzAt A 0) (hy₀ : y₀ ∈ A 0) :
    IsCalmAt A 0 y₀ := by
  rcases hA with ⟨_, σ, hσ, L, hL, hbound⟩
  exact ⟨hy₀, L, hL, 1, zero_lt_one, σ, hσ, fun x hx y hy ↦ hbound x hx y hy.1⟩

/-- Pointwise negation `(-A)(x) = {-y | y ∈ A(x)}` of a set-valued operator `A : X → Set Y`. -/
@[expose] def opNeg {X Y : Type*} [Neg Y] (A : X → Set Y) (x : X) : Set Y :=
  Neg.neg '' A x

/-- Definitional unfolding of `opNeg`. -/
theorem opNeg_def {X Y : Type*} [Neg Y] (A : X → Set Y) (x : X) :
    opNeg A x = Neg.neg '' A x := rfl

/-- Membership characterization for `opNeg`. -/
@[simp, grind =]
theorem mem_opNeg_iff {X Y : Type*} [InvolutiveNeg Y] {A : X → Set Y} {x : X} {y : Y} :
    y ∈ opNeg A x ↔ -y ∈ A x :=
  ⟨fun ⟨z, hz, hzy⟩ ↦ by subst hzy; simpa using hz, fun hy ↦ ⟨-y, hy, neg_neg y⟩⟩

/-- Pointwise negation is an involution on set-valued operators. -/
@[simp]
theorem opNeg_opNeg {X Y : Type*} [InvolutiveNeg Y] (A : X → Set Y) :
    opNeg (opNeg A) = A := by
  funext x; ext y; simp

/-- Pointwise negation preserves $R$-continuity at `x₀` with the same modulus and radius. -/
theorem IsRContinuousAt.opNeg {X Y : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    {A : X → Set Y} {x₀ : X} (h : IsRContinuousAt A x₀) :
    IsRContinuousAt (opNeg A) x₀ := by
  rcases h with ⟨⟨y₀, hy₀⟩, σ, hσ, ρ, hmono, h0, hlim, hbound⟩
  refine ⟨⟨-y₀, mem_opNeg_iff.mpr (by simpa using hy₀)⟩, σ, hσ, ρ, hmono, h0, hlim, ?_⟩
  intro x hx y hy
  obtain ⟨y₁, hy₁, hle⟩ := hbound x hx (-y) (mem_opNeg_iff.mp hy)
  refine ⟨-y₁, mem_opNeg_iff.mpr (by simpa using hy₁), ?_⟩
  have hnorm : ‖y - -y₁‖ = ‖-y - y₁‖ := by
    rw [← norm_neg (-y - y₁)]
    congr 1
    abel
  exact hnorm.le.trans hle

/-- Remark 1: `A` is $R$-continuous at `x₀` iff `-A` is $R$-continuous at `x₀` (preserving the
modulus function and radius). -/
theorem isRContinuousAt_opNeg_iff {X Y : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    {A : X → Set Y} {x₀ : X} :
    IsRContinuousAt (opNeg A) x₀ ↔ IsRContinuousAt A x₀ :=
  ⟨fun h ↦ by simpa using IsRContinuousAt.opNeg h, IsRContinuousAt.opNeg⟩

/-- Proposition 1: if `A` is globally metrically regular, then `opInv A` is
globally $R$-Lipschitz continuous. -/
theorem isGloballyRLipschitz_opInv_of_isGloballyMetricallyRegular {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedAddCommGroup Y]
    {A : X → Set Y} (hA : IsGloballyMetricallyRegular A) :
    IsGloballyRLipschitz (opInv A) := by
  rcases hA with ⟨κ, hκ, hreg⟩
  intro y₀ hy₀
  obtain ⟨x₀, hx₀⟩ := hy₀
  refine ⟨⟨x₀, hx₀⟩, 2 * κ, by linarith, fun y x hx ↦ ?_⟩
  have hyA : y ∈ A x := hx
  have hnn : 0 ≤ κ * ‖y - y₀‖ := mul_nonneg hκ.le (norm_nonneg _)
  have hed_y : Metric.infEDist y₀ (A x) ≤ ENNReal.ofReal ‖y - y₀‖ := by
    have hle := Metric.infEDist_le_edist_of_mem hyA (x := y₀)
    simpa [edist_dist, dist_eq_norm, norm_sub_rev] using hle
  have hed_le : Metric.infEDist x (opInv A y₀) ≤ ENNReal.ofReal (κ * ‖y - y₀‖) := by
    calc Metric.infEDist x (opInv A y₀)
        ≤ ENNReal.ofReal κ * Metric.infEDist y₀ (A x) := hreg x y₀
      _ ≤ ENNReal.ofReal κ * ENNReal.ofReal ‖y - y₀‖ :=
        mul_le_mul_of_nonneg_left hed_y bot_le
      _ = ENNReal.ofReal (κ * ‖y - y₀‖) := (ENNReal.ofReal_mul hκ.le).symm
  have hinf : Metric.infDist x (opInv A y₀) ≤ κ * ‖y - y₀‖ :=
    (infEDist_le_ofReal_iff_infDist_le ⟨x₀, hx₀⟩ hnn).mp hed_le
  rcases eq_or_lt_of_le (norm_nonneg (y - y₀)) with hzero | hpos
  · have hy_eq : y = y₀ := sub_eq_zero.mp (norm_eq_zero.mp hzero.symm)
    subst hy_eq
    exact ⟨x, hx, by simp⟩
  · have hlt : Metric.infDist x (opInv A y₀) < (2 * κ) * ‖y - y₀‖ := by
      have hpos_m : 0 < κ * ‖y - y₀‖ := mul_pos hκ hpos
      linarith
    obtain ⟨x₁, hx₁, hlt_d⟩ := (Metric.infDist_lt_iff ⟨x₀, hx₀⟩).mp hlt
    exact ⟨x₁, hx₁, by simpa [dist_eq_norm] using hlt_d.le⟩

end RegularityRelations

section Example4Section

/-- Example 1 operator $\mathcal{A} : \mathbb{R} \rightrightarrows \mathbb{R}$ defined by
$\mathcal{A}(1) = [0, \infty)$, $\mathcal{A}(x) = \{0\}$ for $-1 < x < 1$,
$\mathcal{A}(x) = (-\infty, 0]$ for $x \le -1$ (resolving the overlapping `x < 0` case in
`LT.tex` line 416 via nested `else if`), and $\emptyset$ otherwise. -/
@[expose] noncomputable def example4Op : ℝ → Set ℝ :=
  fun x ↦ if x = 1 then Set.Ici 0
    else if -1 < x ∧ x < 1 then {0}
    else if x < 0 then Set.Iic 0
    else ∅

/-- Definitional unfolding of `example4Op`. -/
theorem example4Op_def (x : ℝ) :
    example4Op x =
      if x = 1 then Set.Ici 0
      else if -1 < x ∧ x < 1 then {0}
      else if x < 0 then Set.Iic 0
      else ∅ := rfl

@[simp]
theorem example4Op_one : example4Op 1 = Set.Ici 0 := by
  simp [example4Op_def]

@[simp]
theorem example4Op_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    example4Op x = {0} := by
  have hne : x ≠ 1 := hx.2.ne
  simp [example4Op_def, hne, hx.1, hx.2]

@[simp]
theorem example4Op_of_le_neg_one {x : ℝ} (hx : x ≤ -1) :
    example4Op x = Set.Iic 0 := by
  have hne : x ≠ 1 := by linarith
  have hnot : ¬ (-1 < x ∧ x < 1) := fun h ↦ by linarith [h.1]
  have hlt : x < 0 := by linarith
  simp [example4Op_def, hne, hnot, hlt]

@[simp]
theorem example4Op_of_one_lt {x : ℝ} (hx : 1 < x) :
    example4Op x = ∅ := by
  have hne : x ≠ 1 := hx.ne'
  have hnot1 : ¬ (-1 < x ∧ x < 1) := fun h ↦ by linarith [h.2]
  have hnot2 : ¬ x < 0 := by linarith
  simp [example4Op_def, hne, hnot1, hnot2]

private lemma example4Op_opInv_subset_zero (y : ℝ) :
    opInv example4Op y ⊆ opInv example4Op 0 := by
  intro x hx
  change y ∈ example4Op x at hx
  change (0 : ℝ) ∈ example4Op x
  rw [example4Op_def] at hx ⊢
  by_cases h1 : x = 1
  · simp [h1]
  · by_cases h2 : -1 < x ∧ x < 1
    · simp [h1, h2]
    · by_cases h3 : x < 0
      · simp [h1, h2, h3]
      · simp [h1, h2, h3] at hx

private lemma example4Op_opInv_of_neg {y : ℝ} (hy : y < 0) :
    opInv example4Op y = Set.Iic (-1) := by
  ext x
  change y ∈ example4Op x ↔ x ≤ -1
  rw [example4Op_def]
  by_cases h1 : x = 1
  · simp [h1, not_le.mpr hy]
  · by_cases h2 : -1 < x ∧ x < 1
    · simp [h1, h2, hy.ne]
    · by_cases h3 : x < 0
      · simp only [h1, ite_false, h2, h3, ite_true, Set.mem_Iic, hy.le, true_iff]
        by_contra hgt
        push Not at hgt
        exact h2 ⟨hgt, lt_trans h3 zero_lt_one⟩
      · simp [h1, h2, h3]; linarith

private lemma example4Op_opInv_of_pos {y : ℝ} (hy : 0 < y) :
    opInv example4Op y = {1} := by
  ext x
  change y ∈ example4Op x ↔ x = 1
  rw [example4Op_def]
  by_cases h1 : x = 1
  · simp [h1, hy.le]
  · by_cases h2 : -1 < x ∧ x < 1
    · simp [h1, h2, hy.ne']
    · by_cases h3 : x < 0
      · simp [h1, h2, h3, not_le.mpr hy]
      · simp [h1, h2, h3]

/-- In Example 1, `opInv example4Op` is $R$-Lipschitz continuous at `0` for every modulus
`L > 0`. -/
theorem example4Op_opInv_isRLipschitzAt_zero (L : ℝ) (hL : 0 < L) :
    ∃ σ > (0 : ℝ), ∀ y ∈ Metric.closedBall (0 : ℝ) σ, ∀ x ∈ opInv example4Op y,
      ∃ x₀ ∈ opInv example4Op 0, ‖x - x₀‖ ≤ L * ‖y - 0‖ := by
  refine ⟨1, zero_lt_one, fun y _ x hx ↦ ⟨x, example4Op_opInv_subset_zero y hx, ?_⟩⟩
  rw [sub_self, norm_zero]
  exact mul_nonneg hL.le (norm_nonneg _)

/-- In Example 1, `opInv example4Op` is globally $R$-Lipschitz continuous at `0`. -/
theorem example4Op_opInv_isGloballyRLipschitzAt_zero :
    IsGloballyRLipschitzAt (opInv example4Op) 0 := by
  refine ⟨⟨1, by simp⟩, 1, zero_lt_one, fun y x hx ↦ ⟨x, example4Op_opInv_subset_zero y hx, ?_⟩⟩
  simp

/-- In Example 1, `opInv example4Op` is $R$-Lipschitz continuous everywhere on its domain for
every modulus `L > 0` (and in particular `IsRLipschitz (opInv example4Op)`). -/
theorem example4Op_opInv_isRLipschitz :
    (∀ y₀ ∈ effectiveDomain (opInv example4Op), ∀ L > (0 : ℝ),
      ∃ σ > (0 : ℝ), ∀ y ∈ Metric.closedBall y₀ σ, ∀ x ∈ opInv example4Op y,
        ∃ x₀ ∈ opInv example4Op y₀, ‖x - x₀‖ ≤ L * ‖y - y₀‖) ∧
    IsRLipschitz (opInv example4Op) := by
  have hall : ∀ y₀ : ℝ, ∀ L > (0 : ℝ),
      ∃ σ > (0 : ℝ), ∀ y ∈ Metric.closedBall y₀ σ, ∀ x ∈ opInv example4Op y,
        ∃ x₀ ∈ opInv example4Op y₀, ‖x - x₀‖ ≤ L * ‖y - y₀‖ := by
    intro y₀ L hL
    rcases lt_trichotomy y₀ 0 with hy₀ | rfl | hy₀
    · refine ⟨(-y₀) / 2, by linarith, fun y hy x hx ↦ ?_⟩
      have hy_neg : y < 0 := by
        have hd : |y - y₀| ≤ (-y₀) / 2 := by
          simpa [Metric.mem_closedBall, Real.dist_eq] using hy
        linarith [(abs_le.mp hd).2]
      rw [example4Op_opInv_of_neg hy_neg] at hx
      rw [example4Op_opInv_of_neg hy₀]
      exact ⟨x, hx, by rw [sub_self, norm_zero]; exact mul_nonneg hL.le (norm_nonneg _)⟩
    · exact example4Op_opInv_isRLipschitzAt_zero L hL
    · refine ⟨y₀ / 2, by linarith, fun y hy x hx ↦ ?_⟩
      have hy_pos : 0 < y := by
        have hd : |y - y₀| ≤ y₀ / 2 := by
          simpa [Metric.mem_closedBall, Real.dist_eq] using hy
        linarith [(abs_le.mp hd).1]
      rw [example4Op_opInv_of_pos hy_pos] at hx
      rw [example4Op_opInv_of_pos hy₀]
      exact ⟨x, hx, by rw [sub_self, norm_zero]; exact mul_nonneg hL.le (norm_nonneg _)⟩
  refine ⟨fun y₀ _ L hL ↦ hall y₀ L hL, fun y₀ hy₀ ↦ ?_⟩
  obtain ⟨σ, hσ, hbound⟩ := hall y₀ 1 zero_lt_one
  exact ⟨hy₀, σ, hσ, 1, zero_lt_one, hbound⟩

/-- Example 1: `example4Op` is not metrically regular at `(1, 0)`. -/
theorem example4Op_not_isMetricallyRegularAt :
    ¬ IsMetricallyRegularAt example4Op 1 0 := by
  rintro ⟨_, κ, hκ, δ, hδ, hreg⟩
  let n : ℕ := Nat.ceil (max (1 / δ) κ)
  have hn_gt : max (1 / δ) κ < (n : ℝ) + 1 :=
    lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let y : ℝ := -1 / ((n : ℝ) + 1)
  have hy_neg : y < 0 := div_neg_of_neg_of_pos (by norm_num) hn_pos
  have hy_abs : |y| = 1 / ((n : ℝ) + 1) := by
    simp [y, abs_div, abs_of_pos hn_pos]
  have hy_lt_delta : |y| < δ := by
    rw [hy_abs, div_lt_iff₀ hn_pos]
    have h1 : 1 / δ < (n : ℝ) + 1 := lt_of_le_of_lt (le_max_left _ _) hn_gt
    have h2 : 1 < ((n : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp h1
    linarith
  have hy_ball : y ∈ Metric.closedBall (0 : ℝ) δ := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact hy_lt_delta.le
  have hx_ball : (1 : ℝ) ∈ Metric.closedBall (1 : ℝ) δ := Metric.mem_closedBall_self hδ.le
  have h1 : (2 : ℝ≥0∞) ≤ Metric.infEDist (1 : ℝ) (opInv example4Op y) := by
    rw [example4Op_opInv_of_neg hy_neg]
    refine le_iInf fun z ↦ le_iInf fun hz ↦ ?_
    rw [Set.mem_Iic] at hz
    rw [edist_dist, Real.dist_eq, abs_of_nonneg (by linarith)]
    exact (by norm_num : (2 : ℝ≥0∞) = ENNReal.ofReal 2) ▸ ENNReal.ofReal_le_ofReal (by linarith)
  have h2 : Metric.infEDist y (example4Op 1) ≤ ENNReal.ofReal |y| := by
    rw [example4Op_one]
    have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := mem_Ici.mpr le_rfl
    simpa [edist_dist, dist_zero_right, Real.norm_eq_abs] using Metric.infEDist_le_edist_of_mem h0
  have h3 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (κ * |y|) := by
    calc (2 : ℝ≥0∞) ≤ Metric.infEDist (1 : ℝ) (opInv example4Op y) := h1
      _ ≤ ENNReal.ofReal κ * Metric.infEDist y (example4Op 1) := hreg 1 hx_ball y hy_ball
      _ ≤ ENNReal.ofReal κ * ENNReal.ofReal |y| := mul_le_mul_of_nonneg_left h2 bot_le
      _ = ENNReal.ofReal (κ * |y|) := (ENNReal.ofReal_mul hκ.le).symm
  have h4 : (2 : ℝ) ≤ κ * |y| := by
    have h3' : ENNReal.ofReal 2 ≤ ENNReal.ofReal (κ * |y|) := by simpa using h3
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hκ.le (abs_nonneg y))).mp h3'
  have h5 : κ * |y| < 1 := by
    rw [hy_abs, ← mul_div_assoc, mul_one, div_lt_one hn_pos]
    exact lt_of_le_of_lt (le_max_right _ _) hn_gt
  linarith

end Example4Section

section ClosedGraphProperties

/-- A set-valued mapping `A : X → Set Y` is *locally compact* if every point `x₀ : X` admits a
closed ball `closedBall x₀ ε` (`ε > 0`) whose image `⋃ x ∈ closedBall x₀ ε, A x` is compact. -/
@[expose] def IsLocallyCompactOp {X Y : Type*} [SeminormedAddCommGroup X] [TopologicalSpace Y]
    (A : X → Set Y) : Prop :=
  ∀ x₀ : X, ∃ ε > (0 : ℝ), IsCompact (⋃ x ∈ Metric.closedBall x₀ ε, A x)

/-- Definitional unfolding of `IsLocallyCompactOp`. -/
theorem isLocallyCompactOp_def {X Y : Type*} [SeminormedAddCommGroup X] [TopologicalSpace Y]
    (A : X → Set Y) :
    IsLocallyCompactOp A =
      (∀ x₀ : X, ∃ ε > (0 : ℝ), IsCompact (⋃ x ∈ Metric.closedBall x₀ ε, A x)) := rfl

/-- Characterization of `IsLocallyCompactOp`. -/
@[simp, grind =]
theorem isLocallyCompactOp_iff {X Y : Type*} [SeminormedAddCommGroup X] [TopologicalSpace Y]
    {A : X → Set Y} :
    IsLocallyCompactOp A ↔
      ∀ x₀ : X, ∃ ε > (0 : ℝ), IsCompact (⋃ x ∈ Metric.closedBall x₀ ε, A x) := Iff.rfl

variable {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]

/-- Proposition 2: `opInv A` has a closed graph if and only if `A` has a closed graph. -/
theorem hasClosedGraph_opInv_iff {A : X → Set Y} :
    HasClosedGraph (opInv A) ↔ HasClosedGraph A :=
  ⟨fun h x y x₀ y₀ hmem hx hy ↦
      mem_opInv_iff.mp (h y x y₀ x₀ (fun n ↦ mem_opInv_iff.mpr (hmem n)) hy hx),
    fun h y x y₀ x₀ hmem hy hx ↦
      mem_opInv_iff.mpr (h x y x₀ y₀ (fun n ↦ mem_opInv_iff.mp (hmem n)) hx hy)⟩

private lemma hasClosedGraph_ofFun_ite_inv (c a : ℝ) (ha : a ≠ 0) :
    HasClosedGraph (ofFun (fun x : ℝ ↦ if x = 0 then c else a * x⁻¹)) := by
  intro x y x₀ y₀ hy hx hy_lim
  simp only [mem_ofFun_iff] at hy ⊢
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    have hfreq : ∃ᶠ n in atTop, x n = 0 := by
      by_contra hnot
      rw [not_frequently, eventually_atTop] at hnot
      obtain ⟨N, hN⟩ := hnot
      have hmul_lim : Tendsto (fun n ↦ x n * y n) atTop (𝓝 (0 * y₀)) := hx.mul hy_lim
      have hev_a : ∀ᶠ n in atTop, x n * y n = a := by
        rw [eventually_atTop]
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [hy n, ite_eq_right_iff.mpr (fun h ↦ absurd h (hN n hn))]
        calc x n * (a * (x n)⁻¹) = a * (x n * (x n)⁻¹) := by ring
          _ = a := by rw [mul_inv_cancel₀ (hN n hn), mul_one]
      have ha0 : (0 : ℝ) * y₀ = a :=
        tendsto_nhds_unique hmul_lim (tendsto_const_nhds.congr' (hev_a.mono fun _ h ↦ h.symm))
      rw [zero_mul] at ha0
      exact ha ha0.symm
    have hy₀ : y₀ = c := by
      by_contra hne
      have hev_ne : ∀ᶠ n in atTop, y n ≠ c := by
        have hball : ∀ᶠ n in atTop, y n ∈ Metric.ball y₀ (‖y₀ - c‖ / 2) :=
          hy_lim.eventually (Metric.ball_mem_nhds y₀ (half_pos (norm_sub_pos_iff.mpr hne)))
        filter_upwards [hball] with n hn hnc
        rw [hnc, Metric.mem_ball, dist_comm, dist_eq_norm] at hn
        linarith [norm_sub_pos_iff.mpr hne]
      have hnot : ¬ ∃ᶠ n in atTop, x n = 0 := by
        rw [not_frequently]
        filter_upwards [hev_ne] with n hyn hxn
        apply hyn
        rw [hy n, ite_eq_left_iff.mpr (fun h ↦ absurd hxn h)]
      exact hnot hfreq
    simp [hy₀]
  · have hev_ne : ∀ᶠ n in atTop, x n ≠ 0 := hx.eventually_ne hx₀
    have hev_eq : ∀ᶠ n in atTop, y n = a * (x n)⁻¹ := by
      filter_upwards [hev_ne] with n hn
      rw [hy n, ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
    have hlim' : Tendsto y atTop (𝓝 (a * x₀⁻¹)) :=
      (((tendsto_inv₀ hx₀).const_mul a).comp hx).congr' (hev_eq.mono fun _ h ↦ h.symm)
    rw [tendsto_nhds_unique hy_lim hlim', ite_eq_right_iff.mpr (fun h ↦ absurd h hx₀)]

/-- Counterexample for Proposition 3(a): two single-valued real functions `f₁, f₂ : ℝ → ℝ` whose
graphs are closed in `ℝ × ℝ`, yet the graph of `f₁ + f₂` fails to be closed at `0`. -/
theorem exists_hasClosedGraph_ofFun_not_hasClosedGraph_opAdd :
    ∃ (f₁ f₂ : ℝ → ℝ),
      HasClosedGraph (ofFun f₁) ∧ HasClosedGraph (ofFun f₂) ∧
        ¬ HasClosedGraph (opAdd (ofFun f₁) (ofFun f₂)) := by
  let f₁ : ℝ → ℝ := fun x ↦ if x = 0 then 1 else (-1) * x⁻¹
  let f₂ : ℝ → ℝ := fun x ↦ if x = 0 then 0 else (1 : ℝ) * x⁻¹
  refine ⟨f₁, f₂,
    hasClosedGraph_ofFun_ite_inv 1 (-1) (by norm_num),
    hasClosedGraph_ofFun_ite_inv 0 1 one_ne_zero, ?_⟩
  intro hclosed
  let x : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hmem : ∀ n : ℕ, (0 : ℝ) ∈ opAdd (ofFun f₁) (ofFun f₂) (x n) := by
    intro n
    have hne : x n ≠ 0 := by positivity
    simp only [opAdd_ofFun, mem_ofFun_iff]
    dsimp only [f₁, f₂]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    ring
  have hx : Tendsto x atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h0 : (0 : ℝ) ∈ opAdd (ofFun f₁) (ofFun f₂) 0 :=
    hclosed x (fun _ ↦ 0) 0 0 hmem hx tendsto_const_nhds
  simp [opAdd_ofFun, f₁, f₂] at h0

/-- Repaired Proposition 3(a): if `A₁ : X → Set Y` has a closed graph
and `f₂ : X → Y` is continuous, then `opAdd A₁ (ofFun f₂)` has a closed graph. -/
theorem hasClosedGraph_opAdd_ofFun_of_continuous {A₁ : X → Set Y} {f₂ : X → Y}
    (h₁ : HasClosedGraph A₁) (hf₂ : Continuous f₂) :
    HasClosedGraph (opAdd A₁ (ofFun f₂)) := by
  intro x y x₀ y₀ hmem hx hy
  have hz_mem : ∀ n, y n - f₂ (x n) ∈ A₁ (x n) := by
    intro n
    rcases hmem n with ⟨z, hz, w, hw, hsum⟩
    rw [mem_ofFun_iff] at hw
    subst hw
    simpa [← hsum] using hz
  have hz_lim : Tendsto (fun n ↦ y n - f₂ (x n)) atTop (𝓝 (y₀ - f₂ x₀)) :=
    hy.sub ((hf₂.tendsto x₀).comp hx)
  refine ⟨y₀ - f₂ x₀, h₁ x (fun n ↦ y n - f₂ (x n)) x₀ (y₀ - f₂ x₀) hz_mem hx hz_lim,
    f₂ x₀, rfl, sub_add_cancel y₀ (f₂ x₀)⟩

/-- Proposition 3(b): if `A₁, A₂ : X → Set Y` have closed graphs and
`A₂` is locally compact, then `opAdd A₁ A₂` has a closed graph. -/
theorem hasClosedGraph_opAdd_of_isLocallyCompact {A₁ A₂ : X → Set Y}
    (h₁ : HasClosedGraph A₁) (h₂ : HasClosedGraph A₂) (hcomp : IsLocallyCompactOp A₂) :
    HasClosedGraph (opAdd A₁ A₂) := by
  intro x y x₀ y₀ hmem hx hy
  choose z hz v hv hsum using hmem
  obtain ⟨ε, hε, hK⟩ := hcomp x₀
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx ε hε
  have hvK : ∀ k : ℕ, v (k + N) ∈ ⋃ u ∈ Metric.closedBall x₀ ε, A₂ u := by
    intro k
    refine Set.mem_iUnion₂.mpr ⟨x (k + N), ?_, hv (k + N)⟩
    exact Metric.mem_closedBall.mpr (hN (k + N) (Nat.le_add_left N k)).le
  obtain ⟨v₀, _, φ, hφ, hv_lim⟩ := hK.isSeqCompact hvK
  let ψ : ℕ → ℕ := fun k ↦ φ k + N
  have hψ : Tendsto ψ atTop atTop := tendsto_atTop.mpr fun b ↦
    (tendsto_atTop.mp hφ.tendsto_atTop b).mono fun k hk ↦ le_trans hk (Nat.le_add_right _ N)
  have hx_sub : Tendsto (fun k ↦ x (ψ k)) atTop (𝓝 x₀) := hx.comp hψ
  have hy_sub : Tendsto (fun k ↦ y (ψ k)) atTop (𝓝 y₀) := hy.comp hψ
  have hv₀ : v₀ ∈ A₂ x₀ := h₂ (fun k ↦ x (ψ k)) (fun k ↦ v (ψ k)) x₀ v₀
    (fun k ↦ hv (ψ k)) hx_sub hv_lim
  have hz_lim : Tendsto (fun k ↦ z (ψ k)) atTop (𝓝 (y₀ - v₀)) := by
    have heq : (fun k ↦ z (ψ k)) = fun k ↦ y (ψ k) - v (ψ k) := by
      funext k
      exact eq_sub_of_add_eq (hsum (ψ k))
    rw [heq]
    exact hy_sub.sub hv_lim
  have hz₀ : y₀ - v₀ ∈ A₁ x₀ := h₁ (fun k ↦ x (ψ k)) (fun k ↦ z (ψ k)) x₀ (y₀ - v₀)
    (fun k ↦ hz (ψ k)) hx_sub hz_lim
  exact ⟨y₀ - v₀, hz₀, v₀, hv₀, sub_add_cancel y₀ v₀⟩

end ClosedGraphProperties

section CoercivityAndPairMonotonicity

/-- Every `γ`-strongly monotone operator (`γ > 0`) on a real inner product space is `γ`-coercive
(Section 2, line 476). -/
theorem IsSetStronglyMonotone.isSetCoercive {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {γ : ℝ} (hγ : 0 < γ) {A : H → Set H} (hA : IsSetStronglyMonotone γ A) :
    IsSetCoercive γ A := by
  refine ⟨hγ, fun x y u v hu hv ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hne
  · simp
  · have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hne
    have hcs : γ * ‖x - y‖ ^ 2 ≤ ‖x - y‖ * ‖u - v‖ :=
      (hA hu hv).trans (real_inner_le_norm (x - y) (u - v))
    have hmul : (γ * ‖x - y‖) * ‖x - y‖ ≤ ‖u - v‖ * ‖x - y‖ := by
      calc (γ * ‖x - y‖) * ‖x - y‖ = γ * ‖x - y‖ ^ 2 := by ring
        _ ≤ ‖x - y‖ * ‖u - v‖ := hcs
        _ = ‖u - v‖ * ‖x - y‖ := mul_comm _ _
    exact le_of_mul_le_mul_right hmul hpos

/-- In a real inner product space, Banach-space pair monotonicity (Equation (13)) is
equivalent to inner-product pair monotonicity `MonotoneOperator.IsSetPairMonotone`
(Section 2, lines 490–493). -/
theorem isBanachSetPairMonotone_iff_isSetPairMonotone {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B C : X → Set H} :
    IsBanachSetPairMonotone B C ↔ IsSetPairMonotone B C := by
  simp only [isBanachSetPairMonotone_iff, isSetPairMonotone_iff]
  refine ⟨fun h x y xb yb xc yc hxb hyb hxc hyc ↦ ?_,
    fun h x y xb yb xc yc hxb hyb hxc hyc ↦ ?_⟩
  · have hsq := h hxb hyb hxc hyc
    linarith [norm_add_sq_real (xb - yb) (xc - yc)]
  · have h0 := h hxb hyb hxc hyc
    linarith [norm_add_sq_real (xb - yb) (xc - yc)]

/-- Remark 2(2): if `(B, C)` is Banach pair monotone, then
`‖x_b - y_b‖ ≤ ‖(x_b - y_b) + (x_c - y_c)‖` for all `x_b ∈ B x`, `y_b ∈ B y`, `x_c ∈ C x`,
`y_c ∈ C y`. -/
theorem IsBanachSetPairMonotone.norm_sub_le_norm_add {X Y : Type*}
    [SeminormedAddCommGroup Y]
    {B C : X → Set Y} (h : IsBanachSetPairMonotone B C)
    {x y : X} {xb yb xc yc : Y}
    (hxb : xb ∈ B x) (hyb : yb ∈ B y) (hxc : xc ∈ C x) (hyc : yc ∈ C y) :
    ‖xb - yb‖ ≤ ‖(xb - yb) + (xc - yc)‖ := by
  have hsq : ‖xb - yb‖ ^ 2 ≤ ‖(xb - yb) + (xc - yc)‖ ^ 2 := by
    linarith [h hxb hyb hxc hyc, sq_nonneg ‖xc - yc‖]
  nlinarith [norm_nonneg (xb - yb), norm_nonneg ((xb - yb) + (xc - yc))]

/-- Remark 2(3): if `B : H → Set H` is monotone on a real inner product space `H`, then the pair
`(B, ofFun id)` is Banach pair monotone. -/
theorem IsSetMonotone.isBanachSetPairMonotone_id {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B : H → Set H} (hB : IsSetMonotone B) :
    IsBanachSetPairMonotone B (ofFun id) :=
  isBanachSetPairMonotone_iff_isSetPairMonotone.mpr (isSetPairMonotone_id_iff.mpr hB)

end CoercivityAndPairMonotonicity

section Example10Section

/-- The set-valued sign operator $\mathbf{Sign} : \mathbb{R} \rightrightarrows \mathbb{R}$
taking $a > 0$ to $\{1\}$, $a < 0$ to $\{-1\}$, and $0$ to $[-1, 1]$. -/
@[expose] noncomputable def signSet : ℝ → Set ℝ :=
  fun a ↦ if 0 < a then {1} else if a < 0 then {-1} else Set.Icc (-1) 1

/-- Definitional unfolding of `signSet`. -/
theorem signSet_def (a : ℝ) :
    signSet a = if 0 < a then {1} else if a < 0 then {-1} else Set.Icc (-1) 1 := rfl

@[simp]
theorem signSet_zero : signSet 0 = Set.Icc (-1 : ℝ) 1 := by
  simp [signSet_def]

@[simp]
theorem signSet_of_pos {a : ℝ} (ha : 0 < a) : signSet a = {1} := by
  simp [signSet_def, ha]

@[simp]
theorem signSet_of_neg {a : ℝ} (ha : a < 0) : signSet a = {-1} := by
  have hnot : ¬ 0 < a := not_lt.mpr ha.le
  simp [signSet_def, hnot, ha]

private lemma signSet_monotone {a b u v : ℝ} (hu : u ∈ signSet a) (hv : v ∈ signSet b) :
    0 ≤ (u - v) * (a - b) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;>
    rcases lt_trichotomy b 0 with hb | rfl | hb
  · simp only [signSet_of_neg ha, signSet_of_neg hb, Set.mem_singleton_iff] at hu hv
    subst hu; subst hv; norm_num
  · simp only [signSet_of_neg ha, signSet_zero, Set.mem_singleton_iff, Set.mem_Icc] at hu hv
    subst hu; rcases hv with ⟨hv1, hv2⟩; nlinarith
  · simp only [signSet_of_neg ha, signSet_of_pos hb, Set.mem_singleton_iff] at hu hv
    subst hu; subst hv; nlinarith
  · simp only [signSet_zero, signSet_of_neg hb, Set.mem_Icc, Set.mem_singleton_iff] at hu hv
    rcases hu with ⟨hu1, hu2⟩; subst hv; nlinarith
  · norm_num
  · simp only [signSet_zero, signSet_of_pos hb, Set.mem_Icc, Set.mem_singleton_iff] at hu hv
    rcases hu with ⟨hu1, hu2⟩; subst hv; nlinarith
  · simp only [signSet_of_pos ha, signSet_of_neg hb, Set.mem_singleton_iff] at hu hv
    subst hu; subst hv; nlinarith
  · simp only [signSet_of_pos ha, signSet_zero, Set.mem_singleton_iff, Set.mem_Icc] at hu hv
    subst hu; rcases hv with ⟨hv1, hv2⟩; nlinarith
  · simp only [signSet_of_pos ha, signSet_of_pos hb, Set.mem_singleton_iff] at hu hv
    subst hu; subst hv; norm_num

/-- Operator $\mathcal{B} : \mathbb{R}^2 \rightrightarrows \mathbb{R}^2$ from Example 2:
$\mathcal{B}(x_1, x_2) =
(\mathbf{Sign}(x_2) + 3x_2 + \sin|x_1|,\, \mathbf{Sign}(x_1) + 3x_1 + \cos|x_2|)$. -/
@[expose] noncomputable def example10B (x : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | ∃ s₁ ∈ signSet (x 1), ∃ s₀ ∈ signSet (x 0),
    u = WithLp.toLp 2 ![s₁ + 3 * x 1 + Real.sin |x 0|, s₀ + 3 * x 0 + Real.cos |x 1|]}

/-- Definitional unfolding of `example10B`. -/
theorem example10B_def (x : EuclideanSpace ℝ (Fin 2)) :
    example10B x =
      {u | ∃ s₁ ∈ signSet (x 1), ∃ s₀ ∈ signSet (x 0),
        u = WithLp.toLp 2 ![s₁ + 3 * x 1 + Real.sin |x 0|, s₀ + 3 * x 0 + Real.cos |x 1|]} :=
  rfl

/-- Membership characterization for `example10B`. -/
@[simp, grind =]
theorem mem_example10B_iff {x u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ example10B x ↔
      ∃ s₁ ∈ signSet (x 1), ∃ s₀ ∈ signSet (x 0),
        u = WithLp.toLp 2 ![s₁ + 3 * x 1 + Real.sin |x 0|, s₀ + 3 * x 0 + Real.cos |x 1|] :=
  Iff.rfl

/-- Single-valued operator $\mathcal{C}_{\mathrm{fun}} : \mathbb{R}^2 \to \mathbb{R}^2$ from
Example 2: $\mathcal{C}(x_1, x_2) = (3x_2, 3x_1)$. -/
@[expose] noncomputable def example10CFun (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![3 * x 1, 3 * x 0]

/-- Definitional unfolding of `example10CFun`. -/
theorem example10CFun_def (x : EuclideanSpace ℝ (Fin 2)) :
    example10CFun x = WithLp.toLp 2 ![3 * x 1, 3 * x 0] := rfl

/-- Applied formula for `example10CFun`. -/
@[simp, grind =]
theorem example10CFun_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example10CFun x = WithLp.toLp 2 ![3 * x 1, 3 * x 0] := rfl

/-- Set-valued lift $\mathcal{C} = \mathrm{ofFun}(\mathcal{C}_{\mathrm{fun}})$ from Example 2. -/
@[expose] noncomputable def example10C :
    EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
  ofFun example10CFun

/-- Definitional unfolding of `example10C`. -/
theorem example10C_def : example10C = ofFun example10CFun := rfl

/-- Membership characterization for `example10C`. -/
@[simp, grind =]
theorem mem_example10C_iff {x u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ example10C x ↔ u = example10CFun x := Iff.rfl

/-- Example 2: $\mathcal{B}$ is not monotone on $\mathbb{R}^2$. -/
theorem example10B_not_isSetMonotone : ¬ IsSetMonotone example10B := by
  intro hmono
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let u : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![-1 + 3 * (-1) + Real.sin 1, 1 + 3 * 1 + Real.cos 1]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hu : u ∈ example10B x := by
    refine ⟨-1, ?_, 1, ?_, ?_⟩
    · simp [x]
    · simp [x]
    · simp [u, x]
  have hv : v ∈ example10B 0 := by
    refine ⟨0, by simp, 0, by simp, ?_⟩
    simp [v]
  have h0 := hmono hu hv
  rw [PiLp.inner_apply] at h0
  simp only [Fin.sum_univ_two, PiLp.sub_apply, sub_zero, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, x, u, v] at h0
  linarith [Real.sin_le_one 1, Real.neg_one_le_cos 1]

/-- Example 2: $\mathcal{C}$ is not monotone on $\mathbb{R}^2$. -/
theorem example10C_not_isSetMonotone : ¬ IsSetMonotone example10C := by
  intro hmono
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have h0 := hmono (x := x) (y := 0) (u := example10CFun x) (v := example10CFun 0) rfl rfl
  rw [PiLp.inner_apply] at h0
  simp only [Fin.sum_univ_two, example10CFun_apply, PiLp.sub_apply, sub_zero,
    PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial, x] at h0
  norm_num at h0

private lemma abs_sin_abs_sub_mul_le (a b c : ℝ) :
    -(|a - b| * |c|) ≤ (Real.sin (|a|) - Real.sin (|b|)) * c := by
  have hsin_lip : |Real.sin (|a|) - Real.sin (|b|)| ≤ |(|a| - |b|)| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (|a|) (|b|)
  have hsin : |Real.sin (|a|) - Real.sin (|b|)| ≤ |a - b| :=
    hsin_lip.trans (abs_abs_sub_abs_le_abs_sub a b)
  have h1 : |Real.sin (|a|) - Real.sin (|b|)| * |c| ≤ |a - b| * |c| :=
    mul_le_mul_of_nonneg_right hsin (abs_nonneg c)
  have h2 : -(|Real.sin (|a|) - Real.sin (|b|)| * |c|) ≤
      (Real.sin (|a|) - Real.sin (|b|)) * c := by
    rw [← abs_mul]
    exact neg_abs_le _
  linarith

private lemma abs_cos_abs_sub_mul_le (a b c : ℝ) :
    -(|a - b| * |c|) ≤ (Real.cos (|a|) - Real.cos (|b|)) * c := by
  have hcos_lip : |Real.cos (|a|) - Real.cos (|b|)| ≤ |(|a| - |b|)| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (|a|) (|b|)
  have hcos : |Real.cos (|a|) - Real.cos (|b|)| ≤ |a - b| :=
    hcos_lip.trans (abs_abs_sub_abs_le_abs_sub a b)
  have h1 : |Real.cos (|a|) - Real.cos (|b|)| * |c| ≤ |a - b| * |c| :=
    mul_le_mul_of_nonneg_right hcos (abs_nonneg c)
  have h2 : -(|Real.cos (|a|) - Real.cos (|b|)| * |c|) ≤
      (Real.cos (|a|) - Real.cos (|b|)) * c := by
    rw [← abs_mul]
    exact neg_abs_le _
  linarith

/-- Example 2: the pair $(\mathcal{B}, \mathcal{C})$ is $6$-strongly monotone
on $\mathbb{R}^2$. -/
theorem example10_isSetPairStronglyMonotone :
    IsSetPairStronglyMonotone 6 example10B example10C := by
  rintro x y u v xc yc ⟨s₁, hs₁, s₀, hs₀, rfl⟩ ⟨t₁, ht₁, t₀, ht₀, rfl⟩ hxc hyc
  rw [mem_example10C_iff] at hxc hyc
  subst hxc; subst hyc
  have hnorm : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [PiLp.inner_apply, hnorm]
  simp only [Fin.sum_univ_two, example10CFun_apply, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  have hm₁ : 0 ≤ (s₁ - t₁) * (x 1 - y 1) := signSet_monotone hs₁ ht₁
  have hm₀ : 0 ≤ (s₀ - t₀) * (x 0 - y 0) := signSet_monotone hs₀ ht₀
  have hsin := abs_sin_abs_sub_mul_le (x 0) (y 0) (x 1 - y 1)
  have hcos := abs_cos_abs_sub_mul_le (x 1) (y 1) (x 0 - y 0)
  have hsq₀ : |x 0 - y 0| ^ 2 = (x 0 - y 0) ^ 2 := sq_abs _
  have hsq₁ : |x 1 - y 1| ^ 2 = (x 1 - y 1) ^ 2 := sq_abs _
  have hamgm : 2 * (|x 0 - y 0| * |x 1 - y 1|) ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    nlinarith [sq_nonneg (|x 0 - y 0| - |x 1 - y 1|)]
  nlinarith

end Example10Section

end Papers.arxiv_2408_09139
