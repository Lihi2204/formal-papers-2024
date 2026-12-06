module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Otis Chodosh, Ian Ruohoniemi, "On
   minimizers in the liquid drop model", arXiv:2401.04822, https://arxiv.org/abs/2401.04822.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.LiquidDrop.RegularityExistence
public import Papers.arxiv_2401_04822.SantaloEstimates

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Binding Energy per Particle, Sharp Scaling Inequality, and Santaló Lower Bound

Complete formalization of Appendix B (`\section{Binding energy per particle}\label{sec:binding}`,
lines 723–750) of O. Chodosh and I. Ruohoniemi, *On minimizers in the liquid drop model*
(`arXiv:2401.04822`), connecting the sharp Santaló–Coulomb bulk inequality to the Frank–Lieb
specific binding energy per particle `PaperLib.LiquidDrop.specificBindingEnergy`:

1. **Minimum specific binding energy per particle (`e_* = min_{0 < |Ω| < ∞} ℰ(Ω) / |Ω|`)**:
   pointwise lower bounds and `IsLeast` minimum characterizations in both `ℝ≥0∞` (with zero
   finiteness restriction on `PaperLib.LiquidDrop.liquidDropEnergy Ω`) and `ℝ` (attained by a
   nonempty compact
   smooth-boundary domain).
2. **Sharp scale-invariant cubic inequality, errata counterexamples, and repaired `↔`
   characterizations**:
   unconditional `ℝ≥0∞` and finite-energy `ℝ` forms of
   `|Ω| ^ 3 ≤ (27 / (4 * e_* ^ 3)) * P(Ω) ^ 2 * D(Ω)`; explicit infinite-volume counterexample
   `Ω = Set.univ` when `volume Ω ≠ ⊤` is omitted; validity of the backward implication
   `ℰ(Ω) = e_* |Ω| →` cubic equality together with a smooth-domain dilation counterexample
   `Ω = (2 : ℝ) • Ω_*` refuting the literal forward implication; and both repaired `↔`
   characterizations (up to positive dilation, and at unit scale via virial equipartition
   `P(Ω) = 2 * D(Ω)`), valid for all finite-volume finite-perimeter Borel sets including `∅`.
3. **Strict Santaló lower bound, Knüpfer–Muratov–Novaga comparison, and spherical optimization**:
   strict inequality `(36 * π) ^ (1 / 3) < specificBindingEnergy` (`4.835 < e_*`), strict
   improvement over `(243 * π / 16) ^ (1 / 3)` (`≈ 3.627`), exact minimization of the spherical
   specific energy `ℰ(B_R) / |B_R|` at `R_* = (15 / (8 * π)) ^ (1 / 3)` with minimum value
   `3 * (9 * π / 5) ^ (1 / 3)` (`≈ 5.345`), and the resulting upper bound on
   `specificBindingEnergy`.

## Main declarations

* `Papers.arxiv_2401_04822.specificBindingEnergyENNReal_le_div`,
  `Papers.arxiv_2401_04822.isLeast_specificBindingEnergyENNReal`,
  `Papers.arxiv_2401_04822.specificBindingEnergy_le_div`,
  `Papers.arxiv_2401_04822.isLeast_specificBindingEnergy`.
* `Papers.arxiv_2401_04822.volume_pow_three_le_specificBindingEnergy`,
  `Papers.arxiv_2401_04822.mul_volume_pow_three_le_perimeter_sq_coulombEnergy`,
  `Papers.arxiv_2401_04822.volume_real_pow_three_le_specificBindingEnergy`,
  `Papers.arxiv_2401_04822.not_volume_pow_three_le_univ`.
* `Papers.arxiv_2401_04822.volume_real_pow_three_eq_of_liquidDropEnergyReal_eq`,
  `Papers.arxiv_2401_04822.exists_cubic_equality_and_liquidDropEnergyReal_ne`,
  `Papers.arxiv_2401_04822.volume_real_pow_three_eq_specificBindingEnergy_iff`,
  `Papers.arxiv_2401_04822.liquidDropEnergyReal_eq_specificBindingEnergy_mul_volume_real_iff`.
* `Papers.arxiv_2401_04822.three_six_pi_rpow_lt_specificBindingEnergy`,
  `Papers.arxiv_2401_04822.three_six_pi_rpow_bounds`,
  `Papers.arxiv_2401_04822.four_point_eight_three_five_lt_specificBindingEnergy`.
* `Papers.arxiv_2401_04822.knupferMuratovNovaga_bound_lt_three_six_pi_rpow`,
  `Papers.arxiv_2401_04822.knupferMuratovNovaga_bound_lt_specificBindingEnergy`,
  `Papers.arxiv_2401_04822.knupferMuratovNovaga_bound_bounds`.
* `Papers.arxiv_2401_04822.ball_specific_energy_eq_min_iff`,
  `Papers.arxiv_2401_04822.isLeast_ball_specific_energy`,
  `Papers.arxiv_2401_04822.specificBindingEnergy_le_ball_min`,
  `Papers.arxiv_2401_04822.ball_min_specific_energy_bounds`.

## Source correspondence

* `Chodosh_Ruohoniemi_-_Liquid_Drop.tex`, Section
  `\label{sec:binding}` (lines 723–750):
  - Equation `\eqref{eq:min-binding}`, lines 725–728
    (`specificBindingEnergyENNReal_le_div`, `isLeast_specificBindingEnergyENNReal`,
    `specificBindingEnergy_le_div`, `isLeast_specificBindingEnergy`)
  - Lemma `\label{lem:estar-ineq}`, lines 729–735
    (`volume_pow_three_le_specificBindingEnergy`,
    `mul_volume_pow_three_le_perimeter_sq_coulombEnergy`,
    `volume_real_pow_three_le_specificBindingEnergy`, `not_volume_pow_three_le_univ`,
    `volume_real_pow_three_eq_of_liquidDropEnergyReal_eq`,
    `exists_cubic_equality_and_liquidDropEnergyReal_ne`,
    `volume_real_pow_three_eq_specificBindingEnergy_iff`,
    `liquidDropEnergyReal_eq_specificBindingEnergy_mul_volume_real_iff`)
  - Corollary `\label{coro:binding-est}`, lines 738–740
    (`three_six_pi_rpow_lt_specificBindingEnergy`, `three_six_pi_rpow_bounds`,
    `four_point_eight_three_five_lt_specificBindingEnergy`)
  - Unlabelled remark on Knüpfer–Muratov–Novaga, lines 742–744
    (`knupferMuratovNovaga_bound_lt_three_six_pi_rpow`,
    `knupferMuratovNovaga_bound_lt_specificBindingEnergy`,
    `knupferMuratovNovaga_bound_bounds`)
  - Spherical optimization identity and upper bound, lines 745–750
    (`ball_specific_energy_eq_min_iff`, `isLeast_ball_specific_energy`,
    `specificBindingEnergy_le_ball_min`, `ball_min_specific_energy_bounds`)

## Formalization notes

* **Missing finite-volume hypothesis `|Ω| < ∞` in Lemma `\label{lem:estar-ineq}`** (line 730):
  Line 730 states `|Ω| ^ 3 ≤ (27 / (4 * e_* ^ 3)) * P(Ω) ^ 2 * D(Ω)` for arbitrary measurable
  `Ω ⊆ ℝ³` without requiring `volume Ω ≠ ⊤`. Taking `Ω = Set.univ` in `ℝ³` gives a Borel-measurable
  set with `volume Set.univ = ⊤` and `perimeter volume ⊤ Set.univ = 0`, so in `[0, ∞]` the left-hand
  side is `⊤` while the right-hand side is `0 * ⊤ = 0` under standard measure-theoretic `0 * ∞ = 0`
  arithmetic. This counterexample is proved in
  `Papers.arxiv_2401_04822.not_volume_pow_three_le_univ`, and the repaired inequality holds
  unconditionally for all measurable finite-volume sets
  (`Papers.arxiv_2401_04822.volume_pow_three_le_specificBindingEnergy`,
  `Papers.arxiv_2401_04822.mul_volume_pow_three_le_perimeter_sq_coulombEnergy`,
  `Papers.arxiv_2401_04822.volume_real_pow_three_le_specificBindingEnergy`).
* **Scale-invariance failure of the forward equality direction in Lemma `\label{lem:estar-ineq}`**
  (line 734):
  Line 734 asserts that equality holds in `|Ω| ^ 3 ≤ (27 / (4 * e_* ^ 3)) * P(Ω) ^ 2 * D(Ω)` if and
  only if `ℰ(Ω) = e_* |Ω|`. Because `|r • Ω| ^ 3 = r ^ 9 |Ω| ^ 3` and
  `P(r • Ω) ^ 2 * D(r • Ω) = (r ^ 2 P(Ω)) ^ 2 * (r ^ 5 D(Ω)) = r ^ 9 P(Ω) ^ 2 D(Ω)` are homogeneous
  of the same degree `9` in `r > 0`, the cubic equality is dilation-invariant, whereas
  `ℰ(r • Ω) / |r • Ω| = r⁻¹ P(Ω) / |Ω| + r ^ 2 D(Ω) / |Ω|` is strictly minimized at the unique
  virial scale `r₀ = (P(Ω) / (2 D(Ω))) ^ (1 / 3)`. While the backward implication
  `ℰ(Ω) = e_* |Ω| →` cubic equality holds unconditionally
  (`Papers.arxiv_2401_04822.volume_real_pow_three_eq_of_liquidDropEnergyReal_eq`), dilating a
  smooth `e_*`-minimizer `Ω_*` by `2` yields a nonempty compact smooth-boundary domain
  `Ω = (2 : ℝ) • Ω_*` attaining cubic equality with `e_* |Ω| < ℰ(Ω)`
  (`Papers.arxiv_2401_04822.exists_cubic_equality_and_liquidDropEnergyReal_ne`). Both sharp
  repaired `↔` characterizations — up to positive dilation
  (`Papers.arxiv_2401_04822.volume_real_pow_three_eq_specificBindingEnergy_iff`) and at unit
  scale with virial equipartition `P(Ω) = 2 D(Ω)`
  (`Papers.arxiv_2401_04822.liquidDropEnergyReal_eq_specificBindingEnergy_mul_volume_real_iff`) —
  are proved.
* **Decimal approximation typo `(36 π) ^ (1 / 3) ≈ 3.836` in Corollary `\label{coro:binding-est}`**
  (line 739):
  Line 739 writes `e_* > (36 π) ^ (1 / 3) ≈ 3.836`, dropping `1` in the units digit: in fact
  `(36 π) ^ (1 / 3) = 4.83597586... ≈ 4.836`, verified under standard Lean axioms by
  `Papers.arxiv_2401_04822.three_six_pi_rpow_bounds` (`4.835 < (36 * π) ^ (1 / 3) < 4.836`),
  yielding `Papers.arxiv_2401_04822.four_point_eight_three_five_lt_specificBindingEnergy`
  (`4.835 < e_*`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_04822

open Bornology MeasureTheory Metric Module PaperLib.LiquidDrop Set TauCeti TauCeti.PDE
open scoped ContDiff ENNReal Gradient Pointwise

/-! ### 1. Minimum Specific Binding Energy per Particle -/

section MinimumCharacterization

/-- For every Borel-measurable set `Ω ⊆ ℝ³` with `0 < volume Ω < ⊤`, the minimal specific binding
energy `specificBindingEnergyENNReal` bounds `liquidDropEnergy Ω / volume Ω` from below in
`[0, ∞]`. -/
theorem specificBindingEnergyENNReal_le_div {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasurableSet Ω) (hpos : 0 < volume Ω) (hfin : volume Ω ≠ ⊤) :
    specificBindingEnergyENNReal ≤ liquidDropEnergy Ω / volume Ω :=
  (ENNReal.le_div_iff_mul_le (Or.inl hpos.ne') (Or.inl hfin)).mpr
    (specificBindingEnergyENNReal_mul_volume_le hΩ hfin)

/-- Extended-nonnegative minimum characterization of `specificBindingEnergyENNReal` over all
Borel-measurable sets `Ω ⊆ ℝ³` with `0 < volume Ω < ⊤`, with no finiteness restriction on
`liquidDropEnergy Ω`. -/
theorem isLeast_specificBindingEnergyENNReal :
    IsLeast
      {q : ℝ≥0∞ | ∃ Ω : Set (EuclideanSpace ℝ (Fin 3)),
        MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω ≠ ⊤ ∧ q = liquidDropEnergy Ω / volume Ω}
      specificBindingEnergyENNReal := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Ω, hΩ, hpos, hfin, heq⟩ := frankLieb_exists_specificBindingEnergy_minimizer
    refine ⟨Ω, hΩ, hpos, hfin, ?_⟩
    rw [heq, ENNReal.mul_div_cancel_right hpos.ne' hfin]
  · rintro _ ⟨Ω, hΩ, hpos, hfin, rfl⟩
    exact specificBindingEnergyENNReal_le_div hΩ hpos hfin

/-- For every Borel-measurable set `Ω ⊆ ℝ³` with `0 < volume Ω < ⊤` and `liquidDropEnergy Ω ≠ ⊤`,
`specificBindingEnergy ≤ liquidDropEnergyReal Ω / volume.real Ω`. -/
theorem specificBindingEnergy_le_div {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasurableSet Ω) (hpos : 0 < volume Ω) (hfin : volume Ω ≠ ⊤)
    (hE : liquidDropEnergy Ω ≠ ⊤) :
    specificBindingEnergy ≤ liquidDropEnergyReal Ω / volume.real Ω := by
  have hP : perimeter volume ⊤ Ω ≠ ⊤ :=
    (ENNReal.add_ne_top.mp (liquidDropEnergy_def Ω ▸ hE)).1
  have hv_pos : 0 < volume.real Ω := ENNReal.toReal_pos hpos.ne' hfin
  exact (le_div_iff₀ hv_pos).mpr (specificBindingEnergy_mul_volume_real_le hΩ hfin hP)

/-- Real-valued minimum characterization of `specificBindingEnergy` over all Borel-measurable sets
`Ω ⊆ ℝ³` with `0 < volume Ω < ⊤` and `liquidDropEnergy Ω ≠ ⊤`, attained on a nonempty compact
smooth-boundary domain. -/
theorem isLeast_specificBindingEnergy :
    IsLeast
      {q : ℝ | ∃ Ω : Set (EuclideanSpace ℝ (Fin 3)),
        MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω ≠ ⊤ ∧ liquidDropEnergy Ω ≠ ⊤ ∧
          q = liquidDropEnergyReal Ω / volume.real Ω}
      specificBindingEnergy := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Ω, _, _, hV, hmin, heq⟩ := exists_compactSmoothDomain_specificBindingEnergy_minimizer
    obtain ⟨hΩ, hv_eq, hE, _⟩ := isLiquidDropMinimizer_iff_real.mp hmin
    have hpos : 0 < volume Ω := hv_eq ▸ ENNReal.ofReal_pos.mpr hV
    have hfin : volume Ω ≠ ⊤ := hv_eq ▸ ENNReal.ofReal_ne_top
    exact ⟨Ω, hΩ, hpos, hfin, hE, by rw [heq, mul_div_cancel_right₀ _ hV.ne']⟩
  · rintro _ ⟨Ω, hΩ, hpos, hfin, hE, rfl⟩
    exact specificBindingEnergy_le_div hΩ hpos hfin hE

end MinimumCharacterization

/-! ### 2. Sharp Cubic Inequality, Errata Counterexamples, and Equality -/

section SharpCubicInequality

/-- Unconditional `[0, ∞]` scale-invariant cubic inequality: every Borel-measurable finite-volume
set `Ω ⊆ ℝ³` satisfies
`volume Ω ^ 3 ≤ ENNReal.ofReal (27 / (4 * specificBindingEnergy ^ 3)) *
  perimeter volume ⊤ Ω ^ 2 * coulombEnergy Ω`. -/
theorem volume_pow_three_le_specificBindingEnergy {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ⊤) :
    volume Ω ^ 3 ≤
      ENNReal.ofReal (27 / (4 * specificBindingEnergy ^ 3)) *
        perimeter volume ⊤ Ω ^ 2 * coulombEnergy Ω :=
  volume_pow_three_le_mul_perimeter_sq_coulombEnergy hΩ hfin

/-- Cleared-denominator `[0, ∞]` form of the sharp cubic inequality: every Borel-measurable
finite-volume set `Ω ⊆ ℝ³` satisfies
`ENNReal.ofReal (4 * specificBindingEnergy ^ 3 / 27) * volume Ω ^ 3 ≤
  perimeter volume ⊤ Ω ^ 2 * coulombEnergy Ω`. -/
theorem mul_volume_pow_three_le_perimeter_sq_coulombEnergy
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ⊤) :
    ENNReal.ofReal (4 * specificBindingEnergy ^ 3 / 27) * volume Ω ^ 3 ≤
      perimeter volume ⊤ Ω ^ 2 * coulombEnergy Ω := by
  have he_pos := specificBindingEnergy_pos
  have hle := volume_pow_three_le_mul_perimeter_sq_coulombEnergy hΩ hfin
  calc ENNReal.ofReal (4 * specificBindingEnergy ^ 3 / 27) * volume Ω ^ 3
      ≤ ENNReal.ofReal (4 * specificBindingEnergy ^ 3 / 27) *
          (ENNReal.ofReal (27 / (4 * specificBindingEnergy ^ 3)) *
            perimeter volume ⊤ Ω ^ 2 * coulombEnergy Ω) :=
        mul_le_mul_right hle _
    _ = (ENNReal.ofReal (4 * specificBindingEnergy ^ 3 / 27) *
          ENNReal.ofReal (27 / (4 * specificBindingEnergy ^ 3))) *
          (perimeter volume ⊤ Ω ^ 2 * coulombEnergy Ω) := by ring
    _ = perimeter volume ⊤ Ω ^ 2 * coulombEnergy Ω := by
        rw [← ENNReal.ofReal_mul (by positivity),
          show 4 * specificBindingEnergy ^ 3 / 27 * (27 / (4 * specificBindingEnergy ^ 3)) = 1 by
            field_simp [he_pos.ne'],
          ENNReal.ofReal_one, one_mul]

/-- Real-valued sharp scale-invariant cubic inequality: for every Borel-measurable set `Ω ⊆ ℝ³` of
finite volume and finite perimeter (so `coulombEnergy Ω ≠ ⊤` holds automatically by
`PaperLib.LiquidDrop.coulombEnergy_ne_top`),
`volume.real Ω ^ 3 ≤ 27 / (4 * specificBindingEnergy ^ 3) *
  (perimeter volume ⊤ Ω).toReal ^ 2 * coulombEnergyReal Ω`. -/
theorem volume_real_pow_three_le_specificBindingEnergy
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω)
    (hfin : volume Ω ≠ ⊤) (hP : perimeter volume ⊤ Ω ≠ ⊤) :
    volume.real Ω ^ 3 ≤
      27 / (4 * specificBindingEnergy ^ 3) *
        (perimeter volume ⊤ Ω).toReal ^ 2 * coulombEnergyReal Ω :=
  volume_real_pow_three_le_mul_perimeter_sq_coulombEnergyReal hΩ hfin hP

/-- **Infinite-volume counterexample when `volume Ω ≠ ⊤` is omitted**: `Ω = Set.univ` in `ℝ³` is
Borel measurable with `volume Set.univ = ⊤` and `perimeter volume ⊤ Set.univ = 0`, so
`volume Set.univ ^ 3 = ⊤` violates both `[0, ∞]` formulations of the cubic inequality. -/
theorem not_volume_pow_three_le_univ :
    MeasurableSet (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) ∧
      volume (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) = ⊤ ∧
      perimeter volume ⊤ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) = 0 ∧
      ¬ (volume (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) ^ 3 ≤
        ENNReal.ofReal (27 / (4 * specificBindingEnergy ^ 3)) *
          perimeter volume ⊤ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) ^ 2 *
          coulombEnergy (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      ¬ (ENNReal.ofReal (4 * specificBindingEnergy ^ 3 / 27) *
          volume (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) ^ 3 ≤
        perimeter volume ⊤ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) ^ 2 *
          coulombEnergy (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))) := by
  have huniv_top : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) = ⊤ := by
    by_contra hlt
    exact coulombEnergy_ne_top MeasurableSet.univ.nullMeasurableSet hlt coulombEnergy_univ_eq_top
  have hP_univ : perimeter volume ⊤ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) = 0 :=
    perimeter_univ
  have hc0 : ENNReal.ofReal (4 * specificBindingEnergy ^ 3 / 27) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by have := specificBindingEnergy_pos; positivity)).ne'
  refine ⟨MeasurableSet.univ, huniv_top, hP_univ, ?_, ?_⟩
  · rw [huniv_top, hP_univ]; simp
  · rw [huniv_top, hP_univ, ENNReal.top_pow (by norm_num : 3 ≠ 0), ENNReal.mul_top hc0]; simp

/-- **Unconditional backward implication for equality**: if `Ω ⊆ ℝ³` is Borel measurable with
`volume Ω ≠ ⊤`, `liquidDropEnergy Ω ≠ ⊤`, and
`liquidDropEnergyReal Ω = specificBindingEnergy * volume.real Ω`, then equality holds in the cubic
inequality `volume_real_pow_three_le_specificBindingEnergy`. -/
theorem volume_real_pow_three_eq_of_liquidDropEnergyReal_eq
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω)
    (hfin : volume Ω ≠ ⊤) (hE : liquidDropEnergy Ω ≠ ⊤)
    (heq : liquidDropEnergyReal Ω = specificBindingEnergy * volume.real Ω) :
    volume.real Ω ^ 3 =
      27 / (4 * specificBindingEnergy ^ 3) *
        (perimeter volume ⊤ Ω).toReal ^ 2 * coulombEnergyReal Ω := by
  rcases eq_or_ne (volume Ω) 0 with hv0 | hv0
  · have hD0 : coulombEnergyReal Ω = 0 := by
      rw [coulombEnergyReal_congr_ae (ae_eq_empty.mpr hv0), coulombEnergyReal_empty]
    simp [measureReal_def, hv0, hD0]
  · have hP : perimeter volume ⊤ Ω ≠ ⊤ :=
      (ENNReal.add_ne_top.mp (liquidDropEnergy_def Ω ▸ hE)).1
    exact ((liquidDropEnergyReal_eq_specificBindingEnergy_mul_iff hΩ
      (pos_iff_ne_zero.mpr hv0) hfin hP).mp heq).1

private lemma isCompactSmoothDomain_smul_of_pos {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω) {r : ℝ} (hr : 0 < r) :
    IsCompactSmoothDomain (r • Ω) := by
  let g : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    Homeomorph.smulOfNeZero r hr.ne'
  have hg_img : ∀ s : Set (EuclideanSpace ℝ (Fin n)), g '' s = r • s := fun s ↦ by
    ext x; simp [g, mem_smul_set]
  have hint : interior (r • Ω) = r • interior Ω := by
    rw [← hg_img Ω, ← hg_img (interior Ω), g.image_interior]
  have hcl : closure (r • interior Ω) = r • closure (interior Ω) := by
    rw [← hg_img (interior Ω), ← hg_img (closure (interior Ω)), g.image_closure]
  refine isCompactSmoothDomain_iff.mpr ⟨hint ▸ ?_, by rw [hint, hcl, hΩ.closure_interior]⟩
  rcases isSmoothBoundedDomain_iff.mp hΩ.isSmoothBoundedDomain_interior with ⟨hopen, hbdd, hcharts⟩
  have hopen' : IsOpen (r • interior Ω) := hg_img (interior Ω) ▸ g.isOpenMap _ hopen
  have hbdd' : IsBounded (r • interior Ω) := hbdd.smul₀ r
  refine isSmoothBoundedDomain_iff.mpr ⟨hopen', hbdd', fun y hy ↦ ?_⟩
  have hy_fr : r⁻¹ • y ∈ frontier (interior Ω) := by
    have hfr : frontier (r • interior Ω) = r • frontier (interior Ω) := by
      rw [← hg_img (interior Ω), ← hg_img (frontier (interior Ω)), g.image_frontier]
    rw [hfr, mem_smul_set_iff_inv_smul_mem₀ hr.ne'] at hy
    exact hy
  obtain ⟨V, φ, hV, hxV, hφ, hφ0, hgrad, hchart⟩ := hcharts (r⁻¹ • y) hy_fr
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ φ (r⁻¹ • z)
  have hψ_cd : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_id.const_smul r⁻¹)
  have hψ_grad : HasGradientAt ψ (r⁻¹ • gradient φ (r⁻¹ • y)) y := by
    have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ r⁻¹ • z)
        (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y :=
      (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).hasFDerivAt
    have hφ_fd : HasFDerivAt φ
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient φ (r⁻¹ • y)))
        (r⁻¹ • y) :=
      hasGradientAt_iff_hasFDerivAt.mp (hφ.differentiable (by simp) (r⁻¹ • y)).hasGradientAt
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (hφ_fd.comp y hlin).congr_fderiv (by ext v; simp)
  refine ⟨r • V, ψ, hg_img V ▸ g.isOpenMap _ hV,
    (mem_smul_set_iff_inv_smul_mem₀ hr.ne' V y).mpr hxV, hψ_cd, hφ0, ?_, ?_⟩
  · rw [hψ_grad.gradient]; exact smul_ne_zero (inv_ne_zero hr.ne') hgrad
  · ext z; simp only [ψ, mem_inter_iff, mem_smul_set_iff_inv_smul_mem₀ hr.ne']
    exact Set.ext_iff.mp hchart (r⁻¹ • z)

/-- **Smooth dilation counterexample to the literal forward equality implication**:
there exists a nonempty compact smooth-boundary domain `Ω ⊆ ℝ³` (`MeasurableSet Ω`,
`0 < volume.real Ω`, `volume Ω ≠ ⊤`, `perimeter volume ⊤ Ω ≠ ⊤`, `coulombEnergy Ω ≠ ⊤`) attaining
equality in `volume_real_pow_three_le_specificBindingEnergy` while strictly failing
`liquidDropEnergyReal Ω = specificBindingEnergy * volume.real Ω`
(`specificBindingEnergy * volume.real Ω < liquidDropEnergyReal Ω`). -/
theorem exists_cubic_equality_and_liquidDropEnergyReal_ne :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin 3)),
      Ω.Nonempty ∧ IsCompactSmoothDomain Ω ∧ MeasurableSet Ω ∧
        0 < volume.real Ω ∧ volume Ω ≠ ⊤ ∧
        perimeter volume ⊤ Ω ≠ ⊤ ∧ coulombEnergy Ω ≠ ⊤ ∧
        volume.real Ω ^ 3 =
          27 / (4 * specificBindingEnergy ^ 3) *
            (perimeter volume ⊤ Ω).toReal ^ 2 * coulombEnergyReal Ω ∧
        specificBindingEnergy * volume.real Ω < liquidDropEnergyReal Ω := by
  obtain ⟨Ω₀, hne₀, hsm₀, hV₀, hmin₀, heq₀⟩ :=
    exists_compactSmoothDomain_specificBindingEnergy_minimizer
  obtain ⟨hmeas₀, hv₀_eq, hE₀, _⟩ := isLiquidDropMinimizer_iff_real.mp hmin₀
  have hpos₀ : 0 < volume Ω₀ := hv₀_eq ▸ ENNReal.ofReal_pos.mpr hV₀
  have hfin₀ : volume Ω₀ ≠ ⊤ := hv₀_eq ▸ ENNReal.ofReal_ne_top
  have hP₀ : perimeter volume ⊤ Ω₀ ≠ ⊤ :=
    (ENNReal.add_ne_top.mp (liquidDropEnergy_def Ω₀ ▸ hE₀)).1
  have hD₀ : coulombEnergy Ω₀ ≠ ⊤ := coulombEnergy_ne_top hmeas₀.nullMeasurableSet hfin₀
  have hvir₀ : (perimeter volume ⊤ Ω₀).toReal = 2 * coulombEnergyReal Ω₀ :=
    ((liquidDropEnergyReal_eq_specificBindingEnergy_mul_iff hmeas₀ hpos₀ hfin₀ hP₀).mp heq₀).2
  have hD₀_pos : 0 < coulombEnergyReal Ω₀ :=
    ENNReal.toReal_pos (coulombEnergy_pos_of_volume_ne_zero hpos₀.ne').ne' hD₀
  let Ω : Set (EuclideanSpace ℝ (Fin 3)) := (2 : ℝ) • Ω₀
  have hne : Ω.Nonempty := hne₀.smul_set
  have hsm : IsCompactSmoothDomain Ω := isCompactSmoothDomain_smul_of_pos hsm₀ two_pos
  have hmeas : MeasurableSet Ω := hsm.isClosed.measurableSet
  have hv_smul : volume Ω = ENNReal.ofReal ((2 : ℝ) ^ 3) * volume Ω₀ := by
    rw [(volume : Measure (EuclideanSpace ℝ (Fin 3))).addHaar_smul_of_nonneg zero_le_two,
      finrank_euclideanSpace, Fintype.card_fin]
  have hpos : 0 < volume Ω :=
    hv_smul ▸ ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hpos₀.ne'
  have hfin : volume Ω ≠ ⊤ := hv_smul ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₀
  have hV_real : volume.real Ω = 8 * volume.real Ω₀ := by
    rw [measureReal_def, hv_smul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), measureReal_def]; ring
  have hV_pos : 0 < volume.real Ω := by linarith
  have hE_fin : liquidDropEnergy Ω ≠ ⊤ := by
    rw [liquidDropEnergy_smul two_pos]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP₀,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD₀⟩
  have hP : perimeter volume ⊤ Ω ≠ ⊤ := (ENNReal.add_ne_top.mp (liquidDropEnergy_def Ω ▸ hE_fin)).1
  have hD : coulombEnergy Ω ≠ ⊤ := coulombEnergy_ne_top hmeas.nullMeasurableSet hfin
  have hcube : volume.real Ω ^ 3 =
      27 / (4 * specificBindingEnergy ^ 3) *
        (perimeter volume ⊤ Ω).toReal ^ 2 * coulombEnergyReal Ω := by
    refine (volume_real_pow_three_eq_mul_perimeter_sq_coulombEnergyReal_iff
      hmeas hpos hfin hP).mpr ⟨1 / 2, by norm_num, ?_⟩
    have hhalf : (1 / 2 : ℝ) • Ω = Ω₀ := by dsimp only [Ω]; rw [smul_smul]; norm_num
    simpa only [hhalf] using heq₀
  have hlt : specificBindingEnergy * volume.real Ω < liquidDropEnergyReal Ω := by
    have hE₀_add : liquidDropEnergyReal Ω₀ = 3 * coulombEnergyReal Ω₀ := by
      rw [liquidDropEnergyReal_eq_add hP₀ hD₀, hvir₀]; ring
    have hE_val : liquidDropEnergyReal Ω = 40 * coulombEnergyReal Ω₀ := by
      rw [liquidDropEnergyReal_smul two_pos hP₀ hD₀, finrank_euclideanSpace, Fintype.card_fin,
        hvir₀]; ring
    have heV_val : specificBindingEnergy * volume.real Ω = 24 * coulombEnergyReal Ω₀ := by
      rw [hV_real]; linarith [heq₀, hE₀_add]
    linarith
  exact ⟨Ω, hne, hsm, hmeas, hV_pos, hfin, hP, hD, hcube, hlt⟩

/-- **First sharp repaired `↔` equality characterization (up to positive dilation)**: for every
Borel-measurable set `Ω ⊆ ℝ³` of finite volume and finite perimeter (including `Ω = ∅` and null
sets), equality holds in `volume_real_pow_three_le_specificBindingEnergy` if and only if some
positive dilation `r • Ω` (`r > 0`) satisfies
`liquidDropEnergyReal (r • Ω) = specificBindingEnergy * volume.real (r • Ω)`. -/
theorem volume_real_pow_three_eq_specificBindingEnergy_iff
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω)
    (hfin : volume Ω ≠ ⊤) (hP : perimeter volume ⊤ Ω ≠ ⊤) :
    volume.real Ω ^ 3 =
        27 / (4 * specificBindingEnergy ^ 3) *
          (perimeter volume ⊤ Ω).toReal ^ 2 * coulombEnergyReal Ω ↔
      ∃ r > (0 : ℝ),
        liquidDropEnergyReal (r • Ω) = specificBindingEnergy * volume.real (r • Ω) := by
  rcases eq_or_ne (volume Ω) 0 with hv0 | hv0
  · have hae : Ω =ᵐ[volume] (∅ : Set (EuclideanSpace ℝ (Fin 3))) := ae_eq_empty.mpr hv0
    have hD0 : coulombEnergyReal Ω = 0 := by
      rw [coulombEnergyReal_congr_ae hae, coulombEnergyReal_empty]
    have hE0 : liquidDropEnergyReal Ω = 0 := by
      rw [liquidDropEnergyReal_congr_ae hae, liquidDropEnergyReal_empty]
    refine ⟨fun _ ↦ ⟨1, one_pos, ?_⟩, fun _ ↦ by simp [measureReal_def, hv0, hD0]⟩
    simp [one_smul, hE0, measureReal_def, hv0]
  · exact volume_real_pow_three_eq_mul_perimeter_sq_coulombEnergyReal_iff
      hΩ (pos_iff_ne_zero.mpr hv0) hfin hP

/-- **Second sharp repaired `↔` equality characterization (unit scale and virial equipartition)**:
for every Borel-measurable set `Ω ⊆ ℝ³` of finite volume and finite perimeter (including `Ω = ∅`
and null sets), `liquidDropEnergyReal Ω = specificBindingEnergy * volume.real Ω` holds if and only
if equality holds in `volume_real_pow_three_le_specificBindingEnergy` AND virial equipartition
`(perimeter volume ⊤ Ω).toReal = 2 * coulombEnergyReal Ω` holds. -/
theorem liquidDropEnergyReal_eq_specificBindingEnergy_mul_volume_real_iff
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω)
    (hfin : volume Ω ≠ ⊤) (hP : perimeter volume ⊤ Ω ≠ ⊤) :
    liquidDropEnergyReal Ω = specificBindingEnergy * volume.real Ω ↔
      volume.real Ω ^ 3 =
          27 / (4 * specificBindingEnergy ^ 3) *
            (perimeter volume ⊤ Ω).toReal ^ 2 * coulombEnergyReal Ω ∧
        (perimeter volume ⊤ Ω).toReal = 2 * coulombEnergyReal Ω := by
  rcases eq_or_ne (volume Ω) 0 with hv0 | hv0
  · have hae : Ω =ᵐ[volume] (∅ : Set (EuclideanSpace ℝ (Fin 3))) := ae_eq_empty.mpr hv0
    have hae' : Ω =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
        (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))] ∅ := by
      simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using hae
    have hP0 : perimeter volume ⊤ Ω = 0 := by
      rw [perimeter_congr_ae hae', perimeter_empty]
    have hD0 : coulombEnergyReal Ω = 0 := by
      rw [coulombEnergyReal_congr_ae hae, coulombEnergyReal_empty]
    have hE0 : liquidDropEnergyReal Ω = 0 := by
      rw [liquidDropEnergyReal_congr_ae hae, liquidDropEnergyReal_empty]
    simp [measureReal_def, hv0, hP0, hD0, hE0]
  · exact liquidDropEnergyReal_eq_specificBindingEnergy_mul_iff
      hΩ (pos_iff_ne_zero.mpr hv0) hfin hP

end SharpCubicInequality

/-! ### 3. Strict Santaló Lower Bound on `specificBindingEnergy` -/

section SantaloLowerBound

/-- **Strict Santaló lower bound on the minimal specific binding energy**:
`(36 * π) ^ (1 / 3) < specificBindingEnergy`. -/
theorem three_six_pi_rpow_lt_specificBindingEnergy :
    (36 * Real.pi) ^ (1 / 3 : ℝ) < specificBindingEnergy := by
  have he_pos := specificBindingEnergy_pos
  obtain ⟨Ω, hne, hsm, hV, hmin, heq⟩ :=
    exists_compactSmoothDomain_specificBindingEnergy_minimizer
  obtain ⟨hΩ, hv_eq, hE, _⟩ := isLiquidDropMinimizer_iff_real.mp hmin
  have hfin : volume Ω ≠ ⊤ := hv_eq ▸ ENNReal.ofReal_ne_top
  have hcube := volume_real_pow_three_eq_of_liquidDropEnergyReal_eq hΩ hfin hE heq
  have hstrict := volume_real_pow_three_lt_mul_perimeter_sq_coulombEnergyReal hsm hne
  set PD := (perimeter volume ⊤ Ω).toReal ^ 2 * coulombEnergyReal Ω
  have hV3_pos : 0 < volume.real Ω ^ 3 := pow_pos hV 3
  have hc_pos : 0 < 27 / (4 * specificBindingEnergy ^ 3) := by positivity
  have hPD_pos : 0 < PD := by
    by_contra! hPD_le
    have := mul_nonpos_of_nonneg_of_nonpos hc_pos.le hPD_le
    rw [mul_assoc] at hcube; linarith
  have hcoeff_lt : 27 / (4 * specificBindingEnergy ^ 3) < 3 / (16 * Real.pi) := by
    refine lt_of_mul_lt_mul_right ?_ hPD_pos.le
    calc 27 / (4 * specificBindingEnergy ^ 3) * PD
        = volume.real Ω ^ 3 := by rw [hcube, mul_assoc]
      _ < 3 / (16 * Real.pi) * PD := by simpa only [PD, mul_assoc] using hstrict
  have hcube_lt : ((36 * Real.pi) ^ (1 / 3 : ℝ)) ^ 3 < specificBindingEnergy ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    linarith [(div_lt_div_iff₀ (by positivity) (by positivity)).mp hcoeff_lt]
  exact lt_of_pow_lt_pow_left₀ 3 he_pos.le hcube_lt

/-- Exact thousandths numerical enclosure `4.835 < (36 * π) ^ (1 / 3) < 4.836`. -/
theorem three_six_pi_rpow_bounds :
    (4.835 : ℝ) < (36 * Real.pi) ^ (1 / 3 : ℝ) ∧
      (36 * Real.pi) ^ (1 / 3 : ℝ) < 4.836 := by
  have hcube : ((36 * Real.pi) ^ (1 / 3 : ℝ)) ^ 3 = 36 * Real.pi := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  refine ⟨lt_of_pow_lt_pow_left₀ 3 (by positivity) (by rw [hcube]; linarith [Real.pi_gt_d4]),
    lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [hcube]; linarith [Real.pi_lt_d4])⟩

/-- Explicit numerical lower bound `4.835 < specificBindingEnergy`. -/
theorem four_point_eight_three_five_lt_specificBindingEnergy :
    (4.835 : ℝ) < specificBindingEnergy :=
  three_six_pi_rpow_bounds.1.trans three_six_pi_rpow_lt_specificBindingEnergy

end SantaloLowerBound

/-! ### 4. Knüpfer–Muratov–Novaga Comparison and Spherical Optimization Upper Bound -/

section ComparisonAndSphericalUpperBound

/-- The Santaló lower bound `(36 * π) ^ (1 / 3)` strictly improves the Knüpfer–Muratov–Novaga
lower bound `(243 * π / 16) ^ (1 / 3)`. -/
theorem knupferMuratovNovaga_bound_lt_three_six_pi_rpow :
    (243 * Real.pi / 16) ^ (1 / 3 : ℝ) < (36 * Real.pi) ^ (1 / 3 : ℝ) := by
  refine Real.rpow_lt_rpow (by positivity) ?_ (by norm_num); linarith [Real.pi_pos]

/-- Strict Knüpfer–Muratov–Novaga lower bound `(243 * π / 16) ^ (1 / 3) < specificBindingEnergy`. -/
theorem knupferMuratovNovaga_bound_lt_specificBindingEnergy :
    (243 * Real.pi / 16) ^ (1 / 3 : ℝ) < specificBindingEnergy :=
  knupferMuratovNovaga_bound_lt_three_six_pi_rpow.trans three_six_pi_rpow_lt_specificBindingEnergy

/-- Exact thousandths numerical enclosure `3.626 < (243 * π / 16) ^ (1 / 3) < 3.627`. -/
theorem knupferMuratovNovaga_bound_bounds :
    (3.626 : ℝ) < (243 * Real.pi / 16) ^ (1 / 3 : ℝ) ∧
      (243 * Real.pi / 16) ^ (1 / 3 : ℝ) < 3.627 := by
  have hcube : ((243 * Real.pi / 16) ^ (1 / 3 : ℝ)) ^ 3 = 243 * Real.pi / 16 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  refine ⟨lt_of_pow_lt_pow_left₀ 3 (by positivity) (by rw [hcube]; linarith [Real.pi_gt_d4]),
    lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [hcube]; linarith [Real.pi_lt_d4])⟩

private lemma ball_specific_energy_eq_ballLiquidDropOfVolume_div {R : ℝ} (hR : 0 < R) :
    liquidDropEnergyReal (ball (0 : EuclideanSpace ℝ (Fin 3)) R) /
        volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) R) =
      ballLiquidDropOfVolume (4 * Real.pi / 3 * R ^ 3) / (4 * Real.pi / 3 * R ^ 3) := by
  have hrad : R = ballRadiusOfVolume (4 * Real.pi / 3 * R ^ 3) :=
    (ballRadiusOfVolume_four_pi_div_three_mul_cube hR.le).symm
  have hvol : volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) R) =
      4 * Real.pi / 3 * R ^ 3 := by
    rw [measureReal_def, volume_ball_fin_three_of_nonneg 0 hR.le,
      ENNReal.toReal_ofReal (by positivity)]
  have hE : liquidDropEnergyReal (ball (0 : EuclideanSpace ℝ (Fin 3)) R) =
      ballLiquidDropOfVolume (4 * Real.pi / 3 * R ^ 3) := by
    nth_rw 1 [hrad]
    exact liquidDropEnergyReal_ball_ballRadiusOfVolume 0 _
  rw [hE, hvol]

/-- For `R > 0`, the specific energy `liquidDropEnergyReal (ball 0 R) / volume.real (ball 0 R)` of
an open three-dimensional ball equals `3 * (9 * π / 5) ^ (1 / 3)` if and only if
`R = (15 / (8 * π)) ^ (1 / 3)`. -/
theorem ball_specific_energy_eq_min_iff {R : ℝ} (hR : 0 < R) :
    liquidDropEnergyReal (ball (0 : EuclideanSpace ℝ (Fin 3)) R) /
        volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) R) =
      3 * (9 * Real.pi / 5) ^ (1 / 3 : ℝ) ↔
        R = (15 / (8 * Real.pi)) ^ (1 / 3 : ℝ) := by
  rw [ball_specific_energy_eq_ballLiquidDropOfVolume_div hR,
    ← ballLiquidDropOfVolume_ballCriticalMass_div,
    ballLiquidDropOfVolume_div_self_eq_min_iff (by positivity), ballCriticalMass_def]
  set R₀ := (15 / (8 * Real.pi)) ^ (1 / 3 : ℝ)
  have hR₀_nn : 0 ≤ R₀ := by positivity
  have hR₀3 : R₀ ^ 3 = 15 / (8 * Real.pi) := by
    dsimp only [R₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  refine ⟨fun hm ↦ (pow_left_inj₀ hR.le hR₀_nn (by norm_num : 3 ≠ 0)).mp ?_, fun hR_eq ↦ ?_⟩
  · rw [hR₀3]; field_simp [Real.pi_ne_zero] at hm ⊢; linarith
  · rw [hR_eq, hR₀3]; field_simp [Real.pi_ne_zero]; ring

/-- Exact spherical specific-energy optimization: `3 * (9 * π / 5) ^ (1 / 3)` is the least value of
`liquidDropEnergyReal (ball 0 R) / volume.real (ball 0 R)` over all radii `R > 0`, attained at
`R_* = (15 / (8 * π)) ^ (1 / 3)`. -/
theorem isLeast_ball_specific_energy :
    IsLeast
      {q : ℝ | ∃ R > (0 : ℝ),
        q = liquidDropEnergyReal (ball (0 : EuclideanSpace ℝ (Fin 3)) R) /
          volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) R)}
      (3 * (9 * Real.pi / 5) ^ (1 / 3 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · let R₀ : ℝ := (15 / (8 * Real.pi)) ^ (1 / 3 : ℝ)
    have hR₀ : 0 < R₀ := Real.rpow_pos_of_pos (by positivity) _
    exact ⟨R₀, hR₀, ((ball_specific_energy_eq_min_iff hR₀).mpr rfl).symm⟩
  · rintro _ ⟨R, hR, rfl⟩
    rw [ball_specific_energy_eq_ballLiquidDropOfVolume_div hR,
      ← ballLiquidDropOfVolume_ballCriticalMass_div]
    exact ballLiquidDropOfVolume_div_self_min (by positivity)

/-- Spherical competitor upper bound `specificBindingEnergy ≤ 3 * (9 * π / 5) ^ (1 / 3)` obtained
from `isLeast_ball_specific_energy`. -/
theorem specificBindingEnergy_le_ball_min :
    specificBindingEnergy ≤ 3 * (9 * Real.pi / 5) ^ (1 / 3 : ℝ) := by
  obtain ⟨⟨R, hR, heq⟩, _⟩ := isLeast_ball_specific_energy
  have hE : liquidDropEnergy (ball (0 : EuclideanSpace ℝ (Fin 3)) R) ≠ ⊤ := by
    rw [liquidDropEnergy_ball 0 hR.le]; exact ENNReal.ofReal_ne_top
  exact heq ▸ specificBindingEnergy_le_div measurableSet_ball
    (Metric.measure_ball_pos volume 0 hR) measure_ball_ne_top hE

/-- Exact thousandths numerical enclosure `5.344 < 3 * (9 * π / 5) ^ (1 / 3) < 5.345`. -/
theorem ball_min_specific_energy_bounds :
    (5.344 : ℝ) < 3 * (9 * Real.pi / 5) ^ (1 / 3 : ℝ) ∧
      3 * (9 * Real.pi / 5) ^ (1 / 3 : ℝ) < 5.345 := by
  have hcube : (3 * (9 * Real.pi / 5) ^ (1 / 3 : ℝ)) ^ 3 = 243 * Real.pi / 5 := by
    rw [mul_pow, ← Real.rpow_natCast ((9 * Real.pi / 5) ^ (1 / 3 : ℝ)),
      ← Real.rpow_mul (by positivity)]; norm_num; ring
  refine ⟨lt_of_pow_lt_pow_left₀ 3 (by positivity) (by rw [hcube]; linarith [Real.pi_gt_d4]),
    lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [hcube]; linarith [Real.pi_lt_d4])⟩

end ComparisonAndSphericalUpperBound

end Papers.arxiv_2401_04822
