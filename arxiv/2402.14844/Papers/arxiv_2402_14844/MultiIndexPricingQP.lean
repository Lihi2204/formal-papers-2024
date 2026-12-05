module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo Bramao, Ilia Tarygin, "The New Era
   of Dynamic Pricing: Synergizing Supervised Learning and Quadratic Programming",
   arXiv:2402.14844, https://arxiv.org/abs/2402.14844. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.ContinuousAffineMap

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases

/-!
# Multi-Index Dynamic Pricing Quadratic Optimization Problem

Formalizes the multi-index car-rental dynamic pricing quadratic program from the Appendix of
Gustavo Bramao and Ilia Tarygin, "The New Era of Dynamic Pricing: Synergizing Supervised Learning
and Quadratic Programming" (`arXiv:2402.14844`), under standard Lean axioms:

1. **Granularity & index space**: `PricingIdx N M L` indexing pickup day `i ∈ {0, ..., N}`,
   advance booking time `j ∈ {0, ..., M}`, and length of rent `k ∈ {0, ..., L}` with cardinality
   `(N + 1) * (M + 1) * (L + 1)`, alongside the interior box index type `InteriorPricingIdx N M L`.
2. **Single-slice linear elasticity demand & margin**: `linearElasticityDemand`, unit-multiplier
   normalization, strict antitonicity, nonnegativity threshold `δ ≤ 1 - ε⁻¹`, quadratic margin
   `linearElasticityMargin`, strict concavity on `Set.univ`, unconstrained maximizer
   `unconstrainedOptMultiplier`, and box-constrained maximizer `boxOptMultiplier` on `[δMin, δMax]`.
3. **Transformation of reservations into daily utilization**: `dailyUtilization`, equivalence with
   nested `Finset.Icc` sums (`dailyUtilization_eq_sum_Icc`), linear and continuous affine map
   representations (`dailyUtilizationLinearMap`, `dailyUtilizationAffineMap`), continuity
   (`continuous_dailyUtilization`), coordinatewise antitonicity (`antitone_dailyUtilization`,
   `monotone_dailyUtilization_dual`), and convexity/closedness of utilization bands
   (`convex_utilizationBand`, `isClosed_utilizationBand`).
4. **Multi-index quadratic program & optimality**: `multiIndexTotalMargin`, diagonal Hessian
   `pricingHessian`, linear gradient `pricingGrad`, exact bridge to `Optimization.qpObj`
   (`multiIndexTotalMargin_eq_sub_qpObj`), positive definiteness (`pricingHessian_posDef`),
   unconstrained minimizer formula (`qpUnconstrainedMin_pricing_apply`), full-index and interior-box
   feasibility (`IsPricingFeasibleFull`, `IsPricingFeasibleInteriorBox`), bridges to
   `Optimization.IsQPFeasible`, global existence and uniqueness (`existsUnique_optimalPricingFull`,
   `existsUnique_optimalPricingInteriorBox`), KKT equivalence
   (`isOptimalPricingFull_iff_exists_kkt`), percentage-vs-fraction unit normalization
   (`isPricingFeasibleFull_percent_iff_fraction`), and fleet-expansion upper-bound monotonicity
   (`optimalTotalMargin_mono_utilUpper`).
5. **Concrete non-degenerate witness**: `exists_nontrivial_multiIndexPricingQP_witness` for
   `N = 2, M = 1, L = 1` with positive fleet, demand, price, and cost parameters, negative
   elasticities, fractional utilization target `u₀ = 1 / 2`, band `[1 / 2, 3 / 2]`, price
   multiplier box `[4 / 5, 6 / 5]`, explicit feasible policy `ΔP₀`, and unique global maximizer.

## Main declarations

- `PricingIdx`, `card_pricingIdx`, `InteriorPricingIdx`, `interiorToPricingIdx`.
- `linearElasticityDemand`, `linearElasticityDemand_one`, `linearElasticityDemand_strictAnti`,
  `linearElasticityDemand_nonneg_iff`, `linearElasticityMargin`,
  `linearElasticityMargin_eq_quadratic`, `strictConcaveOn_linearElasticityMargin`,
  `unconstrainedOptMultiplier`, `isMax_linearElasticityMargin_unconstrainedOptMultiplier`,
  `linearElasticityMargin_lt_unconstrainedOptMultiplier`, `boxOptMultiplier`,
  `isMaxOn_Icc_linearElasticityMargin_boxOptMultiplier`.
- `isUtilActive`, `dailyUtilization`, `dailyUtilization_eq_sum_Icc`, `dailyUtilizationLinearMap`,
  `dailyUtilizationAffineMap`, `dailyUtilizationAffineMap_apply`, `continuous_dailyUtilization`,
  `antitone_dailyUtilization`, `monotone_dailyUtilization_dual`, `utilizationBand`,
  `convex_utilizationBand`, `isClosed_utilizationBand`.
- `multiIndexTotalMargin`, `multiIndexTotalMargin_eq_sum_slice`, `pricingHessian`, `pricingGrad`,
  `multiIndexTotalMargin_eq_sub_qpObj`, `pricingHessian_posDef`, `qpUnconstrainedMin_pricing_apply`,
  `IsPricingFeasibleFull`, `IsPricingFeasibleInteriorBox`, `IsOptimalPricingFull`,
  `IsOptimalPricingInteriorBox`, `pricingQPMatrixFull`, `pricingQPRHSFull`,
  `pricingQPMatrixInteriorBox`, `pricingQPRHSInteriorBox`,
  `isPricingFeasibleFull_iff_isQPFeasible`, `isPricingFeasibleInteriorBox_iff_isQPFeasible`,
  `existsUnique_optimalPricingFull`, `existsUnique_optimalPricingInteriorBox`,
  `isOptimalPricingFull_iff_exists_kkt`, `isOptimalPricingInteriorBox_iff_exists_kkt`,
  `isPricingFeasibleFull_percent_iff_fraction`, `optimalTotalMargin_mono_utilUpper`.
- `exists_nontrivial_multiIndexPricingQP_witness`.

## Source correspondence

Anchored to `paper.tex`, Appendix ("Granularity of the problem",
"Input variables", "Key equations", "Decision variables", and "Optimal pricing as a quadratic
optimization problem"):
- Granularity dimensions `N`, `M`, `L`: `PricingIdx`, `card_pricingIdx`, `InteriorPricingIdx`.
- Linear elasticity demand and slice margin equations: `linearElasticityDemand`,
  `linearElasticityMargin`, `linearElasticityMargin_eq_quadratic`, `unconstrainedOptMultiplier`,
  `boxOptMultiplier`.
- Transformation of reservations into daily utilization `u_t`: `dailyUtilization`,
  `dailyUtilization_eq_sum_Icc`, `dailyUtilizationAffineMap`, `continuous_dailyUtilization`,
  `utilizationBand`, `convex_utilizationBand`, `isClosed_utilizationBand`.
- Multi-index quadratic program and constraints: `multiIndexTotalMargin`, `pricingHessian`,
  `pricingGrad`, `multiIndexTotalMargin_eq_sub_qpObj`, `IsPricingFeasibleFull`,
  `IsPricingFeasibleInteriorBox`, `existsUnique_optimalPricingFull`,
  `existsUnique_optimalPricingInteriorBox`, `isOptimalPricingFull_iff_exists_kkt`,
  `isPricingFeasibleFull_percent_iff_fraction`, `optimalTotalMargin_mono_utilUpper`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2402_14844

/-! ### Granularity and Multi-Index Space -/

section Granularity

/-- Multi-index `(i, j, k)` for the dynamic pricing horizon with pickup window `N`, maximum
advance booking time `M`, and maximum length of rent `L`, ranging over
`{0, ..., N} × {0, ..., M} × {0, ..., L}`. -/
abbrev PricingIdx (N M L : ℕ) : Type := Fin (N + 1) × Fin (M + 1) × Fin (L + 1)

/-- Total number of `(i, j, k)` pricing slices is `(N + 1) * (M + 1) * (L + 1)`. -/
theorem card_pricingIdx (N M L : ℕ) :
    Fintype.card (PricingIdx N M L) = (N + 1) * (M + 1) * (L + 1) := by
  simp [PricingIdx, mul_assoc]

/-- Interior box index `(i, j, k)` corresponding to `{1, ..., N} × {1, ..., M} × {1, ..., L}`. -/
abbrev InteriorPricingIdx (N M L : ℕ) : Type := Fin N × Fin M × Fin L

/-- Canonical embedding of `InteriorPricingIdx N M L` into `PricingIdx N M L` via `Fin.succ` on
each coordinate (`1 ≤ i`, `1 ≤ j`, `1 ≤ k`). -/
def interiorToPricingIdx {N M L : ℕ} (idx : InteriorPricingIdx N M L) : PricingIdx N M L :=
  (idx.1.succ, idx.2.1.succ, idx.2.2.succ)

lemma interiorToPricingIdx_def {N M L : ℕ} (idx : InteriorPricingIdx N M L) :
    interiorToPricingIdx idx = (idx.1.succ, idx.2.1.succ, idx.2.2.succ) := rfl

@[simp, grind =] lemma interiorToPricingIdx_apply {N M L : ℕ}
    (i : Fin N) (j : Fin M) (k : Fin L) :
    interiorToPricingIdx (i, j, k) = (i.succ, j.succ, k.succ) := rfl

end Granularity

/-! ### Single-Slice Linear Elasticity Demand and Margin -/

section SingleSliceModel

/-- Linear elasticity demand `D * (1 - ε * (1 - δ))` for baseline demand `D`, price elasticity
`ε`, and relative price multiplier `δ`. -/
def linearElasticityDemand (D ε δ : ℝ) : ℝ := D * (1 - ε * (1 - δ))

lemma linearElasticityDemand_def (D ε δ : ℝ) :
    linearElasticityDemand D ε δ = D * (1 - ε * (1 - δ)) := rfl

/-- At unit price multiplier (`δ = 1`), realized demand equals baseline demand `D`. -/
@[simp, grind =] theorem linearElasticityDemand_one (D ε : ℝ) :
    linearElasticityDemand D ε 1 = D := by simp [linearElasticityDemand_def]

/-- When baseline demand `D` is zero, `linearElasticityDemand` vanishes. -/
@[simp, grind =] theorem linearElasticityDemand_zero_demand (ε δ : ℝ) :
    linearElasticityDemand 0 ε δ = 0 := by simp [linearElasticityDemand_def]

/-- For positive baseline demand `D > 0` and negative price elasticity `ε < 0`,
`linearElasticityDemand D ε` is strictly antitone in the price multiplier `δ`. -/
theorem linearElasticityDemand_strictAnti {D ε : ℝ} (hD : 0 < D) (hε : ε < 0) :
    StrictAnti (linearElasticityDemand D ε) := by
  intro δ₁ δ₂ hlt
  have hneg : D * ε * (δ₂ - δ₁) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hD hε) (sub_pos.mpr hlt)
  rw [linearElasticityDemand_def, linearElasticityDemand_def]; linarith

/-- For positive baseline demand `D > 0` and negative price elasticity `ε < 0`, realized demand
is nonnegative if and only if `δ ≤ 1 - ε⁻¹`. -/
theorem linearElasticityDemand_nonneg_iff {D ε δ : ℝ} (hD : 0 < D) (hε : ε < 0) :
    0 ≤ linearElasticityDemand D ε δ ↔ δ ≤ 1 - ε⁻¹ := by
  rw [linearElasticityDemand_def, mul_nonneg_iff_of_pos_left hD]
  have hnegε : 0 < -ε := neg_pos.mpr hε
  have hid : 1 - ε * (1 - δ) = (-ε) * ((1 - ε⁻¹) - δ) := by
    calc 1 - ε * (1 - δ) = 1 - ε + ε * δ := by ring
      _ = ε * ε⁻¹ - ε + ε * δ := by rw [mul_inv_cancel₀ hε.ne]
      _ = (-ε) * ((1 - ε⁻¹) - δ) := by ring
  rw [hid, mul_nonneg_iff_of_pos_left hnegε, sub_nonneg]

/-- Single-slice margin `linearElasticityDemand D ε δ * P * δ - D * C` under baseline demand `D`,
baseline price `P`, unit cost `C`, elasticity `ε`, and price multiplier `δ`. -/
def linearElasticityMargin (D P C ε δ : ℝ) : ℝ :=
  linearElasticityDemand D ε δ * P * δ - D * C

lemma linearElasticityMargin_def (D P C ε δ : ℝ) :
    linearElasticityMargin D P C ε δ = linearElasticityDemand D ε δ * P * δ - D * C := rfl

/-- When baseline demand `D` is zero, `linearElasticityMargin` vanishes. -/
@[simp, grind =] theorem linearElasticityMargin_zero_demand (P C ε δ : ℝ) :
    linearElasticityMargin 0 P C ε δ = 0 := by simp [linearElasticityMargin_def]

/-- At unit price multiplier (`δ = 1`), `linearElasticityMargin` equals `D * (P - C)`. -/
@[simp, grind =] theorem linearElasticityMargin_one (D P C ε : ℝ) :
    linearElasticityMargin D P C ε 1 = D * (P - C) := by
  simp [linearElasticityMargin_def]; ring

/-- Exact quadratic expansion of `linearElasticityMargin`:
`D * (P * ((1 - ε) * δ + ε * δ ^ 2) - C)`. -/
theorem linearElasticityMargin_eq_quadratic (D P C ε δ : ℝ) :
    linearElasticityMargin D P C ε δ = D * (P * ((1 - ε) * δ + ε * δ ^ 2) - C) := by
  simp only [linearElasticityMargin_def, linearElasticityDemand_def]; ring

private lemma linearElasticityMargin_combo (D P C ε x y a b : ℝ) (hab : a + b = 1) :
    linearElasticityMargin D P C ε (a * x + b * y) =
      a * linearElasticityMargin D P C ε x + b * linearElasticityMargin D P C ε y +
        a * b * D * P * (-ε) * (x - y) ^ 2 := by
  have hb : b = 1 - a := by linarith
  subst hb
  simp only [linearElasticityMargin_eq_quadratic]; ring

/-- For `D > 0`, `P > 0`, and `ε < 0`, `linearElasticityMargin D P C ε` is strictly concave on
`Set.univ`. -/
theorem strictConcaveOn_linearElasticityMargin {D P : ℝ} (C : ℝ) {ε : ℝ}
    (hD : 0 < D) (hP : 0 < P) (hε : ε < 0) :
    StrictConcaveOn ℝ Set.univ (linearElasticityMargin D P C ε) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [linearElasticityMargin_combo D P C ε x y a b hab]
  have hnegε : 0 < -ε := neg_pos.mpr hε
  have hxy_sq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  have hcurv : 0 < a * b * D * P * (-ε) * (x - y) ^ 2 := by positivity
  linarith

/-- Unconstrained optimal price multiplier `(ε - 1) / (2 * ε)` maximizing single-slice margin
for elasticity `ε < 0`. -/
noncomputable def unconstrainedOptMultiplier (ε : ℝ) : ℝ := (ε - 1) / (2 * ε)

lemma unconstrainedOptMultiplier_def (ε : ℝ) :
    unconstrainedOptMultiplier ε = (ε - 1) / (2 * ε) := rfl

/-- For unit elasticity `ε = -1`, the unconstrained optimal multiplier is `1`. -/
@[simp, grind =] theorem unconstrainedOptMultiplier_neg_one :
    unconstrainedOptMultiplier (-1) = 1 := by norm_num [unconstrainedOptMultiplier_def]

private lemma linearElasticityMargin_sub_unconstrainedOptMultiplier
    (D P C : ℝ) {ε : ℝ} (hε : ε ≠ 0) (δ : ℝ) :
    linearElasticityMargin D P C ε δ =
      linearElasticityMargin D P C ε (unconstrainedOptMultiplier ε) -
        D * P * (-ε) * (δ - unconstrainedOptMultiplier ε) ^ 2 := by
  rw [linearElasticityMargin_eq_quadratic, linearElasticityMargin_eq_quadratic,
    unconstrainedOptMultiplier_def]
  field_simp; ring

/-- For `D > 0`, `P > 0`, and `ε < 0`, `unconstrainedOptMultiplier ε` is a global maximizer of
`linearElasticityMargin D P C ε` on `Set.univ`. -/
theorem isMax_linearElasticityMargin_unconstrainedOptMultiplier {D P : ℝ} (C : ℝ) {ε : ℝ}
    (hD : 0 < D) (hP : 0 < P) (hε : ε < 0) :
    IsMaxOn (linearElasticityMargin D P C ε) Set.univ (unconstrainedOptMultiplier ε) := by
  intro δ _
  change linearElasticityMargin D P C ε δ ≤
    linearElasticityMargin D P C ε (unconstrainedOptMultiplier ε)
  rw [linearElasticityMargin_sub_unconstrainedOptMultiplier D P C hε.ne δ]
  have hnegε : 0 < -ε := neg_pos.mpr hε
  have hquad : 0 ≤ D * P * (-ε) * (δ - unconstrainedOptMultiplier ε) ^ 2 := by positivity
  linarith

/-- Strict global optimality of `unconstrainedOptMultiplier ε`: for `D > 0`, `P > 0`, `ε < 0`,
any `δ ≠ unconstrainedOptMultiplier ε` yields strictly smaller slice margin. -/
theorem linearElasticityMargin_lt_unconstrainedOptMultiplier {D P : ℝ} (C : ℝ) {ε δ : ℝ}
    (hD : 0 < D) (hP : 0 < P) (hε : ε < 0) (hne : δ ≠ unconstrainedOptMultiplier ε) :
    linearElasticityMargin D P C ε δ <
      linearElasticityMargin D P C ε (unconstrainedOptMultiplier ε) := by
  rw [linearElasticityMargin_sub_unconstrainedOptMultiplier D P C hε.ne δ]
  have hnegε : 0 < -ε := neg_pos.mpr hε
  have hsq : 0 < (δ - unconstrainedOptMultiplier ε) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hquad : 0 < D * P * (-ε) * (δ - unconstrainedOptMultiplier ε) ^ 2 := by positivity
  linarith

/-- Box-constrained optimal price multiplier `max δMin (min δMax (unconstrainedOptMultiplier ε))`
clamping the unconstrained slice optimum onto `[δMin, δMax]`. -/
noncomputable def boxOptMultiplier (ε δMin δMax : ℝ) : ℝ :=
  max δMin (min δMax (unconstrainedOptMultiplier ε))

lemma boxOptMultiplier_def (ε δMin δMax : ℝ) :
    boxOptMultiplier ε δMin δMax = max δMin (min δMax (unconstrainedOptMultiplier ε)) := rfl

/-- On a singleton box `[δ, δ]`, `boxOptMultiplier ε δ δ` equals `δ`. -/
@[simp, grind =] theorem boxOptMultiplier_self (ε δ : ℝ) :
    boxOptMultiplier ε δ δ = δ := by simp [boxOptMultiplier_def]

/-- Whenever `δMin ≤ δMax`, `boxOptMultiplier ε δMin δMax` lies in `Set.Icc δMin δMax`. -/
theorem mem_Icc_boxOptMultiplier {ε δMin δMax : ℝ} (h : δMin ≤ δMax) :
    boxOptMultiplier ε δMin δMax ∈ Set.Icc δMin δMax :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

/-- For `D > 0`, `P > 0`, `ε < 0`, and `δMin ≤ δMax`, `boxOptMultiplier ε δMin δMax` maximizes
`linearElasticityMargin D P C ε` over `Set.Icc δMin δMax`. -/
theorem isMaxOn_Icc_linearElasticityMargin_boxOptMultiplier {D P : ℝ} (C : ℝ)
    {ε δMin δMax : ℝ} (hD : 0 < D) (hP : 0 < P) (hε : ε < 0) (h : δMin ≤ δMax) :
    IsMaxOn (linearElasticityMargin D P C ε) (Set.Icc δMin δMax)
      (boxOptMultiplier ε δMin δMax) := by
  intro δ hδ
  change linearElasticityMargin D P C ε δ ≤
    linearElasticityMargin D P C ε (boxOptMultiplier ε δMin δMax)
  rw [linearElasticityMargin_sub_unconstrainedOptMultiplier D P C hε.ne δ,
    linearElasticityMargin_sub_unconstrainedOptMultiplier D P C hε.ne
      (boxOptMultiplier ε δMin δMax)]
  set δStar := unconstrainedOptMultiplier ε
  have hsq : (boxOptMultiplier ε δMin δMax - δStar) ^ 2 ≤ (δ - δStar) ^ 2 := by
    rw [boxOptMultiplier_def]
    rcases le_total δStar δMin with hlo | hlo
    · rw [min_eq_right (hlo.trans h), max_eq_left hlo]; nlinarith [hδ.1]
    · rcases le_total δMax δStar with hhi | hhi
      · rw [min_eq_left hhi, max_eq_right h]; nlinarith [hδ.2]
      · rw [min_eq_right hhi, max_eq_right hlo, sub_self, zero_pow two_ne_zero]
        exact sq_nonneg _
  have hnegε : 0 < -ε := neg_pos.mpr hε
  have hcoef : 0 ≤ D * P * (-ε) := by positivity
  linarith [mul_le_mul_of_nonneg_left hsq hcoef]

end SingleSliceModel

/-! ### Transformation of Reservations into Daily Utilization -/

section DailyUtilization

/-- Indicator predicate for a pricing slice `(i, j, k) : PricingIdx N M L` being on-rent on
pickup day `t : Fin (N + 1)`: `i ≤ t`, `j ≤ t - i`, and `t - i ≤ k`. -/
def isUtilActive {N M L : ℕ} (t : Fin (N + 1)) (idx : PricingIdx N M L) : Prop :=
  idx.1.1 ≤ t.1 ∧ idx.2.1.1 ≤ t.1 - idx.1.1 ∧ t.1 - idx.1.1 ≤ idx.2.2.1

lemma isUtilActive_def {N M L : ℕ} (t : Fin (N + 1)) (idx : PricingIdx N M L) :
    isUtilActive t idx =
      (idx.1.1 ≤ t.1 ∧ idx.2.1.1 ≤ t.1 - idx.1.1 ∧ t.1 - idx.1.1 ≤ idx.2.2.1) := rfl

@[simp, grind =] lemma isUtilActive_iff {N M L : ℕ} (t : Fin (N + 1))
    (i : Fin (N + 1)) (j : Fin (M + 1)) (k : Fin (L + 1)) :
    isUtilActive t (i, j, k) ↔ i.1 ≤ t.1 ∧ j.1 ≤ t.1 - i.1 ∧ t.1 - i.1 ≤ k.1 := Iff.rfl

instance {N M L : ℕ} (t : Fin (N + 1)) (idx : PricingIdx N M L) :
    Decidable (isUtilActive t idx) :=
  inferInstanceAs
    (Decidable (idx.1.1 ≤ t.1 ∧ idx.2.1.1 ≤ t.1 - idx.1.1 ∧ t.1 - idx.1.1 ≤ idx.2.2.1))

/-- Daily fleet utilization `u_t` on day `t : Fin (N + 1)`, defined as `(1 / F_t)` times the sum
of realized demands `D_{ijk} (1 - ε_{jk} (1 - ΔP_{ijk}))` over all active slices `(i, j, k)` with
`i ≤ t`, `j ≤ t - i`, and `t - i ≤ k`. -/
noncomputable def dailyUtilization {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (ΔP : PricingIdx N M L → ℝ) (t : Fin (N + 1)) : ℝ :=
  (1 / F t) * ∑ i : Fin (N + 1), ∑ j : Fin (M + 1), ∑ k : Fin (L + 1),
    if i.1 ≤ t.1 ∧ j.1 ≤ t.1 - i.1 ∧ t.1 - i.1 ≤ k.1 then
      D (i, j, k) * (1 - ε (j, k) * (1 - ΔP (i, j, k)))
    else 0

lemma dailyUtilization_def {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (ΔP : PricingIdx N M L → ℝ) (t : Fin (N + 1)) :
    dailyUtilization F D ε ΔP t =
      (1 / F t) * ∑ i : Fin (N + 1), ∑ j : Fin (M + 1), ∑ k : Fin (L + 1),
        if i.1 ≤ t.1 ∧ j.1 ≤ t.1 - i.1 ∧ t.1 - i.1 ≤ k.1 then
          D (i, j, k) * (1 - ε (j, k) * (1 - ΔP (i, j, k)))
        else 0 := rfl

/-- When baseline demand `D` is identically zero, `dailyUtilization` vanishes. -/
@[simp, grind =] theorem dailyUtilization_zero_demand {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (ε : Fin (M + 1) × Fin (L + 1) → ℝ) (ΔP : PricingIdx N M L → ℝ)
    (t : Fin (N + 1)) :
    dailyUtilization F 0 ε ΔP t = 0 := by simp [dailyUtilization_def]

/-- Single-sum representation of `dailyUtilization` over `idx : PricingIdx N M L`. -/
theorem dailyUtilization_eq_sum_pricingIdx {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (ΔP : PricingIdx N M L → ℝ) (t : Fin (N + 1)) :
    dailyUtilization F D ε ΔP t =
      (1 / F t) * ∑ idx : PricingIdx N M L,
        if isUtilActive t idx then
          linearElasticityDemand (D idx) (ε (idx.2.1, idx.2.2)) (ΔP idx)
        else 0 := by
  rw [dailyUtilization_def]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  rfl

private lemma sum_fin_succ_eq_sum_Icc {n : ℕ} (f : Fin (n + 1) → ℝ) :
    (∑ x : Fin (n + 1), f x) =
      ∑ x ∈ Finset.Icc 0 n, if hx : x ≤ n then f ⟨x, Nat.lt_succ_of_le hx⟩ else 0 := by
  let g : ℕ → ℝ := fun x ↦ if hx : x ≤ n then f ⟨x, Nat.lt_succ_of_le hx⟩ else 0
  have h1 : (∑ x : Fin (n + 1), f x) = ∑ x : Fin (n + 1), g x.1 :=
    Finset.sum_congr rfl fun x _ ↦ by
      have hx : x.1 ≤ n := Nat.le_of_lt_succ x.isLt
      dsimp only [g]
      split_ifs
      rfl
  rw [h1, Fin.sum_univ_eq_sum_range g]
  have hr : Finset.range (n + 1) = Finset.Icc 0 n := by ext x; simp
  rw [hr]

private lemma sum_Icc_subset_zero {a₁ b₁ a₂ b₂ : ℕ} (hsub : Finset.Icc a₁ b₁ ⊆ Finset.Icc a₂ b₂)
    (f : ℕ → ℝ) (hzero : ∀ x ∈ Finset.Icc a₂ b₂, x ∉ Finset.Icc a₁ b₁ → f x = 0) :
    (∑ x ∈ Finset.Icc a₂ b₂, f x) = ∑ x ∈ Finset.Icc a₁ b₁, f x := by
  rw [← Finset.sum_sdiff hsub]
  have hs : (∑ x ∈ Finset.Icc a₂ b₂ \ Finset.Icc a₁ b₁, f x) = 0 :=
    Finset.sum_eq_zero fun x hx ↦
      hzero x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2
  rw [hs, zero_add]

/-- Equivalence between `dailyUtilization` and the nested `Finset.Icc` sum over
`i ∈ Finset.Icc 0 t.1`, `j ∈ Finset.Icc 0 (t.1 - i)`, and `k ∈ Finset.Icc (t.1 - i) L`
whenever `t.1 ≤ M`. -/
theorem dailyUtilization_eq_sum_Icc {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (ΔP : PricingIdx N M L → ℝ) (t : Fin (N + 1)) (htM : t.1 ≤ M) :
    dailyUtilization F D ε ΔP t =
      (1 / F t) * ∑ i ∈ Finset.Icc 0 t.1,
        ∑ j ∈ Finset.Icc 0 (t.1 - i),
          ∑ k ∈ Finset.Icc (t.1 - i) L,
            if h : i ≤ N ∧ j ≤ M ∧ k ≤ L then
              linearElasticityDemand
                (D (⟨i, Nat.lt_succ_of_le h.1⟩,
                    ⟨j, Nat.lt_succ_of_le h.2.1⟩,
                    ⟨k, Nat.lt_succ_of_le h.2.2⟩))
                (ε (⟨j, Nat.lt_succ_of_le h.2.1⟩, ⟨k, Nat.lt_succ_of_le h.2.2⟩))
                (ΔP (⟨i, Nat.lt_succ_of_le h.1⟩,
                     ⟨j, Nat.lt_succ_of_le h.2.1⟩,
                     ⟨k, Nat.lt_succ_of_le h.2.2⟩))
            else 0 := by
  rw [dailyUtilization_def]
  congr 1
  have htN : t.1 ≤ N := Nat.le_of_lt_succ t.isLt
  rw [sum_fin_succ_eq_sum_Icc]
  rw [sum_Icc_subset_zero (Finset.Icc_subset_Icc_right htN)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hit : i ≤ t.1 := (Finset.mem_Icc.mp hi).2
    have hiN : i ≤ N := hit.trans htN
    split_ifs
    rw [sum_fin_succ_eq_sum_Icc]
    rw [sum_Icc_subset_zero (Finset.Icc_subset_Icc_right ((Nat.sub_le t.1 i).trans htM))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjti : j ≤ t.1 - i := (Finset.mem_Icc.mp hj).2
      have hjM : j ≤ M := hjti.trans ((Nat.sub_le t.1 i).trans htM)
      split_ifs
      rw [sum_fin_succ_eq_sum_Icc]
      rw [sum_Icc_subset_zero (Finset.Icc_subset_Icc_left (Nat.zero_le _))]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have htik : t.1 - i ≤ k := (Finset.mem_Icc.mp hk).1
        have hkL : k ≤ L := (Finset.mem_Icc.mp hk).2
        have hcond : (⟨i, Nat.lt_succ_of_le hiN⟩ : Fin (N + 1)).1 ≤ t.1 ∧
            (⟨j, Nat.lt_succ_of_le hjM⟩ : Fin (M + 1)).1 ≤
              t.1 - (⟨i, Nat.lt_succ_of_le hiN⟩ : Fin (N + 1)).1 ∧
            t.1 - (⟨i, Nat.lt_succ_of_le hiN⟩ : Fin (N + 1)).1 ≤
              (⟨k, Nat.lt_succ_of_le hkL⟩ : Fin (L + 1)).1 := ⟨hit, hjti, htik⟩
        have hbounds : i ≤ N ∧ j ≤ M ∧ k ≤ L := ⟨hiN, hjM, hkL⟩
        split_ifs
        rfl
      · intro k hk hknot
        simp only [Finset.mem_Icc, not_and, not_le] at hk hknot
        split_ifs with hkL' h1
        · exact absurd hk.2 (not_le_of_gt (hknot h1.2.2))
        · rfl
        · rfl
    · intro j hj hjnot
      simp only [Finset.mem_Icc, not_and, not_le] at hj hjnot
      split_ifs with hjM'
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        split_ifs with h1
        · exact absurd h1.2.1 (not_le_of_gt (hjnot hj.1))
        · rfl
      · exact absurd hj.2 hjM'
  · intro i hi hinot
    simp only [Finset.mem_Icc, not_and, not_le] at hi hinot
    split_ifs with hiN'
    · refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with h1
      · exact absurd h1.1 (not_le_of_gt (hinot hi.1))
      · rfl
    · exact absurd hi.2 hiN'

/-- Linear part of `dailyUtilization` with respect to price multipliers `ΔP`. -/
noncomputable def dailyUtilizationLinearMap {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (t : Fin (N + 1)) : (PricingIdx N M L → ℝ) →ₗ[ℝ] ℝ where
  toFun v := (1 / F t) * ∑ idx : PricingIdx N M L,
    if isUtilActive t idx then D idx * ε (idx.2.1, idx.2.2) * v idx else 0
  map_add' u v := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    split_ifs <;> simp [mul_add]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun idx _ ↦ by split_ifs <;> ring

lemma dailyUtilizationLinearMap_def {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (t : Fin (N + 1)) :
    dailyUtilizationLinearMap F D ε t =
      { toFun := fun v ↦ (1 / F t) * ∑ idx : PricingIdx N M L,
          if isUtilActive t idx then D idx * ε (idx.2.1, idx.2.2) * v idx else 0
        map_add' := (dailyUtilizationLinearMap F D ε t).map_add'
        map_smul' := (dailyUtilizationLinearMap F D ε t).map_smul' } := rfl

@[simp, grind =] lemma dailyUtilizationLinearMap_apply {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (t : Fin (N + 1)) (v : PricingIdx N M L → ℝ) :
    dailyUtilizationLinearMap F D ε t v =
      (1 / F t) * ∑ idx : PricingIdx N M L,
        if isUtilActive t idx then D idx * ε (idx.2.1, idx.2.2) * v idx else 0 := rfl

private lemma dailyUtilization_eq_linear_add_const {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (ΔP : PricingIdx N M L → ℝ) (t : Fin (N + 1)) :
    dailyUtilization F D ε ΔP t =
      dailyUtilizationLinearMap F D ε t ΔP +
        (1 / F t) * ∑ idx : PricingIdx N M L,
          if isUtilActive t idx then D idx * (1 - ε (idx.2.1, idx.2.2)) else 0 := by
  rw [dailyUtilization_eq_sum_pricingIdx, dailyUtilizationLinearMap_apply,
    ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  split_ifs
  · rw [linearElasticityDemand_def]; ring
  · ring

/-- Continuity of `dailyUtilization` with respect to the price multiplier vector `ΔP`. -/
theorem continuous_dailyUtilization {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (t : Fin (N + 1)) :
    Continuous (fun ΔP : PricingIdx N M L → ℝ ↦ dailyUtilization F D ε ΔP t) := by
  have hfun : (fun ΔP : PricingIdx N M L → ℝ ↦ dailyUtilization F D ε ΔP t) =
      fun ΔP ↦ (1 / F t) * ∑ idx : PricingIdx N M L,
        if isUtilActive t idx then
          linearElasticityDemand (D idx) (ε (idx.2.1, idx.2.2)) (ΔP idx)
        else 0 :=
    funext fun ΔP ↦ dailyUtilization_eq_sum_pricingIdx F D ε ΔP t
  rw [hfun]
  refine continuous_const.mul (continuous_finsetSum _ fun idx _ ↦ ?_)
  by_cases hact : isUtilActive t idx
  · have hbranch : (fun ΔP : PricingIdx N M L → ℝ ↦
        if isUtilActive t idx then
          linearElasticityDemand (D idx) (ε (idx.2.1, idx.2.2)) (ΔP idx)
        else 0) =
        fun ΔP ↦ D idx * (1 - ε (idx.2.1, idx.2.2) * (1 - ΔP idx)) :=
      funext fun ΔP ↦ by split_ifs; rfl
    rw [hbranch]
    exact continuous_const.mul
      (continuous_const.sub (continuous_const.mul (continuous_const.sub (continuous_apply idx))))
  · have hbranch : (fun ΔP : PricingIdx N M L → ℝ ↦
        if isUtilActive t idx then
          linearElasticityDemand (D idx) (ε (idx.2.1, idx.2.2)) (ΔP idx)
        else 0) = fun _ ↦ 0 :=
      funext fun ΔP ↦ by split_ifs; rfl
    rw [hbranch]
    exact continuous_const

/-- Daily utilization as a continuous affine map `(PricingIdx N M L → ℝ) →ᴬ[ℝ] ℝ` of the price
multiplier vector `ΔP`. -/
noncomputable def dailyUtilizationAffineMap {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (t : Fin (N + 1)) : (PricingIdx N M L → ℝ) →ᴬ[ℝ] ℝ where
  toFun ΔP := dailyUtilization F D ε ΔP t
  linear := dailyUtilizationLinearMap F D ε t
  map_vadd' ΔP v := by
    simp only [vadd_eq_add]
    rw [dailyUtilization_eq_linear_add_const, dailyUtilization_eq_linear_add_const, map_add]
    ring
  cont := continuous_dailyUtilization F D ε t

lemma dailyUtilizationAffineMap_def {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (t : Fin (N + 1)) :
    dailyUtilizationAffineMap F D ε t =
      { toFun := fun ΔP ↦ dailyUtilization F D ε ΔP t
        linear := dailyUtilizationLinearMap F D ε t
        map_vadd' := (dailyUtilizationAffineMap F D ε t).map_vadd'
        cont := continuous_dailyUtilization F D ε t } := rfl

@[simp, grind =] lemma dailyUtilizationAffineMap_apply {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (t : Fin (N + 1)) (ΔP : PricingIdx N M L → ℝ) :
    dailyUtilizationAffineMap F D ε t ΔP = dailyUtilization F D ε ΔP t := rfl

/-- Coordinatewise antitonicity of `dailyUtilization` in `ΔP`: raising price multipliers
`ΔP₁ ≤ ΔP₂` under nonpositive elasticities `ε ≤ 0`, nonnegative baseline demands `D ≥ 0`,
and positive fleet `F t > 0` decreases daily utilization. -/
theorem antitone_dailyUtilization {N M L : ℕ} {F : Fin (N + 1) → ℝ}
    {D : PricingIdx N M L → ℝ} {ε : Fin (M + 1) × Fin (L + 1) → ℝ}
    {t : Fin (N + 1)} (hF : 0 < F t) (hD : ∀ idx, 0 ≤ D idx) (hε : ∀ jk, ε jk ≤ 0) :
    Antitone (fun ΔP : PricingIdx N M L → ℝ ↦ dailyUtilization F D ε ΔP t) := by
  intro ΔP₁ ΔP₂ hle
  dsimp only
  rw [dailyUtilization_eq_sum_pricingIdx, dailyUtilization_eq_sum_pricingIdx]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun idx _ ↦ ?_) (one_div_nonneg.mpr hF.le)
  split_ifs
  · rw [linearElasticityDemand_def, linearElasticityDemand_def]
    have hdiff : D idx * (1 - ε (idx.2.1, idx.2.2) * (1 - ΔP₁ idx)) -
        D idx * (1 - ε (idx.2.1, idx.2.2) * (1 - ΔP₂ idx)) =
        D idx * (-ε (idx.2.1, idx.2.2)) * (ΔP₂ idx - ΔP₁ idx) := by ring
    have hnonneg : 0 ≤ D idx * (-ε (idx.2.1, idx.2.2)) * (ΔP₂ idx - ΔP₁ idx) :=
      mul_nonneg (mul_nonneg (hD idx) (neg_nonneg.mpr (hε _))) (sub_nonneg.mpr (hle idx))
    linarith
  · exact le_rfl

/-- Order-dual monotonicity of `dailyUtilization` with respect to `(PricingIdx N M L → ℝ)ᵒᵈ`. -/
theorem monotone_dailyUtilization_dual {N M L : ℕ} {F : Fin (N + 1) → ℝ}
    {D : PricingIdx N M L → ℝ} {ε : Fin (M + 1) × Fin (L + 1) → ℝ}
    {t : Fin (N + 1)} (hF : 0 < F t) (hD : ∀ idx, 0 ≤ D idx) (hε : ∀ jk, ε jk ≤ 0) :
    Monotone (fun ΔP : (PricingIdx N M L → ℝ)ᵒᵈ ↦
      dailyUtilization F D ε (OrderDual.ofDual ΔP) t) :=
  fun _ _ hle ↦ antitone_dailyUtilization hF hD hε hle

/-- Daily utilization band `{ΔP | a * u₀ ≤ dailyUtilization F D ε ΔP t ∧
dailyUtilization F D ε ΔP t ≤ b * u₀}` on pickup day `t`. -/
def utilizationBand {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (t : Fin (N + 1)) (a b u₀ : ℝ) : Set (PricingIdx N M L → ℝ) :=
  {ΔP | a * u₀ ≤ dailyUtilization F D ε ΔP t ∧ dailyUtilization F D ε ΔP t ≤ b * u₀}

lemma utilizationBand_def {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (t : Fin (N + 1)) (a b u₀ : ℝ) :
    utilizationBand F D ε t a b u₀ =
      {ΔP | a * u₀ ≤ dailyUtilization F D ε ΔP t ∧
        dailyUtilization F D ε ΔP t ≤ b * u₀} := rfl

@[simp, grind =] lemma mem_utilizationBand_iff {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (t : Fin (N + 1)) (a b u₀ : ℝ) (ΔP : PricingIdx N M L → ℝ) :
    ΔP ∈ utilizationBand F D ε t a b u₀ ↔
      a * u₀ ≤ dailyUtilization F D ε ΔP t ∧ dailyUtilization F D ε ΔP t ≤ b * u₀ :=
  Iff.rfl

private lemma affineMap_apply_combo {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ᵃ[ℝ] ℝ) (x y : E) {w₁ w₂ : ℝ} (hsum : w₁ + w₂ = 1) :
    f (w₁ • x + w₂ • y) = w₁ * f x + w₂ * f y := by
  have hw₂ : w₂ = 1 - w₁ := by linarith
  subst hw₂
  have hpt : w₁ • x + (1 - w₁) • y = (w₁ • (x -ᵥ y)) +ᵥ y := by
    simp only [vsub_eq_sub, vadd_eq_add, smul_sub, sub_smul, one_smul]; abel
  rw [hpt, f.map_vadd, map_smul, f.linear_apply_vsub]
  simp only [vsub_eq_sub, vadd_eq_add, smul_eq_mul]; ring

/-- Every utilization band `utilizationBand F D ε t a b u₀` is convex. -/
theorem convex_utilizationBand {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (t : Fin (N + 1)) (a b u₀ : ℝ) :
    Convex ℝ (utilizationBand F D ε t a b u₀) := by
  intro ΔP₁ h₁ ΔP₂ h₂ w₁ w₂ hw₁ hw₂ hsum
  rw [mem_utilizationBand_iff] at h₁ h₂ ⊢
  have haff : dailyUtilization F D ε (w₁ • ΔP₁ + w₂ • ΔP₂) t =
      w₁ * dailyUtilization F D ε ΔP₁ t + w₂ * dailyUtilization F D ε ΔP₂ t :=
    affineMap_apply_combo (dailyUtilizationAffineMap F D ε t).toAffineMap ΔP₁ ΔP₂ hsum
  rw [haff]
  refine ⟨?_, ?_⟩
  · calc a * u₀ = w₁ * (a * u₀) + w₂ * (a * u₀) := by rw [← add_mul, hsum, one_mul]
      _ ≤ w₁ * dailyUtilization F D ε ΔP₁ t + w₂ * dailyUtilization F D ε ΔP₂ t :=
          add_le_add (mul_le_mul_of_nonneg_left h₁.1 hw₁) (mul_le_mul_of_nonneg_left h₂.1 hw₂)
  · calc w₁ * dailyUtilization F D ε ΔP₁ t + w₂ * dailyUtilization F D ε ΔP₂ t
        ≤ w₁ * (b * u₀) + w₂ * (b * u₀) :=
          add_le_add (mul_le_mul_of_nonneg_left h₁.2 hw₁) (mul_le_mul_of_nonneg_left h₂.2 hw₂)
      _ = b * u₀ := by rw [← add_mul, hsum, one_mul]

/-- Every utilization band `utilizationBand F D ε t a b u₀` is closed. -/
theorem isClosed_utilizationBand {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (t : Fin (N + 1)) (a b u₀ : ℝ) :
    IsClosed (utilizationBand F D ε t a b u₀) := by
  have heq : utilizationBand F D ε t a b u₀ =
      {ΔP | a * u₀ ≤ dailyUtilization F D ε ΔP t} ∩
        {ΔP | dailyUtilization F D ε ΔP t ≤ b * u₀} := by ext ΔP; rfl
  rw [heq]
  exact (isClosed_le continuous_const (continuous_dailyUtilization F D ε t)).inter
    (isClosed_le (continuous_dailyUtilization F D ε t) continuous_const)

end DailyUtilization

/-! ### Multi-Index Quadratic Optimization Problem and QP Reduction -/

section MultiIndexQP

/-- Total margin objective across all `(i, j, k) : PricingIdx N M L`:
`∑ idx, D idx * (P idx * ((1 - ε (idx.2.1, idx.2.2)) * ΔP idx +
ε (idx.2.1, idx.2.2) * ΔP idx ^ 2) - C idx)`. -/
def multiIndexTotalMargin {N M L : ℕ} (D P C : PricingIdx N M L → ℝ)
    (ε : Fin (M + 1) × Fin (L + 1) → ℝ) (ΔP : PricingIdx N M L → ℝ) : ℝ :=
  ∑ idx : PricingIdx N M L,
    D idx * (P idx * ((1 - ε (idx.2.1, idx.2.2)) * ΔP idx +
      ε (idx.2.1, idx.2.2) * ΔP idx ^ 2) - C idx)

lemma multiIndexTotalMargin_def {N M L : ℕ} (D P C : PricingIdx N M L → ℝ)
    (ε : Fin (M + 1) × Fin (L + 1) → ℝ) (ΔP : PricingIdx N M L → ℝ) :
    multiIndexTotalMargin D P C ε ΔP =
      ∑ idx : PricingIdx N M L,
        D idx * (P idx * ((1 - ε (idx.2.1, idx.2.2)) * ΔP idx +
          ε (idx.2.1, idx.2.2) * ΔP idx ^ 2) - C idx) := rfl

/-- When baseline demand `D` is zero, `multiIndexTotalMargin` vanishes. -/
@[simp, grind =] theorem multiIndexTotalMargin_zero_demand {N M L : ℕ}
    (P C : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (ΔP : PricingIdx N M L → ℝ) :
    multiIndexTotalMargin 0 P C ε ΔP = 0 := by simp [multiIndexTotalMargin_def]

/-- Decomposition of `multiIndexTotalMargin` as the sum of single-slice margins
`linearElasticityMargin`. -/
theorem multiIndexTotalMargin_eq_sum_slice {N M L : ℕ}
    (D P C : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (ΔP : PricingIdx N M L → ℝ) :
    multiIndexTotalMargin D P C ε ΔP =
      ∑ idx : PricingIdx N M L,
        linearElasticityMargin (D idx) (P idx) (C idx)
          (ε (idx.2.1, idx.2.2)) (ΔP idx) := by
  rw [multiIndexTotalMargin_def]
  exact Finset.sum_congr rfl fun idx _ ↦
    (linearElasticityMargin_eq_quadratic (D idx) (P idx) (C idx)
      (ε (idx.2.1, idx.2.2)) (ΔP idx)).symm

/-- Diagonal Hessian matrix `H` of the negated multi-index total margin `-multiIndexTotalMargin`
with diagonal entries `-2 * D idx * P idx * ε (idx.2.1, idx.2.2)`. -/
def pricingHessian {N M L : ℕ} (D P : PricingIdx N M L → ℝ)
    (ε : Fin (M + 1) × Fin (L + 1) → ℝ) :
    Matrix (PricingIdx N M L) (PricingIdx N M L) ℝ :=
  Matrix.diagonal fun idx ↦ -2 * D idx * P idx * ε (idx.2.1, idx.2.2)

lemma pricingHessian_def {N M L : ℕ} (D P : PricingIdx N M L → ℝ)
    (ε : Fin (M + 1) × Fin (L + 1) → ℝ) :
    pricingHessian D P ε =
      Matrix.diagonal fun idx ↦ -2 * D idx * P idx * ε (idx.2.1, idx.2.2) := rfl

@[simp, grind =] lemma pricingHessian_apply {N M L : ℕ} (D P : PricingIdx N M L → ℝ)
    (ε : Fin (M + 1) × Fin (L + 1) → ℝ) (idx₁ idx₂ : PricingIdx N M L) :
    pricingHessian D P ε idx₁ idx₂ =
      if idx₁ = idx₂ then -2 * D idx₁ * P idx₁ * ε (idx₁.2.1, idx₁.2.2) else 0 := by
  simp [pricingHessian_def, Matrix.diagonal_apply]

/-- Linear gradient vector `g` of the negated multi-index total margin `-multiIndexTotalMargin`
with entries `-D idx * P idx * (1 - ε (idx.2.1, idx.2.2))`. -/
def pricingGrad {N M L : ℕ} (D P : PricingIdx N M L → ℝ)
    (ε : Fin (M + 1) × Fin (L + 1) → ℝ) : PricingIdx N M L → ℝ :=
  fun idx ↦ -D idx * P idx * (1 - ε (idx.2.1, idx.2.2))

lemma pricingGrad_def {N M L : ℕ} (D P : PricingIdx N M L → ℝ)
    (ε : Fin (M + 1) × Fin (L + 1) → ℝ) :
    pricingGrad D P ε = fun idx ↦ -D idx * P idx * (1 - ε (idx.2.1, idx.2.2)) := rfl

@[simp, grind =] lemma pricingGrad_apply {N M L : ℕ} (D P : PricingIdx N M L → ℝ)
    (ε : Fin (M + 1) × Fin (L + 1) → ℝ) (idx : PricingIdx N M L) :
    pricingGrad D P ε idx = -D idx * P idx * (1 - ε (idx.2.1, idx.2.2)) := rfl

/-- Exact algebraic reduction of `multiIndexTotalMargin` to `Optimization.qpObj`:
`multiIndexTotalMargin D P C ε ΔP = -(∑ idx, D idx * C idx) -
Optimization.qpObj (pricingHessian D P ε) (pricingGrad D P ε) ΔP`. -/
theorem multiIndexTotalMargin_eq_sub_qpObj {N M L : ℕ}
    (D P C : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (ΔP : PricingIdx N M L → ℝ) :
    multiIndexTotalMargin D P C ε ΔP =
      -(∑ idx : PricingIdx N M L, D idx * C idx) -
        Optimization.qpObj (pricingHessian D P ε) (pricingGrad D P ε) ΔP := by
  rw [multiIndexTotalMargin_def, Optimization.qpObj_def]
  simp only [dotProduct, pricingGrad_apply, pricingHessian_def, Matrix.mulVec_diagonal]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun idx _ ↦ by ring

/-- Positive definiteness of `pricingHessian D P ε` when all baseline demands `D idx` and base
prices `P idx` are strictly positive and all price elasticities `ε jk` are strictly negative. -/
theorem pricingHessian_posDef {N M L : ℕ}
    {D P : PricingIdx N M L → ℝ} {ε : Fin (M + 1) × Fin (L + 1) → ℝ}
    (hD : ∀ idx, 0 < D idx) (hP : ∀ idx, 0 < P idx) (hε : ∀ jk, ε jk < 0) :
    (pricingHessian D P ε).PosDef := by
  refine Matrix.PosDef.diagonal fun idx ↦ ?_
  have hDi : 0 < D idx := hD idx
  have hPi : 0 < P idx := hP idx
  have hnegε : 0 < -ε (idx.2.1, idx.2.2) := neg_pos.mpr (hε _)
  have hpos : 0 < 2 * D idx * P idx * (-ε (idx.2.1, idx.2.2)) := by positivity
  linarith

/-- Closed-form coordinate evaluation of the unconstrained QP minimizer
`Optimization.qpUnconstrainedMin (pricingHessian D P ε) (pricingGrad D P ε)`: for `D > 0`,
`P > 0`, and `ε < 0`, coordinate `idx` equals
`unconstrainedOptMultiplier (ε (idx.2.1, idx.2.2))`. -/
theorem qpUnconstrainedMin_pricing_apply {N M L : ℕ}
    {D P : PricingIdx N M L → ℝ} {ε : Fin (M + 1) × Fin (L + 1) → ℝ}
    (hD : ∀ idx, 0 < D idx) (hP : ∀ idx, 0 < P idx) (hε : ∀ jk, ε jk < 0)
    (idx : PricingIdx N M L) :
    Optimization.qpUnconstrainedMin (pricingHessian D P ε) (pricingGrad D P ε) idx =
      unconstrainedOptMultiplier (ε (idx.2.1, idx.2.2)) := by
  let pStar : PricingIdx N M L → ℝ := fun j ↦ unconstrainedOptMultiplier (ε (j.2.1, j.2.2))
  have hH : (pricingHessian D P ε).PosDef := pricingHessian_posDef hD hP hε
  have hstat : pricingHessian D P ε *ᵥ pStar = -pricingGrad D P ε := by
    ext j
    simp only [pricingHessian_def, Matrix.mulVec_diagonal, Pi.neg_apply, pricingGrad_apply,
      pStar, unconstrainedOptMultiplier_def]
    have hεj : ε (j.2.1, j.2.2) ≠ 0 := (hε _).ne
    field_simp
    ring
  have hmul := congrArg ((pricingHessian D P ε)⁻¹ *ᵥ ·) hstat
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit),
    one_mulVec, mulVec_neg] at hmul
  exact congr_fun hmul.symm idx

/-- Full-index feasibility predicate: utilization band `a * u₀ ≤ dailyUtilization F D ε ΔP t.succ
≤ b * u₀` for every `t : Fin N` and price-multiplier box `δMin ≤ ΔP idx ≤ δMax` for every
`idx : PricingIdx N M L`. -/
def IsPricingFeasibleFull {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (a b u₀ δMin δMax : ℝ) (ΔP : PricingIdx N M L → ℝ) : Prop :=
  (∀ t : Fin N,
    a * u₀ ≤ dailyUtilization F D ε ΔP t.succ ∧
      dailyUtilization F D ε ΔP t.succ ≤ b * u₀) ∧
    ∀ idx : PricingIdx N M L, δMin ≤ ΔP idx ∧ ΔP idx ≤ δMax

lemma isPricingFeasibleFull_def {N M L : ℕ} (F : Fin (N + 1) → ℝ) (D : PricingIdx N M L → ℝ)
    (ε : Fin (M + 1) × Fin (L + 1) → ℝ) (a b u₀ δMin δMax : ℝ) (ΔP : PricingIdx N M L → ℝ) :
    IsPricingFeasibleFull F D ε a b u₀ δMin δMax ΔP =
      ((∀ t : Fin N, a * u₀ ≤ dailyUtilization F D ε ΔP t.succ ∧
          dailyUtilization F D ε ΔP t.succ ≤ b * u₀) ∧
        ∀ idx : PricingIdx N M L, δMin ≤ ΔP idx ∧ ΔP idx ≤ δMax) := rfl

@[simp, grind =] lemma isPricingFeasibleFull_iff {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (a b u₀ δMin δMax : ℝ) (ΔP : PricingIdx N M L → ℝ) :
    IsPricingFeasibleFull F D ε a b u₀ δMin δMax ΔP ↔
      (∀ t : Fin N, a * u₀ ≤ dailyUtilization F D ε ΔP t.succ ∧
          dailyUtilization F D ε ΔP t.succ ≤ b * u₀) ∧
        ∀ idx : PricingIdx N M L, δMin ≤ ΔP idx ∧ ΔP idx ≤ δMax := Iff.rfl

/-- Interior-box feasibility predicate: utilization band `a * u₀ ≤ dailyUtilization F D ε ΔP t.succ
≤ b * u₀` for every `t : Fin N` and box constraints `δMin ≤ ΔP (i.succ, j.succ, k.succ) ≤ δMax`
for every `(i, j, k) : InteriorPricingIdx N M L` (`1 ≤ i ≤ N`, `1 ≤ j ≤ M`, `1 ≤ k ≤ L`). -/
def IsPricingFeasibleInteriorBox {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (a b u₀ δMin δMax : ℝ) (ΔP : PricingIdx N M L → ℝ) : Prop :=
  (∀ t : Fin N,
    a * u₀ ≤ dailyUtilization F D ε ΔP t.succ ∧
      dailyUtilization F D ε ΔP t.succ ≤ b * u₀) ∧
    ∀ idx : InteriorPricingIdx N M L,
      δMin ≤ ΔP (interiorToPricingIdx idx) ∧ ΔP (interiorToPricingIdx idx) ≤ δMax

lemma isPricingFeasibleInteriorBox_def {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (a b u₀ δMin δMax : ℝ) (ΔP : PricingIdx N M L → ℝ) :
    IsPricingFeasibleInteriorBox F D ε a b u₀ δMin δMax ΔP =
      ((∀ t : Fin N, a * u₀ ≤ dailyUtilization F D ε ΔP t.succ ∧
          dailyUtilization F D ε ΔP t.succ ≤ b * u₀) ∧
        ∀ idx : InteriorPricingIdx N M L,
          δMin ≤ ΔP (interiorToPricingIdx idx) ∧
            ΔP (interiorToPricingIdx idx) ≤ δMax) := rfl

@[simp, grind =] lemma isPricingFeasibleInteriorBox_iff {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (a b u₀ δMin δMax : ℝ) (ΔP : PricingIdx N M L → ℝ) :
    IsPricingFeasibleInteriorBox F D ε a b u₀ δMin δMax ΔP ↔
      (∀ t : Fin N, a * u₀ ≤ dailyUtilization F D ε ΔP t.succ ∧
          dailyUtilization F D ε ΔP t.succ ≤ b * u₀) ∧
        ∀ idx : InteriorPricingIdx N M L,
          δMin ≤ ΔP (interiorToPricingIdx idx) ∧
            ΔP (interiorToPricingIdx idx) ≤ δMax := Iff.rfl

/-- Full-index feasibility implies interior-box feasibility. -/
theorem IsPricingFeasibleFull.interiorBox {N M L : ℕ} {F : Fin (N + 1) → ℝ}
    {D : PricingIdx N M L → ℝ} {ε : Fin (M + 1) × Fin (L + 1) → ℝ}
    {a b u₀ δMin δMax : ℝ} {ΔP : PricingIdx N M L → ℝ}
    (h : IsPricingFeasibleFull F D ε a b u₀ δMin δMax ΔP) :
    IsPricingFeasibleInteriorBox F D ε a b u₀ δMin δMax ΔP :=
  ⟨h.1, fun idx ↦ h.2 (interiorToPricingIdx idx)⟩

/-- Global optimality predicate for the full-index dynamic pricing problem: `ΔP` satisfies
`IsPricingFeasibleFull` and maximizes `multiIndexTotalMargin D P C ε` over all full-feasible
policies. -/
def IsOptimalPricingFull {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D P C : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (a b u₀ δMin δMax : ℝ) (ΔP : PricingIdx N M L → ℝ) : Prop :=
  IsPricingFeasibleFull F D ε a b u₀ δMin δMax ΔP ∧
    ∀ ΔQ : PricingIdx N M L → ℝ, IsPricingFeasibleFull F D ε a b u₀ δMin δMax ΔQ →
      multiIndexTotalMargin D P C ε ΔQ ≤ multiIndexTotalMargin D P C ε ΔP

lemma isOptimalPricingFull_def {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D P C : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (a b u₀ δMin δMax : ℝ) (ΔP : PricingIdx N M L → ℝ) :
    IsOptimalPricingFull F D P C ε a b u₀ δMin δMax ΔP =
      (IsPricingFeasibleFull F D ε a b u₀ δMin δMax ΔP ∧
        ∀ ΔQ : PricingIdx N M L → ℝ, IsPricingFeasibleFull F D ε a b u₀ δMin δMax ΔQ →
          multiIndexTotalMargin D P C ε ΔQ ≤ multiIndexTotalMargin D P C ε ΔP) := rfl

@[simp, grind =] lemma isOptimalPricingFull_iff {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D P C : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (a b u₀ δMin δMax : ℝ) (ΔP : PricingIdx N M L → ℝ) :
    IsOptimalPricingFull F D P C ε a b u₀ δMin δMax ΔP ↔
      IsPricingFeasibleFull F D ε a b u₀ δMin δMax ΔP ∧
        ∀ ΔQ : PricingIdx N M L → ℝ, IsPricingFeasibleFull F D ε a b u₀ δMin δMax ΔQ →
          multiIndexTotalMargin D P C ε ΔQ ≤ multiIndexTotalMargin D P C ε ΔP := Iff.rfl

/-- Global optimality predicate for the interior-box dynamic pricing problem: `ΔP` satisfies
`IsPricingFeasibleInteriorBox` and maximizes `multiIndexTotalMargin D P C ε` over all
interior-box-feasible policies. -/
def IsOptimalPricingInteriorBox {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D P C : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (a b u₀ δMin δMax : ℝ) (ΔP : PricingIdx N M L → ℝ) : Prop :=
  IsPricingFeasibleInteriorBox F D ε a b u₀ δMin δMax ΔP ∧
    ∀ ΔQ : PricingIdx N M L → ℝ, IsPricingFeasibleInteriorBox F D ε a b u₀ δMin δMax ΔQ →
      multiIndexTotalMargin D P C ε ΔQ ≤ multiIndexTotalMargin D P C ε ΔP

lemma isOptimalPricingInteriorBox_def {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D P C : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (a b u₀ δMin δMax : ℝ) (ΔP : PricingIdx N M L → ℝ) :
    IsOptimalPricingInteriorBox F D P C ε a b u₀ δMin δMax ΔP =
      (IsPricingFeasibleInteriorBox F D ε a b u₀ δMin δMax ΔP ∧
        ∀ ΔQ : PricingIdx N M L → ℝ, IsPricingFeasibleInteriorBox F D ε a b u₀ δMin δMax ΔQ →
          multiIndexTotalMargin D P C ε ΔQ ≤ multiIndexTotalMargin D P C ε ΔP) := rfl

@[simp, grind =] lemma isOptimalPricingInteriorBox_iff {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D P C : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (a b u₀ δMin δMax : ℝ) (ΔP : PricingIdx N M L → ℝ) :
    IsOptimalPricingInteriorBox F D P C ε a b u₀ δMin δMax ΔP ↔
      IsPricingFeasibleInteriorBox F D ε a b u₀ δMin δMax ΔP ∧
        ∀ ΔQ : PricingIdx N M L → ℝ, IsPricingFeasibleInteriorBox F D ε a b u₀ δMin δMax ΔQ →
          multiIndexTotalMargin D P C ε ΔQ ≤ multiIndexTotalMargin D P C ε ΔP := Iff.rfl

/-- Constraint index type parametrized by pickup days `Fin N` (upper and lower utilization)
and box-constrained index type `β` (upper and lower multiplier bounds). -/
abbrev PricingConstraintIdx (N : ℕ) (β : Type*) : Type _ := (Fin N ⊕ Fin N) ⊕ (β ⊕ β)

/-- Constraint index type for the full-index pricing quadratic program. -/
abbrev PricingConstraintFullIdx (N M L : ℕ) : Type := PricingConstraintIdx N (PricingIdx N M L)

/-- Constraint index type for the interior-box pricing quadratic program. -/
abbrev PricingConstraintInteriorIdx (N M L : ℕ) : Type :=
  PricingConstraintIdx N (InteriorPricingIdx N M L)

/-- Parametric constraint matrix `A` for utilization band constraints on `Fin N` and box
constraints on `boxIdx : β → PricingIdx N M L`. -/
def pricingQPMatrixOn {N M L : ℕ} {β : Type*} [DecidableEq (PricingIdx N M L)]
    (boxIdx : β → PricingIdx N M L) (D : PricingIdx N M L → ℝ)
    (ε : Fin (M + 1) × Fin (L + 1) → ℝ) :
    Matrix (PricingConstraintIdx N β) (PricingIdx N M L) ℝ :=
  Matrix.of fun r j ↦ match r with
    | Sum.inl (Sum.inl t) => if isUtilActive t.succ j then D j * ε (j.2.1, j.2.2) else 0
    | Sum.inl (Sum.inr t) => if isUtilActive t.succ j then -(D j * ε (j.2.1, j.2.2)) else 0
    | Sum.inr (Sum.inl b) => if j = boxIdx b then 1 else 0
    | Sum.inr (Sum.inr b) => if j = boxIdx b then -1 else 0

lemma pricingQPMatrixOn_def {N M L : ℕ} {β : Type*} [DecidableEq (PricingIdx N M L)]
    (boxIdx : β → PricingIdx N M L) (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ) :
    pricingQPMatrixOn boxIdx D ε = Matrix.of fun r j ↦ match r with
      | Sum.inl (Sum.inl t) => if isUtilActive t.succ j then D j * ε (j.2.1, j.2.2) else 0
      | Sum.inl (Sum.inr t) => if isUtilActive t.succ j then -(D j * ε (j.2.1, j.2.2)) else 0
      | Sum.inr (Sum.inl b) => if j = boxIdx b then 1 else 0
      | Sum.inr (Sum.inr b) => if j = boxIdx b then -1 else 0 := rfl

@[simp, grind =] lemma pricingQPMatrixOn_inl_inl {N M L : ℕ} {β : Type*}
    [DecidableEq (PricingIdx N M L)] (boxIdx : β → PricingIdx N M L) (D : PricingIdx N M L → ℝ)
    (ε : Fin (M + 1) × Fin (L + 1) → ℝ) (t : Fin N) (j : PricingIdx N M L) :
    pricingQPMatrixOn boxIdx D ε (Sum.inl (Sum.inl t)) j =
      if isUtilActive t.succ j then D j * ε (j.2.1, j.2.2) else 0 := rfl

@[simp, grind =] lemma pricingQPMatrixOn_inl_inr {N M L : ℕ} {β : Type*}
    [DecidableEq (PricingIdx N M L)] (boxIdx : β → PricingIdx N M L) (D : PricingIdx N M L → ℝ)
    (ε : Fin (M + 1) × Fin (L + 1) → ℝ) (t : Fin N) (j : PricingIdx N M L) :
    pricingQPMatrixOn boxIdx D ε (Sum.inl (Sum.inr t)) j =
      if isUtilActive t.succ j then -(D j * ε (j.2.1, j.2.2)) else 0 := rfl

@[simp, grind =] lemma pricingQPMatrixOn_inr_inl {N M L : ℕ} {β : Type*}
    [DecidableEq (PricingIdx N M L)] (boxIdx : β → PricingIdx N M L) (D : PricingIdx N M L → ℝ)
    (ε : Fin (M + 1) × Fin (L + 1) → ℝ) (b : β) (j : PricingIdx N M L) :
    pricingQPMatrixOn boxIdx D ε (Sum.inr (Sum.inl b)) j = if j = boxIdx b then 1 else 0 := rfl

@[simp, grind =] lemma pricingQPMatrixOn_inr_inr {N M L : ℕ} {β : Type*}
    [DecidableEq (PricingIdx N M L)] (boxIdx : β → PricingIdx N M L) (D : PricingIdx N M L → ℝ)
    (ε : Fin (M + 1) × Fin (L + 1) → ℝ) (b : β) (j : PricingIdx N M L) :
    pricingQPMatrixOn boxIdx D ε (Sum.inr (Sum.inr b)) j = if j = boxIdx b then -1 else 0 := rfl

/-- Parametric right-hand side vector matching `pricingQPMatrixOn`. -/
def pricingQPRHSOn {N M L : ℕ} {β : Type*} (F : Fin (N + 1) → ℝ) (D : PricingIdx N M L → ℝ)
    (ε : Fin (M + 1) × Fin (L + 1) → ℝ) (a b u₀ δMin δMax : ℝ) :
    PricingConstraintIdx N β → ℝ
  | Sum.inl (Sum.inl t) =>
      F t.succ * (b * u₀) -
        ∑ j : PricingIdx N M L, if isUtilActive t.succ j then D j * (1 - ε (j.2.1, j.2.2)) else 0
  | Sum.inl (Sum.inr t) =>
      (∑ j : PricingIdx N M L,
        if isUtilActive t.succ j then D j * (1 - ε (j.2.1, j.2.2)) else 0) - F t.succ * (a * u₀)
  | Sum.inr (Sum.inl _) => δMax
  | Sum.inr (Sum.inr _) => -δMin

lemma pricingQPRHSOn_def {N M L : ℕ} {β : Type*} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ) (a b u₀ δMin δMax : ℝ) :
    pricingQPRHSOn (β := β) F D ε a b u₀ δMin δMax = fun r ↦ match r with
      | Sum.inl (Sum.inl t) =>
          F t.succ * (b * u₀) - ∑ j : PricingIdx N M L,
            if isUtilActive t.succ j then D j * (1 - ε (j.2.1, j.2.2)) else 0
      | Sum.inl (Sum.inr t) =>
          (∑ j : PricingIdx N M L,
            if isUtilActive t.succ j then D j * (1 - ε (j.2.1, j.2.2)) else 0) -
            F t.succ * (a * u₀)
      | Sum.inr (Sum.inl _) => δMax
      | Sum.inr (Sum.inr _) => -δMin := by
  ext r; rcases r with (t | t) | (idx | idx) <;> rfl

@[simp, grind =] lemma pricingQPRHSOn_inl_inl {N M L : ℕ} {β : Type*} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ) (a b u₀ δMin δMax : ℝ)
    (t : Fin N) :
    pricingQPRHSOn (β := β) F D ε a b u₀ δMin δMax (Sum.inl (Sum.inl t)) =
      F t.succ * (b * u₀) - ∑ j : PricingIdx N M L,
        if isUtilActive t.succ j then D j * (1 - ε (j.2.1, j.2.2)) else 0 := rfl

@[simp, grind =] lemma pricingQPRHSOn_inl_inr {N M L : ℕ} {β : Type*} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ) (a b u₀ δMin δMax : ℝ)
    (t : Fin N) :
    pricingQPRHSOn (β := β) F D ε a b u₀ δMin δMax (Sum.inl (Sum.inr t)) =
      (∑ j : PricingIdx N M L,
        if isUtilActive t.succ j then D j * (1 - ε (j.2.1, j.2.2)) else 0) -
        F t.succ * (a * u₀) := rfl

@[simp, grind =] lemma pricingQPRHSOn_inr_inl {N M L : ℕ} {β : Type*} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ) (a b u₀ δMin δMax : ℝ)
    (bIdx : β) :
    pricingQPRHSOn (β := β) F D ε a b u₀ δMin δMax (Sum.inr (Sum.inl bIdx)) = δMax := rfl

@[simp, grind =] lemma pricingQPRHSOn_inr_inr {N M L : ℕ} {β : Type*} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ) (a b u₀ δMin δMax : ℝ)
    (bIdx : β) :
    pricingQPRHSOn (β := β) F D ε a b u₀ δMin δMax (Sum.inr (Sum.inr bIdx)) = -δMin := rfl

/-- Constraint matrix for the full-index dynamic pricing QP. -/
def pricingQPMatrixFull {N M L : ℕ} (D : PricingIdx N M L → ℝ)
    (ε : Fin (M + 1) × Fin (L + 1) → ℝ) :
    Matrix (PricingConstraintFullIdx N M L) (PricingIdx N M L) ℝ :=
  pricingQPMatrixOn id D ε

lemma pricingQPMatrixFull_def {N M L : ℕ} (D : PricingIdx N M L → ℝ)
    (ε : Fin (M + 1) × Fin (L + 1) → ℝ) : pricingQPMatrixFull D ε = pricingQPMatrixOn id D ε := rfl

@[simp, grind =] lemma pricingQPMatrixFull_apply {N M L : ℕ} (D : PricingIdx N M L → ℝ)
    (ε : Fin (M + 1) × Fin (L + 1) → ℝ) (r : PricingConstraintFullIdx N M L)
    (j : PricingIdx N M L) :
    pricingQPMatrixFull D ε r j = pricingQPMatrixOn id D ε r j := rfl

/-- Right-hand side vector for the full-index dynamic pricing QP. -/
def pricingQPRHSFull {N M L : ℕ} (F : Fin (N + 1) → ℝ) (D : PricingIdx N M L → ℝ)
    (ε : Fin (M + 1) × Fin (L + 1) → ℝ) (a b u₀ δMin δMax : ℝ) :
    PricingConstraintFullIdx N M L → ℝ :=
  pricingQPRHSOn F D ε a b u₀ δMin δMax

lemma pricingQPRHSFull_def {N M L : ℕ} (F : Fin (N + 1) → ℝ) (D : PricingIdx N M L → ℝ)
    (ε : Fin (M + 1) × Fin (L + 1) → ℝ) (a b u₀ δMin δMax : ℝ) :
    pricingQPRHSFull F D ε a b u₀ δMin δMax = pricingQPRHSOn F D ε a b u₀ δMin δMax := rfl

@[simp, grind =] lemma pricingQPRHSFull_apply {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ) (a b u₀ δMin δMax : ℝ)
    (r : PricingConstraintFullIdx N M L) :
    pricingQPRHSFull F D ε a b u₀ δMin δMax r = pricingQPRHSOn F D ε a b u₀ δMin δMax r := rfl

/-- Constraint matrix for the interior-box dynamic pricing QP. -/
def pricingQPMatrixInteriorBox {N M L : ℕ} (D : PricingIdx N M L → ℝ)
    (ε : Fin (M + 1) × Fin (L + 1) → ℝ) :
    Matrix (PricingConstraintInteriorIdx N M L) (PricingIdx N M L) ℝ :=
  pricingQPMatrixOn interiorToPricingIdx D ε

lemma pricingQPMatrixInteriorBox_def {N M L : ℕ} (D : PricingIdx N M L → ℝ)
    (ε : Fin (M + 1) × Fin (L + 1) → ℝ) :
    pricingQPMatrixInteriorBox D ε = pricingQPMatrixOn interiorToPricingIdx D ε := rfl

@[simp, grind =] lemma pricingQPMatrixInteriorBox_apply {N M L : ℕ} (D : PricingIdx N M L → ℝ)
    (ε : Fin (M + 1) × Fin (L + 1) → ℝ) (r : PricingConstraintInteriorIdx N M L)
    (j : PricingIdx N M L) :
    pricingQPMatrixInteriorBox D ε r j = pricingQPMatrixOn interiorToPricingIdx D ε r j := rfl

/-- Right-hand side vector for the interior-box dynamic pricing QP. -/
def pricingQPRHSInteriorBox {N M L : ℕ} (F : Fin (N + 1) → ℝ) (D : PricingIdx N M L → ℝ)
    (ε : Fin (M + 1) × Fin (L + 1) → ℝ) (a b u₀ δMin δMax : ℝ) :
    PricingConstraintInteriorIdx N M L → ℝ :=
  pricingQPRHSOn F D ε a b u₀ δMin δMax

lemma pricingQPRHSInteriorBox_def {N M L : ℕ} (F : Fin (N + 1) → ℝ) (D : PricingIdx N M L → ℝ)
    (ε : Fin (M + 1) × Fin (L + 1) → ℝ) (a b u₀ δMin δMax : ℝ) :
    pricingQPRHSInteriorBox F D ε a b u₀ δMin δMax =
      pricingQPRHSOn F D ε a b u₀ δMin δMax := rfl

@[simp, grind =] lemma pricingQPRHSInteriorBox_apply {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ) (a b u₀ δMin δMax : ℝ)
    (r : PricingConstraintInteriorIdx N M L) :
    pricingQPRHSInteriorBox F D ε a b u₀ δMin δMax r =
      pricingQPRHSOn F D ε a b u₀ δMin δMax r := rfl

private lemma mul_dailyUtilization_eq {N M L : ℕ} {F : Fin (N + 1) → ℝ}
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (ΔP : PricingIdx N M L → ℝ) {t : Fin (N + 1)} (hFt : 0 < F t) :
    F t * dailyUtilization F D ε ΔP t =
      (∑ j : PricingIdx N M L,
        if isUtilActive t j then D j * (1 - ε (j.2.1, j.2.2)) else 0) +
      ∑ j : PricingIdx N M L,
        (if isUtilActive t j then D j * ε (j.2.1, j.2.2) else 0) * ΔP j := by
  rw [dailyUtilization_eq_sum_pricingIdx, ← mul_assoc, mul_one_div_cancel hFt.ne', one_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [linearElasticityDemand_def]; ring
  · ring

private lemma isPricingFeasibleOn_iff_isQPFeasible {N M L : ℕ} {β : Type*}
    (boxIdx : β → PricingIdx N M L) {F : Fin (N + 1) → ℝ} (hF : ∀ t, 0 < F t)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (a b u₀ δMin δMax : ℝ) (ΔP : PricingIdx N M L → ℝ) :
    Optimization.IsQPFeasible (pricingQPMatrixOn boxIdx D ε)
        (pricingQPRHSOn F D ε a b u₀ δMin δMax) ΔP ↔
      (∀ t : Fin N,
        a * u₀ ≤ dailyUtilization F D ε ΔP t.succ ∧
          dailyUtilization F D ε ΔP t.succ ≤ b * u₀) ∧
        ∀ bIdx : β, δMin ≤ ΔP (boxIdx bIdx) ∧ ΔP (boxIdx bIdx) ≤ δMax := by
  rw [Optimization.isQPFeasible_iff, Sum.forall, Sum.forall, Sum.forall]
  have hub_util :
      (∀ t : Fin N,
        (pricingQPMatrixOn boxIdx D ε *ᵥ ΔP) (Sum.inl (Sum.inl t)) ≤
          pricingQPRHSOn (β := β) F D ε a b u₀ δMin δMax (Sum.inl (Sum.inl t))) ↔
      (∀ t : Fin N, dailyUtilization F D ε ΔP t.succ ≤ b * u₀) := by
    refine forall_congr' fun t ↦ ?_
    simp only [Matrix.mulVec, dotProduct, pricingQPMatrixOn_inl_inl, pricingQPRHSOn_inl_inl]
    have hmul := mul_dailyUtilization_eq D ε ΔP (hF t.succ)
    rw [le_sub_iff_add_le', ← hmul, mul_le_mul_iff_right₀ (hF t.succ)]
  have hlb_util :
      (∀ t : Fin N,
        (pricingQPMatrixOn boxIdx D ε *ᵥ ΔP) (Sum.inl (Sum.inr t)) ≤
          pricingQPRHSOn (β := β) F D ε a b u₀ δMin δMax (Sum.inl (Sum.inr t))) ↔
      (∀ t : Fin N, a * u₀ ≤ dailyUtilization F D ε ΔP t.succ) := by
    refine forall_congr' fun t ↦ ?_
    simp only [Matrix.mulVec, dotProduct, pricingQPMatrixOn_inl_inr, pricingQPRHSOn_inl_inr]
    have hneg :
        (∑ j : PricingIdx N M L,
          (if isUtilActive t.succ j then -(D j * ε (j.2.1, j.2.2)) else 0) * ΔP j) =
        -(∑ j : PricingIdx N M L,
          (if isUtilActive t.succ j then D j * ε (j.2.1, j.2.2) else 0) * ΔP j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    have hmul := mul_dailyUtilization_eq D ε ΔP (hF t.succ)
    rw [hneg, neg_le_sub_iff_le_add, ← hmul, mul_le_mul_iff_right₀ (hF t.succ)]
  have hub_box :
      (∀ bIdx : β,
        (pricingQPMatrixOn boxIdx D ε *ᵥ ΔP) (Sum.inr (Sum.inl bIdx)) ≤
          pricingQPRHSOn (β := β) F D ε a b u₀ δMin δMax (Sum.inr (Sum.inl bIdx))) ↔
      (∀ bIdx : β, ΔP (boxIdx bIdx) ≤ δMax) :=
    forall_congr' fun bIdx ↦ by simp [Matrix.mulVec, dotProduct]
  have hlb_box :
      (∀ bIdx : β,
        (pricingQPMatrixOn boxIdx D ε *ᵥ ΔP) (Sum.inr (Sum.inr bIdx)) ≤
          pricingQPRHSOn (β := β) F D ε a b u₀ δMin δMax (Sum.inr (Sum.inr bIdx))) ↔
      (∀ bIdx : β, δMin ≤ ΔP (boxIdx bIdx)) :=
    forall_congr' fun bIdx ↦ by simp [Matrix.mulVec, dotProduct]
  rw [hub_util, hlb_util, hub_box, hlb_box]
  simp only [forall_and]
  tauto

/-- Exact bridge between full-index dynamic pricing feasibility `IsPricingFeasibleFull` and
`Optimization.IsQPFeasible` for `(pricingQPMatrixFull, pricingQPRHSFull)`. -/
theorem isPricingFeasibleFull_iff_isQPFeasible {N M L : ℕ}
    {F : Fin (N + 1) → ℝ} (hF : ∀ t, 0 < F t)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (a b u₀ δMin δMax : ℝ) (ΔP : PricingIdx N M L → ℝ) :
    IsPricingFeasibleFull F D ε a b u₀ δMin δMax ΔP ↔
      Optimization.IsQPFeasible (pricingQPMatrixFull D ε)
        (pricingQPRHSFull F D ε a b u₀ δMin δMax) ΔP :=
  (isPricingFeasibleOn_iff_isQPFeasible id hF D ε a b u₀ δMin δMax ΔP).symm

/-- Exact bridge between interior-box dynamic pricing feasibility `IsPricingFeasibleInteriorBox`
and `Optimization.IsQPFeasible` for `(pricingQPMatrixInteriorBox, pricingQPRHSInteriorBox)`. -/
theorem isPricingFeasibleInteriorBox_iff_isQPFeasible {N M L : ℕ}
    {F : Fin (N + 1) → ℝ} (hF : ∀ t, 0 < F t)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (a b u₀ δMin δMax : ℝ) (ΔP : PricingIdx N M L → ℝ) :
    IsPricingFeasibleInteriorBox F D ε a b u₀ δMin δMax ΔP ↔
      Optimization.IsQPFeasible (pricingQPMatrixInteriorBox D ε)
        (pricingQPRHSInteriorBox F D ε a b u₀ δMin δMax) ΔP :=
  (isPricingFeasibleOn_iff_isQPFeasible interiorToPricingIdx hF D ε a b u₀ δMin δMax ΔP).symm

/-- Equivalence between `IsOptimalPricingFull` and `Optimization.IsQPPrimalOpt` for the full-index
dynamic pricing quadratic program. -/
theorem isOptimalPricingFull_iff_isQPPrimalOpt {N M L : ℕ}
    {F : Fin (N + 1) → ℝ} (hF : ∀ t, 0 < F t)
    (D P C : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (a b u₀ δMin δMax : ℝ) (ΔP : PricingIdx N M L → ℝ) :
    IsOptimalPricingFull F D P C ε a b u₀ δMin δMax ΔP ↔
      Optimization.IsQPPrimalOpt (pricingHessian D P ε) (pricingGrad D P ε)
        (pricingQPMatrixFull D ε) (pricingQPRHSFull F D ε a b u₀ δMin δMax) ΔP := by
  rw [isOptimalPricingFull_iff, Optimization.isQPPrimalOpt_iff,
    isPricingFeasibleFull_iff_isQPFeasible hF]
  refine and_congr_right fun _ ↦ forall_congr' fun ΔQ ↦ ?_
  rw [isPricingFeasibleFull_iff_isQPFeasible hF]
  refine imp_congr_right fun _ ↦ ?_
  rw [multiIndexTotalMargin_eq_sub_qpObj D P C ε ΔQ, multiIndexTotalMargin_eq_sub_qpObj D P C ε ΔP]
  exact sub_le_sub_iff_left _

/-- Equivalence between `IsOptimalPricingInteriorBox` and `Optimization.IsQPPrimalOpt` for the
interior-box dynamic pricing quadratic program. -/
theorem isOptimalPricingInteriorBox_iff_isQPPrimalOpt {N M L : ℕ}
    {F : Fin (N + 1) → ℝ} (hF : ∀ t, 0 < F t)
    (D P C : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ)
    (a b u₀ δMin δMax : ℝ) (ΔP : PricingIdx N M L → ℝ) :
    IsOptimalPricingInteriorBox F D P C ε a b u₀ δMin δMax ΔP ↔
      Optimization.IsQPPrimalOpt (pricingHessian D P ε) (pricingGrad D P ε)
        (pricingQPMatrixInteriorBox D ε)
        (pricingQPRHSInteriorBox F D ε a b u₀ δMin δMax) ΔP := by
  rw [isOptimalPricingInteriorBox_iff, Optimization.isQPPrimalOpt_iff,
    isPricingFeasibleInteriorBox_iff_isQPFeasible hF]
  refine and_congr_right fun _ ↦ forall_congr' fun ΔQ ↦ ?_
  rw [isPricingFeasibleInteriorBox_iff_isQPFeasible hF]
  refine imp_congr_right fun _ ↦ ?_
  rw [multiIndexTotalMargin_eq_sub_qpObj D P C ε ΔQ, multiIndexTotalMargin_eq_sub_qpObj D P C ε ΔP]
  exact sub_le_sub_iff_left _

/-- Main existence and uniqueness theorem for the full-index multi-index dynamic pricing QP:
whenever `∀ t, 0 < F t`, `∀ idx, 0 < D idx`, `∀ idx, 0 < P idx`, `∀ jk, ε jk < 0`, and the
full-index feasible set is nonempty, there exists a unique global maximizer `ΔP*` of
`multiIndexTotalMargin D P C ε`. -/
theorem existsUnique_optimalPricingFull {N M L : ℕ}
    {F : Fin (N + 1) → ℝ} {D P C : PricingIdx N M L → ℝ}
    {ε : Fin (M + 1) × Fin (L + 1) → ℝ}
    (hF : ∀ t, 0 < F t) (hD : ∀ idx, 0 < D idx) (hP : ∀ idx, 0 < P idx)
    (hε : ∀ jk, ε jk < 0) (a b u₀ δMin δMax : ℝ)
    (hfeas : ∃ ΔP₀ : PricingIdx N M L → ℝ,
      IsPricingFeasibleFull F D ε a b u₀ δMin δMax ΔP₀) :
    ∃! ΔP : PricingIdx N M L → ℝ, IsOptimalPricingFull F D P C ε a b u₀ δMin δMax ΔP := by
  obtain ⟨ΔP₀, hΔP₀⟩ := hfeas
  obtain ⟨ΔPStar, hopt, huniq⟩ := Optimization.existsUnique_isQPPrimalOpt_of_posDef
    (pricingHessian_posDef hD hP hε) (pricingGrad D P ε) (pricingQPMatrixFull D ε)
    (pricingQPRHSFull F D ε a b u₀ δMin δMax)
    ⟨ΔP₀, (isPricingFeasibleFull_iff_isQPFeasible hF D ε a b u₀ δMin δMax ΔP₀).mp hΔP₀⟩
  exact ⟨ΔPStar,
    (isOptimalPricingFull_iff_isQPPrimalOpt hF D P C ε a b u₀ δMin δMax ΔPStar).mpr hopt,
    fun ΔQ hQ ↦
      huniq ΔQ ((isOptimalPricingFull_iff_isQPPrimalOpt hF D P C ε a b u₀ δMin δMax ΔQ).mp hQ)⟩

/-- Main existence and uniqueness theorem for the interior-box multi-index dynamic pricing QP:
whenever `∀ t, 0 < F t`, `∀ idx, 0 < D idx`, `∀ idx, 0 < P idx`, `∀ jk, ε jk < 0`, and the
interior-box feasible set is nonempty, there exists a unique global maximizer `ΔP*` of
`multiIndexTotalMargin D P C ε`. -/
theorem existsUnique_optimalPricingInteriorBox {N M L : ℕ}
    {F : Fin (N + 1) → ℝ} {D P C : PricingIdx N M L → ℝ}
    {ε : Fin (M + 1) × Fin (L + 1) → ℝ}
    (hF : ∀ t, 0 < F t) (hD : ∀ idx, 0 < D idx) (hP : ∀ idx, 0 < P idx)
    (hε : ∀ jk, ε jk < 0) (a b u₀ δMin δMax : ℝ)
    (hfeas : ∃ ΔP₀ : PricingIdx N M L → ℝ,
      IsPricingFeasibleInteriorBox F D ε a b u₀ δMin δMax ΔP₀) :
    ∃! ΔP : PricingIdx N M L → ℝ, IsOptimalPricingInteriorBox F D P C ε a b u₀ δMin δMax ΔP := by
  obtain ⟨ΔP₀, hΔP₀⟩ := hfeas
  obtain ⟨ΔPStar, hopt, huniq⟩ := Optimization.existsUnique_isQPPrimalOpt_of_posDef
    (pricingHessian_posDef hD hP hε) (pricingGrad D P ε) (pricingQPMatrixInteriorBox D ε)
    (pricingQPRHSInteriorBox F D ε a b u₀ δMin δMax)
    ⟨ΔP₀, (isPricingFeasibleInteriorBox_iff_isQPFeasible hF D ε a b u₀ δMin δMax ΔP₀).mp hΔP₀⟩
  exact ⟨ΔPStar,
    (isOptimalPricingInteriorBox_iff_isQPPrimalOpt hF D P C ε a b u₀ δMin δMax ΔPStar).mpr hopt,
    fun ΔQ hQ ↦ huniq ΔQ
      ((isOptimalPricingInteriorBox_iff_isQPPrimalOpt hF D P C ε a b u₀ δMin δMax ΔQ).mp hQ)⟩

/-- First-order KKT characterization of global optimality for the full-index multi-index dynamic
pricing problem. -/
theorem isOptimalPricingFull_iff_exists_kkt {N M L : ℕ}
    {F : Fin (N + 1) → ℝ} {D P C : PricingIdx N M L → ℝ}
    {ε : Fin (M + 1) × Fin (L + 1) → ℝ}
    (hF : ∀ t, 0 < F t) (hD : ∀ idx, 0 < D idx) (hP : ∀ idx, 0 < P idx)
    (hε : ∀ jk, ε jk < 0) (a b u₀ δMin δMax : ℝ) (ΔP : PricingIdx N M L → ℝ) :
    IsOptimalPricingFull F D P C ε a b u₀ δMin δMax ΔP ↔
      ∃ lam : PricingConstraintFullIdx N M L → ℝ,
        Optimization.IsQPKKT (pricingHessian D P ε) (pricingGrad D P ε)
          (pricingQPMatrixFull D ε) (pricingQPRHSFull F D ε a b u₀ δMin δMax) ΔP lam :=
  (isOptimalPricingFull_iff_isQPPrimalOpt hF D P C ε a b u₀ δMin δMax ΔP).trans
    (Optimization.isQPPrimalOpt_iff_exists_isQPKKT
      (pricingHessian_posDef hD hP hε).posSemidef _ _ _ _)

/-- First-order KKT characterization of global optimality for the interior-box multi-index dynamic
pricing problem. -/
theorem isOptimalPricingInteriorBox_iff_exists_kkt {N M L : ℕ}
    {F : Fin (N + 1) → ℝ} {D P C : PricingIdx N M L → ℝ}
    {ε : Fin (M + 1) × Fin (L + 1) → ℝ}
    (hF : ∀ t, 0 < F t) (hD : ∀ idx, 0 < D idx) (hP : ∀ idx, 0 < P idx)
    (hε : ∀ jk, ε jk < 0) (a b u₀ δMin δMax : ℝ) (ΔP : PricingIdx N M L → ℝ) :
    IsOptimalPricingInteriorBox F D P C ε a b u₀ δMin δMax ΔP ↔
      ∃ lam : PricingConstraintInteriorIdx N M L → ℝ,
        Optimization.IsQPKKT (pricingHessian D P ε) (pricingGrad D P ε)
          (pricingQPMatrixInteriorBox D ε)
          (pricingQPRHSInteriorBox F D ε a b u₀ δMin δMax) ΔP lam :=
  (isOptimalPricingInteriorBox_iff_isQPPrimalOpt hF D P C ε a b u₀ δMin δMax ΔP).trans
    (Optimization.isQPPrimalOpt_iff_exists_isQPKKT
      (pricingHessian_posDef hD hP hε).posSemidef _ _ _ _)

end MultiIndexQP

/-! ### Unit-Normalization Equivalence and Fleet-Expansion Monotonicity -/

section ComparativeStatics

/-- Unit-normalization equivalence for full-index feasibility: replacing fractional target `u₀`
with percentage target `u₀Percent = 100 * u₀` and rescaled multipliers `(a / 100, b / 100)`
preserves the exact feasible set. -/
theorem isPricingFeasibleFull_percent_iff_fraction {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ) (a b u₀ δMin δMax : ℝ)
    (ΔP : PricingIdx N M L → ℝ) :
    IsPricingFeasibleFull F D ε (a / 100) (b / 100) (100 * u₀) δMin δMax ΔP ↔
      IsPricingFeasibleFull F D ε a b u₀ δMin δMax ΔP := by
  have ha : (a / 100) * (100 * u₀) = a * u₀ := by ring
  have hb : (b / 100) * (100 * u₀) = b * u₀ := by ring
  simp only [isPricingFeasibleFull_iff, ha, hb]

/-- Unit-normalization equivalence for full-index optimal pricing policies. -/
theorem isOptimalPricingFull_percent_iff_fraction {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D P C : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ) (a b u₀ δMin δMax : ℝ)
    (ΔP : PricingIdx N M L → ℝ) :
    IsOptimalPricingFull F D P C ε (a / 100) (b / 100) (100 * u₀) δMin δMax ΔP ↔
      IsOptimalPricingFull F D P C ε a b u₀ δMin δMax ΔP := by
  simp only [isOptimalPricingFull_iff, isPricingFeasibleFull_percent_iff_fraction]

/-- Unit-normalization equivalence for interior-box feasibility. -/
theorem isPricingFeasibleInteriorBox_percent_iff_fraction {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ) (a b u₀ δMin δMax : ℝ)
    (ΔP : PricingIdx N M L → ℝ) :
    IsPricingFeasibleInteriorBox F D ε (a / 100) (b / 100) (100 * u₀) δMin δMax ΔP ↔
      IsPricingFeasibleInteriorBox F D ε a b u₀ δMin δMax ΔP := by
  have ha : (a / 100) * (100 * u₀) = a * u₀ := by ring
  have hb : (b / 100) * (100 * u₀) = b * u₀ := by ring
  simp only [isPricingFeasibleInteriorBox_iff, ha, hb]

/-- Relaxing the upper utilization bound `b₁ ≤ b₂` when `0 ≤ u₀` enlarges the full-index
feasible set. -/
theorem isPricingFeasibleFull_mono_utilUpper {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ) {a b₁ b₂ u₀ δMin δMax : ℝ}
    (hb : b₁ ≤ b₂) (hu₀ : 0 ≤ u₀) {ΔP : PricingIdx N M L → ℝ}
    (hfeas : IsPricingFeasibleFull F D ε a b₁ u₀ δMin δMax ΔP) :
    IsPricingFeasibleFull F D ε a b₂ u₀ δMin δMax ΔP :=
  ⟨fun t ↦ ⟨(hfeas.1 t).1, (hfeas.1 t).2.trans (mul_le_mul_of_nonneg_right hb hu₀)⟩, hfeas.2⟩

/-- Fleet-expansion monotonicity for optimal total margin: relaxing the upper utilization bound
`b₁ ≤ b₂` (for `0 ≤ u₀`) increases the optimal total margin. -/
theorem optimalTotalMargin_mono_utilUpper {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    (D P C : PricingIdx N M L → ℝ) (ε : Fin (M + 1) × Fin (L + 1) → ℝ) {a b₁ b₂ u₀ δMin δMax : ℝ}
    (hb : b₁ ≤ b₂) (hu₀ : 0 ≤ u₀) {ΔP₁ ΔP₂ : PricingIdx N M L → ℝ}
    (hopt₁ : IsOptimalPricingFull F D P C ε a b₁ u₀ δMin δMax ΔP₁)
    (hopt₂ : IsOptimalPricingFull F D P C ε a b₂ u₀ δMin δMax ΔP₂) :
    multiIndexTotalMargin D P C ε ΔP₁ ≤ multiIndexTotalMargin D P C ε ΔP₂ :=
  hopt₂.2 ΔP₁ (isPricingFeasibleFull_mono_utilUpper F D ε hb hu₀ hopt₁.1)

/-- Supremum version of fleet-expansion monotonicity: relaxing `b₁ ≤ b₂` (for `0 ≤ u₀`)
increases `sSup` of `multiIndexTotalMargin D P C ε` over the full-index feasible set whenever
`0 < D`, `0 < P`, `ε < 0`, and the `b₁`-feasible set is nonempty. -/
theorem sSup_multiIndexTotalMargin_mono_utilUpper {N M L : ℕ} (F : Fin (N + 1) → ℝ)
    {D P C : PricingIdx N M L → ℝ} {ε : Fin (M + 1) × Fin (L + 1) → ℝ}
    (hD : ∀ idx, 0 < D idx) (hP : ∀ idx, 0 < P idx) (hε : ∀ jk, ε jk < 0)
    {a b₁ b₂ u₀ δMin δMax : ℝ} (hb : b₁ ≤ b₂) (hu₀ : 0 ≤ u₀)
    (hfeas : ∃ ΔP₀ : PricingIdx N M L → ℝ, IsPricingFeasibleFull F D ε a b₁ u₀ δMin δMax ΔP₀) :
    sSup (multiIndexTotalMargin D P C ε ''
        {ΔP | IsPricingFeasibleFull F D ε a b₁ u₀ δMin δMax ΔP}) ≤
      sSup (multiIndexTotalMargin D P C ε ''
        {ΔP | IsPricingFeasibleFull F D ε a b₂ u₀ δMin δMax ΔP}) := by
  obtain ⟨ΔP₀, hΔP₀⟩ := hfeas
  have hne : (multiIndexTotalMargin D P C ε ''
      {ΔP | IsPricingFeasibleFull F D ε a b₁ u₀ δMin δMax ΔP}).Nonempty :=
    ⟨multiIndexTotalMargin D P C ε ΔP₀, ΔP₀, hΔP₀, rfl⟩
  have hsub : (multiIndexTotalMargin D P C ε ''
      {ΔP | IsPricingFeasibleFull F D ε a b₁ u₀ δMin δMax ΔP}) ⊆
      (multiIndexTotalMargin D P C ε ''
      {ΔP | IsPricingFeasibleFull F D ε a b₂ u₀ δMin δMax ΔP}) := by
    rintro y ⟨ΔP, hΔP, rfl⟩
    exact ⟨ΔP, isPricingFeasibleFull_mono_utilUpper F D ε hb hu₀ hΔP, rfl⟩
  have hbdd : BddAbove (multiIndexTotalMargin D P C ε ''
      {ΔP | IsPricingFeasibleFull F D ε a b₂ u₀ δMin δMax ΔP}) := by
    refine ⟨∑ idx : PricingIdx N M L, linearElasticityMargin (D idx) (P idx) (C idx)
      (ε (idx.2.1, idx.2.2)) (unconstrainedOptMultiplier (ε (idx.2.1, idx.2.2))), ?_⟩
    rintro y ⟨ΔP, _, rfl⟩
    rw [multiIndexTotalMargin_eq_sum_slice]
    exact Finset.sum_le_sum fun idx _ ↦ isMax_linearElasticityMargin_unconstrainedOptMultiplier
      (C idx) (hD idx) (hP idx) (hε _) (Set.mem_univ _)
  exact csSup_le_csSup hbdd hne hsub

end ComparativeStatics

/-! ### Concrete Non-Degenerate Intended-Domain Witness -/

section Witness

private def witnessFleet (t : Fin 3) : ℝ := 14 + (t.1 : ℝ)
private def witnessDemand : PricingIdx 2 1 1 → ℝ := fun _ ↦ 2
private def witnessPrice (idx : PricingIdx 2 1 1) : ℝ :=
  10 + (idx.1.1 : ℝ) + 2 * (idx.2.1.1 : ℝ) + 3 * (idx.2.2.1 : ℝ)
private def witnessCost (idx : PricingIdx 2 1 1) : ℝ := 3 + (idx.1.1 : ℝ)
private noncomputable def witnessElasticity (jk : Fin 2 × Fin 2) : ℝ :=
  if jk.1.1 = 0 then (if jk.2.1 = 0 then -1 else -2)
  else (if jk.2.1 = 0 then -1 / 2 else -3 / 2)
private noncomputable def witnessOptPolicy (idx : PricingIdx 2 1 1) : ℝ :=
  boxOptMultiplier (witnessElasticity (idx.2.1, idx.2.2)) (4 / 5) (6 / 5)

private lemma forall_fin2 {P : Fin 2 → Prop} : (∀ x : Fin 2, P x) ↔ P 0 ∧ P 1 :=
  ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ x ↦ by fin_cases x <;> assumption⟩
private lemma forall_fin3 {P : Fin 3 → Prop} : (∀ x : Fin 3, P x) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ x ↦ by fin_cases x <;> assumption⟩
private lemma forall_pricingIdx211 {P : PricingIdx 2 1 1 → Prop} :
    (∀ idx : PricingIdx 2 1 1, P idx) ↔ ∀ (i : Fin 3) (j : Fin 2) (k : Fin 2), P (i, j, k) :=
  ⟨fun h i j k ↦ h (i, j, k), fun h ⟨i, j, k⟩ ↦ h i j k⟩
private lemma sum_pricingIdx211 (f : PricingIdx 2 1 1 → ℝ) :
    (∑ idx : PricingIdx 2 1 1, f idx) = ∑ i : Fin 3, ∑ j : Fin 2, ∑ k : Fin 2, f (i, j, k) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Fintype.sum_prod_type _

/-- Concrete non-degenerate intended-domain witness for `N = 2, M = 1, L = 1` with strictly
positive fleet `F`, positive baseline demands `D`, positive base prices `P`, positive unit costs
`C`, strictly negative elasticities `ε`, fractional utilization target `u₀ = 1 / 2` with band
`[1 / 2, 3 / 2]`, price multiplier box `[4 / 5, 6 / 5]`, explicit feasible baseline policy `ΔP₀`,
and verified unique global maximizer `ΔPStar` distinct from `ΔP₀`. -/
theorem exists_nontrivial_multiIndexPricingQP_witness :
    ∃ (F : Fin 3 → ℝ) (D P C : PricingIdx 2 1 1 → ℝ)
      (ε : Fin 2 × Fin 2 → ℝ) (ΔP₀ ΔPStar : PricingIdx 2 1 1 → ℝ),
      (∀ t, 0 < F t) ∧ (∀ idx, 0 < D idx) ∧ (∀ idx, 0 < P idx) ∧
      (∀ idx, 0 < C idx) ∧ (∀ jk, ε jk < 0) ∧
      IsPricingFeasibleFull F D ε (1 / 2) (3 / 2) (1 / 2) (4 / 5) (6 / 5) ΔP₀ ∧
      IsOptimalPricingFull F D P C ε (1 / 2) (3 / 2) (1 / 2) (4 / 5) (6 / 5) ΔPStar ∧
      (∀ ΔQ, IsOptimalPricingFull F D P C ε (1 / 2) (3 / 2) (1 / 2) (4 / 5) (6 / 5) ΔQ →
        ΔQ = ΔPStar) ∧
      ΔP₀ ≠ ΔPStar ∧
      (∀ idx, 0 < linearElasticityDemand (D idx) (ε (idx.2.1, idx.2.2)) (ΔPStar idx)) ∧
      0 < multiIndexTotalMargin D P C ε ΔPStar := by
  let F := witnessFleet; let D := witnessDemand; let P := witnessPrice; let C := witnessCost
  let ε := witnessElasticity; let ΔP₀ : PricingIdx 2 1 1 → ℝ := fun _ ↦ 1
  let ΔPStar := witnessOptPolicy
  have hF : ∀ t, 0 < F t := forall_fin3.mpr (by norm_num [F, witnessFleet])
  have hD : ∀ idx, 0 < D idx := fun _ ↦ by norm_num [D, witnessDemand]
  have hP : ∀ idx, 0 < P idx := forall_pricingIdx211.mpr fun i j k ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [P, witnessPrice]
  have hC : ∀ idx, 0 < C idx := forall_pricingIdx211.mpr fun i j k ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [C, witnessCost]
  have hε : ∀ jk, ε jk < 0 := by
    rintro ⟨j, k⟩; fin_cases j <;> fin_cases k <;> norm_num [ε, witnessElasticity]
  have hbox_le : (4 / 5 : ℝ) ≤ 6 / 5 := by norm_num
  have hfeas₀ : IsPricingFeasibleFull F D ε (1 / 2) (3 / 2) (1 / 2) (4 / 5) (6 / 5) ΔP₀ := by
    refine ⟨forall_fin2.mpr ⟨?_, ?_⟩, fun _ ↦ ⟨by norm_num [ΔP₀], by norm_num [ΔP₀]⟩⟩
    · simp only [dailyUtilization_def, Fin.sum_univ_succ, Fin.sum_univ_zero]
      norm_num [F, witnessFleet, D, witnessDemand, ε, witnessElasticity, ΔP₀]
    · simp only [dailyUtilization_def, Fin.sum_univ_succ, Fin.sum_univ_zero]
      norm_num [F, witnessFleet, D, witnessDemand, ε, witnessElasticity, ΔP₀]
  have hboxStar : ∀ idx : PricingIdx 2 1 1, (4 / 5 : ℝ) ≤ ΔPStar idx ∧ ΔPStar idx ≤ 6 / 5 :=
    fun idx ↦ mem_Icc_boxOptMultiplier hbox_le
  have hutilStar : ∀ t : Fin 2,
      (1 / 2 : ℝ) * (1 / 2) ≤ dailyUtilization F D ε ΔPStar t.succ ∧
        dailyUtilization F D ε ΔPStar t.succ ≤ (3 / 2) * (1 / 2) := by
    refine forall_fin2.mpr ⟨?_, ?_⟩
    · simp only [dailyUtilization_def, Fin.sum_univ_succ, Fin.sum_univ_zero]
      norm_num [F, witnessFleet, D, witnessDemand, ε, witnessElasticity, ΔPStar, witnessOptPolicy,
        boxOptMultiplier_def, unconstrainedOptMultiplier_def]
    · simp only [dailyUtilization_def, Fin.sum_univ_succ, Fin.sum_univ_zero]
      norm_num [F, witnessFleet, D, witnessDemand, ε, witnessElasticity, ΔPStar, witnessOptPolicy,
        boxOptMultiplier_def, unconstrainedOptMultiplier_def]
  have hfeasStar : IsPricingFeasibleFull F D ε (1 / 2) (3 / 2) (1 / 2) (4 / 5) (6 / 5) ΔPStar :=
    ⟨hutilStar, hboxStar⟩
  have hoptStar :
      IsOptimalPricingFull F D P C ε (1 / 2) (3 / 2) (1 / 2) (4 / 5) (6 / 5) ΔPStar := by
    refine ⟨hfeasStar, fun ΔQ hΔQ ↦ ?_⟩
    rw [multiIndexTotalMargin_eq_sum_slice, multiIndexTotalMargin_eq_sum_slice]
    exact Finset.sum_le_sum fun idx _ ↦ isMaxOn_Icc_linearElasticityMargin_boxOptMultiplier
      (C idx) (hD idx) (hP idx) (hε (idx.2.1, idx.2.2)) hbox_le (hΔQ.2 idx)
  obtain ⟨_, _, huniq⟩ := existsUnique_optimalPricingFull hF hD hP hε
    (1 / 2) (3 / 2) (1 / 2) (4 / 5) (6 / 5) ⟨ΔP₀, hfeas₀⟩
  have hne : ΔP₀ ≠ ΔPStar := by
    intro heq
    have hval := congr_fun heq (0, 0, 1)
    norm_num [ΔP₀, ΔPStar, witnessOptPolicy, boxOptMultiplier_def, unconstrainedOptMultiplier_def,
      witnessElasticity] at hval
  have hdemStar :
      ∀ idx, 0 < linearElasticityDemand (D idx) (ε (idx.2.1, idx.2.2)) (ΔPStar idx) :=
    forall_pricingIdx211.mpr fun i j k ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        norm_num [linearElasticityDemand_def, D, witnessDemand, ε, witnessElasticity,
          ΔPStar, witnessOptPolicy, boxOptMultiplier_def, unconstrainedOptMultiplier_def]
  have hmarginPos : 0 < multiIndexTotalMargin D P C ε ΔPStar := by
    rw [multiIndexTotalMargin_def, sum_pricingIdx211]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [D, witnessDemand, P, witnessPrice, C, witnessCost, ε, witnessElasticity,
      ΔPStar, witnessOptPolicy, boxOptMultiplier_def, unconstrainedOptMultiplier_def]
  exact ⟨F, D, P, C, ε, ΔP₀, ΔPStar, hF, hD, hP, hC, hε, hfeas₀, hoptStar,
    fun ΔQ hQ ↦ (huniq ΔQ hQ).trans (huniq ΔPStar hoptStar).symm, hne, hdemStar, hmarginPos⟩

end Witness

end Papers.arxiv_2402_14844
