module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Penn, Lee M. Gunderson, Gecia
   Bravo-Hermsdorff, Ricardo Silva, David S. Watson, "BudgetIV: Optimal Partial Identification
   of Causal Effects with Mostly Invalid Instruments", arXiv:2411.06913 (v1),
   https://arxiv.org/abs/2411.06913. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.StarKernel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Budget Constraints, Cuboid Decomposition, and Scalar Solver

This module formalizes the budget constraint geometry, cuboid decomposition, combinatorial
cardinality formulas, and scalar critical-knot solver for `BudgetIV`:

- **Star domain and Starfish principle bridge**: characterizes membership of the origin in
  `Convex.starKernel S` (`zero_mem_starKernel_iff`) and deduces star-convexity
  (`isStarConvex_of_zero_mem_starKernel`).
- **Budget specifications and budget sets**: defines `BudgetSpec dZ K`, the $L_0$-norm
  special case `l0BudgetSpec`, the threshold-group assignment map `groupIndex`, and the
  budget search space `budgetSet spec`. Proves that `0 ∈ Convex.starKernel (budgetSet spec)`
  (`zero_mem_starKernel_budgetSet`), `Convex.IsStarConvex (budgetSet spec)`
  (`isStarConvex_budgetSet`), convexity of the star kernel (`convex_starKernel_budget`),
  inclusion of the inner $\tau_0$-box in the star kernel (`box_subset_starKernel_budgetSet`),
  and non-convexity of `budgetSet` in general (`exists_not_convex_budgetSet`).
- **Cuboid decomposition and cardinalities**: defines the valid assignment set `SigmaB spec`,
  maximally relaxed assignments `SigmaBMax spec`, and convex cuboids `cuboid spec U`. Proves
  maximality (`mem_SigmaBMax_iff_maximal`), the finite union decomposition
  `budgetSet spec = ⋃ U ∈ SigmaBMax spec, cuboid spec U` (`budgetSet_eq_iUnion_SigmaBMax`),
  and exact multinomial and factorial-quotient formulas for `(SigmaBMax spec).card` and
  `(SigmaB spec).card` (`card_SigmaBMax`, `card_SigmaBMax_eq_factorial_div`, `card_SigmaB`,
  `card_SigmaB_eq_factorial_div`).
- **Scalar critical-knot solver**: defines `criticalKnots` and `budgetIVScalar` over sorted
  knots, midpoints, and outer rays; proves exact soundness and completeness
  (`mem_budgetIVScalar_iff`); characterizes unidentifiability via `adjustedScalarBudget`
  (`budgetIVScalar_eq_univ_iff_adjustedScalarBudget_nonpos`); and exhibits a witness for the
  missing absolute value in the zero-slope branch of the scalar pseudocode
  (`exists_alg2_missing_abs_counterexample`).

## Source correspondence

Corresponds to `arXiv:2411.06913v1`:

- Section 2.3 (`sec:Budget constraints`, Star domain, Starfish principle, budget constraints
  $\bm{\Gamma}(\bm{\tau}, \bm{b})$): `zero_mem_starKernel_iff`,
  `isStarConvex_of_zero_mem_starKernel`, `BudgetSpec`, `l0BudgetSpec`, `groupIndex`, `budgetSet`,
  `zero_mem_starKernel_budgetSet`, `isStarConvex_budgetSet`, `convex_starKernel_budget`,
  `box_subset_starKernel_budgetSet`, `exists_not_convex_budgetSet`.
- Section 3.1 & Appendix C (`sec:BudgetIV`, `app:Further technical details`, cuboid decomposition
  over $\bm{\Sigma}_{\bm{b}}^{(\mathrm{max})}$ and multinomial/nested-sum cardinalities):
  `SigmaB`, `SigmaBMax`, `mem_SigmaBMax_iff_maximal`, `cuboid`, `convex_cuboid`,
  `budgetSet_eq_iUnion_SigmaBMax`, `blockSize`, `sum_blockSize_eq`, `card_SigmaBMax`,
  `card_SigmaBMax_eq_factorial_div`, `validCumCounts`, `cumDiffs`, `card_SigmaB`,
  `card_SigmaB_eq_factorial_div`.
- Section 3.1 & Appendix D (`sec:BudgetIV`, `app:Algorithms`, scalar critical-knot solver):
  `criticalKnots`, `budgetIVScalar`, `mem_budgetIVScalar_iff`, `adjustedScalarBudget`,
  `budgetIVScalar_eq_univ_iff_adjustedScalarBudget_nonpos`,
  `exists_alg2_missing_abs_counterexample`.
-/

@[expose] public section

open scoped Nat

namespace Papers.arxiv_2411_06913

/-! ### Star domain and Starfish principle bridge -/

section StarBridge

/-- The origin belongs to `Convex.starKernel S` if and only if `S` is closed under scaling by
all `t ∈ [0, 1]`. -/
theorem zero_mem_starKernel_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) :
    (0 : E) ∈ Convex.starKernel S ↔ ∀ y ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1, t • y ∈ S := by
  rw [Convex.mem_starKernel_iff_forall_Icc]
  constructor
  · intro h y hy t ht
    have h1t : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
    simpa [smul_zero, zero_add, sub_sub_cancel] using h y hy (1 - t) h1t
  · intro h y hy t ht
    have h1t : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
    simpa [smul_zero, zero_add] using h y hy (1 - t) h1t

/-- Any subset of a real vector space whose star kernel contains the origin is star-convex. -/
theorem isStarConvex_of_zero_mem_starKernel {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (h0 : (0 : E) ∈ Convex.starKernel S) : Convex.IsStarConvex S :=
  ⟨0, h0⟩

end StarBridge

/-! ### Budget specifications, group index, and budget sets -/

section BudgetSets

/-- A budget constraint specification for `dZ` candidate instruments and `K` threshold-budget
pairs `(τ_l, b_l)`, with nonnegative strictly increasing thresholds `τ` and positive strictly
increasing integer budgets `b` bounded above by `dZ`. -/
@[ext]
structure BudgetSpec (dZ K : ℕ) where
  /-- Threshold levels bounding absolute residual instrument-outcome covariances. -/
  τ : Fin K → ℝ
  /-- Minimum number of candidate instruments required at each threshold level. -/
  b : Fin K → ℕ
  /-- Nonnegativity of all threshold levels. -/
  τ_nonneg : ∀ l : Fin K, 0 ≤ τ l
  /-- Strict monotonicity of the threshold sequence. -/
  τ_strictMono : StrictMono τ
  /-- Strict positivity of all integer budgets. -/
  b_pos : ∀ l : Fin K, 0 < b l
  /-- Strict monotonicity of the integer budget sequence. -/
  b_strictMono : StrictMono b
  /-- Every budget is at most the number of candidate instruments `dZ`. -/
  b_le : ∀ l : Fin K, b l ≤ dZ
  /-- The number of threshold-budget pairs `K` is at most `dZ`. -/
  k_le : K ≤ dZ

/-- The single-tier `L₀`-norm budget specification requiring at least `b` valid instruments
with zero residual covariance (`τ₀ = 0`). -/
def l0BudgetSpec (dZ b : ℕ) (hb_pos : 0 < b) (hb_le : b ≤ dZ) : BudgetSpec dZ 1 where
  τ := ![0]
  b := ![b]
  τ_nonneg := fun l ↦ by fin_cases l; exact le_rfl
  τ_strictMono := fun l₁ l₂ h ↦ by fin_cases l₁; fin_cases l₂; exact absurd h (lt_irrefl _)
  b_pos := fun l ↦ by fin_cases l; exact hb_pos
  b_strictMono := fun l₁ l₂ h ↦ by fin_cases l₁; fin_cases l₂; exact absurd h (lt_irrefl _)
  b_le := fun l ↦ by fin_cases l; exact hb_le
  k_le := hb_pos.trans_le hb_le

/-- Evaluation of the threshold vector of `l0BudgetSpec`. -/
@[simp]
theorem l0BudgetSpec_τ (dZ b : ℕ) (hb_pos : 0 < b) (hb_le : b ≤ dZ) (l : Fin 1) :
    (l0BudgetSpec dZ b hb_pos hb_le).τ l = 0 := by
  fin_cases l
  rfl

/-- Evaluation of the budget vector of `l0BudgetSpec`. -/
@[simp]
theorem l0BudgetSpec_b (dZ b : ℕ) (hb_pos : 0 < b) (hb_le : b ≤ dZ) (l : Fin 1) :
    (l0BudgetSpec dZ b hb_pos hb_le).b l = b := by
  fin_cases l
  rfl

/-- The threshold-group index `U_i(γ) ∈ Fin (K + 1)` of coordinate `i` of `γ`, counting how many
thresholds `spec.τ l` are strictly exceeded by `|γ i|`. -/
noncomputable def groupIndex {dZ K : ℕ} (spec : BudgetSpec dZ K) (γ : EuclideanSpace ℝ (Fin dZ))
    (i : Fin dZ) : Fin (K + 1) :=
  ⟨(Finset.univ.filter fun l : Fin K ↦ spec.τ l < |γ i|).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin K))⟩

/-- Definitional unfolding of `groupIndex`. -/
theorem groupIndex_def {dZ K : ℕ} (spec : BudgetSpec dZ K) (γ : EuclideanSpace ℝ (Fin dZ))
    (i : Fin dZ) :
    groupIndex spec γ i =
      ⟨(Finset.univ.filter fun l : Fin K ↦ spec.τ l < |γ i|).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin K))⟩ :=
  rfl

/-- Coordinate `i` has group index at most `l` if and only if `|γ i| ≤ spec.τ l`. -/
@[simp, grind =]
theorem groupIndex_le_iff {dZ K : ℕ} (spec : BudgetSpec dZ K)
    (γ : EuclideanSpace ℝ (Fin dZ)) (i : Fin dZ) (l : Fin K) :
    (groupIndex spec γ i).val ≤ l.val ↔ |γ i| ≤ spec.τ l := by
  simp only [groupIndex]
  set S : Finset (Fin K) := Finset.univ.filter fun m : Fin K ↦ spec.τ m < |γ i|
  constructor
  · intro hcard
    by_contra hlt
    push Not at hlt
    have hsub : Finset.Iic l ⊆ S := fun m hm ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ m, (spec.τ_strictMono.monotone (Finset.mem_Iic.mp hm)).trans_lt hlt⟩
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hle
    omega
  · intro hle
    have hsub : S ⊆ Finset.Iio l := fun m hm ↦ Finset.mem_Iio.mpr
      (spec.τ_strictMono.lt_iff_lt.mp ((Finset.mem_filter.mp hm).2.trans_le hle))
    have hcard := Finset.card_le_card hsub
    rwa [Fin.card_Iio] at hcard

/-- The budget constraint set `Γ(τ, b) ⊆ ℝ^{dZ}` of vectors `γ` for which at least `spec.b l`
coordinates have group index at most `l`, for every `l : Fin K`. -/
def budgetSet {dZ K : ℕ} (spec : BudgetSpec dZ K) : Set (EuclideanSpace ℝ (Fin dZ)) :=
  {γ | ∀ l : Fin K,
    spec.b l ≤ (Finset.univ.filter fun i : Fin dZ ↦ (groupIndex spec γ i).val ≤ l.val).card}

/-- Definitional unfolding of `budgetSet`. -/
theorem budgetSet_def {dZ K : ℕ} (spec : BudgetSpec dZ K) :
    budgetSet spec =
      {γ | ∀ l : Fin K, spec.b l ≤
        (Finset.univ.filter fun i : Fin dZ ↦ (groupIndex spec γ i).val ≤ l.val).card} :=
  rfl

/-- Membership in `budgetSet spec` expressed directly via coordinatewise threshold counts. -/
@[simp, grind =]
theorem mem_budgetSet_iff {dZ K : ℕ} (spec : BudgetSpec dZ K)
    (γ : EuclideanSpace ℝ (Fin dZ)) :
    γ ∈ budgetSet spec ↔
      ∀ l : Fin K, spec.b l ≤ (Finset.univ.filter fun i : Fin dZ ↦ |γ i| ≤ spec.τ l).card := by
  simp only [budgetSet, Set.mem_ofPred_eq, groupIndex_le_iff]

/-- Membership in the `L₀` budget set `budgetSet (l0BudgetSpec dZ b hb_pos hb_le)` holds if and
only if at least `b` coordinates of `γ` vanish. -/
theorem mem_budgetSet_l0BudgetSpec_iff (dZ b : ℕ) (hb_pos : 0 < b) (hb_le : b ≤ dZ)
    (γ : EuclideanSpace ℝ (Fin dZ)) :
    γ ∈ budgetSet (l0BudgetSpec dZ b hb_pos hb_le) ↔
      b ≤ (Finset.univ.filter fun i : Fin dZ ↦ γ i = 0).card := by
  rw [mem_budgetSet_iff, Fin.forall_fin_one]
  simp [l0BudgetSpec_b, l0BudgetSpec_τ]

/-- The origin belongs to the star kernel of every budget set `budgetSet spec`. -/
theorem zero_mem_starKernel_budgetSet {dZ K : ℕ} (spec : BudgetSpec dZ K) :
    (0 : EuclideanSpace ℝ (Fin dZ)) ∈ Convex.starKernel (budgetSet spec) := by
  rw [zero_mem_starKernel_iff]
  intro γ hγ t ht
  rw [mem_budgetSet_iff] at hγ ⊢
  intro l
  refine (hγ l).trans (Finset.card_le_card fun i hi ↦ ?_)
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨Finset.mem_univ i, ?_⟩
  rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht.1]
  calc
    t * |γ i| ≤ 1 * |γ i| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
    _ = |γ i| := one_mul _
    _ ≤ spec.τ l := hi.2

/-- Every budget set `budgetSet spec` is star-convex. -/
theorem isStarConvex_budgetSet {dZ K : ℕ} (spec : BudgetSpec dZ K) :
    Convex.IsStarConvex (budgetSet spec) :=
  isStarConvex_of_zero_mem_starKernel (zero_mem_starKernel_budgetSet spec)

/-- The star kernel of any budget set `budgetSet spec` is convex. -/
theorem convex_starKernel_budget {dZ K : ℕ} (spec : BudgetSpec dZ K) :
    Convex ℝ (Convex.starKernel (budgetSet spec)) :=
  Convex.convex_starKernel (budgetSet spec)

/-- When `0 < K`, the closed `ℓ∞`-box of radius `spec.τ ⟨0, hk⟩` around the origin is contained
in `Convex.starKernel (budgetSet spec)`. -/
theorem box_subset_starKernel_budgetSet {dZ K : ℕ} (spec : BudgetSpec dZ K) (hk : 0 < K) :
    {γ : EuclideanSpace ℝ (Fin dZ) | ∀ i : Fin dZ, |γ i| ≤ spec.τ ⟨0, hk⟩} ⊆
      Convex.starKernel (budgetSet spec) := by
  intro γ₀ hγ₀
  rw [Convex.mem_starKernel_iff_forall_Icc]
  intro γ hγ t ht
  rw [mem_budgetSet_iff] at hγ ⊢
  intro l
  refine (hγ l).trans (Finset.card_le_card fun i hi ↦ ?_)
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨Finset.mem_univ i, ?_⟩
  have hτ0l : spec.τ ⟨0, hk⟩ ≤ spec.τ l :=
    spec.τ_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le l.val))
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  have ht1 : t * |γ₀ i| ≤ t * spec.τ l :=
    mul_le_mul_of_nonneg_left ((hγ₀ i).trans hτ0l) ht.1
  have ht2 : (1 - t) * |γ i| ≤ (1 - t) * spec.τ l :=
    mul_le_mul_of_nonneg_left hi.2 h1t
  calc
    |t * γ₀ i + (1 - t) * γ i|
      ≤ |t * γ₀ i| + |(1 - t) * γ i| := abs_add_le _ _
    _ = t * |γ₀ i| + (1 - t) * |γ i| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg h1t]
    _ ≤ t * spec.τ l + (1 - t) * spec.τ l := add_le_add ht1 ht2
    _ = spec.τ l := by ring

/-- Budget sets are not convex in general: in `ℝ²` with `τ = ![1]` and `b = ![1]`, the budget
set is the non-convex cross `{γ | |γ₀| ≤ 1 ∨ |γ₁| ≤ 1}`. -/
theorem exists_not_convex_budgetSet :
    ∃ spec : BudgetSpec 2 1, ¬ Convex ℝ (budgetSet spec) := by
  let spec : BudgetSpec 2 1 :=
    { τ := ![1]
      b := ![1]
      τ_nonneg := fun l ↦ by fin_cases l; norm_num
      τ_strictMono := fun l₁ l₂ h ↦ by fin_cases l₁; fin_cases l₂; exact absurd h (lt_irrefl _)
      b_pos := fun l ↦ by fin_cases l; norm_num
      b_strictMono := fun l₁ l₂ h ↦ by fin_cases l₁; fin_cases l₂; exact absurd h (lt_irrefl _)
      b_le := fun l ↦ by fin_cases l; norm_num
      k_le := by norm_num }
  refine ⟨spec, fun hconv ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![0, 4] : Fin 2 → ℝ)
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![4, 0] : Fin 2 → ℝ)
  have hx : x ∈ budgetSet spec := (mem_budgetSet_iff spec x).mpr fun l ↦ by
    fin_cases l
    exact Finset.card_pos.mpr ⟨0, by simp [x, spec]⟩
  have hy : y ∈ budgetSet spec := (mem_budgetSet_iff spec y).mpr fun l ↦ by
    fin_cases l
    exact Finset.card_pos.mpr ⟨1, by simp [y, spec]⟩
  have hmid := hconv hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [mem_budgetSet_iff] at hmid
  have hcard := hmid 0
  have hempty :
      (Finset.univ.filter fun i : Fin 2 ↦ |((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) i| ≤ spec.τ 0) =
        ∅ := by
    ext i
    fin_cases i <;> simp [x, y, spec] <;> norm_num
  rw [hempty, Finset.card_empty] at hcard
  exact absurd hcard (by simp [spec])

end BudgetSets

/-! ### Cuboid decomposition and combinatorial cardinalities -/

section CuboidsAndCombinatorics

/-- The finite set `Σ_b` of discrete threshold-group assignments `U : Fin dZ → Fin (K + 1)`
satisfying `spec.b l ≤ #{i | U i ≤ l}` for every `l : Fin K`. -/
def SigmaB {dZ K : ℕ} (spec : BudgetSpec dZ K) : Finset (Fin dZ → Fin (K + 1)) :=
  Finset.univ.filter fun U ↦
    ∀ l : Fin K, spec.b l ≤ (Finset.univ.filter fun i : Fin dZ ↦ (U i).val ≤ l.val).card

/-- Definitional unfolding of `SigmaB`. -/
theorem SigmaB_def {dZ K : ℕ} (spec : BudgetSpec dZ K) :
    SigmaB spec = Finset.univ.filter fun U ↦
      ∀ l : Fin K, spec.b l ≤ (Finset.univ.filter fun i : Fin dZ ↦ (U i).val ≤ l.val).card :=
  rfl

/-- Membership characterization of `SigmaB`. -/
@[simp]
theorem mem_SigmaB_iff {dZ K : ℕ} (spec : BudgetSpec dZ K) (U : Fin dZ → Fin (K + 1)) :
    U ∈ SigmaB spec ↔
      ∀ l : Fin K, spec.b l ≤ (Finset.univ.filter fun i : Fin dZ ↦ (U i).val ≤ l.val).card := by
  simp [SigmaB]

/-- The finite set `Σ_b^{(max)}` of maximally relaxed assignments `U : Fin dZ → Fin (K + 1)`
satisfying `#{i | U i ≤ l} = spec.b l` for every `l : Fin K`. -/
def SigmaBMax {dZ K : ℕ} (spec : BudgetSpec dZ K) : Finset (Fin dZ → Fin (K + 1)) :=
  Finset.univ.filter fun U ↦
    ∀ l : Fin K, (Finset.univ.filter fun i : Fin dZ ↦ (U i).val ≤ l.val).card = spec.b l

/-- Definitional unfolding of `SigmaBMax`. -/
theorem SigmaBMax_def {dZ K : ℕ} (spec : BudgetSpec dZ K) :
    SigmaBMax spec = Finset.univ.filter fun U ↦
      ∀ l : Fin K, (Finset.univ.filter fun i : Fin dZ ↦ (U i).val ≤ l.val).card = spec.b l :=
  rfl

/-- Membership characterization of `SigmaBMax`. -/
@[simp]
theorem mem_SigmaBMax_iff {dZ K : ℕ} (spec : BudgetSpec dZ K) (U : Fin dZ → Fin (K + 1)) :
    U ∈ SigmaBMax spec ↔
      ∀ l : Fin K, (Finset.univ.filter fun i : Fin dZ ↦ (U i).val ≤ l.val).card = spec.b l := by
  simp [SigmaBMax]

/-- Every maximally relaxed assignment belongs to `SigmaB spec`. -/
theorem SigmaBMax_subset_SigmaB {dZ K : ℕ} (spec : BudgetSpec dZ K) :
    SigmaBMax spec ⊆ SigmaB spec := by
  intro U hU
  rw [mem_SigmaBMax_iff] at hU
  rw [mem_SigmaB_iff]
  exact fun l ↦ (hU l).ge

/-- `SigmaBMax spec` consists precisely of the maximal elements of `SigmaB spec` under the
componentwise partial order. -/
theorem mem_SigmaBMax_iff_maximal {dZ K : ℕ} (spec : BudgetSpec dZ K)
    (U : Fin dZ → Fin (K + 1)) :
    U ∈ SigmaBMax spec ↔
      U ∈ SigmaB spec ∧ ∀ V ∈ SigmaB spec, (∀ i : Fin dZ, U i ≤ V i) → V = U := by
  constructor
  · intro hU
    refine ⟨SigmaBMax_subset_SigmaB spec hU, fun V hV hUV ↦ ?_⟩
    rw [mem_SigmaBMax_iff] at hU
    rw [mem_SigmaB_iff] at hV
    have hfilter_eq : ∀ l : Fin K,
        (Finset.univ.filter fun i : Fin dZ ↦ (V i).val ≤ l.val) =
          (Finset.univ.filter fun i : Fin dZ ↦ (U i).val ≤ l.val) := by
      intro l
      refine Finset.eq_of_subset_of_card_le (fun i hi ↦ ?_) (by rw [hU l]; exact hV l)
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ i, (Fin.le_def.mp (hUV i)).trans hi.2⟩
    funext i
    apply Fin.ext
    apply le_antisymm _ (Fin.le_def.mp (hUV i))
    by_contra hlt
    push Not at hlt
    let l : Fin K := ⟨(U i).val, lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp (V i).isLt)⟩
    have hiU : i ∈ Finset.univ.filter fun j : Fin dZ ↦ (U j).val ≤ l.val := by simp [l]
    rw [← hfilter_eq l, Finset.mem_filter] at hiU
    exact absurd hiU.2 (not_le_of_gt hlt)
  · rintro ⟨hU, hmax⟩
    rw [mem_SigmaBMax_iff]
    rw [mem_SigmaB_iff] at hU
    by_contra hex
    push Not at hex
    obtain ⟨l₀, hl₀⟩ := hex
    have hlt₀ : spec.b l₀ < (Finset.univ.filter fun i : Fin dZ ↦ (U i).val ≤ l₀.val).card :=
      lt_of_le_of_ne (hU l₀) (Ne.symm hl₀)
    set S : Finset (Fin dZ) := Finset.univ.filter fun i : Fin dZ ↦ (U i).val ≤ l₀.val
    obtain ⟨i₀, hi₀S, hi₀_max⟩ := Finset.exists_max_image S (fun i ↦ (U i).val)
      (Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hlt₀))
    have hi₀_le : (U i₀).val ≤ l₀.val := (Finset.mem_filter.mp hi₀S).2
    let V : Fin dZ → Fin (K + 1) := fun i ↦
      if i = i₀ then ⟨l₀.val + 1, Nat.succ_lt_succ l₀.isLt⟩ else U i
    have hV_mem : V ∈ SigmaB spec := by
      rw [mem_SigmaB_iff]
      intro l
      by_cases hmid : (U i₀).val ≤ l.val ∧ l.val ≤ l₀.val
      · have hsub : S \ {i₀} ⊆ Finset.univ.filter fun i : Fin dZ ↦ (V i).val ≤ l.val := by
          intro i hi
          rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ i, ?_⟩
          simp only [V]
          split_ifs with heq
          · exact absurd heq hi.2
          · exact (hi₀_max i hi.1).trans hmid.1
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_sdiff, Finset.singleton_inter_of_mem hi₀S, Finset.card_singleton] at hcard
        have hbl : spec.b l ≤ spec.b l₀ := spec.b_strictMono.monotone (Fin.le_def.mpr hmid.2)
        omega
      · have hfilt : (Finset.univ.filter fun i : Fin dZ ↦ (V i).val ≤ l.val) =
            Finset.univ.filter fun i : Fin dZ ↦ (U i).val ≤ l.val := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, V]
          split_ifs with heq
          · subst heq
            rcases (by omega : l.val < (U i).val ∨ l₀.val < l.val) with hlt | hlt0
            · have h1 : ¬ (l₀.val + 1 ≤ l.val) := by omega
              have h2 : ¬ ((U i).val ≤ l.val) := by omega
              simp [h1, h2]
            · have h1 : l₀.val + 1 ≤ l.val := hlt0
              have h2 : (U i).val ≤ l.val := hi₀_le.trans hlt0.le
              simp [h1, h2]
          · rfl
        rw [hfilt]
        exact hU l
    have hUV : ∀ i : Fin dZ, U i ≤ V i := fun i ↦ by
      rw [Fin.le_def]
      dsimp only [V]
      split_ifs with heq
      · subst heq
        exact hi₀_le.trans (Nat.le_succ _)
      · exact le_rfl
    have hi₀_eq : (V i₀).val = (U i₀).val := congrArg Fin.val (congrFun (hmax V hV_mem hUV) i₀)
    simp only [V, ↓reduceIte] at hi₀_eq
    omega

/-- The axis-aligned closed cuboid `Γ̃_U ⊆ ℝ^{dZ}` associated with an assignment
`U : Fin dZ → Fin (K + 1)`, consisting of vectors `γ` with `|γ i| ≤ spec.τ l` whenever
`U i ≤ l`. -/
def cuboid {dZ K : ℕ} (spec : BudgetSpec dZ K) (U : Fin dZ → Fin (K + 1)) :
    Set (EuclideanSpace ℝ (Fin dZ)) :=
  {γ | ∀ i : Fin dZ, ∀ l : Fin K, (U i).val ≤ l.val → |γ i| ≤ spec.τ l}

/-- Definitional unfolding of `cuboid`. -/
theorem cuboid_def {dZ K : ℕ} (spec : BudgetSpec dZ K) (U : Fin dZ → Fin (K + 1)) :
    cuboid spec U = {γ | ∀ i : Fin dZ, ∀ l : Fin K, (U i).val ≤ l.val → |γ i| ≤ spec.τ l} :=
  rfl

/-- Membership characterization of `cuboid`. -/
@[simp, grind =]
theorem mem_cuboid_iff {dZ K : ℕ} (spec : BudgetSpec dZ K) (U : Fin dZ → Fin (K + 1))
    (γ : EuclideanSpace ℝ (Fin dZ)) :
    γ ∈ cuboid spec U ↔ ∀ i : Fin dZ, ∀ l : Fin K, (U i).val ≤ l.val → |γ i| ≤ spec.τ l :=
  Iff.rfl

/-- Every cuboid `cuboid spec U` is convex. -/
theorem convex_cuboid {dZ K : ℕ} (spec : BudgetSpec dZ K) (U : Fin dZ → Fin (K + 1)) :
    Convex ℝ (cuboid spec U) := by
  intro γ₁ hγ₁ γ₂ hγ₂ a b ha hb hab
  rw [mem_cuboid_iff] at hγ₁ hγ₂ ⊢
  intro i l hil
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  have ht1 : a * |γ₁ i| ≤ a * spec.τ l := mul_le_mul_of_nonneg_left (hγ₁ i l hil) ha
  have ht2 : b * |γ₂ i| ≤ b * spec.τ l := mul_le_mul_of_nonneg_left (hγ₂ i l hil) hb
  calc
    |a * γ₁ i + b * γ₂ i|
      ≤ |a * γ₁ i| + |b * γ₂ i| := abs_add_le _ _
    _ = a * |γ₁ i| + b * |γ₂ i| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * spec.τ l + b * spec.τ l := add_le_add ht1 ht2
    _ = spec.τ l := by rw [← add_mul, hab, one_mul]

/-- For any valid assignment `U ∈ SigmaB spec`, the cuboid `cuboid spec U` is contained in
`budgetSet spec`. -/
theorem cuboid_subset_budgetSet {dZ K : ℕ} (spec : BudgetSpec dZ K)
    {U : Fin dZ → Fin (K + 1)} (hU : U ∈ SigmaB spec) :
    cuboid spec U ⊆ budgetSet spec := by
  intro γ hγ
  rw [mem_SigmaB_iff] at hU
  rw [mem_cuboid_iff] at hγ
  rw [mem_budgetSet_iff]
  intro l
  refine (hU l).trans (Finset.card_le_card fun i hi ↦ ?_)
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨Finset.mem_univ i, hγ i l hi.2⟩

/-- The group-index vector `groupIndex spec γ` of any point `γ ∈ budgetSet spec` belongs to
`SigmaB spec`. -/
theorem groupIndex_mem_SigmaB {dZ K : ℕ} (spec : BudgetSpec dZ K)
    {γ : EuclideanSpace ℝ (Fin dZ)} (hγ : γ ∈ budgetSet spec) :
    groupIndex spec γ ∈ SigmaB spec := by
  simpa [SigmaB, budgetSet] using hγ

private theorem exists_le_mem_SigmaBMax {dZ K : ℕ} (spec : BudgetSpec dZ K)
    {U₀ : Fin dZ → Fin (K + 1)} (hU₀ : U₀ ∈ SigmaB spec) :
    ∃ Umax ∈ SigmaBMax spec, ∀ i : Fin dZ, U₀ i ≤ Umax i := by
  set S : Finset (Fin dZ → Fin (K + 1)) :=
    (SigmaB spec).filter fun V ↦ ∀ i : Fin dZ, U₀ i ≤ V i
  obtain ⟨Umax, hUmaxS, hUmax⟩ := Finset.exists_max_image S
    (fun V ↦ ∑ i : Fin dZ, (V i).val) ⟨U₀, Finset.mem_filter.mpr ⟨hU₀, fun _ ↦ le_rfl⟩⟩
  rw [Finset.mem_filter] at hUmaxS
  refine ⟨Umax, (mem_SigmaBMax_iff_maximal spec Umax).mpr ⟨hUmaxS.1, fun V hV hUV ↦ ?_⟩, hUmaxS.2⟩
  have hsum_le : ∑ i : Fin dZ, (V i).val ≤ ∑ i : Fin dZ, (Umax i).val :=
    hUmax V (Finset.mem_filter.mpr ⟨hV, fun i ↦ (hUmaxS.2 i).trans (hUV i)⟩)
  have hle_sum : ∑ i : Fin dZ, (Umax i).val ≤ ∑ i : Fin dZ, (V i).val :=
    Finset.sum_le_sum fun i _ ↦ Fin.le_def.mp (hUV i)
  funext i
  apply Fin.ext
  exact ((Finset.sum_eq_sum_iff_of_le (fun j _ ↦ Fin.le_def.mp (hUV j))).mp
    (le_antisymm hle_sum hsum_le) i (Finset.mem_univ i)).symm

/-- The budget set `budgetSet spec` equals the finite union of the convex cuboids `cuboid spec U`
indexed by `U ∈ SigmaBMax spec`. -/
theorem budgetSet_eq_iUnion_SigmaBMax {dZ K : ℕ} (spec : BudgetSpec dZ K) :
    budgetSet spec = ⋃ U ∈ SigmaBMax spec, cuboid spec U := by
  ext γ
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · intro hγ
    obtain ⟨Umax, hUmax, hle⟩ := exists_le_mem_SigmaBMax spec (groupIndex_mem_SigmaB spec hγ)
    refine ⟨Umax, hUmax, (mem_cuboid_iff spec Umax γ).mpr fun i l hil ↦ ?_⟩
    exact (groupIndex_le_iff spec γ i l).mp ((Fin.le_def.mp (hle i)).trans hil)
  · rintro ⟨U, hU, hγ⟩
    exact cuboid_subset_budgetSet spec (SigmaBMax_subset_SigmaB spec hU) hγ

/-- First-order backward differences of a sequence `d : Fin (K + 1) → ℕ`: `d 0` at index `0`,
and `d l - d (l - 1)` for `l > 0`. -/
def cumDiffs {K : ℕ} (d : Fin (K + 1) → ℕ) (l : Fin (K + 1)) : ℕ :=
  if h : l.val = 0 then d 0
  else d l - d ⟨l.val - 1, (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.zero_lt_one).trans l.isLt⟩

/-- Definitional unfolding of `cumDiffs`. -/
theorem cumDiffs_def {K : ℕ} (d : Fin (K + 1) → ℕ) (l : Fin (K + 1)) :
    cumDiffs d l =
      if h : l.val = 0 then d 0
      else d l - d ⟨l.val - 1, (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.zero_lt_one).trans l.isLt⟩ :=
  rfl

/-- At index `0`, `cumDiffs d` evaluates to `d 0`. -/
@[simp]
theorem cumDiffs_zero {K : ℕ} (d : Fin (K + 1) → ℕ) :
    cumDiffs d 0 = d 0 := by
  rw [cumDiffs]
  split_ifs with h
  · rfl
  · exact absurd (Fin.val_zero (n := K + 1)) h

/-- At a positive index `j.succ`, `cumDiffs d` evaluates to `d j.succ - d j.castSucc`. -/
@[simp]
theorem cumDiffs_succ {K : ℕ} (d : Fin (K + 1) → ℕ) (j : Fin K) :
    cumDiffs d j.succ = d j.succ - d j.castSucc := by
  rw [cumDiffs]
  split_ifs with h
  · exact absurd h (Nat.succ_ne_zero j.val)
  · rfl

/-- Telescoping sum of `cumDiffs d` for any monotone sequence `d : Fin (K + 1) → ℕ`. -/
theorem sum_cumDiffs_eq {K : ℕ} {d : Fin (K + 1) → ℕ} (hd : Monotone d) :
    ∑ l : Fin (K + 1), cumDiffs d l = d ⟨K, Nat.lt_succ_self K⟩ := by
  induction K with
  | zero =>
    rw [Fin.sum_univ_one]
    exact cumDiffs_zero d
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]
    have hd_cast : Monotone (fun l : Fin (K + 1) ↦ d l.castSucc) :=
      fun a b hab ↦ hd (Fin.castSucc_le_castSucc_iff.mpr hab)
    have hdiff_cast : ∀ l : Fin (K + 1),
        cumDiffs d l.castSucc = cumDiffs (fun m : Fin (K + 1) ↦ d m.castSucc) l := by
      intro l
      cases l using Fin.cases with
      | zero =>
        have h0 : (0 : Fin (K + 1)).castSucc = (0 : Fin (K + 2)) := rfl
        rw [h0, cumDiffs_zero, cumDiffs_zero]
        rfl
      | succ j =>
        have hs : j.succ.castSucc = j.castSucc.succ := rfl
        rw [hs, cumDiffs_succ, cumDiffs_succ]
        rfl
    simp_rw [hdiff_cast]
    rw [ih hd_cast]
    let kFin : Fin (K + 1) := ⟨K, Nat.lt_succ_self K⟩
    have hlast : (⟨K, Nat.lt_succ_self K⟩ : Fin (K + 1)).castSucc = kFin.castSucc := rfl
    have hsucc : Fin.last (K + 1) = kFin.succ := rfl
    have hlast_rhs : (⟨K + 1, Nat.lt_succ_self (K + 1)⟩ : Fin (K + 2)) = kFin.succ := rfl
    rw [hlast, hsucc, hlast_rhs, cumDiffs_succ]
    have hle : d kFin.castSucc ≤ d kFin.succ := hd (Fin.castSucc_le_succ kFin)
    omega

/-- The block sizes `(b_0, b_1 - b_0, ..., b_{K-1} - b_{K-2}, dZ - b_{K-1})` (and `dZ` when
`K = 0`) of a maximally relaxed assignment in `SigmaBMax spec`. -/
def blockSize {dZ K : ℕ} (spec : BudgetSpec dZ K) (l : Fin (K + 1)) : ℕ :=
  cumDiffs (fun j : Fin (K + 1) ↦ if h : j.val < K then spec.b ⟨j.val, h⟩ else dZ) l

/-- Definitional unfolding of `blockSize`. -/
theorem blockSize_def {dZ K : ℕ} (spec : BudgetSpec dZ K) (l : Fin (K + 1)) :
    blockSize spec l =
      cumDiffs (fun j : Fin (K + 1) ↦ if h : j.val < K then spec.b ⟨j.val, h⟩ else dZ) l :=
  rfl

/-- Evaluation of `blockSize` at the initial threshold group when `0 < K`. -/
@[simp]
theorem blockSize_zero {dZ K : ℕ} (spec : BudgetSpec dZ K) (hk : 0 < K) :
    blockSize spec 0 = spec.b ⟨0, hk⟩ := by
  simp only [blockSize, cumDiffs_zero, Fin.val_zero, hk, ↓reduceDIte]

/-- Evaluation of `blockSize` at interior threshold groups `0 < l < K`. -/
theorem blockSize_interior {dZ K : ℕ} (spec : BudgetSpec dZ K)
    {l : ℕ} (hl_pos : 0 < l) (hl_lt : l < K) :
    blockSize spec ⟨l, Nat.lt_succ_of_lt hl_lt⟩ =
      spec.b ⟨l, hl_lt⟩ - spec.b ⟨l - 1, (Nat.sub_lt hl_pos Nat.zero_lt_one).trans hl_lt⟩ := by
  simp only [blockSize, cumDiffs, hl_pos.ne', ↓reduceDIte, hl_lt,
    (Nat.sub_lt hl_pos Nat.zero_lt_one).trans hl_lt]

/-- Evaluation of `blockSize` at the unconstrained overflow group `K` when `0 < K`. -/
@[simp]
theorem blockSize_last {dZ K : ℕ} (spec : BudgetSpec dZ K) (hk : 0 < K) :
    blockSize spec ⟨K, Nat.lt_succ_self K⟩ =
      dZ - spec.b ⟨K - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
  simp only [blockSize, cumDiffs, hk.ne', ↓reduceDIte, lt_irrefl K,
    Nat.sub_lt hk Nat.zero_lt_one]

/-- Evaluation of `blockSize` when `K = 0`. -/
@[simp]
theorem blockSize_eq_of_zero {dZ : ℕ} (spec : BudgetSpec dZ 0) (l : Fin 1) :
    blockSize spec l = dZ := by
  fin_cases l
  dsimp only
  simp [blockSize]

private theorem blockSeq_monotone {dZ K : ℕ} (spec : BudgetSpec dZ K) :
    Monotone (fun j : Fin (K + 1) ↦ if h : j.val < K then spec.b ⟨j.val, h⟩ else dZ) := by
  intro l₁ l₂ hle
  dsimp only
  split_ifs with h1 h2 h2
  · exact spec.b_strictMono.monotone (Fin.mk_le_mk.mpr hle)
  · exact spec.b_le _
  · omega
  · exact le_rfl

private theorem blockSeq_last {dZ K : ℕ} (spec : BudgetSpec dZ K) :
    (if h : (⟨K, Nat.lt_succ_self K⟩ : Fin (K + 1)).val < K then
      spec.b ⟨(⟨K, Nat.lt_succ_self K⟩ : Fin (K + 1)).val, h⟩ else dZ) = dZ := by
  dsimp only
  split_ifs with h
  · exact absurd h (lt_irrefl K)
  · rfl

/-- The sum of all block sizes `blockSize spec l` over `l : Fin (K + 1)` equals `dZ`. -/
theorem sum_blockSize_eq {dZ K : ℕ} (spec : BudgetSpec dZ K) :
    ∑ l : Fin (K + 1), blockSize spec l = dZ := by
  change (∑ l : Fin (K + 1), cumDiffs _ l) = dZ
  rw [sum_cumDiffs_eq (blockSeq_monotone spec), blockSeq_last spec]

/-- The finite set of valid cumulative count sequences `d : Fin (K + 1) → ℕ` with
`d ⟨K, _⟩ = dZ`, `Monotone d`, and `spec.b l ≤ d l.castSucc` for all `l : Fin K`. -/
def validCumCounts {dZ K : ℕ} (spec : BudgetSpec dZ K) : Finset (Fin (K + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (K + 1) ↦ Finset.range (dZ + 1)).filter fun d ↦
    d ⟨K, Nat.lt_succ_self K⟩ = dZ ∧ Monotone d ∧ ∀ l : Fin K, spec.b l ≤ d l.castSucc

/-- Definitional unfolding of `validCumCounts`. -/
theorem validCumCounts_def {dZ K : ℕ} (spec : BudgetSpec dZ K) :
    validCumCounts spec =
      (Fintype.piFinset fun _ : Fin (K + 1) ↦ Finset.range (dZ + 1)).filter fun d ↦
        d ⟨K, Nat.lt_succ_self K⟩ = dZ ∧ Monotone d ∧ ∀ l : Fin K, spec.b l ≤ d l.castSucc :=
  rfl

/-- Membership characterization of `validCumCounts`. -/
@[simp]
theorem mem_validCumCounts_iff {dZ K : ℕ} (spec : BudgetSpec dZ K) (d : Fin (K + 1) → ℕ) :
    d ∈ validCumCounts spec ↔
      d ⟨K, Nat.lt_succ_self K⟩ = dZ ∧ Monotone d ∧ ∀ l : Fin K, spec.b l ≤ d l.castSucc := by
  simp only [validCumCounts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  rintro ⟨hlast, hmono, _⟩ l
  have hle : d l ≤ d ⟨K, Nat.lt_succ_self K⟩ := hmono (Fin.le_last l)
  omega

private def extendMap {α β : Type*} [DecidableEq α] (y₀ : β) (s : Finset α)
    (g : ∀ a ∈ s, β) (a : α) : β :=
  if h : a ∈ s then g a h else y₀

private theorem extendMap_of_mem {α β : Type*} [DecidableEq α] (y₀ : β) (s : Finset α)
    (g : ∀ a ∈ s, β) {a : α} (ha : a ∈ s) : extendMap y₀ s g a = g a ha := by
  rw [extendMap]; split_ifs; rfl

private theorem extendMap_of_notMem {α β : Type*} [DecidableEq α] (y₀ : β) (s : Finset α)
    (g : ∀ a ∈ s, β) {a : α} (ha : a ∉ s) : extendMap y₀ s g a = y₀ := by
  rw [extendMap]; split_ifs; rfl

private def fiberMaps {α β : Type*} [DecidableEq α] [DecidableEq β]
    (y₀ : β) (s : Finset α) (t : Finset β) (c : β → ℕ) : Finset (α → β) :=
  ((s.pi fun _ ↦ t).map
    ⟨extendMap y₀ s, fun f g hfg ↦ by
      ext a ha
      rw [← extendMap_of_mem y₀ s f ha, ← extendMap_of_mem y₀ s g ha, hfg]⟩).filter
    fun f ↦ ∀ y ∈ t, (s.filter fun a ↦ f a = y).card = c y

private theorem mem_fiberMaps_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (y₀ : β) (s : Finset α) (t : Finset β) (c : β → ℕ) (f : α → β) :
    f ∈ fiberMaps y₀ s t c ↔
      (∀ a ∉ s, f a = y₀) ∧ (∀ a ∈ s, f a ∈ t) ∧
        ∀ y ∈ t, (s.filter fun a ↦ f a = y).card = c y := by
  rw [fiberMaps, Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨⟨g, hg, rfl⟩, hcard⟩
    rw [Finset.mem_pi] at hg
    refine ⟨fun a ha ↦ extendMap_of_notMem y₀ s g ha, fun a ha ↦ ?_, hcard⟩
    change extendMap y₀ s g a ∈ t
    rw [extendMap_of_mem y₀ s g ha]
    exact hg a ha
  · rintro ⟨hout, hin, hcard⟩
    refine ⟨⟨fun a _ ↦ f a, Finset.mem_pi.mpr fun a ha ↦ hin a ha, ?_⟩, hcard⟩
    ext a
    by_cases ha : a ∈ s
    · exact extendMap_of_mem y₀ s (fun a _ ↦ f a) ha
    · exact (extendMap_of_notMem y₀ s (fun a _ ↦ f a) ha).trans (hout a ha).symm

private theorem card_fiberMaps {α β : Type*} [DecidableEq α] [DecidableEq β]
    (y₀ : β) (c : β → ℕ) (t : Finset β) :
    ∀ s : Finset α, ∑ y ∈ t, c y = s.card →
      (fiberMaps y₀ s t c).card = Nat.multinomial t c := by
  induction t using Finset.induction_on with
  | empty =>
    intro s hsum
    rw [Finset.sum_empty] at hsum
    obtain rfl : s = ∅ := Finset.card_eq_zero.mp hsum.symm
    have hsingleton : fiberMaps y₀ (∅ : Finset α) (∅ : Finset β) c = {fun _ ↦ y₀} := by
      ext f; simp [mem_fiberMaps_iff, funext_iff]
    rw [hsingleton, Finset.card_singleton, Nat.multinomial_empty]
  | @insert y t' hy ih =>
    intro s hsum
    rw [Finset.sum_insert hy] at hsum
    let P : Finset (Σ A : Finset α, α → β) :=
      (s.powersetCard (c y)).sigma fun A ↦ fiberMaps y₀ (s \ A) t' c
    have hbij : (fiberMaps y₀ s (insert y t') c).card = P.card := by
      refine (Finset.card_bij (s := P) (t := fiberMaps y₀ s (insert y t') c)
        (fun x _ a ↦ if a ∈ x.1 then y else x.2 a) ?_ ?_ ?_).symm
      · rintro ⟨A, f'⟩ hx
        dsimp only
        rw [Finset.mem_sigma, Finset.mem_powersetCard, mem_fiberMaps_iff] at hx
        dsimp only at hx
        rcases hx with ⟨⟨hAs, hAcard⟩, hf'_out, hf'_in, hf'_card⟩
        rw [mem_fiberMaps_iff]
        refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_, fun z hz ↦ ?_⟩
        · split_ifs with haA
          · exact absurd (hAs haA) ha
          · exact hf'_out a (fun h ↦ ha (Finset.mem_sdiff.mp h).1)
        · split_ifs with haA
          · exact Finset.mem_insert_self y t'
          · exact Finset.mem_insert_of_mem (hf'_in a (Finset.mem_sdiff.mpr ⟨ha, haA⟩))
        · rcases Finset.mem_insert.mp hz with hzy | hz'
          · rw [hzy]
            have hfilt : (s.filter fun a ↦ (if a ∈ A then y else f' a) = y) = A := by
              ext a; rw [Finset.mem_filter]
              refine ⟨fun ⟨has, ha_eq⟩ ↦ ?_, fun haA ↦ ⟨hAs haA, by split_ifs; rfl⟩⟩
              split_ifs at ha_eq with haA
              · exact haA
              · exact absurd (ha_eq ▸ hf'_in a (Finset.mem_sdiff.mpr ⟨has, haA⟩)) hy
            rw [hfilt]
            exact hAcard
          · have hzy : z ≠ y := ne_of_mem_of_not_mem hz' hy
            have hfilt : (s.filter fun a ↦ (if a ∈ A then y else f' a) = z) =
                (s \ A).filter fun a ↦ f' a = z := by
              ext a; simp only [Finset.mem_filter, Finset.mem_sdiff]
              split_ifs with haA
              · exact ⟨fun ⟨_, heq⟩ ↦ absurd heq.symm hzy, fun ⟨⟨_, hna⟩, _⟩ ↦ absurd haA hna⟩
              · exact ⟨fun ⟨has, heq⟩ ↦ ⟨⟨has, haA⟩, heq⟩, fun ⟨⟨has, _⟩, heq⟩ ↦ ⟨has, heq⟩⟩
            rw [hfilt]
            exact hf'_card z hz'
      · rintro ⟨A₁, f₁'⟩ hx₁ ⟨A₂, f₂'⟩ hx₂ h_eq
        dsimp only at h_eq ⊢
        rw [Finset.mem_sigma, Finset.mem_powersetCard, mem_fiberMaps_iff] at hx₁ hx₂
        dsimp only at hx₁ hx₂
        have hA_eq : A₁ = A₂ := by
          have hfilt : ∀ (A : Finset α) (f' : α → β), A ⊆ s → (∀ a ∈ s \ A, f' a ∈ t') →
              A = s.filter fun a ↦ (if a ∈ A then y else f' a) = y := by
            intro A f' hAs hf'; ext a; rw [Finset.mem_filter]
            refine ⟨fun ha ↦ ⟨hAs ha, by split_ifs; rfl⟩, fun ⟨has, ha_eq⟩ ↦ ?_⟩
            split_ifs at ha_eq with ha
            · exact ha
            · exact absurd (ha_eq ▸ hf' a (Finset.mem_sdiff.mpr ⟨has, ha⟩)) hy
          rw [hfilt A₁ f₁' hx₁.1.1 hx₁.2.2.1, hfilt A₂ f₂' hx₂.1.1 hx₂.2.2.1]
          congr 1; ext a; rw [congr_fun h_eq a]
        subst hA_eq; congr 1; ext a
        by_cases ha : a ∈ s \ A₁
        · have hfa := congr_fun h_eq a
          split_ifs at hfa with haA
          · exact absurd haA (Finset.mem_sdiff.mp ha).2
          · exact hfa
        · exact (hx₁.2.1 a ha).trans (hx₂.2.1 a ha).symm
      · intro f hf
        rw [mem_fiberMaps_iff] at hf
        rcases hf with ⟨hf_out, hf_in, hf_card⟩
        let A : Finset α := s.filter fun a ↦ f a = y
        let f' : α → β := fun a ↦ if a ∈ s \ A then f a else y₀
        refine ⟨⟨A, f'⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma, Finset.mem_powersetCard, mem_fiberMaps_iff]
          dsimp only
          refine ⟨⟨Finset.filter_subset _ s, hf_card y (Finset.mem_insert_self y t')⟩,
            fun a ha ↦ ?_, fun a ha ↦ ?_, fun z hz ↦ ?_⟩
          · dsimp only [f']; split_ifs; rfl
          · dsimp only [f']; split_ifs
            have has : a ∈ s := (Finset.mem_sdiff.mp ha).1
            exact Or.resolve_left (Finset.mem_insert.mp (hf_in a has))
              fun heq ↦ (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨has, heq⟩)
          · have hzy : z ≠ y := ne_of_mem_of_not_mem hz hy
            have hfilt : ((s \ A).filter fun a ↦ f' a = z) = s.filter fun a ↦ f a = z := by
              ext a; rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_sdiff]
              constructor
              · rintro ⟨⟨has, haA⟩, heq⟩
                have h1 : f' a = f a := by
                  dsimp only [f']
                  split_ifs with hsa
                  · rfl
                  · exact absurd (Finset.mem_sdiff.mpr ⟨has, haA⟩) hsa
                exact ⟨has, h1 ▸ heq⟩
              · rintro ⟨has, heq⟩
                have haA : a ∉ A := fun h ↦ hzy (heq.symm.trans (Finset.mem_filter.mp h).2)
                have h1 : f' a = f a := by
                  dsimp only [f']
                  split_ifs with hsa
                  · rfl
                  · exact absurd (Finset.mem_sdiff.mpr ⟨has, haA⟩) hsa
                exact ⟨⟨has, haA⟩, h1.trans heq⟩
            rw [hfilt]
            exact hf_card z (Finset.mem_insert_of_mem hz)
        · ext a
          change (if a ∈ A then y else if a ∈ s \ A then f a else y₀) = f a
          split_ifs with haA hsa
          · exact (Finset.mem_filter.mp haA).2.symm
          · rfl
          · exact (hf_out a (fun hs ↦ hsa (Finset.mem_sdiff.mpr ⟨hs, haA⟩))).symm
    rw [hbij, Finset.card_sigma]
    have hconst : ∀ A ∈ s.powersetCard (c y),
        (fiberMaps y₀ (s \ A) t' c).card = Nat.multinomial t' c := by
      intro A hA; rw [Finset.mem_powersetCard] at hA
      refine ih (s \ A) ?_
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA.1, hA.2]; omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
      Finset.card_powersetCard, ← hsum, Nat.multinomial_insert hy c]

private theorem card_filter_fiber_card_eq {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty β]
    (c : β → ℕ) (hsum : ∑ y : β, c y = Fintype.card α) :
    (Finset.univ.filter fun f : α → β ↦
      ∀ y : β, (Finset.univ.filter fun a : α ↦ f a = y).card = c y).card =
      Nat.multinomial Finset.univ c := by
  obtain ⟨y₀⟩ := ‹Nonempty β›
  have hfilt : (Finset.univ.filter fun f : α → β ↦
      ∀ y : β, (Finset.univ.filter fun a : α ↦ f a = y).card = c y) =
      fiberMaps y₀ Finset.univ Finset.univ c := by
    ext f; rw [mem_fiberMaps_iff]; simp
  rw [hfilt]
  exact card_fiberMaps y₀ c Finset.univ Finset.univ (by simpa using hsum)

private theorem fiber_card_eq_cumDiffs {dZ K : ℕ} (U : Fin dZ → Fin (K + 1))
    (d : Fin (K + 1) → ℕ) (hd_mono : Monotone d) (hd_last : d ⟨K, Nat.lt_succ_self K⟩ = dZ) :
    (∀ l : Fin K, (Finset.univ.filter fun i : Fin dZ ↦ (U i).val ≤ l.val).card = d l.castSucc) ↔
      ∀ l : Fin (K + 1), (Finset.univ.filter fun i : Fin dZ ↦ U i = l).card = cumDiffs d l := by
  have hcum_all : (∀ l : Fin K,
      (Finset.univ.filter fun i : Fin dZ ↦ (U i).val ≤ l.val).card = d l.castSucc) ↔
      ∀ l : Fin (K + 1), (Finset.univ.filter fun i : Fin dZ ↦ (U i).val ≤ l.val).card = d l := by
    constructor
    · intro h l
      cases l using Fin.lastCases with
      | last =>
        have huniv : (Finset.univ.filter fun i : Fin dZ ↦ (U i).val ≤ (Fin.last K).val) =
            Finset.univ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_last, true_and, iff_true]
          exact Nat.lt_succ_iff.mp (U i).isLt
        rw [huniv, Finset.card_univ, Fintype.card_fin]
        exact hd_last.symm
      | cast l => exact h l
    · intro h l; exact h l.castSucc
  rw [hcum_all]
  constructor
  · intro hcum l
    cases l using Fin.cases with
    | zero =>
      rw [cumDiffs_zero, ← hcum 0]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_zero,
        Nat.le_zero]
    | succ j =>
      rw [cumDiffs_succ, ← hcum j.succ, ← hcum j.castSucc]
      have hdisj : Disjoint
          (Finset.univ.filter fun i : Fin dZ ↦ (U i).val ≤ j.castSucc.val)
          (Finset.univ.filter fun i : Fin dZ ↦ U i = j.succ) := by
        rw [Finset.disjoint_filter]; intro i _ hle heq
        rw [heq, Fin.val_succ, Fin.val_castSucc] at hle; omega
      have hunion :
          (Finset.univ.filter fun i : Fin dZ ↦ (U i).val ≤ j.castSucc.val) ∪
            (Finset.univ.filter fun i : Fin dZ ↦ U i = j.succ) =
          Finset.univ.filter fun i : Fin dZ ↦ (U i).val ≤ j.succ.val := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]; omega
      rw [← hunion, Finset.card_union_of_disjoint hdisj]; omega
  · intro hfib l
    obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, ∃ hm : m < K + 1, l = ⟨m, hm⟩ := ⟨l.val, l.isLt, rfl⟩
    induction m with
    | zero =>
      change (Finset.univ.filter fun i : Fin dZ ↦ (U i).val ≤ (0 : Fin (K + 1)).val).card = d 0
      rw [← cumDiffs_zero d, ← hfib 0]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_zero,
        Nat.le_zero]
    | succ m ihm =>
      have hm' : m < K + 1 := Nat.lt_of_succ_lt hm
      let j : Fin K := ⟨m, Nat.succ_lt_succ_iff.mp hm⟩
      have hj_cast : j.castSucc = ⟨m, hm'⟩ := rfl
      have hj_succ : j.succ = ⟨m + 1, hm⟩ := rfl
      have hdisj : Disjoint
          (Finset.univ.filter fun i : Fin dZ ↦ (U i).val ≤ (⟨m, hm'⟩ : Fin (K + 1)).val)
          (Finset.univ.filter fun i : Fin dZ ↦ U i = ⟨m + 1, hm⟩) := by
        rw [Finset.disjoint_filter]; intro i _ hle heq; rw [heq] at hle
        exact Nat.not_succ_le_self m hle
      have hunion :
          (Finset.univ.filter fun i : Fin dZ ↦ (U i).val ≤ (⟨m, hm'⟩ : Fin (K + 1)).val) ∪
            (Finset.univ.filter fun i : Fin dZ ↦ U i = ⟨m + 1, hm⟩) =
          Finset.univ.filter fun i : Fin dZ ↦ (U i).val ≤ (⟨m + 1, hm⟩ : Fin (K + 1)).val := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
        omega
      rw [← hunion, Finset.card_union_of_disjoint hdisj, ihm hm', hfib ⟨m + 1, hm⟩,
        ← hj_succ, cumDiffs_succ, hj_cast, hj_succ]
      have hle : d ⟨m, hm'⟩ ≤ d ⟨m + 1, hm⟩ := hd_mono (Fin.mk_le_mk.mpr (Nat.le_succ m))
      omega

/-- The cardinality of `SigmaBMax spec` equals the multinomial coefficient of `blockSize spec`. -/
theorem card_SigmaBMax {dZ K : ℕ} (spec : BudgetSpec dZ K) :
    (SigmaBMax spec).card = Nat.multinomial Finset.univ (blockSize spec) := by
  have hfilt : SigmaBMax spec = Finset.univ.filter fun U : Fin dZ → Fin (K + 1) ↦
      ∀ l : Fin (K + 1),
        (Finset.univ.filter fun i : Fin dZ ↦ U i = l).card = blockSize spec l := by
    ext U
    rw [mem_SigmaBMax_iff, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    have hiff := fiber_card_eq_cumDiffs U _ (blockSeq_monotone spec) (blockSeq_last spec)
    refine ⟨fun h ↦ hiff.mp fun l ↦ ?_, fun h l ↦ ?_⟩
    · change (Finset.univ.filter fun i : Fin dZ ↦ (U i).val ≤ l.val).card =
        if h : l.val < K then spec.b ⟨l.val, h⟩ else dZ
      split_ifs with hl
      · exact h l
      · exact absurd l.isLt hl
    · have hl := hiff.mpr h l
      change (Finset.univ.filter fun i : Fin dZ ↦ (U i).val ≤ l.val).card =
        if h : l.val < K then spec.b ⟨l.val, h⟩ else dZ at hl
      split_ifs at hl with hlt
      · exact hl
      · exact absurd l.isLt hlt
  rw [hfilt]
  convert card_filter_fiber_card_eq (blockSize spec)
    ((sum_blockSize_eq spec).trans (Fintype.card_fin dZ).symm)

/-- Factorial-quotient formula for the cardinality of `SigmaBMax spec`. -/
theorem card_SigmaBMax_eq_factorial_div {dZ K : ℕ} (spec : BudgetSpec dZ K) :
    (SigmaBMax spec).card = dZ ! / ∏ l : Fin (K + 1), (blockSize spec l)! := by
  rw [card_SigmaBMax, Nat.multinomial, sum_blockSize_eq]

/-- The cardinality of `SigmaB spec` equals the sum over `d ∈ validCumCounts spec` of the
multinomial coefficients of `cumDiffs d`. -/
theorem card_SigmaB {dZ K : ℕ} (spec : BudgetSpec dZ K) :
    (SigmaB spec).card =
      ∑ d ∈ validCumCounts spec, Nat.multinomial Finset.univ (cumDiffs d) := by
  let fiberSet : (Fin (K + 1) → ℕ) → Finset (Fin dZ → Fin (K + 1)) := fun d ↦
    Finset.univ.filter fun U : Fin dZ → Fin (K + 1) ↦
      ∀ l : Fin (K + 1), (Finset.univ.filter fun i : Fin dZ ↦ U i = l).card = cumDiffs d l
  have hunion : SigmaB spec = (validCumCounts spec).biUnion fiberSet := by
    ext U
    rw [mem_SigmaB_iff, Finset.mem_biUnion]
    constructor
    · intro hU
      let d : Fin (K + 1) → ℕ := fun l ↦
        (Finset.univ.filter fun i : Fin dZ ↦ (U i).val ≤ l.val).card
      have hd_last : d ⟨K, Nat.lt_succ_self K⟩ = dZ := by
        have huniv : (Finset.univ.filter fun i : Fin dZ ↦ (U i).val ≤ K) = Finset.univ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact Nat.lt_succ_iff.mp (U i).isLt
        dsimp only [d]
        rw [huniv, Finset.card_univ, Fintype.card_fin]
      have hd_mono : Monotone d := fun l₁ l₂ hle ↦ Finset.card_le_card fun i hi ↦ by
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_univ i, hi.2.trans (Fin.le_def.mp hle)⟩
      refine ⟨d, (mem_validCumCounts_iff spec d).mpr ⟨hd_last, hd_mono, hU⟩, ?_⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ U, (fiber_card_eq_cumDiffs U d hd_mono hd_last).mp fun _ ↦ rfl⟩
    · rintro ⟨d, hd, hU⟩
      rw [mem_validCumCounts_iff] at hd
      rw [Finset.mem_filter] at hU
      have hcum := (fiber_card_eq_cumDiffs U d hd.2.1 hd.1).mpr hU.2
      intro l
      rw [hcum l]
      exact hd.2.2 l
  have hdisj : (validCumCounts spec : Set (Fin (K + 1) → ℕ)).PairwiseDisjoint fiberSet := by
    intro d₁ hd₁ d₂ hd₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro U hU₁ hU₂
    rw [Finset.mem_coe, mem_validCumCounts_iff] at hd₁ hd₂
    rw [Finset.mem_filter] at hU₁ hU₂
    have hcum₁ := (fiber_card_eq_cumDiffs U d₁ hd₁.2.1 hd₁.1).mpr hU₁.2
    have hcum₂ := (fiber_card_eq_cumDiffs U d₂ hd₂.2.1 hd₂.1).mpr hU₂.2
    apply hne
    funext l
    cases l using Fin.lastCases with
    | last => exact hd₁.1.trans hd₂.1.symm
    | cast j => exact (hcum₁ j).symm.trans (hcum₂ j)
  rw [hunion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [mem_validCumCounts_iff] at hd
  convert card_filter_fiber_card_eq (cumDiffs d)
    ((sum_cumDiffs_eq hd.2.1).trans (hd.1.trans (Fintype.card_fin dZ).symm))

/-- Factorial-quotient formula for the cardinality of `SigmaB spec`. -/
theorem card_SigmaB_eq_factorial_div {dZ K : ℕ} (spec : BudgetSpec dZ K) :
    (SigmaB spec).card =
      ∑ d ∈ validCumCounts spec, dZ ! / ∏ l : Fin (K + 1), (cumDiffs d l)! := by
  rw [card_SigmaB]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [mem_validCumCounts_iff] at hd
  rw [Nat.multinomial, sum_cumDiffs_eq hd.2.1, hd.1]

end CuboidsAndCombinatorics

/-! ### Scalar critical-knot solver -/

section ScalarSolver

/-- The finite set of critical knot points `((βy i ± spec.τ j) / βΦ i)` where a scalar linear
residual `|βy i - θ * βΦ i|` crosses a budget threshold `spec.τ j`, over all `i` with
`βΦ i ≠ 0` and `j : Fin K`. -/
noncomputable def criticalKnots {dZ K : ℕ} (spec : BudgetSpec dZ K)
    (βΦ : Fin dZ → ℝ) (βy : Fin dZ → ℝ) : Finset ℝ := by
  classical
  exact ((Finset.univ.filter fun i : Fin dZ ↦ βΦ i ≠ 0) ×ˢ (Finset.univ : Finset (Fin K))).biUnion
    fun p ↦ {(βy p.1 - spec.τ p.2) / βΦ p.1, (βy p.1 + spec.τ p.2) / βΦ p.1}

/-- Definitional unfolding of `criticalKnots`. -/
theorem criticalKnots_def {dZ K : ℕ} (spec : BudgetSpec dZ K)
    (βΦ : Fin dZ → ℝ) (βy : Fin dZ → ℝ) :
    criticalKnots spec βΦ βy = by
      classical
      exact ((Finset.univ.filter fun i : Fin dZ ↦ βΦ i ≠ 0) ×ˢ
        (Finset.univ : Finset (Fin K))).biUnion
        fun p ↦ {(βy p.1 - spec.τ p.2) / βΦ p.1, (βy p.1 + spec.τ p.2) / βΦ p.1} :=
  rfl

/-- Membership characterization of `criticalKnots`. -/
@[simp]
theorem mem_criticalKnots_iff {dZ K : ℕ} (spec : BudgetSpec dZ K)
    (βΦ : Fin dZ → ℝ) (βy : Fin dZ → ℝ) (θ : ℝ) :
    θ ∈ criticalKnots spec βΦ βy ↔
      ∃ i : Fin dZ, ∃ j : Fin K, βΦ i ≠ 0 ∧
        (θ = (βy i - spec.τ j) / βΦ i ∨ θ = (βy i + spec.τ j) / βΦ i) := by
  classical
  simp [criticalKnots]

/-- The scalar feasible set computed from the sorted critical knots `L := (criticalKnots ...).sort`
by testing midpoints of adjacent knots (`Set.Icc`), outer test points (`Set.Iic` and `Set.Ici`),
and the knots themselves (`{t}`). -/
noncomputable def budgetIVScalar {dZ K : ℕ} (spec : BudgetSpec dZ K)
    (βΦ : Fin dZ → ℝ) (βy : Fin dZ → ℝ) : Set ℝ := by
  classical
  let P : ℝ → Prop := fun θ ↦ (WithLp.toLp 2 fun i ↦ βy i - θ * βΦ i) ∈ budgetSet spec
  exact match (criticalKnots spec βΦ βy).sort (· ≤ ·) with
  | [] => if P 0 then Set.univ else ∅
  | t₀ :: ts =>
    let L := t₀ :: ts
    let tLast := L.getLast (List.cons_ne_nil t₀ ts)
    (if P (t₀ - 1) then Set.Iic t₀ else ∅) ∪
    (⋃ p ∈ (L.zip L.tail).toFinset, if P ((p.1 + p.2) / 2) then Set.Icc p.1 p.2 else ∅) ∪
    (if P (tLast + 1) then Set.Ici tLast else ∅) ∪
    (⋃ t ∈ L.toFinset, if P t then ({t} : Set ℝ) else ∅)

/-- Definitional unfolding of `budgetIVScalar`. -/
theorem budgetIVScalar_def {dZ K : ℕ} (spec : BudgetSpec dZ K)
    (βΦ : Fin dZ → ℝ) (βy : Fin dZ → ℝ) :
    budgetIVScalar spec βΦ βy = by
      classical
      let P : ℝ → Prop := fun θ ↦ (WithLp.toLp 2 fun i ↦ βy i - θ * βΦ i) ∈ budgetSet spec
      exact match (criticalKnots spec βΦ βy).sort (· ≤ ·) with
      | [] => if P 0 then Set.univ else ∅
      | t₀ :: ts =>
        let L := t₀ :: ts
        let tLast := L.getLast (List.cons_ne_nil t₀ ts)
        (if P (t₀ - 1) then Set.Iic t₀ else ∅) ∪
        (⋃ p ∈ (L.zip L.tail).toFinset, if P ((p.1 + p.2) / 2) then Set.Icc p.1 p.2 else ∅) ∪
        (if P (tLast + 1) then Set.Ici tLast else ∅) ∪
        (⋃ t ∈ L.toFinset, if P t then ({t} : Set ℝ) else ∅) :=
  rfl

private theorem abs_sub_mul_eq_imp_mem_criticalKnots {dZ K : ℕ} (spec : BudgetSpec dZ K)
    (βΦ : Fin dZ → ℝ) (βy : Fin dZ → ℝ) {i : Fin dZ} (hβ : βΦ i ≠ 0) (j : Fin K) {θ : ℝ}
    (heq : |βy i - θ * βΦ i| = spec.τ j) :
    θ ∈ criticalKnots spec βΦ βy := by
  rw [mem_criticalKnots_iff]
  refine ⟨i, j, hβ, ?_⟩
  rcases (abs_eq (spec.τ_nonneg j)).mp heq with hpos | hneg
  · left
    field_simp [hβ]
    linarith
  · right
    field_simp [hβ]
    linarith

private theorem eval_mem_budgetSet_of_no_knot {dZ K : ℕ} (spec : BudgetSpec dZ K)
    (βΦ : Fin dZ → ℝ) (βy : Fin dZ → ℝ) {m θ : ℝ}
    (hm_not : m ∉ criticalKnots spec βΦ βy)
    (hno : ∀ c : ℝ, min m θ < c → c < max m θ → c ∉ criticalKnots spec βΦ βy)
    (hm : (WithLp.toLp 2 fun i ↦ βy i - m * βΦ i) ∈ budgetSet spec) :
    (WithLp.toLp 2 fun i ↦ βy i - θ * βΦ i) ∈ budgetSet spec := by
  rw [mem_budgetSet_iff] at hm ⊢
  intro l
  refine (hm l).trans (Finset.card_le_card fun i hi ↦ ?_)
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨Finset.mem_univ i, ?_⟩
  have him : |βy i - m * βΦ i| ≤ spec.τ l := by simpa using hi.2
  change |βy i - θ * βΦ i| ≤ spec.τ l
  by_cases hβ : βΦ i = 0
  · simpa [hβ] using him
  · by_contra hiθ
    push Not at hiθ
    let g : ℝ → ℝ := fun x ↦ |βy i - x * βΦ i|
    have hg : Continuous g :=
      continuous_abs.comp (continuous_const.sub (continuous_id.mul continuous_const))
    have hc_not : ∀ c ∈ Set.Icc (min m θ) (max m θ), g c ≠ spec.τ l := by
      intro c hc hgc
      have hc_mem : c ∈ criticalKnots spec βΦ βy :=
        abs_sub_mul_eq_imp_mem_criticalKnots spec βΦ βy hβ l hgc
      have hc_ne_θ : c ≠ θ := fun h ↦ hiθ.ne' (h ▸ hgc)
      by_cases hcm : c = m
      · exact hm_not (hcm ▸ hc_mem)
      · rcases le_total m θ with hmθ | hθm
        · rw [min_eq_left hmθ, max_eq_right hmθ] at hc
          exact hno c (by rw [min_eq_left hmθ]; exact lt_of_le_of_ne hc.1 (Ne.symm hcm))
            (by rw [max_eq_right hmθ]; exact lt_of_le_of_ne hc.2 hc_ne_θ) hc_mem
        · rw [min_eq_right hθm, max_eq_left hθm] at hc
          exact hno c (by rw [min_eq_right hθm]; exact lt_of_le_of_ne hc.1 (Ne.symm hc_ne_θ))
            (by rw [max_eq_left hθm]; exact lt_of_le_of_ne hc.2 hcm) hc_mem
    rcases le_total m θ with hmθ | hθm
    · rw [min_eq_left hmθ, max_eq_right hmθ] at hc_not
      obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc hmθ hg.continuousOn ⟨him, hiθ.le⟩
      exact hc_not c hc hgc
    · rw [min_eq_right hθm, max_eq_left hθm] at hc_not
      obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc' hθm hg.continuousOn ⟨him, hiθ.le⟩
      exact hc_not c hc hgc

private theorem sortedLT_head_le {t₀ : ℝ} {ts : List ℝ} (hL : (t₀ :: ts).SortedLT) :
    ∀ x ∈ t₀ :: ts, t₀ ≤ x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact le_rfl
  · exact ((List.sortedLT_cons.mp hL).1 x hx').le

private theorem sortedLT_le_getLast :
    ∀ (ts : List ℝ) (t₀ : ℝ), (t₀ :: ts).SortedLT →
      ∀ x ∈ t₀ :: ts, x ≤ (t₀ :: ts).getLast (List.cons_ne_nil t₀ ts)
  | [], t₀, _, x, hx => by
    simp only [List.getLast_singleton, List.mem_singleton] at hx ⊢
    exact hx.le
  | t₁ :: ts', t₀, hL, x, hx => by
    obtain ⟨hhead, htail⟩ := List.sortedLT_cons.mp hL
    have hlast_eq : (t₀ :: t₁ :: ts').getLast (List.cons_ne_nil t₀ (t₁ :: ts')) =
        (t₁ :: ts').getLast (List.cons_ne_nil t₁ ts') := rfl
    rw [hlast_eq]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact (hhead t₁ List.mem_cons_self).le.trans
        (sortedLT_le_getLast ts' t₁ htail t₁ List.mem_cons_self)
    · exact sortedLT_le_getLast ts' t₁ htail x hx'

private theorem sortedLT_zip_gap :
    ∀ (ts : List ℝ) (t₀ : ℝ), (t₀ :: ts).SortedLT →
      ∀ p ∈ (t₀ :: ts).zip (t₀ :: ts).tail,
        p.1 < p.2 ∧ ∀ x ∈ t₀ :: ts, ¬ (p.1 < x ∧ x < p.2)
  | [], _, _, p, hp => by simp at hp
  | t₁ :: ts', t₀, hL, p, hp => by
    obtain ⟨hhead, htail⟩ := List.sortedLT_cons.mp hL
    have hzip : (t₀ :: t₁ :: ts').zip (t₀ :: t₁ :: ts').tail =
        (t₀, t₁) :: (t₁ :: ts').zip (t₁ :: ts').tail := rfl
    rw [hzip, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · refine ⟨hhead t₁ List.mem_cons_self, fun x hx ⟨h1, h2⟩ ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact lt_irrefl _ h1
      · rcases List.mem_cons.mp hx' with rfl | hx''
        · exact lt_irrefl _ h2
        · exact lt_asymm h2 ((List.sortedLT_cons.mp htail).1 x hx'')
    · obtain ⟨hlt, hno⟩ := sortedLT_zip_gap ts' t₁ htail p hp'
      refine ⟨hlt, fun x hx ⟨h1, h2⟩ ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact lt_asymm h1 (hhead p.1 (List.of_mem_zip hp').1)
      · exact hno x hx' ⟨h1, h2⟩

private theorem sortedLT_trichotomy :
    ∀ (ts : List ℝ) (t₀ : ℝ), (t₀ :: ts).SortedLT →
      ∀ θ : ℝ, θ ∉ t₀ :: ts →
        θ < t₀ ∨ (t₀ :: ts).getLast (List.cons_ne_nil t₀ ts) < θ ∨
          ∃ p ∈ (t₀ :: ts).zip (t₀ :: ts).tail, p.1 < θ ∧ θ < p.2
  | [], t₀, _, θ, hθ => by
    have hne : θ ≠ t₀ := by simpa using hθ
    rcases lt_trichotomy θ t₀ with hlt | rfl | hgt
    · exact Or.inl hlt
    · exact absurd rfl hne
    · exact Or.inr (Or.inl hgt)
  | t₁ :: ts', t₀, hL, θ, hθ => by
    have hne₀ : θ ≠ t₀ := fun h ↦ hθ (h ▸ List.mem_cons_self)
    have hnot₁ : θ ∉ t₁ :: ts' := fun h ↦ hθ (List.mem_cons_of_mem t₀ h)
    obtain ⟨_, htail⟩ := List.sortedLT_cons.mp hL
    rcases sortedLT_trichotomy ts' t₁ htail θ hnot₁ with hlt₁ | hlast | ⟨p, hp, h1, h2⟩
    · rcases lt_trichotomy θ t₀ with hlt₀ | rfl | hgt₀
      · exact Or.inl hlt₀
      · exact absurd rfl hne₀
      · exact Or.inr (Or.inr ⟨(t₀, t₁), by simp, hgt₀, hlt₁⟩)
    · exact Or.inr (Or.inl hlast)
    · exact Or.inr (Or.inr ⟨p, List.mem_cons_of_mem _ hp, h1, h2⟩)

/-- Exact soundness and completeness of `budgetIVScalar`: a scalar parameter `θ : ℝ` belongs to
`budgetIVScalar spec βΦ βy` if and only if `βy - θ • βΦ ∈ budgetSet spec`. -/
@[simp, grind =]
theorem mem_budgetIVScalar_iff {dZ K : ℕ} (spec : BudgetSpec dZ K)
    (βΦ : Fin dZ → ℝ) (βy : Fin dZ → ℝ) (θ : ℝ) :
    θ ∈ budgetIVScalar spec βΦ βy ↔
      (WithLp.toLp 2 fun i ↦ βy i - θ * βΦ i) ∈ budgetSet spec := by
  classical
  let P : ℝ → Prop := fun x ↦ (WithLp.toLp 2 fun i ↦ βy i - x * βΦ i) ∈ budgetSet spec
  change θ ∈ budgetIVScalar spec βΦ βy ↔ P θ
  rw [budgetIVScalar_def]
  dsimp only
  set L : List ℝ := (criticalKnots spec βΦ βy).sort (· ≤ ·)
  have hL_sorted : L.SortedLT := (criticalKnots spec βΦ βy).sortedLT_sort
  have hL_mem : ∀ x : ℝ, x ∈ L ↔ x ∈ criticalKnots spec βΦ βy :=
    fun x ↦ (criticalKnots spec βΦ βy).mem_sort (· ≤ ·)
  cases hL : L with
  | nil =>
    have hempty : ∀ x : ℝ, x ∉ criticalKnots spec βΦ βy := fun x hx ↦
      List.not_mem_nil (hL ▸ (hL_mem x).mpr hx)
    split_ifs with h0
    · simp only [Set.mem_univ, true_iff]
      exact eval_mem_budgetSet_of_no_knot spec βΦ βy (hempty 0) (fun c _ _ ↦ hempty c) h0
    · simp only [Set.mem_empty_iff_false, false_iff]
      exact fun hθ ↦
        h0 (eval_mem_budgetSet_of_no_knot spec βΦ βy (hempty θ) (fun c _ _ ↦ hempty c) hθ)
  | cons t₀ ts =>
    rw [hL] at hL_sorted
    have hL_mem' : ∀ x : ℝ, x ∈ t₀ :: ts ↔ x ∈ criticalKnots spec βΦ βy := fun x ↦ by
      rw [← hL, hL_mem]
    set tLast : ℝ := (t₀ :: ts).getLast (List.cons_ne_nil t₀ ts)
    have hleft_not : t₀ - 1 ∉ criticalKnots spec βΦ βy := fun hmem ↦ by
      have hle := sortedLT_head_le hL_sorted (t₀ - 1) ((hL_mem' _).mpr hmem)
      linarith
    have hright_not : tLast + 1 ∉ criticalKnots spec βΦ βy := fun hmem ↦ by
      have hle := sortedLT_le_getLast ts t₀ hL_sorted (tLast + 1) ((hL_mem' _).mpr hmem)
      linarith
    constructor
    · intro hmem
      simp only [Set.mem_union, Set.mem_iUnion, exists_prop] at hmem
      rcases hmem with ((hleft | ⟨p, hp, hmid⟩) | hright) | ⟨t, _, hpt⟩
      · split_ifs at hleft with hP
        · rw [Set.mem_Iic] at hleft
          refine eval_mem_budgetSet_of_no_knot spec βΦ βy hleft_not (fun c _ hcmax hc_mem ↦ ?_) hP
          have hc_lt : c < t₀ := hcmax.trans_le (max_le (by linarith) hleft)
          exact absurd (sortedLT_head_le hL_sorted c ((hL_mem' c).mpr hc_mem)) (not_le_of_gt hc_lt)
        · exact absurd hleft (Set.notMem_empty θ)
      · rw [List.mem_toFinset] at hp
        obtain ⟨_, hp_no⟩ := sortedLT_zip_gap ts t₀ hL_sorted p hp
        split_ifs at hmid with hP
        · rw [Set.mem_Icc] at hmid
          have hm_not : (p.1 + p.2) / 2 ∉ criticalKnots spec βΦ βy := fun hmem ↦
            hp_no _ ((hL_mem' _).mpr hmem) ⟨by linarith, by linarith⟩
          refine eval_mem_budgetSet_of_no_knot spec βΦ βy hm_not (fun c hcmin hcmax hc_mem ↦ ?_) hP
          exact hp_no c ((hL_mem' c).mpr hc_mem)
            ⟨(le_min (by linarith) hmid.1).trans_lt hcmin,
              hcmax.trans_le (max_le (by linarith) hmid.2)⟩
        · exact absurd hmid (Set.notMem_empty θ)
      · split_ifs at hright with hP
        · rw [Set.mem_Ici] at hright
          refine eval_mem_budgetSet_of_no_knot spec βΦ βy hright_not
            (fun c hcmin _ hc_mem ↦ ?_) hP
          have hc_gt : tLast < c := (le_min (by linarith) hright).trans_lt hcmin
          exact absurd (sortedLT_le_getLast ts t₀ hL_sorted c ((hL_mem' c).mpr hc_mem))
            (not_le_of_gt hc_gt)
        · exact absurd hright (Set.notMem_empty θ)
      · split_ifs at hpt with hP
        · rw [Set.mem_singleton_iff] at hpt
          exact hpt ▸ hP
        · exact absurd hpt (Set.notMem_empty θ)
    · intro hPθ
      simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
      by_cases hθL : θ ∈ t₀ :: ts
      · refine Or.inr ⟨θ, List.mem_toFinset.mpr hθL, ?_⟩
        dsimp only [P] at hPθ
        simp only [hPθ, ↓reduceIte]
        exact Set.mem_singleton θ
      · have hθ_not : θ ∉ criticalKnots spec βΦ βy := fun h ↦ hθL ((hL_mem' θ).mpr h)
        rcases sortedLT_trichotomy ts t₀ hL_sorted θ hθL with hlt | hgt | ⟨p, hp, h1, h2⟩
        · have hPleft : P (t₀ - 1) := eval_mem_budgetSet_of_no_knot spec βΦ βy hθ_not
            (fun c _ hcmax hc_mem ↦ absurd
              (sortedLT_head_le hL_sorted c ((hL_mem' c).mpr hc_mem))
              (not_le_of_gt (lt_trans hcmax (max_lt hlt (by linarith))))) hPθ
          refine Or.inl (Or.inl (Or.inl ?_))
          dsimp only [P] at hPleft
          simp only [hPleft, ↓reduceIte, Set.mem_Iic]
          exact hlt.le
        · have hPright : P (tLast + 1) := eval_mem_budgetSet_of_no_knot spec βΦ βy hθ_not
            (fun c hcmin _ hc_mem ↦ absurd
              (sortedLT_le_getLast ts t₀ hL_sorted c ((hL_mem' c).mpr hc_mem))
              (not_le_of_gt ((lt_min hgt (by linarith)).trans hcmin))) hPθ
          refine Or.inl (Or.inr ?_)
          dsimp only [P, tLast] at hPright
          simp only [hPright, ↓reduceIte, Set.mem_Ici]
          exact hgt.le
        · obtain ⟨_, hp_no⟩ := sortedLT_zip_gap ts t₀ hL_sorted p hp
          have hPmid : P ((p.1 + p.2) / 2) := eval_mem_budgetSet_of_no_knot spec βΦ βy hθ_not
            (fun c hcmin hcmax hc_mem ↦ hp_no c ((hL_mem' c).mpr hc_mem)
              ⟨(lt_min h1 (by linarith)).trans hcmin,
                lt_trans hcmax (max_lt h2 (by linarith))⟩) hPθ
          refine Or.inl (Or.inl (Or.inr ⟨p, List.mem_toFinset.mpr hp, ?_⟩))
          dsimp only [P] at hPmid
          simp only [hPmid, ↓reduceIte, Set.mem_Icc]
          exact ⟨h1.le, h2.le⟩

/-- The residual budget at threshold tier `j : Fin K` after subtracting all zero-slope
candidate instruments `i` with `βΦ i = 0` and `|βy i| ≤ spec.τ j`. -/
noncomputable def adjustedScalarBudget {dZ K : ℕ} (spec : BudgetSpec dZ K)
    (βΦ βy : Fin dZ → ℝ) (j : Fin K) : ℤ :=
  (spec.b j : ℤ) - (Finset.univ.filter fun i : Fin dZ ↦ βΦ i = 0 ∧ |βy i| ≤ spec.τ j).card

/-- Definitional unfolding of `adjustedScalarBudget`. -/
theorem adjustedScalarBudget_def {dZ K : ℕ} (spec : BudgetSpec dZ K)
    (βΦ βy : Fin dZ → ℝ) (j : Fin K) :
    adjustedScalarBudget spec βΦ βy j =
      (spec.b j : ℤ) -
        (Finset.univ.filter fun i : Fin dZ ↦ βΦ i = 0 ∧ |βy i| ≤ spec.τ j).card :=
  rfl

/-- Evaluation lemma for `adjustedScalarBudget`. -/
@[simp]
theorem adjustedScalarBudget_apply {dZ K : ℕ} (spec : BudgetSpec dZ K)
    (βΦ βy : Fin dZ → ℝ) (j : Fin K) :
    adjustedScalarBudget spec βΦ βy j =
      (spec.b j : ℤ) -
        (Finset.univ.filter fun i : Fin dZ ↦ βΦ i = 0 ∧ |βy i| ≤ spec.τ j).card :=
  rfl

/-- The scalar feasible set `budgetIVScalar spec βΦ βy` equals all of `ℝ` (unidentifiable)
if and only if `adjustedScalarBudget spec βΦ βy j ≤ 0` for every `j : Fin K`. -/
theorem budgetIVScalar_eq_univ_iff_adjustedScalarBudget_nonpos {dZ K : ℕ} (spec : BudgetSpec dZ K)
    (βΦ βy : Fin dZ → ℝ) :
    budgetIVScalar spec βΦ βy = Set.univ ↔
      ∀ j : Fin K, adjustedScalarBudget spec βΦ βy j ≤ 0 := by
  rw [Set.eq_univ_iff_forall]
  simp_rw [mem_budgetIVScalar_iff, mem_budgetSet_iff, adjustedScalarBudget]
  constructor
  · intro huniv j
    let M : ℝ := 1 + ∑ x ∈ criticalKnots spec βΦ βy, |x|
    have hM_gt : ∀ x ∈ criticalKnots spec βΦ βy, x < M := fun x hx ↦ by
      have hx_le : x ≤ ∑ y ∈ criticalKnots spec βΦ βy, |y| :=
        (le_abs_self x).trans (Finset.single_le_sum (fun y _ ↦ abs_nonneg y) hx)
      linarith
    have hfilt : (Finset.univ.filter fun i : Fin dZ ↦
        |(WithLp.toLp 2 fun k ↦ βy k - M * βΦ k) i| ≤ spec.τ j) =
        Finset.univ.filter fun i : Fin dZ ↦ βΦ i = 0 ∧ |βy i| ≤ spec.τ j := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hi
        by_cases hβ : βΦ i = 0
        · exact ⟨hβ, by simpa [hβ] using hi⟩
        · exfalso
          rcases lt_trichotomy (βΦ i) 0 with hneg | hzero | hpos
          · have hlt : (βy i - spec.τ j) / βΦ i < M :=
              hM_gt _ ((mem_criticalKnots_iff spec βΦ βy _).mpr ⟨i, j, hβ, Or.inl rfl⟩)
            have hmul : M * βΦ i < βy i - spec.τ j := by
              have := mul_lt_mul_of_neg_right hlt hneg
              rwa [div_mul_cancel₀ _ hβ] at this
            exact absurd hi (not_le_of_gt ((by linarith : spec.τ j < βy i - M * βΦ i).trans_le
              (le_abs_self _)))
          · exact hβ hzero
          · have hlt : (βy i + spec.τ j) / βΦ i < M :=
              hM_gt _ ((mem_criticalKnots_iff spec βΦ βy _).mpr ⟨i, j, hβ, Or.inr rfl⟩)
            have hmul : βy i + spec.τ j < M * βΦ i := by
              have := mul_lt_mul_of_pos_right hlt hpos
              rwa [div_mul_cancel₀ _ hβ] at this
            have habs : spec.τ j < |βy i - M * βΦ i| := by
              have := neg_lt_neg (by linarith : βy i - M * βΦ i < -spec.τ j)
              rw [neg_neg] at this
              exact this.trans_le (neg_le_abs _)
            exact absurd hi (not_le_of_gt habs)
      · rintro ⟨hβ, hy⟩
        simpa [hβ] using hy
    have hcard := huniv M j
    rw [hfilt] at hcard
    omega
  · intro hadj θ j
    have hle : spec.b j ≤
        (Finset.univ.filter fun i : Fin dZ ↦ βΦ i = 0 ∧ |βy i| ≤ spec.τ j).card := by
      have hj := hadj j
      omega
    refine hle.trans (Finset.card_le_card fun i hi ↦ ?_)
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ i, by simpa [hi.2.1] using hi.2.2⟩

/-- Counterexample showing that omitting the absolute value in the zero-slope test
`βΦ i = 0 ∧ βy i ≤ spec.τ j` falsely triggers the unidentifiability check (`≤ 0` for all `j`)
even when `βΦ ≠ 0` and `budgetIVScalar spec βΦ βy ≠ Set.univ`. -/
theorem exists_alg2_missing_abs_counterexample :
    ∃ (spec : BudgetSpec 2 1) (βΦ βy : Fin 2 → ℝ),
      βΦ ≠ 0 ∧
      (∀ j : Fin 1,
        (spec.b j : ℤ) -
          (Finset.univ.filter fun i : Fin 2 ↦ βΦ i = 0 ∧ βy i ≤ spec.τ j).card ≤ 0) ∧
      budgetIVScalar spec βΦ βy ≠ Set.univ := by
  let spec : BudgetSpec 2 1 :=
    { τ := ![1]
      b := ![1]
      τ_nonneg := fun l ↦ by fin_cases l; norm_num
      τ_strictMono := fun l₁ l₂ h ↦ by fin_cases l₁; fin_cases l₂; exact absurd h (lt_irrefl _)
      b_pos := fun l ↦ by fin_cases l; norm_num
      b_strictMono := fun l₁ l₂ h ↦ by fin_cases l₁; fin_cases l₂; exact absurd h (lt_irrefl _)
      b_le := fun l ↦ by fin_cases l; norm_num
      k_le := by norm_num }
  let βΦ : Fin 2 → ℝ := ![0, 1]
  let βy : Fin 2 → ℝ := ![-2, 0]
  refine ⟨spec, βΦ, βy, ?_, ?_, ?_⟩
  · intro hzero
    have h1 : βΦ 1 = 0 := congrFun hzero 1
    simp [βΦ] at h1
  · intro j
    fin_cases j
    dsimp only
    have hmem : (0 : Fin 2) ∈
        Finset.univ.filter fun i : Fin 2 ↦ βΦ i = 0 ∧ βy i ≤ spec.τ 0 := by
      simp [βΦ, βy, spec]
      norm_num
    have hpos : 0 < (Finset.univ.filter fun i : Fin 2 ↦ βΦ i = 0 ∧ βy i ≤ spec.τ 0).card :=
      Finset.card_pos.mpr ⟨0, hmem⟩
    change (spec.b 0 : ℤ) -
      (Finset.univ.filter fun i : Fin 2 ↦ βΦ i = 0 ∧ βy i ≤ spec.τ 0).card ≤ 0
    have hb : spec.b 0 = 1 := rfl
    rw [hb]
    omega
  · intro huniv
    have h2 : (2 : ℝ) ∈ budgetIVScalar spec βΦ βy := huniv ▸ Set.mem_univ (2 : ℝ)
    rw [mem_budgetIVScalar_iff, mem_budgetSet_iff] at h2
    have hcard := h2 0
    have hempty :
        (Finset.univ.filter fun i : Fin 2 ↦
          |(WithLp.toLp 2 fun k ↦ βy k - (2 : ℝ) * βΦ k) i| ≤ spec.τ 0) = ∅ := by
      ext i
      fin_cases i <;> simp [βΦ, βy, spec]
    rw [hempty, Finset.card_empty] at hcard
    exact absurd hcard (by simp [spec])

end ScalarSolver

end Papers.arxiv_2411_06913
