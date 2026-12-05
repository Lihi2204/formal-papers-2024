module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie J. Su, "A Statistical Viewpoint on
   Differential Privacy: Hypothesis Testing, Representation and Blackwell's Theorem",
   arXiv:2409.09558 (v2), https://arxiv.org/abs/2409.09558. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.NeymanPearson
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Probability.Kernel.Composition.MeasureComp

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Deterministic

/-!
# Hypothesis Testing Trade-Off Functions and $f$-Differential Privacy

This module formalizes the hypothesis testing formulation of differential privacy, trade-off
functions between probability distributions, the intrinsic convex-analytic and Stieltjes-measure
characterization of trade-off functions, functional inversion, Markov-kernel post-processing, and
the core algebra of $f$-differential privacy under standard Lean axioms:

1. **Unit-interval clamping (`unitClamp`)**: totalized projection $\alpha \mapsto \max(0, \min(1,
   \alpha))$ onto $[0, 1]$, idempotence, monotonicity, and continuity.
2. **Hypothesis testing errors and trade-off functions (`typeIError`, `typeIIError`, `tradeOff`)**:
   optimal Type II error $T(P, Q)(\alpha) = \inf_\varphi \{1 - \mathbb{E}_Q[\varphi] :
   \mathbb{E}_P[\varphi] \le \alpha\}$ over randomized tests, exact attainment by Neyman–Pearson
   most powerful tests, dual order characterizations, boundary values, antitonicity, convexity on
   $[0, 1]$, global continuity, and the Radon–Nikodym likelihood-ratio parametric identity when
   $P \ll Q$.
3. **Intrinsic characterization and canonical representation (`IsTradeOffFun`,
   `canonicalAltMeasure`)**: equivalence between abstract trade-off functions (clamped outside
   $[0, 1]$ and convex, continuous, antitone, and bounded by $0 \le f(\alpha) \le 1 - \alpha$ on
   $[0, 1]$) and concrete testing trade-off functions $T(P, Q)$ of Borel probability measures on
   $\mathbb{R}$, realized explicitly via `unitUniform` and the Stieltjes measure of $1 - f$.
4. **Functional inverse, post-processing, and $f$-differential privacy (`tradeOffInv`,
   `IsFDiffPrivate`)**: generalized inverse $f^{-1}(\beta) = \inf\{\alpha \in [0, 1] :
   f(\alpha) \le \beta\}$, state-swap identity $(T(P, Q))^{-1} = T(Q, P)$, Galois equivalence,
   involution, monotonicity, closure under $\max(f, f^{-1})$, Markov-kernel data processing
   $T(P, Q) \le T(\mathrm{Proc} \circ P, \mathrm{Proc} \circ Q)$, and symmetrization of
   $f$-differential privacy under symmetric dataset adjacency.

## Main declarations

- `Papers.«arxiv-2409.09558».unitClamp`: projection onto $[0, 1]$.
- `Papers.«arxiv-2409.09558».typeIError`, `Papers.«arxiv-2409.09558».typeIIError`,
  `Papers.«arxiv-2409.09558».tradeOff`: Type I error, Type II error, and trade-off function
  $T(P, Q)$.
- `Papers.«arxiv-2409.09558».exists_isMostPowerfulTest_attains_tradeOff`,
  `Papers.«arxiv-2409.09558».tradeOff_npTest`,
  `Papers.«arxiv-2409.09558».tradeOff_measureReal_rnDeriv_le`: Neyman–Pearson attainment and
  Radon–Nikodym likelihood-ratio parametric formula.
- `Papers.«arxiv-2409.09558».antitone_tradeOff`, `Papers.«arxiv-2409.09558».convexOn_tradeOff`,
  `Papers.«arxiv-2409.09558».continuous_tradeOff`: shape and regularity of $T(P, Q)$.
- `Papers.«arxiv-2409.09558».IsTradeOffFun`, `Papers.«arxiv-2409.09558».idTradeOff`,
  `Papers.«arxiv-2409.09558».unitUniform`, `Papers.«arxiv-2409.09558».canonicalAltStieltjes`,
  `Papers.«arxiv-2409.09558».canonicalAltMeasure`,
  `Papers.«arxiv-2409.09558».tradeOff_unitUniform_canonicalAltMeasure`,
  `Papers.«arxiv-2409.09558».isTradeOffFun_iff_exists_measure_real`: intrinsic characterization and
  canonical real-line representation of trade-off functions.
- `Papers.«arxiv-2409.09558».tradeOffInv`, `Papers.«arxiv-2409.09558».tradeOffInv_tradeOff`,
  `Papers.«arxiv-2409.09558».IsTradeOffFun.tradeOffInv_le_iff`,
  `Papers.«arxiv-2409.09558».IsTradeOffFun.tradeOffInv_tradeOffInv`,
  `Papers.«arxiv-2409.09558».IsTradeOffFun.sup_tradeOffInv`: generalized inverse and symmetrized
  trade-off functions.
- `Papers.«arxiv-2409.09558».tradeOff_comp_ge`, `Papers.«arxiv-2409.09558».IsFDiffPrivate`,
  `Papers.«arxiv-2409.09558».IsFDiffPrivate.comp_markovKernel`,
  `Papers.«arxiv-2409.09558».IsFDiffPrivate.tradeOffInv`,
  `Papers.«arxiv-2409.09558».IsFDiffPrivate.sup_tradeOffInv`: post-processing inequality and
  $f$-differential privacy calculus.

## Source correspondence

Corresponds to `arXiv:2409.09558v2` (`ht.tex`, `techniques.tex`):
- `\label{eq:ht}` (`ht.tex:28–33`) and `techniques.tex:11–19` — `typeIError`, `typeIIError`,
  `tradeOff`, `exists_isMostPowerfulTest_attains_tradeOff`, `le_tradeOff_iff`, `tradeOff_le_iff`,
  `antitone_tradeOff`, `convexOn_tradeOff`, `continuous_tradeOff`.
- `\label{eq:lration}` (`ht.tex:76–82`) — `tradeOff_npTest`, `tradeOff_measureReal_rnDeriv_le`.
- `techniques.tex:21` (and Dong–Roth–Su characterization of trade-off functions) — `IsTradeOffFun`,
  `idTradeOff`, `unitUniform`, `canonicalAltStieltjes`, `canonicalAltMeasure`,
  `tradeOff_unitUniform_canonicalAltMeasure`, `isTradeOffFun_iff_exists_measure_real`.
- `\label{def:kstable}` and `\label{eq:tf1}` (`techniques.tex:22–28`, plus post-processing in
  `ht.tex:57–69`) — `tradeOff_comp_ge`, `tradeOff_map_ge`, `tradeOff_map_measurableEquiv`,
  `IsFDiffPrivate`, `IsFDiffPrivate.mono`, `IsFDiffPrivate.comp_markovKernel`,
  `IsFDiffPrivate.map`, `isFDiffPrivate_const`.
- `\label{eq:tf2}` (`techniques.tex:39–47`) — `tradeOffInv`, `tradeOffInv_tradeOff`,
  `IsTradeOffFun.tradeOffInv`, `IsTradeOffFun.tradeOffInv_le_iff`,
  `IsTradeOffFun.tradeOffInv_tradeOffInv`, `tradeOffInv_mono_of_le`, `tradeOffInv_idTradeOff`,
  `IsTradeOffFun.sup_tradeOffInv`, `IsFDiffPrivate.tradeOffInv`, `IsFDiffPrivate.sup_tradeOffInv`.
-/

public section

namespace Papers.arxiv_2409_09558

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Unit-interval clamping -/

/-- Clamping map projecting $\mathbb{R}$ onto the unit interval $[0, 1]$ via
$\alpha \mapsto \max(0, \min(1, \alpha))$. -/
def unitClamp (α : ℝ) : ℝ := max 0 (min 1 α)

/-- Definitional unfolding of `unitClamp`. -/
lemma unitClamp_def (α : ℝ) : unitClamp α = max 0 (min 1 α) := by rfl

/-- `unitClamp` acts as the identity on $[0, 1]$. -/
@[simp, grind =]
lemma unitClamp_of_mem_Icc {α : ℝ} (hα : α ∈ Set.Icc 0 1) : unitClamp α = α := by
  rw [unitClamp_def, min_eq_right hα.2, max_eq_right hα.1]

/-- Every clamped value lies in $[0, 1]$. -/
lemma unitClamp_mem_Icc (α : ℝ) : unitClamp α ∈ Set.Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- `unitClamp α` is nonnegative for all `α : ℝ`. -/
lemma unitClamp_nonneg (α : ℝ) : 0 ≤ unitClamp α := (unitClamp_mem_Icc α).1

/-- `unitClamp α` is at most $1$ for all `α : ℝ`. -/
lemma unitClamp_le_one (α : ℝ) : unitClamp α ≤ 1 := (unitClamp_mem_Icc α).2

/-- On $(-\infty, 0]$, `unitClamp` evaluates to $0$. -/
lemma unitClamp_of_nonpos {α : ℝ} (hα : α ≤ 0) : unitClamp α = 0 := by
  rw [unitClamp_def, min_eq_right (hα.trans zero_le_one), max_eq_left hα]

/-- On $[1, \infty)$, `unitClamp` evaluates to $1$. -/
lemma unitClamp_of_one_le {α : ℝ} (hα : 1 ≤ α) : unitClamp α = 1 := by
  rw [unitClamp_def, min_eq_left hα, max_eq_right zero_le_one]

/-- `unitClamp` maps $0$ to $0$. -/
@[simp high, grind =] lemma unitClamp_zero : unitClamp 0 = 0 := unitClamp_of_nonpos le_rfl

/-- `unitClamp` maps $1$ to $1$. -/
@[simp high, grind =] lemma unitClamp_one : unitClamp 1 = 1 := unitClamp_of_one_le le_rfl

/-- `unitClamp` is idempotent. -/
@[simp, grind =] lemma unitClamp_idem (α : ℝ) : unitClamp (unitClamp α) = unitClamp α :=
  unitClamp_of_mem_Icc (unitClamp_mem_Icc α)

/-- `unitClamp` is monotone on $\mathbb{R}$. -/
lemma monotone_unitClamp : Monotone unitClamp := fun _ _ h ↦ max_le_max_left 0 (min_le_min_left 1 h)

/-- `unitClamp` is continuous on $\mathbb{R}$. -/
lemma continuous_unitClamp : Continuous unitClamp :=
  continuous_const.max (continuous_const.min continuous_id)

/-! ### Type I / Type II errors and hypothesis testing trade-off functions -/

section TestingErrors

/-- The Type I error $\alpha_\varphi = \mathbb{E}_P[\varphi]$ of a rejection rule $\varphi$ under
the null distribution $P$. -/
noncomputable def typeIError {X : Type*} [MeasurableSpace X] (P : Measure X) (φ : X → ℝ) : ℝ :=
  ProbabilityTheory.testPower φ P

/-- Definitional unfolding of `typeIError`. -/
lemma typeIError_def {X : Type*} [MeasurableSpace X] (P : Measure X) (φ : X → ℝ) :
    typeIError P φ = ProbabilityTheory.testPower φ P := by rfl

/-- `typeIError` coincides with `ProbabilityTheory.testPower` under the null distribution. -/
@[simp, grind =] lemma typeIError_eq_testPower {X : Type*} [MeasurableSpace X] (P : Measure X)
    (φ : X → ℝ) : typeIError P φ = ProbabilityTheory.testPower φ P := by rfl

/-- The Type II error $\beta_\varphi = 1 - \mathbb{E}_Q[\varphi]$ of a rejection rule $\varphi$
under the alternative distribution $Q$. -/
noncomputable def typeIIError {X : Type*} [MeasurableSpace X] (Q : Measure X) (φ : X → ℝ) : ℝ :=
  1 - ProbabilityTheory.testPower φ Q

/-- Definitional unfolding of `typeIIError`. -/
lemma typeIIError_def {X : Type*} [MeasurableSpace X] (Q : Measure X) (φ : X → ℝ) :
    typeIIError Q φ = 1 - ProbabilityTheory.testPower φ Q := by rfl

/-- `typeIIError` equals one minus `ProbabilityTheory.testPower` under the alternative
distribution. -/
@[simp, grind =] lemma typeIIError_eq_one_sub_testPower {X : Type*} [MeasurableSpace X]
    (Q : Measure X) (φ : X → ℝ) : typeIIError Q φ = 1 - ProbabilityTheory.testPower φ Q := by rfl

/-- The hypothesis testing trade-off function $T(P, Q)(\alpha)$ giving the minimum Type II error
$1 - \mathbb{E}_Q[\varphi]$ over all randomized tests $\varphi : X \to [0, 1]$ with Type I error
$\mathbb{E}_P[\varphi] \le \mathrm{unitClamp}(\alpha)$. -/
noncomputable def tradeOff {X : Type*} [MeasurableSpace X] (P Q : Measure X) (α : ℝ) : ℝ :=
  sInf ((fun φ ↦ 1 - ProbabilityTheory.testPower φ Q) ''
    {φ : X → ℝ | ProbabilityTheory.IsRandomizedTest φ ∧
      ProbabilityTheory.testPower φ P ≤ unitClamp α})

/-- Definitional unfolding of `tradeOff`. -/
lemma tradeOff_def {X : Type*} [MeasurableSpace X] (P Q : Measure X) (α : ℝ) :
    tradeOff P Q α = sInf ((fun φ ↦ 1 - ProbabilityTheory.testPower φ Q) ''
      {φ : X → ℝ | ProbabilityTheory.IsRandomizedTest φ ∧
        ProbabilityTheory.testPower φ P ≤ unitClamp α}) := by rfl

/-- `tradeOff P Q` is invariant under `unitClamp`. -/
@[simp, grind =] lemma tradeOff_unitClamp {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    (α : ℝ) : tradeOff P Q (unitClamp α) = tradeOff P Q α := by
  simp only [tradeOff_def, unitClamp_idem]

/-- On $[0, 1]$, `tradeOff P Q α` is the infimum of $1 - \mathbb{E}_Q[\varphi]$ over randomized
tests with $\mathbb{E}_P[\varphi] \le \alpha$. -/
lemma tradeOff_eq_sInf_of_mem_Icc {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    tradeOff P Q α = sInf ((fun φ ↦ 1 - ProbabilityTheory.testPower φ Q) ''
      {φ : X → ℝ | ProbabilityTheory.IsRandomizedTest φ ∧
        ProbabilityTheory.testPower φ P ≤ α}) := by
  rw [tradeOff_def, unitClamp_of_mem_Icc hα]

end TestingErrors

section TradeOffProbability

variable {X : Type*} [MeasurableSpace X] (P Q : Measure X)
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

omit [IsProbabilityMeasure P] in
private lemma bddBelow_typeII_image (β : ℝ) :
    BddBelow ((fun φ ↦ 1 - testPower φ Q) ''
      {φ : X → ℝ | IsRandomizedTest φ ∧ testPower φ P ≤ β}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨φ, ⟨hφ, -⟩, rfl⟩
  exact sub_nonneg.mpr (hφ.testPower_le_one Q)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
private lemma tradeOff_eq_of_isMostPowerfulTest {α : ℝ} (hα : α ∈ Set.Icc 0 1)
    {φStar : X → ℝ} (hMP : IsMostPowerfulTest P Q α φStar) :
    tradeOff P Q α = 1 - testPower φStar Q := by
  rcases isMostPowerfulTest_iff.mp hMP with ⟨hφStar, hSize, hOpt⟩
  rw [tradeOff_eq_sInf_of_mem_Icc P Q hα]
  refine IsLeast.csInf_eq ⟨⟨φStar, ⟨hφStar, hSize⟩, rfl⟩, ?_⟩
  rintro _ ⟨φ, ⟨hφ, hP⟩, rfl⟩
  exact sub_le_sub_left (hOpt φ hφ hP) 1

/-- For probability measures $P$ and $Q$ and any level $\alpha \in [0, 1]$, there exists a most
powerful randomized test $\varphi^*$ of exact Type I size $\alpha$ whose Type II error attains
`tradeOff P Q α`. -/
theorem exists_isMostPowerfulTest_attains_tradeOff {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    ∃ φStar : X → ℝ, ProbabilityTheory.IsMostPowerfulTest P Q α φStar ∧
      ProbabilityTheory.testPower φStar P = α ∧
      tradeOff P Q α = 1 - ProbabilityTheory.testPower φStar Q := by
  obtain ⟨φStar, hMP, hSize⟩ := exists_isMostPowerfulTest_and_testPower_eq P Q hα
  exact ⟨φStar, hMP, hSize, tradeOff_eq_of_isMostPowerfulTest P Q hα hMP⟩

/-- Any randomized test $\varphi$ satisfying $\mathbb{E}_P[\varphi] \le \alpha$ yields an upper
bound $T(P, Q)(\alpha) \le 1 - \mathbb{E}_Q[\varphi]$. -/
theorem tradeOff_le_one_sub_testPower {φ : X → ℝ} {α : ℝ}
    (hφ : ProbabilityTheory.IsRandomizedTest φ)
    (hα : ProbabilityTheory.testPower φ P ≤ α) :
    tradeOff P Q α ≤ 1 - ProbabilityTheory.testPower φ Q := by
  rw [tradeOff_def]
  have hclamp : testPower φ P ≤ unitClamp α :=
    le_max_of_le_right (le_min (hφ.testPower_le_one P) hα)
  exact csInf_le (bddBelow_typeII_image P Q (unitClamp α)) ⟨φ, ⟨hφ, hclamp⟩, rfl⟩

/-- Greatest-lower-bound characterization of `tradeOff P Q α` for $\alpha \in [0, 1]$. -/
theorem le_tradeOff_iff {α c : ℝ} (hα : α ∈ Set.Icc 0 1) :
    c ≤ tradeOff P Q α ↔
      ∀ φ, ProbabilityTheory.IsRandomizedTest φ →
        ProbabilityTheory.testPower φ P ≤ α → c ≤ 1 - ProbabilityTheory.testPower φ Q := by
  refine ⟨fun hc φ hφ hP ↦ hc.trans (tradeOff_le_one_sub_testPower P Q hφ hP), fun h ↦ ?_⟩
  obtain ⟨φStar, hMP, hSize, hEq⟩ := exists_isMostPowerfulTest_attains_tradeOff P Q hα
  rw [hEq]
  exact h φStar (isMostPowerfulTest_iff.mp hMP).1 hSize.le

/-- Exact-attainment upper-bound characterization of `tradeOff P Q α` for $\alpha \in [0, 1]$. -/
theorem tradeOff_le_iff {α β : ℝ} (hα : α ∈ Set.Icc 0 1) :
    tradeOff P Q α ≤ β ↔
      ∃ φ, ProbabilityTheory.IsRandomizedTest φ ∧
        ProbabilityTheory.testPower φ P ≤ α ∧ 1 - ProbabilityTheory.testPower φ Q ≤ β := by
  refine ⟨fun h ↦ ?_, fun ⟨φ, hφ, hP, hβ⟩ ↦ (tradeOff_le_one_sub_testPower P Q hφ hP).trans hβ⟩
  obtain ⟨φStar, hMP, hSize, hEq⟩ := exists_isMostPowerfulTest_attains_tradeOff P Q hα
  exact ⟨φStar, (isMostPowerfulTest_iff.mp hMP).1, hSize.le, hEq ▸ h⟩

/-- The trade-off function is everywhere nonnegative. -/
theorem tradeOff_nonneg (α : ℝ) : 0 ≤ tradeOff P Q α := by
  rw [← tradeOff_unitClamp P Q α, le_tradeOff_iff P Q (unitClamp_mem_Icc α)]
  exact fun φ hφ _ ↦ sub_nonneg.mpr (hφ.testPower_le_one Q)

/-- On $[0, 1]$, `tradeOff P Q α` is bounded above by the trivial randomized coin-flip bound
$1 - \alpha$. -/
theorem tradeOff_le_one_sub {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    tradeOff P Q α ≤ 1 - α := by
  have hP : testPower (fun _ : X ↦ α) P ≤ α := by rw [testPower_const, probReal_univ, mul_one]
  have hQ : testPower (fun _ : X ↦ α) Q = α := by rw [testPower_const, probReal_univ, mul_one]
  simpa [hQ] using tradeOff_le_one_sub_testPower P Q (isRandomizedTest_const hα) hP

/-- The trade-off function is bounded above by $1$ everywhere. -/
theorem tradeOff_le_one (α : ℝ) : tradeOff P Q α ≤ 1 := by
  rw [← tradeOff_unitClamp P Q α]
  exact (tradeOff_le_one_sub P Q (unitClamp_mem_Icc α)).trans (sub_le_self 1 (unitClamp_nonneg α))

/-- Every value of `tradeOff P Q` lies in $[0, 1]$. -/
theorem tradeOff_mem_Icc (α : ℝ) : tradeOff P Q α ∈ Set.Icc 0 1 :=
  ⟨tradeOff_nonneg P Q α, tradeOff_le_one P Q α⟩

/-- At level $\alpha = 1$, the minimum Type II error vanishes. -/
@[simp, grind =]
theorem tradeOff_one : tradeOff P Q 1 = 0 :=
  le_antisymm ((tradeOff_le_one_sub P Q ⟨zero_le_one, le_rfl⟩).trans_eq (sub_self 1))
    (tradeOff_nonneg P Q 1)

/-- At level $\alpha = 0$, `tradeOff P Q 0` equals the Type II error of the singular-support test
`npSingularTest P Q`. -/
theorem tradeOff_zero_eq_one_sub_singular :
    tradeOff P Q 0 = 1 - ProbabilityTheory.testPower (ProbabilityTheory.npSingularTest P Q) Q :=
  tradeOff_eq_of_isMostPowerfulTest P Q ⟨le_rfl, zero_le_one⟩
    (isMostPowerfulTest_npSingularTest P Q)

/-- Testing any probability distribution $P$ against itself yields $T(P, P)(\alpha) = 1 -
\mathrm{unitClamp}(\alpha)$. -/
@[simp, grind =]
theorem tradeOff_self (α : ℝ) : tradeOff P P α = 1 - unitClamp α := by
  rw [← tradeOff_unitClamp P P α]
  refine le_antisymm (tradeOff_le_one_sub P P (unitClamp_mem_Icc α)) ?_
  rw [le_tradeOff_iff P P (unitClamp_mem_Icc α)]
  exact fun φ _ hP ↦ sub_le_sub_left hP 1

/-- `tradeOff P Q` is antitone on $\mathbb{R}$. -/
theorem antitone_tradeOff : Antitone (tradeOff P Q) := by
  intro α₁ α₂ hle
  rw [← tradeOff_unitClamp P Q α₁, ← tradeOff_unitClamp P Q α₂]
  obtain ⟨φStar, hMP, hSize, hEq⟩ :=
    exists_isMostPowerfulTest_attains_tradeOff P Q (unitClamp_mem_Icc α₁)
  rw [hEq]
  exact tradeOff_le_one_sub_testPower P Q (isMostPowerfulTest_iff.mp hMP).1
    (hSize.trans_le (monotone_unitClamp hle))

/-- `tradeOff P Q` is convex on $[0, 1]$. -/
theorem convexOn_tradeOff : ConvexOn ℝ (Set.Icc 0 1) (tradeOff P Q) := by
  refine ⟨convex_Icc 0 1, fun α₁ hα₁ α₂ hα₂ a b ha hb hab ↦ ?_⟩
  obtain ⟨φ₁, hMP₁, hP₁, hQ₁⟩ := exists_isMostPowerfulTest_attains_tradeOff P Q hα₁
  obtain ⟨φ₂, hMP₂, hP₂, hQ₂⟩ := exists_isMostPowerfulTest_attains_tradeOff P Q hα₂
  have hφ₁ : IsRandomizedTest φ₁ := (isMostPowerfulTest_iff.mp hMP₁).1
  have hφ₂ : IsRandomizedTest φ₂ := (isMostPowerfulTest_iff.mp hMP₂).1
  let φ : X → ℝ := fun x ↦ a * φ₁ x + b * φ₂ x
  have hφ : IsRandomizedTest φ := by
    refine isRandomizedTest_iff.mpr
      ⟨(measurable_const.mul hφ₁.measurable).add (measurable_const.mul hφ₂.measurable), fun x ↦ ?_⟩
    have h1 := hφ₁.mem_Icc x
    have h2 := hφ₂.mem_Icc x
    exact ⟨add_nonneg (mul_nonneg ha h1.1) (mul_nonneg hb h2.1),
      by calc a * φ₁ x + b * φ₂ x ≤ a * 1 + b * 1 :=
                add_le_add (mul_le_mul_of_nonneg_left h1.2 ha) (mul_le_mul_of_nonneg_left h2.2 hb)
            _ = 1 := by linear_combination hab⟩
  have hP : testPower φ P ≤ a • α₁ + b • α₂ := by
    rw [testPower_def, integral_add ((hφ₁.integrable P).const_mul a)
      ((hφ₂.integrable P).const_mul b), integral_const_mul, integral_const_mul,
      ← testPower_def, ← testPower_def, hP₁, hP₂, smul_eq_mul, smul_eq_mul]
  have hQ : testPower φ Q = a * testPower φ₁ Q + b * testPower φ₂ Q := by
    rw [testPower_def, integral_add ((hφ₁.integrable Q).const_mul a)
      ((hφ₂.integrable Q).const_mul b), integral_const_mul, integral_const_mul,
      ← testPower_def, ← testPower_def]
  calc
    tradeOff P Q (a • α₁ + b • α₂) ≤ 1 - testPower φ Q :=
      tradeOff_le_one_sub_testPower P Q hφ hP
    _ = a • tradeOff P Q α₁ + b • tradeOff P Q α₂ := by
      rw [hQ, hQ₁, hQ₂, smul_eq_mul, smul_eq_mul]
      linear_combination -hab

private lemma integral_le_of_measure_le {Y : Type*} [MeasurableSpace Y]
    {μ ν : Measure Y} (hν : ν univ < ∞) (hμν : μ ≤ ν) {φ : Y → ℝ} (hφ : IsRandomizedTest φ) :
    ∫ y, φ y ∂μ ≤ ∫ y, φ y ∂ν := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hφ.nonneg)
      hφ.measurable.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hφ.nonneg)
      hφ.measurable.aestronglyMeasurable]
  refine ENNReal.toReal_mono ?_ (lintegral_mono' hμν le_rfl)
  exact (calc
    (∫⁻ y, ENNReal.ofReal (φ y) ∂ν) ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂ν :=
      lintegral_mono fun y ↦ ENNReal.ofReal_le_one.mpr (hφ.le_one y)
    _ = ν univ := by simp
    _ < ∞ := hν).ne

private lemma testPower_npSingularTest_right :
    testPower (npSingularTest P Q) Q = Q.real {x | (P.rnDeriv (P + Q) x).toReal = 0} := by
  have hacQ : Q ≪ P + Q := by rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right P
  have haeQ : ∀ᵐ x ∂Q, 0 < (Q.rnDeriv (P + Q) x).toReal := by
    filter_upwards [Measure.rnDeriv_pos hacQ, hacQ.ae_le (Q.rnDeriv_lt_top (P + Q))] with x hx0 hxt
    exact ENNReal.toReal_pos hx0.ne' hxt.ne
  have hm0 := (Measure.measurable_rnDeriv P (P + Q)).ennreal_toReal
  have hs_meas : MeasurableSet {x | (P.rnDeriv (P + Q) x).toReal = 0} :=
    measurableSet_eq_fun hm0 measurable_const
  rw [← testPower_indicator_one hs_meas Q, testPower_def, testPower_def]
  refine integral_congr_ae ?_
  filter_upwards [haeQ] with x hx
  rw [npSingularTest_apply]
  by_cases hp : (P.rnDeriv (P + Q) x).toReal = 0 <;> simp [hp, hx]

private lemma continuousWithinAt_tradeOff_zero :
    ContinuousWithinAt (tradeOff P Q) (Set.Ici 0) 0 := by
  let p : X → ℝ := fun x ↦ (P.rnDeriv (P + Q) x).toReal
  have hp_meas : Measurable p := (Measure.measurable_rnDeriv P (P + Q)).ennreal_toReal
  have hacP : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hbound : ∀ (δ : ℝ), 0 < δ → ∀ (n : ℕ),
      1 - Q.real {x | p x < δ} - (1 / δ) * (1 / ((n : ℝ) + 1)) ≤
        tradeOff P Q (1 / ((n : ℝ) + 1)) := by
    intro δ hδ n
    have hn_mem : 1 / ((n : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩
    obtain ⟨φ, hMP, hP, hQ⟩ := exists_isMostPowerfulTest_attains_tradeOff P Q hn_mem
    have hφ : IsRandomizedTest φ := (isMostPowerfulTest_iff.mp hMP).1
    let A : Set X := {x | p x < δ}
    have hA_meas : MeasurableSet A := measurableSet_lt hp_meas measurable_const
    have hQ_split : testPower φ Q = (∫ x in A, φ x ∂Q) + ∫ x in Aᶜ, φ x ∂Q := by
      rw [testPower_def, ← integral_add_compl hA_meas (hφ.integrable Q)]
    have hA_le : ∫ x in A, φ x ∂Q ≤ Q.real A := by
      calc ∫ x in A, φ x ∂Q ≤ ∫ _ in A, (1 : ℝ) ∂Q :=
            setIntegral_mono_on (hφ.integrable Q).integrableOn integrableOn_const hA_meas
              fun x _ ↦ hφ.le_one x
        _ = Q.real A := by simp
    have hAc_le : ∫ x in Aᶜ, φ x ∂Q ≤ (1 / δ) * (1 / ((n : ℝ) + 1)) := by
      have hle_meas : Q.restrict Aᶜ ≤ (P + Q).restrict Aᶜ :=
        Measure.restrict_mono subset_rfl (Measure.le_add_left le_rfl)
      have hint_pφ : Integrable (fun x ↦ p x * φ x) (P + Q) :=
        (integrable_toReal_rnDeriv_mul_iff hacP).2 (hφ.integrable P)
      calc
        ∫ x in Aᶜ, φ x ∂Q ≤ ∫ x in Aᶜ, φ x ∂(P + Q) :=
          integral_le_of_measure_le (measure_lt_top _ _) hle_meas hφ
        _ ≤ ∫ x in Aᶜ, (1 / δ) * (p x * φ x) ∂(P + Q) := by
          refine setIntegral_mono_on (hφ.integrable (P + Q)).integrableOn
            (hint_pφ.const_mul (1 / δ)).integrableOn hA_meas.compl fun x hx ↦ ?_
          have h1 : 1 ≤ (1 / δ) * p x := by
            rw [one_div, le_inv_mul_iff₀ hδ, mul_one]; exact not_lt.mp hx
          calc φ x = 1 * φ x := (one_mul _).symm
            _ ≤ ((1 / δ) * p x) * φ x := mul_le_mul_of_nonneg_right h1 (hφ.nonneg x)
            _ = (1 / δ) * (p x * φ x) := by ring
        _ ≤ ∫ x, (1 / δ) * (p x * φ x) ∂(P + Q) := by
          refine setIntegral_le_integral (hint_pφ.const_mul (1 / δ)) (ae_of_all _ fun x ↦ ?_)
          exact mul_nonneg (by positivity) (mul_nonneg ENNReal.toReal_nonneg (hφ.nonneg x))
        _ = (1 / δ) * (1 / ((n : ℝ) + 1)) := by
          rw [integral_const_mul, integral_toReal_rnDeriv_mul hacP, ← testPower_def, hP]
    dsimp only [A] at hQ_split hA_le hAc_le
    linarith [hQ, hQ_split, hA_le, hAc_le]
  have hInter : {x | p x = 0} = ⋂ k : ℕ, {x | p x < 1 / ((k : ℝ) + 1)} := by
    ext x; simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun hx k ↦ by rw [hx]; positivity, fun hx ↦ le_antisymm ?_ ENNReal.toReal_nonneg⟩
    by_contra hpos; push Not at hpos
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
    exact (hx k).not_ge hk.le
  have hQ_tendsto :
      Tendsto (fun k : ℕ ↦ Q.real {x | p x < 1 / ((k : ℝ) + 1)}) atTop
        (𝓝 (Q.real {x | p x = 0})) := by
    have hE : Tendsto (fun k : ℕ ↦ Q {x | p x < 1 / ((k : ℝ) + 1)}) atTop
        (𝓝 (Q {x | p x = 0})) := by
      rw [hInter]
      refine tendsto_measure_iInter_atTop
        (fun k ↦ (measurableSet_lt hp_meas measurable_const).nullMeasurableSet)
        (fun k m hkm x hx ↦ ?_) ⟨0, measure_ne_top Q _⟩
      have hstep : 1 / ((m : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkm 1)
      exact lt_of_lt_of_le hx hstep
    exact (ENNReal.continuousAt_toReal (measure_ne_top Q _)).tendsto.comp hE
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have h0_eq : tradeOff P Q 0 = 1 - Q.real {x | p x = 0} := by
    rw [tradeOff_zero_eq_one_sub_singular P Q, testPower_npSingularTest_right P Q]
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hQ_tendsto (ε / 2) (half_pos hε)
  have hk0 := hk k le_rfl
  let δ : ℝ := 1 / ((k : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 / δ) / (ε / 2))
  refine ⟨1 / ((N : ℝ) + 1), by positivity, fun x hx0 hdist ↦ ?_⟩
  have hx_lt : x < 1 / ((N : ℝ) + 1) := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0] at hdist; exact hdist
  have hle1 : tradeOff P Q (1 / ((N : ℝ) + 1)) ≤ tradeOff P Q x := antitone_tradeOff P Q hx_lt.le
  have hle2 : tradeOff P Q x ≤ tradeOff P Q 0 := antitone_tradeOff P Q hx0
  have hterm : (1 / δ) * (1 / ((N : ℝ) + 1)) < ε / 2 := by
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hlt' : 1 / δ < (ε / 2) * ((N : ℝ) + 1) := by
      calc 1 / δ = ((1 / δ) / (ε / 2)) * (ε / 2) := (div_mul_cancel₀ _ (half_pos hε).ne').symm
        _ < (N : ℝ) * (ε / 2) := mul_lt_mul_of_pos_right hN (half_pos hε)
        _ < ((N : ℝ) + 1) * (ε / 2) := mul_lt_mul_of_pos_right (lt_add_one _) (half_pos hε)
        _ = (ε / 2) * ((N : ℝ) + 1) := mul_comm _ _
    rwa [mul_one_div, div_lt_iff₀ hN_pos]
  have hQ_diff : Q.real {y | p y < δ} - Q.real {y | p y = 0} < ε / 2 := by
    rw [Real.dist_eq] at hk0; exact (le_abs_self _).trans_lt hk0
  have hlow := hbound δ hδ_pos N
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle2), neg_sub]
  linarith

/-- `tradeOff P Q` is continuous on $\mathbb{R}$. -/
theorem continuous_tradeOff : Continuous (tradeOff P Q) := by
  have hcont_one : ContinuousWithinAt (tradeOff P Q) (Set.Iic 1) 1 := by
    have hc1 : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[≤] 1) (𝓝 0) := by
      have h : Continuous fun x : ℝ ↦ 1 - x := continuous_const.sub continuous_id
      simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (tradeOff P Q) (𝓝[≤] 1) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc1
        (Eventually.of_forall (tradeOff_nonneg P Q)) ?_
      filter_upwards [Icc_mem_nhdsLE zero_lt_one] with x hx using tradeOff_le_one_sub P Q hx
    rw [ContinuousWithinAt, tradeOff_one P Q]; exact hlim
  have hcont_Icc : ContinuousOn (tradeOff P Q) (Set.Icc 0 1) :=
    (convexOn_tradeOff P Q).continuousOn_Icc (continuousWithinAt_tradeOff_zero P Q) hcont_one
  have heq : tradeOff P Q = tradeOff P Q ∘ unitClamp :=
    funext fun α ↦ (tradeOff_unitClamp P Q α).symm
  rw [heq]; exact hcont_Icc.comp_continuous continuous_unitClamp unitClamp_mem_Icc

/-- Every Neyman–Pearson threshold test `npTest P Q k γ` with $k \ge 0$ and $\gamma \in [0, 1]$
attains `tradeOff P Q` at its own Type I size. -/
theorem tradeOff_npTest {k γ : ℝ} (hk : 0 ≤ k) (hγ : γ ∈ Set.Icc 0 1) :
    tradeOff P Q (ProbabilityTheory.testPower (ProbabilityTheory.npTest P Q k γ) P) =
      1 - ProbabilityTheory.testPower (ProbabilityTheory.npTest P Q k γ) Q :=
  tradeOff_eq_of_isMostPowerfulTest P Q ((isRandomizedTest_npTest P Q k hγ).testPower_mem_Icc P)
    (isMostPowerfulTest_npTest P Q hk hγ)

/-- **Radon–Nikodym likelihood-ratio parametric formula**: when $P \ll Q$ and $r \ge 0$, setting
$\alpha = P(dP/dQ \le r)$ yields $T(P, Q)(\alpha) = Q(dP/dQ > r)$. -/
theorem tradeOff_measureReal_rnDeriv_le (hPQ : P ≪ Q) {r : ℝ} (hr : 0 ≤ r) :
    tradeOff P Q (P.real {x | (P.rnDeriv Q x).toReal ≤ r}) =
      Q.real {x | r < (P.rnDeriv Q x).toReal} := by
  let A : Set X := {x | (P.rnDeriv Q x).toReal ≤ r}
  have hA_meas : MeasurableSet A :=
    measurableSet_le (Measure.measurable_rnDeriv P Q).ennreal_toReal measurable_const
  let φStar : X → ℝ := A.indicator 1
  have hφStar : IsRandomizedTest φStar := isRandomizedTest_indicator_one hA_meas
  have hMP : IsMostPowerfulTest P Q (P.real A) φStar := by
    refine isMostPowerfulTest_iff.mpr
      ⟨hφStar, (testPower_indicator_one hA_meas P).le, fun φ hφ hP ↦ ?_⟩
    have hint_φStar : Integrable (fun x ↦ (P.rnDeriv Q x).toReal * φStar x) Q :=
      (integrable_toReal_rnDeriv_mul_iff hPQ).2 (hφStar.integrable P)
    have hint_φ : Integrable (fun x ↦ (P.rnDeriv Q x).toReal * φ x) Q :=
      (integrable_toReal_rnDeriv_mul_iff hPQ).2 (hφ.integrable P)
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · have hP_φStar : testPower φStar P = 0 := by
        rw [testPower_def, ← integral_toReal_rnDeriv_mul hPQ]
        refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
        by_cases hx : x ∈ A
        · simp [le_antisymm hx ENNReal.toReal_nonneg]
        · simp [φStar, hx]
      have hP_zero : ∫ x, (P.rnDeriv Q x).toReal * φ x ∂Q = 0 := by
        rw [integral_toReal_rnDeriv_mul hPQ, ← testPower_def]
        exact le_antisymm (by linarith [hP, testPower_indicator_one hA_meas P, hP_φStar])
          (hφ.testPower_nonneg P)
      have hae_zero : (fun x ↦ (P.rnDeriv Q x).toReal * φ x) =ᵐ[Q] 0 :=
        (integral_eq_zero_iff_of_nonneg
          (fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hφ.nonneg x)) hint_φ).1 hP_zero
      rw [testPower_def, testPower_def]
      refine integral_mono_ae (hφ.integrable Q) (hφStar.integrable Q) ?_
      filter_upwards [hae_zero] with x hx
      by_cases hxA : x ∈ A
      · simp [φStar, hxA, hφ.le_one x]
      · have hpos : (P.rnDeriv Q x).toReal ≠ 0 := fun h0 ↦ hxA (by simp [A, h0])
        simp [φStar, hxA, (mul_eq_zero.mp hx).resolve_left hpos]
    · have hgap : 0 ≤ ∫ x, (φStar x - φ x) * (r - (P.rnDeriv Q x).toReal) ∂Q := by
        refine integral_nonneg fun x ↦ ?_
        by_cases hxA : x ∈ A
        · simp only [φStar, hxA, indicator_of_mem, Pi.one_apply]
          exact mul_nonneg (sub_nonneg.mpr (hφ.le_one x)) (sub_nonneg.mpr hxA)
        · have h0 : φStar x = 0 := indicator_of_notMem hxA 1
          rw [h0, zero_sub]
          exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hφ.nonneg x))
            (sub_nonpos.mpr (not_le.mp hxA).le)
      have hgap_eq :
          ∫ x, (φStar x - φ x) * (r - (P.rnDeriv Q x).toReal) ∂Q =
            r * (testPower φStar Q - testPower φ Q) - (P.real A - testPower φ P) := by
        have h1 := ((hφStar.integrable Q).sub (hφ.integrable Q)).const_mul r
        have h2 := hint_φStar.sub hint_φ
        calc
          ∫ x, (φStar x - φ x) * (r - (P.rnDeriv Q x).toReal) ∂Q
            = ∫ x, (r * (φStar x - φ x) -
                ((P.rnDeriv Q x).toReal * φStar x - (P.rnDeriv Q x).toReal * φ x)) ∂Q := by
                congr 1 with x; ring
          _ = (∫ x, r * (φStar x - φ x) ∂Q) -
                ∫ x, ((P.rnDeriv Q x).toReal * φStar x - (P.rnDeriv Q x).toReal * φ x) ∂Q :=
                integral_sub h1 h2
          _ = r * (testPower φStar Q - testPower φ Q) - (P.real A - testPower φ P) := by
                rw [integral_const_mul, integral_sub (hφStar.integrable Q) (hφ.integrable Q),
                  integral_sub hint_φStar hint_φ, integral_toReal_rnDeriv_mul hPQ,
                  integral_toReal_rnDeriv_mul hPQ, ← testPower_def, ← testPower_def,
                  ← testPower_def, ← testPower_def, testPower_indicator_one hA_meas P]
      rw [hgap_eq] at hgap
      have hsub : 0 ≤ testPower φStar Q - testPower φ Q :=
        nonneg_of_mul_nonneg_right (by linarith) hr_pos
      linarith
  have hcompl : {x | r < (P.rnDeriv Q x).toReal} = Aᶜ := by ext x; simp [A, not_le]
  have hPA : P.real A ∈ Set.Icc 0 1 :=
    ⟨measureReal_nonneg, (measureReal_mono (subset_univ A)).trans_eq probReal_univ⟩
  rw [tradeOff_eq_of_isMostPowerfulTest P Q hPA hMP,
    testPower_indicator_one hA_meas Q, hcompl, probReal_compl_eq_one_sub hA_meas]

end TradeOffProbability

/-! ### Intrinsic trade-off function characterization and Stieltjes representation -/

/-- Intrinsic characterization of a trade-off function $f : \mathbb{R} \to \mathbb{R}$: clamped
outside $[0, 1]$, and convex, continuous, antitone, and bounded by $0 \le f(\alpha) \le 1 - \alpha$
on $[0, 1]$. -/
def IsTradeOffFun (f : ℝ → ℝ) : Prop :=
  (∀ α, f α = f (unitClamp α)) ∧ ConvexOn ℝ (Set.Icc 0 1) f ∧
    ContinuousOn f (Set.Icc 0 1) ∧ AntitoneOn f (Set.Icc 0 1) ∧
    ∀ α ∈ Set.Icc 0 1, 0 ≤ f α ∧ f α ≤ 1 - α

/-- Definitional unfolding of `IsTradeOffFun`. -/
lemma isTradeOffFun_def (f : ℝ → ℝ) :
    IsTradeOffFun f = ((∀ α, f α = f (unitClamp α)) ∧ ConvexOn ℝ (Set.Icc 0 1) f ∧
      ContinuousOn f (Set.Icc 0 1) ∧ AntitoneOn f (Set.Icc 0 1) ∧
      ∀ α ∈ Set.Icc 0 1, 0 ≤ f α ∧ f α ≤ 1 - α) := by rfl

/-- Equivalence characterization of `IsTradeOffFun`. -/
@[simp, grind =]
lemma isTradeOffFun_iff {f : ℝ → ℝ} :
    IsTradeOffFun f ↔ (∀ α, f α = f (unitClamp α)) ∧ ConvexOn ℝ (Set.Icc 0 1) f ∧
      ContinuousOn f (Set.Icc 0 1) ∧ AntitoneOn f (Set.Icc 0 1) ∧
      ∀ α ∈ Set.Icc 0 1, 0 ≤ f α ∧ f α ≤ 1 - α := by rfl

/-- Every testing trade-off function `tradeOff P Q` of probability measures $P, Q$ satisfies
`IsTradeOffFun`. -/
theorem isTradeOffFun_tradeOff {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsTradeOffFun (tradeOff P Q) :=
  ⟨fun α ↦ (tradeOff_unitClamp P Q α).symm, convexOn_tradeOff P Q,
    (continuous_tradeOff P Q).continuousOn, (antitone_tradeOff P Q).antitoneOn (Set.Icc 0 1),
    fun α hα ↦ ⟨tradeOff_nonneg P Q α, tradeOff_le_one_sub P Q hα⟩⟩

namespace IsTradeOffFun

/-- A trade-off function is invariant under `unitClamp`. -/
lemma apply_unitClamp {f : ℝ → ℝ} (hf : IsTradeOffFun f) (α : ℝ) : f (unitClamp α) = f α :=
  ((isTradeOffFun_iff.mp hf).1 α).symm

/-- Convexity of a trade-off function on $[0, 1]$. -/
lemma convexOn {f : ℝ → ℝ} (hf : IsTradeOffFun f) : ConvexOn ℝ (Set.Icc 0 1) f :=
  (isTradeOffFun_iff.mp hf).2.1

/-- Continuity of a trade-off function on $[0, 1]$. -/
lemma continuousOn {f : ℝ → ℝ} (hf : IsTradeOffFun f) : ContinuousOn f (Set.Icc 0 1) :=
  (isTradeOffFun_iff.mp hf).2.2.1

/-- Antitonicity of a trade-off function on $[0, 1]$. -/
lemma antitoneOn {f : ℝ → ℝ} (hf : IsTradeOffFun f) : AntitoneOn f (Set.Icc 0 1) :=
  (isTradeOffFun_iff.mp hf).2.2.2.1

/-- Every trade-off function satisfies $f(1) = 0$. -/
lemma apply_one {f : ℝ → ℝ} (hf : IsTradeOffFun f) : f 1 = 0 := by
  linarith [(isTradeOffFun_iff.mp hf).2.2.2.2 1 ⟨zero_le_one, le_rfl⟩]

/-- Every trade-off function is nonnegative everywhere. -/
lemma nonneg {f : ℝ → ℝ} (hf : IsTradeOffFun f) (α : ℝ) : 0 ≤ f α := by
  rw [← hf.apply_unitClamp α]; exact ((isTradeOffFun_iff.mp hf).2.2.2.2 _ (unitClamp_mem_Icc α)).1

/-- On $[0, 1]$, every trade-off function satisfies $f(\alpha) \le 1 - \alpha$. -/
lemma le_one_sub {f : ℝ → ℝ} (hf : IsTradeOffFun f) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    f α ≤ 1 - α := ((isTradeOffFun_iff.mp hf).2.2.2.2 α hα).2

/-- Every trade-off function is bounded above by $1$ everywhere. -/
lemma le_one {f : ℝ → ℝ} (hf : IsTradeOffFun f) (α : ℝ) : f α ≤ 1 := by
  rw [← hf.apply_unitClamp α]
  exact (hf.le_one_sub (unitClamp_mem_Icc α)).trans (sub_le_self 1 (unitClamp_nonneg α))

/-- Every trade-off function takes values in $[0, 1]$. -/
lemma mem_Icc {f : ℝ → ℝ} (hf : IsTradeOffFun f) (α : ℝ) : f α ∈ Set.Icc 0 1 :=
  ⟨hf.nonneg α, hf.le_one α⟩

/-- Every trade-off function is globally continuous on $\mathbb{R}$. -/
lemma continuous {f : ℝ → ℝ} (hf : IsTradeOffFun f) : Continuous f := by
  rw [show f = f ∘ unitClamp from funext fun α ↦ (hf.apply_unitClamp α).symm]
  exact hf.continuousOn.comp_continuous continuous_unitClamp unitClamp_mem_Icc

/-- Every trade-off function is globally antitone on $\mathbb{R}$. -/
lemma antitone {f : ℝ → ℝ} (hf : IsTradeOffFun f) : Antitone f := fun α₁ α₂ hle ↦ by
  rw [← hf.apply_unitClamp α₁, ← hf.apply_unitClamp α₂]
  exact hf.antitoneOn (unitClamp_mem_Icc α₁) (unitClamp_mem_Icc α₂) (monotone_unitClamp hle)

/-- Two trade-off functions that agree on $[0, 1]$ are equal everywhere on $\mathbb{R}$. -/
lemma ext_Icc {f g : ℝ → ℝ} (hf : IsTradeOffFun f) (hg : IsTradeOffFun g)
    (h : ∀ α ∈ Set.Icc 0 1, f α = g α) : f = g := by
  ext α; rw [← hf.apply_unitClamp α, ← hg.apply_unitClamp α, h (unitClamp α) (unitClamp_mem_Icc α)]

/-- Pointwise dominance between trade-off functions on $\mathbb{R}$ is equivalent to dominance on
$[0, 1]$. -/
lemma le_iff_Icc {f g : ℝ → ℝ} (hf : IsTradeOffFun f) (hg : IsTradeOffFun g) :
    f ≤ g ↔ ∀ α ∈ Set.Icc 0 1, f α ≤ g α :=
  ⟨fun h α _ ↦ h α, fun h α ↦ by
    rw [← hf.apply_unitClamp α, ← hg.apply_unitClamp α]
    exact h (unitClamp α) (unitClamp_mem_Icc α)⟩

end IsTradeOffFun

/-- The perfect-indistinguishability (identity) trade-off function
$\mathrm{id}(\alpha) = 1 - \mathrm{unitClamp}(\alpha)$. -/
def idTradeOff (α : ℝ) : ℝ := 1 - unitClamp α

/-- Definitional unfolding of `idTradeOff`. -/
lemma idTradeOff_def (α : ℝ) : idTradeOff α = 1 - unitClamp α := by rfl

/-- On $[0, 1]$, `idTradeOff α` equals $1 - \alpha$. -/
@[simp, grind =]
lemma idTradeOff_of_mem_Icc {α : ℝ} (hα : α ∈ Set.Icc 0 1) : idTradeOff α = 1 - α := by
  rw [idTradeOff_def, unitClamp_of_mem_Icc hα]

/-- `idTradeOff` satisfies `IsTradeOffFun`. -/
theorem isTradeOffFun_idTradeOff : IsTradeOffFun idTradeOff := by
  refine ⟨fun α ↦ by simp [idTradeOff_def], ?_,
    (continuous_const.sub continuous_unitClamp).continuousOn,
    fun _ _ _ _ hxy ↦ sub_le_sub_left (monotone_unitClamp hxy) 1, fun α hα ↦ ?_⟩
  · refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hxy : a • x + b • y ∈ Set.Icc (0 : ℝ) 1 := convex_Icc 0 1 hx hy ha hb hab
    rw [idTradeOff_of_mem_Icc hxy, idTradeOff_of_mem_Icc hx, idTradeOff_of_mem_Icc hy]
    simp only [smul_eq_mul]
    linear_combination -hab
  · rw [idTradeOff_of_mem_Icc hα]
    exact ⟨sub_nonneg.mpr hα.2, le_rfl⟩

/-- The trade-off function of any probability measure $P$ against itself is `idTradeOff`. -/
theorem tradeOff_self_eq_idTradeOff {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] : tradeOff P P = idTradeOff :=
  funext (tradeOff_self P)

/-- The standard uniform probability measure on $(0, 1) \subseteq \mathbb{R}$. -/
noncomputable def unitUniform : Measure ℝ := volume.restrict (Set.Ioo 0 1)

instance : IsProbabilityMeasure unitUniform where
  measure_univ := by
    rw [unitUniform, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]

/-- The right-continuous cumulative distribution Stieltjes function
$F_f(x) = \mathbf{1}_{[0, \infty)}(x)\,(1 - f(x))$ associated with a trade-off function $f$. -/
noncomputable def canonicalAltStieltjes (f : ℝ → ℝ) (hf : IsTradeOffFun f) :
    StieltjesFunction ℝ where
  toFun x := if x < 0 then 0 else 1 - f x
  mono' x y hxy := by
    change (if x < 0 then 0 else 1 - f x) ≤ if y < 0 then 0 else 1 - f y
    split_ifs with hx hy hy
    · exact le_rfl
    · exact sub_nonneg.mpr (hf.le_one y)
    · exact absurd (hxy.trans_lt hy) hx
    · exact sub_le_sub_left (hf.antitone hxy) 1
  right_continuous' x := by
    by_cases hx : x < 0
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ (by simp [hx])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx)] with y (hy : y < 0)
      simp [hy]
    · have hc : Continuous fun y ↦ 1 - f y := continuous_const.sub hf.continuous
      refine hc.continuousWithinAt.congr (fun y hy ↦ ?_) (by simp [hx])
      simp [not_lt.mpr ((not_lt.mp hx).trans hy)]

@[simp]
private lemma canonicalAltStieltjes_apply (f : ℝ → ℝ) (hf : IsTradeOffFun f) (x : ℝ) :
    canonicalAltStieltjes f hf x = if x < 0 then 0 else 1 - f x := rfl

private lemma leftLim_canonicalAltStieltjes_zero {f : ℝ → ℝ} (hf : IsTradeOffFun f) :
    Function.leftLim (canonicalAltStieltjes f hf) 0 = 0 := by
  have hne : (𝓝[<] (0 : ℝ)).NeBot := nhdsLT_neBot_of_exists_lt ⟨-1, by norm_num⟩
  refine tendsto_nhds_unique ((canonicalAltStieltjes f hf).mono.tendsto_leftLim 0) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
  simp [hx]

/-- The canonical alternative Borel probability measure on $\mathbb{R}$ generated by
`canonicalAltStieltjes f hf`, realizing $T(\mathrm{Unif}(0, 1), Q_f) = f$. -/
noncomputable def canonicalAltMeasure (f : ℝ → ℝ) (hf : IsTradeOffFun f) : Measure ℝ :=
  (canonicalAltStieltjes f hf).measure

instance (f : ℝ → ℝ) (hf : IsTradeOffFun f) :
    IsProbabilityMeasure (canonicalAltMeasure f hf) := by
  refine (canonicalAltStieltjes f hf).isProbabilityMeasure ?_ ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot 0] with x hx; simp [hx]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : ¬ x < 0 := not_lt.mpr (zero_le_one.trans hx)
    have hfx : f x = 0 := by rw [← hf.apply_unitClamp x, unitClamp_of_one_le hx, hf.apply_one]
    simp [hx0, hfx]

/-- On $[0, \alpha]$ for $\alpha \in [0, 1]$, `canonicalAltMeasure f hf` has real mass
$1 - f(\alpha)$. -/
theorem canonicalAltMeasure_Icc_zero {f : ℝ → ℝ} (hf : IsTradeOffFun f)
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    (canonicalAltMeasure f hf).real (Set.Icc 0 α) = 1 - f α := by
  rw [measureReal_def, canonicalAltMeasure, StieltjesFunction.measure_Icc,
    leftLim_canonicalAltStieltjes_zero hf, sub_zero, canonicalAltStieltjes_apply,
    ite_eq_right (not_lt.mpr hα.1), ENNReal.toReal_ofReal (sub_nonneg.mpr (hf.le_one α))]

/-- At the origin, `canonicalAltMeasure f hf` has point mass $1 - f(0)$. -/
theorem canonicalAltMeasure_singleton_zero {f : ℝ → ℝ} (hf : IsTradeOffFun f) :
    (canonicalAltMeasure f hf).real {0} = 1 - f 0 := by
  simpa using canonicalAltMeasure_Icc_zero hf (α := 0) ⟨le_rfl, zero_le_one⟩

/-- `canonicalAltMeasure f hf` is supported on $[0, 1]$. -/
theorem canonicalAltMeasure_compl_Icc_zero_one {f : ℝ → ℝ} (hf : IsTradeOffFun f) :
    canonicalAltMeasure f hf (Set.Icc 0 1)ᶜ = 0 := by
  have hIcc : canonicalAltMeasure f hf (Set.Icc 0 1) = 1 := by
    rw [canonicalAltMeasure, StieltjesFunction.measure_Icc, leftLim_canonicalAltStieltjes_zero hf,
      sub_zero, canonicalAltStieltjes_apply, ite_eq_right (not_lt.mpr zero_le_one), hf.apply_one,
      sub_zero, ENNReal.ofReal_one]
  rw [measure_compl measurableSet_Icc (measure_ne_top _ _), measure_univ, hIcc, tsub_self]

private lemma canonicalAltMeasure_idTradeOff :
    canonicalAltMeasure idTradeOff isTradeOffFun_idTradeOff = unitUniform := by
  have hfun : ∀ x, canonicalAltStieltjes idTradeOff isTradeOffFun_idTradeOff x = unitClamp x := by
    intro x; rw [canonicalAltStieltjes_apply]
    split_ifs with hx
    · exact (unitClamp_of_nonpos hx.le).symm
    · rw [idTradeOff_def, sub_sub_cancel]
  refine Measure.ext_of_Ioc _ _ fun u v huv ↦ ?_
  rw [canonicalAltMeasure, StieltjesFunction.measure_Ioc, hfun, hfun, unitUniform,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.restrict_apply measurableSet_Ioc,
    Ioc_inter_Ioc, Real.volume_Ioc]
  by_cases hv0 : v ≤ 0
  · rw [unitClamp_of_nonpos hv0, unitClamp_of_nonpos (huv.le.trans hv0), sub_self,
      ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero.mpr]
    linarith [min_le_left v 1, le_max_right u 0]
  by_cases hu1 : 1 ≤ u
  · rw [unitClamp_of_one_le hu1, unitClamp_of_one_le (hu1.trans huv.le), sub_self,
      ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero.mpr]
    linarith [min_le_right v 1, le_max_left u 0]
  push Not at hv0 hu1
  have hv_clamp : unitClamp v = min v 1 := by
    rw [unitClamp_def, min_comm, max_eq_right (lt_min hv0 zero_lt_one).le]
  have hu_clamp : unitClamp u = max u 0 := by
    rw [unitClamp_def, min_eq_right hu1.le, max_comm]
  rw [hv_clamp, hu_clamp]

private noncomputable def truncStieltjesIcc (f : ℝ → ℝ) (hf : IsTradeOffFun f) (a : ℝ) :
    StieltjesFunction ℝ where
  toFun x := if x < 0 then 0 else 1 - f (min a x)
  mono' x y hxy := by
    change (if x < 0 then 0 else 1 - f (min a x)) ≤ if y < 0 then 0 else 1 - f (min a y)
    split_ifs with hx hy hy
    · exact le_rfl
    · exact sub_nonneg.mpr (hf.le_one _)
    · exact absurd (hxy.trans_lt hy) hx
    · exact sub_le_sub_left (hf.antitone (min_le_min_left a hxy)) 1
  right_continuous' x := by
    by_cases hx : x < 0
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ (by simp [hx])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx)] with y (hy : y < 0)
      simp [hy]
    · have hc : Continuous fun y ↦ 1 - f (min a y) :=
        continuous_const.sub (hf.continuous.comp (continuous_const.min continuous_id))
      refine hc.continuousWithinAt.congr (fun y hy ↦ ?_) (by simp [hx])
      simp [not_lt.mpr ((not_lt.mp hx).trans hy)]

private lemma truncStieltjesIcc_measure {f : ℝ → ℝ} (hf : IsTradeOffFun f)
    {a : ℝ} (ha : a ∈ Set.Icc 0 1) :
    (truncStieltjesIcc f hf a).measure = (canonicalAltMeasure f hf).restrict (Set.Icc 0 a) := by
  refine Measure.ext_of_Ioc _ _ fun u v huv ↦ ?_
  rw [StieltjesFunction.measure_Ioc, Measure.restrict_apply measurableSet_Ioc]
  change ENNReal.ofReal ((if v < 0 then 0 else 1 - f (min a v)) -
      (if u < 0 then 0 else 1 - f (min a u))) = canonicalAltMeasure f hf (Ioc u v ∩ Icc 0 a)
  by_cases hv0 : v < 0
  · have hu0 : u < 0 := huv.trans hv0
    have hemp : Ioc u v ∩ Icc 0 a = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Ioc, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨⟨-, hxv⟩, ⟨hx0, -⟩⟩; linarith
    simp [hv0, hu0, hemp]
  push Not at hv0
  by_cases hu0 : u < 0
  · have hinter : Ioc u v ∩ Icc 0 a = Icc 0 (min a v) := by
      ext x; simp only [mem_inter_iff, mem_Ioc, mem_Icc, le_min_iff]
      exact ⟨fun ⟨⟨_, hxv⟩, ⟨hx0, hxa⟩⟩ ↦ ⟨hx0, hxa, hxv⟩,
        fun ⟨hx0, hxa, hxv⟩ ↦ ⟨⟨hu0.trans_le hx0, hxv⟩, ⟨hx0, hxa⟩⟩⟩
    rw [hinter, canonicalAltMeasure, StieltjesFunction.measure_Icc,
      leftLim_canonicalAltStieltjes_zero hf, sub_zero, canonicalAltStieltjes_apply,
      ite_eq_right (not_lt.mpr (le_min ha.1 hv0))]
    simp [hu0, not_lt.mpr hv0]
  · push Not at hu0
    by_cases hau : a ≤ u
    · have hinter : Ioc u v ∩ Icc 0 a = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Ioc, mem_Icc, mem_empty_iff_false, iff_false]
        rintro ⟨⟨hux, -⟩, ⟨-, hxa⟩⟩; linarith
      rw [hinter, measure_empty, ite_eq_right (not_lt.mpr hv0), ite_eq_right (not_lt.mpr hu0),
        min_eq_left hau, min_eq_left (hau.trans huv.le), sub_self, ENNReal.ofReal_zero]
    · push Not at hau
      have hinter : Ioc u v ∩ Icc 0 a = Ioc u (min a v) := by
        ext x; simp only [mem_inter_iff, mem_Ioc, mem_Icc, le_min_iff]
        exact ⟨fun ⟨⟨hux, hxv⟩, ⟨_, hxa⟩⟩ ↦ ⟨hux, hxa, hxv⟩,
          fun ⟨hux, hxa, hxv⟩ ↦ ⟨⟨hux, hxv⟩, ⟨hu0.trans hux.le, hxa⟩⟩⟩
      rw [hinter, canonicalAltMeasure, StieltjesFunction.measure_Ioc, canonicalAltStieltjes_apply,
        canonicalAltStieltjes_apply, ite_eq_right (not_lt.mpr (le_min ha.1 hv0)),
        ite_eq_right (not_lt.mpr hu0), ite_eq_right (not_lt.mpr hv0),
        ite_eq_right (not_lt.mpr hu0), min_eq_right hau.le]

private noncomputable def truncStieltjesIoc (f : ℝ → ℝ) (hf : IsTradeOffFun f) (a : ℝ) :
    StieltjesFunction ℝ where
  toFun x := 1 - f (max a (min 1 x))
  mono' _ _ hxy :=
    sub_le_sub_left (hf.antitone (max_le_max_left a (min_le_min_left 1 hxy))) 1
  right_continuous' _ :=
    (continuous_const.sub (hf.continuous.comp
      (continuous_const.max (continuous_const.min continuous_id)))).continuousWithinAt

private lemma truncStieltjesIoc_measure {f : ℝ → ℝ} (hf : IsTradeOffFun f)
    {a : ℝ} (ha : a ∈ Set.Icc 0 1) :
    (truncStieltjesIoc f hf a).measure = (canonicalAltMeasure f hf).restrict (Set.Ioc a 1) := by
  refine Measure.ext_of_Ioc _ _ fun u v huv ↦ ?_
  rw [StieltjesFunction.measure_Ioc, Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioc,
    canonicalAltMeasure, StieltjesFunction.measure_Ioc]
  change ENNReal.ofReal ((1 - f (max a (min 1 v))) - (1 - f (max a (min 1 u)))) =
    ENNReal.ofReal (canonicalAltStieltjes f hf (min v 1) - canonicalAltStieltjes f hf (max u a))
  by_cases hlt : max u a < min v 1
  · have hu1 : u < 1 := (le_max_left u a).trans_lt (hlt.trans_le (min_le_right v 1))
    have hav : a < min 1 v := by rw [min_comm]; exact (le_max_right u a).trans_lt hlt
    have hua0 : ¬ max u a < 0 := not_lt.mpr (ha.1.trans (le_max_right u a))
    have hv10 : ¬ min v 1 < 0 := not_lt.mpr ((ha.1.trans (le_max_right u a)).trans hlt.le)
    rw [canonicalAltStieltjes_apply, canonicalAltStieltjes_apply, ite_eq_right hv10,
      ite_eq_right hua0, min_eq_right hu1.le, max_comm a u, max_eq_right hav.le, min_comm 1 v]
  · push Not at hlt
    have hrhs : canonicalAltStieltjes f hf (min v 1) - canonicalAltStieltjes f hf (max u a) ≤ 0 :=
      sub_nonpos.mpr ((canonicalAltStieltjes f hf).mono hlt)
    rw [ENNReal.ofReal_eq_zero.mpr hrhs, ENNReal.ofReal_eq_zero]
    rcases le_or_gt v a with hva | hav
    · have hu_eq : max a (min 1 u) = a := max_eq_left ((min_le_right 1 u).trans (huv.le.trans hva))
      have hv_eq : max a (min 1 v) = a := max_eq_left ((min_le_right 1 v).trans hva)
      rw [hu_eq, hv_eq, sub_self]
    · rcases eq_or_lt_of_le ha.2 with rfl | ha1
      · simp
      · have hu1 : 1 ≤ u := by
          by_contra hnu; push Not at hnu
          exact hlt.not_gt (lt_min (max_lt huv hav) (max_lt hnu ha1))
        rw [min_eq_left hu1, min_eq_left (hu1.trans huv.le), sub_self]

private lemma smul_unitUniform_restrict_Icc_le {f : ℝ → ℝ} (hf : IsTradeOffFun f)
    {a k : ℝ} (ha : a ∈ Set.Icc 0 1) (hk : 0 ≤ k)
    (hsec : ∀ ⦃x y⦄, 0 ≤ x → x ≤ y → y ≤ a → k * (y - x) ≤ f x - f y) :
    ENNReal.ofReal k • unitUniform.restrict (Set.Icc 0 a) ≤
      (canonicalAltMeasure f hf).restrict (Set.Icc 0 a) := by
  let knn : ℝ≥0 := ⟨k, hk⟩
  let F := knn • truncStieltjesIcc idTradeOff isTradeOffFun_idTradeOff a
  let G := truncStieltjesIcc f hf a
  have hF_apply : ∀ x, F x = if x < 0 then 0 else k * min a x := by
    intro x
    change knn * (if x < 0 then 0 else 1 - idTradeOff (min a x)) = _
    split_ifs with hx
    · simp
    · have hmem : min a x ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_min ha.1 (not_lt.mp hx), (min_le_left a x).trans ha.2⟩
      rw [idTradeOff_of_mem_Icc hmem, sub_sub_cancel]; rfl
  let H : StieltjesFunction ℝ :=
    { toFun := fun x ↦ G x - F x
      mono' := fun x y hxy ↦ by
        dsimp only; rw [hF_apply, hF_apply]
        change (if x < 0 then 0 else 1 - f (min a x)) - _ ≤
          (if y < 0 then 0 else 1 - f (min a y)) - _
        split_ifs with hx hy hy
        · linarith
        · have hy0 : 0 ≤ min a y := le_min ha.1 (not_lt.mp hy)
          linarith [hsec le_rfl hy0 (min_le_left a y), hf.le_one 0]
        · exact absurd (hxy.trans_lt hy) hx
        · have hx0 : 0 ≤ min a x := le_min ha.1 (not_lt.mp hx)
          linarith [hsec hx0 (min_le_min_left a hxy) (min_le_left a y)]
      right_continuous' := fun x ↦ by
        by_cases hx : x < 0
        · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
          · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx)] with y (hy : y < 0)
            rw [hF_apply]; simp [G, truncStieltjesIcc, hy]
          · rw [hF_apply]; simp [G, truncStieltjesIcc, hx]
        · have hc : Continuous fun y ↦ (1 - f (min a y)) - k * min a y :=
            (continuous_const.sub (hf.continuous.comp (continuous_const.min continuous_id))).sub
              (continuous_const.mul (continuous_const.min continuous_id))
          refine hc.continuousWithinAt.congr (fun y hy ↦ ?_) ?_
          · have hy0 : ¬ y < 0 := not_lt.mpr ((not_lt.mp hx).trans hy)
            change G y - F y = _; rw [hF_apply]; simp [G, truncStieltjesIcc, hy0]
          · rw [hF_apply]; simp [G, truncStieltjesIcc, hx] }
  have hFG : F + H = G := by ext x; exact add_sub_cancel (F x) (G x)
  have hle : F.measure ≤ G.measure := by
    rw [← hFG, StieltjesFunction.measure_add]; exact Measure.le_add_right le_rfl
  have hle' : knn • unitUniform.restrict (Set.Icc 0 a) ≤
      (canonicalAltMeasure f hf).restrict (Set.Icc 0 a) := by
    simpa only [G, F, truncStieltjesIcc_measure hf ha, StieltjesFunction.measure_smul,
      truncStieltjesIcc_measure isTradeOffFun_idTradeOff ha, canonicalAltMeasure_idTradeOff]
      using hle
  intro s
  have hs := hle' s
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.ofReal_eq_coe_nnreal hk] at hs ⊢
  exact hs

private lemma canonicalAltMeasure_restrict_Ioc_le {f : ℝ → ℝ} (hf : IsTradeOffFun f)
    {a k : ℝ} (ha : a ∈ Set.Icc 0 1) (hk : 0 ≤ k)
    (hsec : ∀ ⦃x y⦄, a ≤ x → x ≤ y → y ≤ 1 → f x - f y ≤ k * (y - x)) :
    (canonicalAltMeasure f hf).restrict (Set.Ioc a 1) ≤
      ENNReal.ofReal k • unitUniform.restrict (Set.Ioc a 1) := by
  let knn : ℝ≥0 := ⟨k, hk⟩
  let G := truncStieltjesIoc f hf a
  let F := knn • truncStieltjesIoc idTradeOff isTradeOffFun_idTradeOff a
  have hF_apply : ∀ x, F x = k * max a (min 1 x) := by
    intro x
    have hmem : max a (min 1 x) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨ha.1.trans (le_max_left _ _), max_le ha.2 (min_le_left 1 x)⟩
    change knn * (1 - idTradeOff (max a (min 1 x))) = _
    rw [idTradeOff_of_mem_Icc hmem, sub_sub_cancel]; rfl
  let H : StieltjesFunction ℝ :=
    { toFun := fun x ↦ F x - G x
      mono' := fun x y hxy ↦ by
        dsimp only; rw [hF_apply, hF_apply]
        change k * max a (min 1 x) - (1 - f (max a (min 1 x))) ≤
          k * max a (min 1 y) - (1 - f (max a (min 1 y)))
        linarith [hsec (le_max_left a (min 1 x))
          (max_le_max_left a (min_le_min_left 1 hxy)) (max_le ha.2 (min_le_left 1 y))]
      right_continuous' := fun _ ↦ by
        have hc : Continuous fun y ↦ F y - G y := by
          simp_rw [hF_apply]
          exact (continuous_const.mul
            (continuous_const.max (continuous_const.min continuous_id))).sub
            (continuous_const.sub
              (hf.continuous.comp (continuous_const.max (continuous_const.min continuous_id))))
        exact hc.continuousWithinAt }
  have hGF : G + H = F := by ext x; exact add_sub_cancel (G x) (F x)
  have hle : G.measure ≤ F.measure := by
    rw [← hGF, StieltjesFunction.measure_add]; exact Measure.le_add_right le_rfl
  have hle' : (canonicalAltMeasure f hf).restrict (Set.Ioc a 1) ≤
      knn • unitUniform.restrict (Set.Ioc a 1) := by
    simpa only [G, F, truncStieltjesIoc_measure hf ha, StieltjesFunction.measure_smul,
      truncStieltjesIoc_measure isTradeOffFun_idTradeOff ha, canonicalAltMeasure_idTradeOff]
      using hle
  intro s
  have hs := hle' s
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.ofReal_eq_coe_nnreal hk] at hs ⊢
  exact hs

/-- **Canonical Stieltjes Representation Theorem**: for every function $f$ satisfying
`IsTradeOffFun f`, the testing trade-off function between `unitUniform` and
`canonicalAltMeasure f hf` is identically equal to $f$. -/
theorem tradeOff_unitUniform_canonicalAltMeasure {f : ℝ → ℝ} (hf : IsTradeOffFun f) :
    tradeOff unitUniform (canonicalAltMeasure f hf) = f := by
  let Q := canonicalAltMeasure f hf
  refine (isTradeOffFun_tradeOff unitUniform Q).ext_Icc hf fun α hα ↦ ?_
  have hU_Icc : ∀ β ∈ Set.Icc (0 : ℝ) 1, unitUniform.real (Set.Icc 0 β) = β := by
    intro β hβ
    rw [← canonicalAltMeasure_idTradeOff, canonicalAltMeasure_Icc_zero isTradeOffFun_idTradeOff hβ,
      idTradeOff_of_mem_Icc hβ, sub_sub_cancel]
  have hupper : tradeOff unitUniform Q α ≤ f α := by
    let φα : ℝ → ℝ := (Set.Icc 0 α).indicator 1
    have hφα : IsRandomizedTest φα := isRandomizedTest_indicator_one measurableSet_Icc
    have hP : testPower φα unitUniform ≤ α := by
      rw [testPower_indicator_one measurableSet_Icc, hU_Icc α hα]
    calc
      tradeOff unitUniform Q α ≤ 1 - testPower φα Q :=
        tradeOff_le_one_sub_testPower unitUniform Q hφα hP
      _ = f α := by
        rw [testPower_indicator_one measurableSet_Icc, canonicalAltMeasure_Icc_zero hf hα,
          sub_sub_cancel]
  refine le_antisymm hupper ((le_tradeOff_iff unitUniform Q hα).2 fun φ hφ hP ↦ ?_)
  have h_supp : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], μ (Set.Icc 0 1)ᶜ = 0 →
      ∀ β ∈ Set.Icc (0 : ℝ) 1,
        testPower φ μ = (∫ x in Set.Icc 0 β, φ x ∂μ) + ∫ x in Set.Ioc β 1, φ x ∂μ := by
    intro μ _ hcompl β hβ
    have hunion : Set.Icc 0 1 = Set.Icc 0 β ∪ Set.Ioc β 1 :=
      (Icc_union_Ioc_eq_Icc hβ.1 hβ.2).symm
    have hdisj : Disjoint (Set.Icc 0 β) (Set.Ioc β 1) :=
      disjoint_left.mpr fun x hx1 hx2 ↦ hx2.1.not_ge hx1.2
    rw [testPower_def, ← integral_add_compl measurableSet_Icc (hφ.integrable μ),
      setIntegral_measure_zero _ hcompl, add_zero, hunion,
      setIntegral_union hdisj measurableSet_Ioc (hφ.integrable μ).integrableOn
        (hφ.integrable μ).integrableOn]
  have hQ_compl : Q (Set.Icc 0 1)ᶜ = 0 := canonicalAltMeasure_compl_Icc_zero_one hf
  have hU_compl : unitUniform (Set.Icc 0 1)ᶜ = 0 := by
    rw [← canonicalAltMeasure_idTradeOff]
    exact canonicalAltMeasure_compl_Icc_zero_one isTradeOffFun_idTradeOff
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · rw [hf.apply_one]; exact sub_nonneg.mpr (hφ.testPower_le_one Q)
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · have hIoc_zero : ∫ x in Set.Ioc 0 1, φ x ∂Q = 0 := by
      have hn_zero : ∀ n : ℕ, ∫ x in Set.Ioc (1 / ((n : ℝ) + 2)) 1, φ x ∂Q = 0 := by
        intro n
        let a : ℝ := 1 / ((n : ℝ) + 2)
        have ha : a ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨by positivity,
            (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
        have hsec : ∀ ⦃x y⦄, a ≤ x → x ≤ y → y ≤ 1 → f x - f y ≤ (1 / a) * (y - x) := by
          intro x y hax hxy hy1
          rcases eq_or_lt_of_le hxy with rfl | hlt
          · simp
          · have hx0 : 0 < x := ha.1.trans_le hax
            have hsl := hf.convexOn.slope_mono_adjacent ⟨le_rfl, zero_le_one⟩
              ⟨hx0.le.trans hlt.le, hy1⟩ hx0 hlt
            rw [sub_zero] at hsl
            have hlow : -(1 / a) ≤ (f x - f 0) / x := by
              have hfx0 : -1 ≤ f x - f 0 := by linarith [hf.nonneg x, hf.le_one 0]
              have h1 : -(1 / a) ≤ -(1 / x) := neg_le_neg (one_div_le_one_div_of_le ha.1 hax)
              have h2 : (-1) / x ≤ (f x - f 0) / x := div_le_div_of_nonneg_right hfx0 hx0.le
              linarith [show -(1 / x) = (-1) / x by ring]
            have hmul := (le_div_iff₀ (sub_pos.mpr hlt)).mp (hlow.trans hsl)
            linarith
        have hdom := canonicalAltMeasure_restrict_Ioc_le hf ⟨ha.1.le, ha.2.le⟩
          (by positivity : 0 ≤ 1 / a) hsec
        have hU0 : ∫ x in Set.Ioc a 1, φ x ∂unitUniform = 0 := by
          refine le_antisymm ?_ (setIntegral_nonneg measurableSet_Ioc fun x _ ↦ hφ.nonneg x)
          calc ∫ x in Set.Ioc a 1, φ x ∂unitUniform ≤ ∫ x, φ x ∂unitUniform :=
                setIntegral_le_integral (hφ.integrable unitUniform) (ae_of_all _ hφ.nonneg)
            _ = testPower φ unitUniform := (testPower_def φ unitUniform).symm
            _ ≤ 0 := hP
        have hfin : (ENNReal.ofReal (1 / a) • unitUniform.restrict (Set.Ioc a 1)) univ < ∞ := by
          simp only [smul_apply, smul_eq_mul]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
        have hQ_le := integral_le_of_measure_le hfin hdom hφ
        rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, hU0,
          mul_zero] at hQ_le
        exact le_antisymm hQ_le (setIntegral_nonneg measurableSet_Ioc fun x _ ↦ hφ.nonneg x)
      let ν := Q.withDensity (fun x ↦ ENNReal.ofReal (φ x))
      have hν_n : ∀ n : ℕ, ν (Set.Ioc (1 / ((n : ℝ) + 2)) 1) = 0 := by
        intro n
        rw [withDensity_apply _ measurableSet_Ioc,
          ← ofReal_integral_eq_lintegral_ofReal (hφ.integrable Q).integrableOn
            (ae_of_all _ hφ.nonneg), hn_zero n, ENNReal.ofReal_zero]
      have hcov : Set.Ioc (0 : ℝ) 1 ⊆ ⋃ n : ℕ, Set.Ioc (1 / ((n : ℝ) + 2)) 1 := by
        rintro x ⟨hx0, hx1⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx0
        refine mem_iUnion.mpr ⟨n, lt_of_le_of_lt ?_ hn, hx1⟩
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have htsum : (∑' n : ℕ, ν (Set.Ioc (1 / ((n : ℝ) + 2)) 1)) = 0 :=
        tsum_eq_zero_iff.mpr hν_n
      have hν0 : ν (Set.Ioc 0 1) = 0 :=
        le_antisymm ((measure_mono hcov).trans ((measure_iUnion_le _).trans_eq htsum)) bot_le
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hφ.nonneg)
          hφ.measurable.aestronglyMeasurable,
        ← withDensity_apply _ measurableSet_Ioc, hν0, ENNReal.toReal_zero]
    have hIcc_zero : ∫ x in Set.Icc 0 0, φ x ∂Q ≤ 1 - f 0 := by
      calc ∫ x in Set.Icc 0 0, φ x ∂Q ≤ ∫ _ in Set.Icc 0 0, (1 : ℝ) ∂Q :=
            setIntegral_mono_on (hφ.integrable Q).integrableOn integrableOn_const measurableSet_Icc
              fun x _ ↦ hφ.le_one x
        _ = Q.real (Set.Icc 0 0) := by
          rw [setIntegral_const, smul_eq_mul, mul_one]
        _ = 1 - f 0 := canonicalAltMeasure_Icc_zero hf ⟨le_rfl, zero_le_one⟩
    have htot := h_supp Q hQ_compl 0 ⟨le_rfl, zero_le_one⟩
    linarith
  · let S : Set ℝ := (fun x : ℝ ↦ (f x - f α) / (α - x)) '' Set.Ico 0 α
    have hS_ne : S.Nonempty := ⟨(f 0 - f α) / (α - 0), 0, ⟨le_rfl, hα0⟩, rfl⟩
    have hlb : ∀ z ∈ Set.Ioc α 1, ∀ s ∈ S, (f α - f z) / (z - α) ≤ s := by
      rintro z ⟨hαz, hz1⟩ _ ⟨x, ⟨hx0, hxα⟩, rfl⟩
      have hsl := hf.convexOn.slope_mono_adjacent ⟨hx0, hxα.le.trans hα.2⟩
        ⟨hα.1.trans hαz.le, hz1⟩ hxα hαz
      linarith [show (f x - f α) / (α - x) = -((f α - f x) / (α - x)) by ring,
        show (f α - f z) / (z - α) = -((f z - f α) / (z - α)) by ring]
    have hlb1 : ∀ s ∈ S, 0 ≤ s := fun s hs ↦
      (div_nonneg (sub_nonneg.mpr (hf.antitone hα1.le)) (sub_nonneg.mpr hα1.le)).trans
        (hlb 1 ⟨hα1, le_rfl⟩ s hs)
    have hS_bdd : BddBelow S := ⟨0, hlb1⟩
    let k : ℝ := sInf S
    have hk : 0 ≤ k := le_csInf hS_ne hlb1
    have hsec_left : ∀ ⦃x y⦄, 0 ≤ x → x ≤ y → y ≤ α → k * (y - x) ≤ f x - f y := by
      intro x y hx0 hxy hyα
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · simp
      · refine (le_div_iff₀ (sub_pos.mpr hlt)).mp ?_
        rcases eq_or_lt_of_le hyα with rfl | hylt
        · exact csInf_le hS_bdd ⟨x, ⟨hx0, hlt⟩, rfl⟩
        · have hk_y : k ≤ (f y - f α) / (α - y) :=
            csInf_le hS_bdd ⟨y, ⟨hx0.trans hlt.le, hylt⟩, rfl⟩
          have hsl := hf.convexOn.slope_mono_adjacent ⟨hx0, (hlt.trans hylt).le.trans hα.2⟩
            hα hlt hylt
          linarith [show (f y - f α) / (α - y) = -((f α - f y) / (α - y)) by ring,
            show (f x - f y) / (y - x) = -((f y - f x) / (y - x)) by ring]
    have hsec_right : ∀ ⦃x y⦄, α ≤ x → x ≤ y → y ≤ 1 → f x - f y ≤ k * (y - x) := by
      intro x y hαx hxy hy1
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · simp
      · refine (div_le_iff₀ (sub_pos.mpr hlt)).mp ?_
        rcases eq_or_lt_of_le hαx with rfl | hxgt
        · exact le_csInf hS_ne (hlb y ⟨hlt, hy1⟩)
        · have hk_x : (f α - f x) / (x - α) ≤ k :=
            le_csInf hS_ne (hlb x ⟨hxgt, hlt.le.trans hy1⟩)
          have hsl := hf.convexOn.slope_mono_adjacent hα
            ⟨hα.1.trans (hxgt.trans hlt).le, hy1⟩ hxgt hlt
          linarith [show (f α - f x) / (x - α) = -((f x - f α) / (x - α)) by ring,
            show (f x - f y) / (y - x) = -((f y - f x) / (y - x)) by ring]
    have hφ_compl : IsRandomizedTest (fun x ↦ 1 - φ x) :=
      isRandomizedTest_iff.mpr ⟨measurable_const.sub hφ.measurable,
        fun x ↦ ⟨sub_nonneg.mpr (hφ.le_one x), sub_le_self 1 (hφ.nonneg x)⟩⟩
    have hdom_left := integral_le_of_measure_le (measure_lt_top _ _)
      (smul_unitUniform_restrict_Icc_le hf hα hk hsec_left) hφ_compl
    rw [integral_smul_measure, ENNReal.toReal_ofReal hk, smul_eq_mul,
      integral_sub integrableOn_const (hφ.integrable unitUniform).integrableOn,
      integral_sub integrableOn_const (hφ.integrable Q).integrableOn,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      hU_Icc α hα, canonicalAltMeasure_Icc_zero hf hα] at hdom_left
    have hfin_right :
        (ENNReal.ofReal k • unitUniform.restrict (Set.Ioc α 1)) univ < ∞ := by
      simp only [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    have hdom_right : ∫ x in Set.Ioc α 1, φ x ∂Q ≤ k * ∫ x in Set.Ioc α 1, φ x ∂unitUniform := by
      have h := integral_le_of_measure_le hfin_right
        (canonicalAltMeasure_restrict_Ioc_le hf hα hk hsec_right) hφ
      rwa [integral_smul_measure, ENNReal.toReal_ofReal hk, smul_eq_mul] at h
    have hQ_tot := h_supp Q hQ_compl α hα
    have hU_tot := h_supp unitUniform hU_compl α hα
    have hk_slack : 0 ≤ k * (α - testPower φ unitUniform) := mul_nonneg hk (sub_nonneg.mpr hP)
    have hk_expand : k * (α - testPower φ unitUniform) =
        k * (α - ∫ x in Set.Icc 0 α, φ x ∂unitUniform) -
          k * ∫ x in Set.Ioc α 1, φ x ∂unitUniform := by
      rw [hU_tot]; ring
    linarith

/-- **Real-Line Realizability Equivalence**: $f : \mathbb{R} \to \mathbb{R}$ satisfies
`IsTradeOffFun f` if and only if $f = T(P, Q)$ for two Borel probability measures $P, Q$ on
$\mathbb{R}$. -/
theorem isTradeOffFun_iff_exists_measure_real {f : ℝ → ℝ} :
    IsTradeOffFun f ↔
      ∃ P Q : Measure ℝ, IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ tradeOff P Q = f :=
  ⟨fun hf ↦ ⟨unitUniform, canonicalAltMeasure f hf, inferInstance, inferInstance,
    tradeOff_unitUniform_canonicalAltMeasure hf⟩,
    fun ⟨P, Q, _, _, hPQ⟩ ↦ hPQ ▸ isTradeOffFun_tradeOff P Q⟩

/-! ### Generalized inverse, Markov-kernel post-processing, and $f$-differential privacy -/

/-- The generalized functional inverse $f^{-1}(\beta) = \inf\{\alpha \in [0, 1] :
f(\alpha) \le \mathrm{unitClamp}(\beta)\}$ of a trade-off function $f$. -/
noncomputable def tradeOffInv (f : ℝ → ℝ) (β : ℝ) : ℝ :=
  sInf {α ∈ Set.Icc (0 : ℝ) 1 | f α ≤ unitClamp β}

/-- Definitional unfolding of `tradeOffInv`. -/
lemma tradeOffInv_def (f : ℝ → ℝ) (β : ℝ) :
    tradeOffInv f β = sInf {α ∈ Set.Icc (0 : ℝ) 1 | f α ≤ unitClamp β} := by rfl

/-- `tradeOffInv f` is invariant under `unitClamp`. -/
@[simp, grind =]
lemma tradeOffInv_unitClamp (f : ℝ → ℝ) (β : ℝ) :
    tradeOffInv f (unitClamp β) = tradeOffInv f β := by
  simp only [tradeOffInv_def, unitClamp_idem]

private lemma tradeOffInv_mem_and_apply_le {f : ℝ → ℝ} (hf : IsTradeOffFun f) (β : ℝ) :
    tradeOffInv f β ∈ Set.Icc (0 : ℝ) 1 ∧ f (tradeOffInv f β) ≤ unitClamp β := by
  let S : Set ℝ := Set.Icc 0 1 ∩ f ⁻¹' Set.Iic (unitClamp β)
  have hS_eq : {α ∈ Set.Icc (0 : ℝ) 1 | f α ≤ unitClamp β} = S := rfl
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_Iic.preimage hf.continuous)
  have hS_ne : S.Nonempty := by
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [mem_preimage, mem_Iic, hf.apply_one]
    exact unitClamp_nonneg β
  have hS_bdd : BddBelow S := ⟨0, fun x hx ↦ hx.1.1⟩
  rw [tradeOffInv_def, hS_eq]
  exact hS_closed.csInf_mem hS_ne hS_bdd

/-- **Galois Equivalence for `tradeOffInv`**: for any trade-off function $f$ and
$\alpha, \beta \in [0, 1]$, $f^{-1}(\beta) \le \alpha$ holds if and only if
$f(\alpha) \le \beta$. -/
theorem IsTradeOffFun.tradeOffInv_le_iff {f : ℝ → ℝ} (hf : IsTradeOffFun f)
    {α β : ℝ} (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) :
    tradeOffInv f β ≤ α ↔ f α ≤ β := by
  obtain ⟨_, hfle⟩ := tradeOffInv_mem_and_apply_le hf β
  rw [unitClamp_of_mem_Icc hβ] at hfle
  refine ⟨fun hle ↦ (hf.antitone hle).trans hfle, fun hfa ↦ ?_⟩
  rw [tradeOffInv_def, unitClamp_of_mem_Icc hβ]
  exact csInf_le ⟨0, fun x hx ↦ hx.1.1⟩ ⟨hα, hfa⟩

private lemma tradeOff_swap_le_of_le {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {α β : ℝ}
    (hα : α ∈ Set.Icc 0 1) (h : tradeOff P Q α ≤ β) : tradeOff Q P β ≤ α := by
  obtain ⟨φ, hφ, hP, hQ⟩ := (tradeOff_le_iff P Q hα).mp h
  have hψ : IsRandomizedTest (fun x ↦ 1 - φ x) :=
    isRandomizedTest_iff.mpr ⟨measurable_const.sub hφ.measurable,
      fun x ↦ ⟨sub_nonneg.mpr (hφ.le_one x), sub_le_self 1 (hφ.nonneg x)⟩⟩
  have hPow : ∀ (μ : Measure X) [IsProbabilityMeasure μ],
      testPower (fun x ↦ 1 - φ x) μ = 1 - testPower φ μ := fun μ _ ↦ by
    rw [testPower_def, integral_sub (integrable_const 1) (hφ.integrable μ), integral_const,
      probReal_univ, smul_eq_mul, one_mul, ← testPower_def]
  exact (tradeOff_le_one_sub_testPower Q P hψ ((hPow Q).trans_le hQ)).trans
    (by rw [hPow P, sub_sub_cancel]; exact hP)

/-- **Hypothesis-Swap Duality**: the generalized inverse of $T(P, Q)$ is $T(Q, P)$, proved via
complemented randomized rejection rules $\psi = 1 - \varphi$. -/
theorem tradeOffInv_tradeOff {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tradeOffInv (tradeOff P Q) = tradeOff Q P := by
  have h_Icc : ∀ β ∈ Set.Icc (0 : ℝ) 1, tradeOffInv (tradeOff P Q) β = tradeOff Q P β := by
    intro β hβ
    obtain ⟨hmem1, hfle1⟩ := tradeOffInv_mem_and_apply_le (isTradeOffFun_tradeOff P Q) β
    rw [unitClamp_of_mem_Icc hβ] at hfle1
    have hmem2 := tradeOff_mem_Icc Q P β
    refine le_antisymm ?_ (tradeOff_swap_le_of_le P Q hmem1 hfle1)
    rw [(isTradeOffFun_tradeOff P Q).tradeOffInv_le_iff hmem2 hβ]
    exact tradeOff_swap_le_of_le Q P hβ le_rfl
  ext β; rw [← tradeOffInv_unitClamp, ← tradeOff_unitClamp Q P β]
  exact h_Icc (unitClamp β) (unitClamp_mem_Icc β)

/-- If $f$ is a trade-off function, then its generalized inverse `tradeOffInv f` is also a
trade-off function. -/
theorem IsTradeOffFun.tradeOffInv {f : ℝ → ℝ} (hf : IsTradeOffFun f) :
    IsTradeOffFun (Papers.arxiv_2409_09558.tradeOffInv f) := by
  have heq := tradeOff_unitUniform_canonicalAltMeasure hf
  rw [← heq, tradeOffInv_tradeOff]
  exact isTradeOffFun_tradeOff (canonicalAltMeasure f hf) unitUniform

/-- Generalized inversion is an involution on trade-off functions: $(f^{-1})^{-1} = f$. -/
theorem IsTradeOffFun.tradeOffInv_tradeOffInv {f : ℝ → ℝ} (hf : IsTradeOffFun f) :
    Papers.arxiv_2409_09558.tradeOffInv (Papers.arxiv_2409_09558.tradeOffInv f) = f := by
  have heq := tradeOff_unitUniform_canonicalAltMeasure hf
  calc
    Papers.arxiv_2409_09558.tradeOffInv (Papers.arxiv_2409_09558.tradeOffInv f)
      = Papers.arxiv_2409_09558.tradeOffInv
          (Papers.arxiv_2409_09558.tradeOffInv
            (tradeOff unitUniform (canonicalAltMeasure f hf))) := by rw [heq]
    _ = f := by rw [tradeOffInv_tradeOff, tradeOffInv_tradeOff, heq]

/-- Generalized inversion preserves the pointwise order on trade-off functions: if
$f_1 \le f_2$, then $f_1^{-1} \le f_2^{-1}$. -/
theorem tradeOffInv_mono_of_le {f₁ f₂ : ℝ → ℝ} (hf₁ : IsTradeOffFun f₁) (hf₂ : IsTradeOffFun f₂)
    (hle : f₁ ≤ f₂) : tradeOffInv f₁ ≤ tradeOffInv f₂ := by
  rw [hf₁.tradeOffInv.le_iff_Icc hf₂.tradeOffInv]
  intro β hβ
  rw [hf₁.tradeOffInv_le_iff (hf₂.tradeOffInv.mem_Icc β) hβ]
  exact (hle _).trans ((hf₂.tradeOffInv_le_iff (hf₂.tradeOffInv.mem_Icc β) hβ).mp le_rfl)

/-- `idTradeOff` is self-inverse under `tradeOffInv`. -/
@[simp, grind =]
theorem tradeOffInv_idTradeOff : tradeOffInv idTradeOff = idTradeOff := by
  rw [← tradeOff_self_eq_idTradeOff unitUniform, tradeOffInv_tradeOff]

/-- For any trade-off function $f$, the symmetrized envelope $f \sqcup f^{-1} = \max(f, f^{-1})$ is
a trade-off function. -/
theorem IsTradeOffFun.sup_tradeOffInv {f : ℝ → ℝ} (hf : IsTradeOffFun f) :
    IsTradeOffFun (f ⊔ Papers.arxiv_2409_09558.tradeOffInv f) := by
  have hg := hf.tradeOffInv
  refine ⟨fun α ↦ by simp only [Pi.sup_apply, hf.apply_unitClamp, hg.apply_unitClamp],
    hf.convexOn.sup hg.convexOn, (hf.continuous.max hg.continuous).continuousOn,
    (hf.antitone.sup hg.antitone).antitoneOn (Set.Icc 0 1), fun α hα ↦ ?_⟩
  exact ⟨(hf.nonneg α).trans (le_max_left _ _), max_le (hf.le_one_sub hα) (hg.le_one_sub hα)⟩

/-- The symmetrized envelope $f \sqcup f^{-1}$ is invariant under `tradeOffInv`. -/
theorem IsTradeOffFun.tradeOffInv_sup_tradeOffInv {f : ℝ → ℝ} (hf : IsTradeOffFun f) :
    Papers.arxiv_2409_09558.tradeOffInv (f ⊔ Papers.arxiv_2409_09558.tradeOffInv f) =
      f ⊔ Papers.arxiv_2409_09558.tradeOffInv f := by
  let h := f ⊔ Papers.arxiv_2409_09558.tradeOffInv f
  have hh : IsTradeOffFun h := hf.sup_tradeOffInv
  refine hh.tradeOffInv.ext_Icc hh fun β hβ ↦ ?_
  have heq : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      Papers.arxiv_2409_09558.tradeOffInv h β ≤ α ↔ h β ≤ α := by
    intro α hα
    rw [hh.tradeOffInv_le_iff hα hβ]
    change max (f α) (Papers.arxiv_2409_09558.tradeOffInv f α) ≤ β ↔
      max (f β) (Papers.arxiv_2409_09558.tradeOffInv f β) ≤ α
    rw [max_le_iff, max_le_iff, ← hf.tradeOffInv_le_iff hα hβ, hf.tradeOffInv_le_iff hβ hα,
      and_comm]
  exact le_antisymm ((heq _ (hh.mem_Icc β)).mpr le_rfl)
    ((heq _ (hh.tradeOffInv.mem_Icc β)).mp le_rfl)

section DataProcessing

/-- **Markov-Kernel Post-Processing Inequality**: applying any Markov kernel
`Proc : Kernel X Y` to probability distributions $P, Q$ cannot make them easier to distinguish,
i.e., $T(P, Q) \le T(\mathrm{Proc} \circ P, \mathrm{Proc} \circ Q)$. -/
theorem tradeOff_comp_ge {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (Proc : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel Proc] :
    tradeOff P Q ≤ tradeOff (Proc ∘ₘ P) (Proc ∘ₘ Q) := by
  rw [(isTradeOffFun_tradeOff P Q).le_iff_Icc (isTradeOffFun_tradeOff (Proc ∘ₘ P) (Proc ∘ₘ Q))]
  intro α hα
  rw [le_tradeOff_iff (Proc ∘ₘ P) (Proc ∘ₘ Q) hα]
  intro φ hφ hP
  let ψ : X → ℝ := fun x ↦ ∫ y, φ y ∂(Proc x)
  have hψ : IsRandomizedTest ψ :=
    isRandomizedTest_iff.mpr
      ⟨(hφ.measurable.stronglyMeasurable.integral_kernel (κ := Proc)).measurable,
        fun x ↦ by dsimp only [ψ]; rw [← testPower_def]; exact hφ.testPower_mem_Icc (Proc x)⟩
  have hpull : ∀ (μ : Measure X) [IsProbabilityMeasure μ],
      testPower ψ μ = testPower φ (Proc ∘ₘ μ) := by
    intro μ _
    have hint : Integrable φ ((Proc ∘ₖ ProbabilityTheory.Kernel.const Unit μ) ()) := by
      rw [← Measure.comp_eq_comp_const_apply]; exact hφ.integrable (Proc ∘ₘ μ)
    rw [testPower_def, testPower_def, Measure.comp_eq_comp_const_apply,
      ProbabilityTheory.Kernel.integral_comp hint, ProbabilityTheory.Kernel.const_apply]
  rw [← hpull Q]
  exact tradeOff_le_one_sub_testPower P Q hψ ((hpull P).trans_le hP)

/-- Deterministic post-processing along a measurable function $g : X \to Y$ preserves or increases
the trade-off function: $T(P, Q) \le T(P \circ g^{-1}, Q \circ g^{-1})$. -/
theorem tradeOff_map_ge {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {g : X → Y} (hg : Measurable g) :
    tradeOff P Q ≤ tradeOff (P.map g) (Q.map g) := by
  rw [← Measure.deterministic_comp_eq_map (f := g) (hf := hg),
    ← Measure.deterministic_comp_eq_map (f := g) (hf := hg)]
  exact tradeOff_comp_ge P Q (ProbabilityTheory.Kernel.deterministic g hg)

/-- Pushing probability measures forward along a measurable equivalence preserves `tradeOff`. -/
theorem tradeOff_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (e : X ≃ᵐ Y) :
    tradeOff (P.map e) (Q.map e) = tradeOff P Q := by
  have hPe : IsProbabilityMeasure (P.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  have hQe : IsProbabilityMeasure (Q.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  refine le_antisymm ?_ (tradeOff_map_ge P Q e.measurable)
  calc
    tradeOff (P.map e) (Q.map e) ≤ tradeOff ((P.map e).map e.symm) ((Q.map e).map e.symm) :=
      tradeOff_map_ge (P.map e) (Q.map e) e.symm.measurable
    _ = tradeOff P Q := by rw [e.map_symm_map, e.map_symm_map]

end DataProcessing

section FDiffPrivate

/-- **$f$-Differential Privacy**: a randomized mechanism $M : S \to \mathrm{Measure}\;Y$ is
$f$-differentially private with respect to a neighboring relation `Adj : S → S → Prop` if
$f \le T(M(s), M(s'))$ holds for every pair of neighboring datasets `Adj s s'`. -/
def IsFDiffPrivate {S Y : Type*} [MeasurableSpace Y]
    (Adj : S → S → Prop) (M : S → Measure Y) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃s s'⦄, Adj s s' → f ≤ tradeOff (M s) (M s')

/-- Definitional unfolding of `IsFDiffPrivate`. -/
lemma isFDiffPrivate_def {S Y : Type*} [MeasurableSpace Y]
    (Adj : S → S → Prop) (M : S → Measure Y) (f : ℝ → ℝ) :
    IsFDiffPrivate Adj M f = ∀ ⦃s s'⦄, Adj s s' → f ≤ tradeOff (M s) (M s') := by rfl

/-- Equivalence characterization of `IsFDiffPrivate`. -/
@[simp, grind =]
lemma isFDiffPrivate_iff {S Y : Type*} [MeasurableSpace Y]
    {Adj : S → S → Prop} {M : S → Measure Y} {f : ℝ → ℝ} :
    IsFDiffPrivate Adj M f ↔ ∀ ⦃s s'⦄, Adj s s' → f ≤ tradeOff (M s) (M s') := by rfl

/-- Weakening a privacy trade-off lower bound from $f$ to $g \le f$ preserves $f$-differential
privacy. -/
theorem IsFDiffPrivate.mono {S Y : Type*} [MeasurableSpace Y]
    {Adj : S → S → Prop} {M : S → Measure Y} {f g : ℝ → ℝ}
    (hM : IsFDiffPrivate Adj M f) (hgf : g ≤ f) : IsFDiffPrivate Adj M g :=
  fun _ _ hadj ↦ hgf.trans (hM hadj)

/-- **Post-Processing for $f$-Differential Privacy**: composing an $f$-differentially private
probability mechanism $M$ with any Markov kernel `Proc` preserves $f$-differential privacy. -/
theorem IsFDiffPrivate.comp_markovKernel {S Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {Adj : S → S → Prop} {M : S → Measure Y} [∀ s, IsProbabilityMeasure (M s)] {f : ℝ → ℝ}
    (hM : IsFDiffPrivate Adj M f)
    (Proc : ProbabilityTheory.Kernel Y Z) [ProbabilityTheory.IsMarkovKernel Proc] :
    IsFDiffPrivate Adj (fun s ↦ Proc ∘ₘ M s) f :=
  fun s s' hadj ↦ (hM hadj).trans (tradeOff_comp_ge (M s) (M s') Proc)

/-- Deterministic measurable post-processing preserves $f$-differential privacy. -/
theorem IsFDiffPrivate.map {S Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {Adj : S → S → Prop} {M : S → Measure Y} [∀ s, IsProbabilityMeasure (M s)] {f : ℝ → ℝ}
    (hM : IsFDiffPrivate Adj M f) {g : Y → Z} (hg : Measurable g) :
    IsFDiffPrivate Adj (fun s ↦ (M s).map g) f :=
  fun s s' hadj ↦ (hM hadj).trans (tradeOff_map_ge (M s) (M s') hg)

/-- A dataset-independent mechanism outputting a fixed probability distribution $P$ satisfies
`idTradeOff`-differential privacy (perfect privacy). -/
theorem isFDiffPrivate_const {S Y : Type*} [MeasurableSpace Y]
    (Adj : S → S → Prop) (P : Measure Y) [IsProbabilityMeasure P] :
    IsFDiffPrivate Adj (fun _ ↦ P) idTradeOff := fun _ _ _ ↦ (tradeOff_self_eq_idTradeOff P).ge

/-- **Inverse Symmetrization of $f$-Differential Privacy**: when the neighboring relation `Adj` is
symmetric (`[Std.Symm Adj]`) and $f$ is a trade-off function, any $f$-differentially private
probability mechanism is also $f^{-1}$-differentially private. -/
theorem IsFDiffPrivate.tradeOffInv {S Y : Type*} [MeasurableSpace Y]
    {Adj : S → S → Prop} [Std.Symm Adj] {M : S → Measure Y} [∀ s, IsProbabilityMeasure (M s)]
    {f : ℝ → ℝ} (hM : IsFDiffPrivate Adj M f) (hf : IsTradeOffFun f) :
    IsFDiffPrivate Adj M (Papers.arxiv_2409_09558.tradeOffInv f) := fun s s' hadj ↦ by
  have hsymm :=
    tradeOffInv_mono_of_le hf (isTradeOffFun_tradeOff (M s') (M s)) (hM (symm_of Adj hadj))
  rwa [tradeOffInv_tradeOff] at hsymm

/-- **Envelope Symmetrization of $f$-Differential Privacy**: when `Adj` is symmetric
(`[Std.Symm Adj]`) and $f$ is a trade-off function, any $f$-differentially private probability
mechanism is $(f \sqcup f^{-1})$-differentially private. -/
theorem IsFDiffPrivate.sup_tradeOffInv {S Y : Type*} [MeasurableSpace Y]
    {Adj : S → S → Prop} [Std.Symm Adj] {M : S → Measure Y} [∀ s, IsProbabilityMeasure (M s)]
    {f : ℝ → ℝ} (hM : IsFDiffPrivate Adj M f) (hf : IsTradeOffFun f) :
    IsFDiffPrivate Adj M (f ⊔ Papers.arxiv_2409_09558.tradeOffInv f) :=
  fun _ _ hadj ↦ sup_le (hM hadj) (hM.tradeOffInv hf hadj)

/-- Distinct point masses in a measurable-singleton space are perfectly distinguishable:
$T(\delta_x, \delta_y) = 0$. -/
theorem tradeOff_dirac_ne {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {x y : X} (hne : x ≠ y) : tradeOff (Measure.dirac x) (Measure.dirac y) = 0 := by
  ext α; refine le_antisymm ?_ (tradeOff_nonneg (Measure.dirac x) (Measure.dirac y) α)
  rw [← tradeOff_unitClamp]
  have hφ : IsRandomizedTest (({y} : Set X).indicator (1 : X → ℝ)) :=
    isRandomizedTest_indicator_one (measurableSet_singleton y)
  have hP : testPower (({y} : Set X).indicator (1 : X → ℝ)) (Measure.dirac x) ≤ unitClamp α := by
    rw [testPower_indicator_one (measurableSet_singleton y), measureReal_def,
      Measure.dirac_apply' x (measurableSet_singleton y)]
    simp [hne, unitClamp_nonneg]
  have hQ : 1 - testPower (({y} : Set X).indicator (1 : X → ℝ)) (Measure.dirac y) = 0 := by
    rw [testPower_indicator_one (measurableSet_singleton y), measureReal_def]; simp
  exact (tradeOff_le_one_sub_testPower _ _ hφ hP).trans_eq hQ

/-- The identically zero function (total distinguishability) satisfies `IsTradeOffFun`. -/
theorem isTradeOffFun_zero : IsTradeOffFun 0 :=
  tradeOff_dirac_ne Bool.false_ne_true ▸
    isTradeOffFun_tradeOff (Measure.dirac false) (Measure.dirac true)

end FDiffPrivate

end Papers.arxiv_2409_09558
