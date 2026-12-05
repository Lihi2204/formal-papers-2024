module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungcheol Shin, Myungjoo Kang,
   "Decomposition of one-layer neural networks via the infinite sum of reproducing kernel Banach
   spaces", arXiv:2409.18132, https://arxiv.org/abs/2409.18132. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.MutuallySingularFamily
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Kernel.CondDistrib

import PaperLib.Topology.ContinuousMap.ExtremePoints
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Risk Functionals, Signed Product Fubini, and Sparse Dirac Representers

Formalizes the statistical learning, measure-theoretic, and convex-analytic optimization
foundations of Seungcheol Shin and Myungjoo Kang, *Decomposition of one-layer neural networks via
the infinite sum of reproducing kernel Banach spaces* (`arXiv:2409.18132`, §5.2–§5.4), under
standard Lean axioms:

1. **Loss functions, $L$-risk, conditional disintegration, empirical $L$-risk, and Nemitski loss**:
   measurable nonnegative loss functions, partial continuity in the prediction variable, extended
   and real-valued $L$-risk functionals, regular conditional probability disintegration via
   `ProbabilityTheory.condDistrib` (both over general standard Borel output spaces and over
   nonempty closed subsets of $\mathbb{R}$), empirical probability measures and empirical $L$-risk,
   and $P$-integrable Nemitski loss bounds ensuring finiteness and integrability of the $L$-risk on
   $L^\infty(P_{\mathcal{X}})$.
2. **Product of signed measures and Fubini's theorem on compact metric spaces**: Jordan-part
   product `radonSignedMeasureProd` on `MeasureTheory.RadonSignedMeasure` together with both
   iterated-integral Fubini identities under `MeasureTheory.signedRieszMarkovEquiv.symm` on
   compact metric Borel spaces.
3. **Isometric invariance of norm-regularized optimization**: preservation of infima (over
   $\mathbb{R}_{\ge 0,\infty}$, $\overline{\mathbb{R}}$, and $\mathbb{R}$) and global minimizers
   under surjective linear isometries `V ≃ₗᵢ[ℝ] W`.
4. **Sparse Dirac measure representer theorem**: for any convex coercive empirical loss and finite
   family of continuous features on a compact metric Borel space $\Omega$, existence of a global
   minimizer of the total-variation regularized empirical objective supported on finitely many
   pairwise distinct atoms with nonzero weights, proved under standard Lean axioms via
   Banach–Alaoglu compactness, Krein–Milman, the Arens–Kelley extreme-point theorem, and
   Carathéodory's theorem.

## Main declarations

- **§5.2 Loss and risk theory**: `Papers.arxiv_2409_18132.IsLossFunction`,
  `Papers.arxiv_2409_18132.IsContinuousLossFunction`, `Papers.arxiv_2409_18132.lRisk`,
  `Papers.arxiv_2409_18132.realLRisk`,
  `Papers.arxiv_2409_18132.lRisk_eq_lintegral_condDistrib`,
  `Papers.arxiv_2409_18132.lRisk_eq_lintegral_condDistrib_closed_real`,
  `Papers.arxiv_2409_18132.empiricalMeasure`, `Papers.arxiv_2409_18132.empiricalLRisk`,
  `Papers.arxiv_2409_18132.lRisk_empiricalMeasure`,
  `Papers.arxiv_2409_18132.IsNemitskiLoss`,
  `Papers.arxiv_2409_18132.integrable_loss_of_memLp_top`,
  `Papers.arxiv_2409_18132.lRisk_lt_top_of_memLp_top`.
- **Signed product measure and Fubini**:
  `Papers.arxiv_2409_18132.radonSignedMeasureProd`,
  `Papers.arxiv_2409_18132.signedRieszMarkovEquiv_symm_radonSignedMeasureProd_left`,
  `Papers.arxiv_2409_18132.signedRieszMarkovEquiv_symm_radonSignedMeasureProd_right`.
- **§5.3 Isometric optimization invariance**:
  `Papers.arxiv_2409_18132.iInf_add_norm_comp_linearIsometryEquiv`,
  `Papers.arxiv_2409_18132.iInf_ereal_add_norm_comp_linearIsometryEquiv`,
  `Papers.arxiv_2409_18132.sInf_add_norm_comp_linearIsometryEquiv`,
  `Papers.arxiv_2409_18132.isMinOn_add_norm_comp_linearIsometryEquiv_iff`.
- **§5.4 Sparse Dirac measure representer**:
  `Papers.arxiv_2409_18132.measureEmpiricalObjective`,
  `Papers.arxiv_2409_18132.norm_sum_smul_dirac_of_pairwise`,
  `Papers.arxiv_2409_18132.exists_sparse_dirac_minimizer_radonSignedMeasure`.

## Source correspondence

Reference: `main.tex` (`arXiv:2409.18132`).

- §5.2 Definitions of loss function, continuous loss, $L$-risk, conditional disintegration,
  empirical $L$-risk, and $P$-integrable Nemitski loss (lines 874–911).
- §5.2 Proposition 5.7 duality pairing product-measure identity (lines 928–931).
- §5.3 Lemma 5.9 isometric invariance of norm-regularized infima (lines 981–998).
- §5.4 Theorem 5.12 / Bartolucci et al. Theorem 3.9 / Bredies–Carioni Theorem 3.3 sparse Dirac
  measure minimizer for empirical regularized risk (lines 1179–1205).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2409_18132

/-! ### 1. Loss functions, `L`-risk, conditional disintegration, empirical risk, and Nemitski loss
-/

section LossAndRisk

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A function `L : X × Y × ℝ → ℝ` is a loss function if it is jointly measurable and everywhere
nonnegative. -/
def IsLossFunction (L : X × Y × ℝ → ℝ) : Prop :=
  Measurable L ∧ ∀ z, 0 ≤ L z

theorem isLossFunction_def (L : X × Y × ℝ → ℝ) :
    IsLossFunction L = (Measurable L ∧ ∀ z, 0 ≤ L z) := by
  rfl

@[simp, grind =]
theorem isLossFunction_iff {L : X × Y × ℝ → ℝ} :
    IsLossFunction L ↔ Measurable L ∧ ∀ z, 0 ≤ L z := by
  rw [isLossFunction_def]

theorem IsLossFunction.measurable {L : X × Y × ℝ → ℝ} (hL : IsLossFunction L) : Measurable L :=
  (isLossFunction_iff.mp hL).1

theorem IsLossFunction.nonneg {L : X × Y × ℝ → ℝ} (hL : IsLossFunction L) (z : X × Y × ℝ) :
    0 ≤ L z :=
  (isLossFunction_iff.mp hL).2 z

/-- Evaluating a loss function along a measurable predictor `f : X → ℝ` produces a measurable
function on `X × Y`. -/
theorem IsLossFunction.measurable_eval {L : X × Y × ℝ → ℝ} (hL : IsLossFunction L) {f : X → ℝ}
    (hf : Measurable f) :
    Measurable fun z : X × Y ↦ L (z.1, z.2, f z.1) :=
  hL.measurable.comp (measurable_fst.prodMk (measurable_snd.prodMk (hf.comp measurable_fst)))

/-- A loss function `L : X × Y × ℝ → ℝ` is continuous if `t ↦ L (x, y, t)` is continuous on `ℝ`
for every `(x, y) ∈ X × Y`. -/
def IsContinuousLossFunction (L : X × Y × ℝ → ℝ) : Prop :=
  IsLossFunction L ∧ ∀ (x : X) (y : Y), Continuous fun t ↦ L (x, y, t)

theorem isContinuousLossFunction_def (L : X × Y × ℝ → ℝ) :
    IsContinuousLossFunction L =
      (IsLossFunction L ∧ ∀ (x : X) (y : Y), Continuous fun t ↦ L (x, y, t)) := by
  rfl

@[simp, grind =]
theorem isContinuousLossFunction_iff {L : X × Y × ℝ → ℝ} :
    IsContinuousLossFunction L ↔
      IsLossFunction L ∧ ∀ (x : X) (y : Y), Continuous fun t ↦ L (x, y, t) := by
  rw [isContinuousLossFunction_def]

theorem IsContinuousLossFunction.isLossFunction {L : X × Y × ℝ → ℝ}
    (hL : IsContinuousLossFunction L) : IsLossFunction L :=
  (isContinuousLossFunction_iff.mp hL).1

theorem IsContinuousLossFunction.continuous_prediction {L : X × Y × ℝ → ℝ}
    (hL : IsContinuousLossFunction L) (x : X) (y : Y) :
    Continuous fun t ↦ L (x, y, t) :=
  (isContinuousLossFunction_iff.mp hL).2 x y

/-- Extended nonnegative `L`-risk $\mathcal{R}_{L, P}(f) = \int_{X \times Y} L(x, y, f(x))\,dP$
valued in `ℝ≥0∞`. -/
def lRisk (L : X × Y × ℝ → ℝ) (P : ProbabilityMeasure (X × Y)) (f : X → ℝ) : ℝ≥0∞ :=
  ∫⁻ z : X × Y, ENNReal.ofReal (L (z.1, z.2, f z.1)) ∂(P : Measure (X × Y))

theorem lRisk_def (L : X × Y × ℝ → ℝ) (P : ProbabilityMeasure (X × Y)) (f : X → ℝ) :
    lRisk L P f = ∫⁻ z : X × Y, ENNReal.ofReal (L (z.1, z.2, f z.1)) ∂(P : Measure (X × Y)) := by
  rfl

/-- Real-valued Bochner `L`-risk $\int_{X \times Y} L(x, y, f(x))\,dP \in \mathbb{R}$. -/
def realLRisk (L : X × Y × ℝ → ℝ) (P : ProbabilityMeasure (X × Y)) (f : X → ℝ) : ℝ :=
  ∫ z : X × Y, L (z.1, z.2, f z.1) ∂(P : Measure (X × Y))

theorem realLRisk_def (L : X × Y × ℝ → ℝ) (P : ProbabilityMeasure (X × Y)) (f : X → ℝ) :
    realLRisk L P f = ∫ z : X × Y, L (z.1, z.2, f z.1) ∂(P : Measure (X × Y)) := by
  rfl

theorem realLRisk_nonneg {L : X × Y × ℝ → ℝ} (hL : ∀ z, 0 ≤ L z)
    (P : ProbabilityMeasure (X × Y)) (f : X → ℝ) :
    0 ≤ realLRisk L P f := by
  rw [realLRisk_def]
  exact integral_nonneg fun z ↦ hL (z.1, z.2, f z.1)

/-- For a measurable predictor `f` and a loss function `L`, `z ↦ L (z.1, z.2, f z.1)` is
`P`-integrable if and only if `lRisk L P f ≠ ⊤`. -/
theorem integrable_loss_iff_lRisk_ne_top {L : X × Y × ℝ → ℝ} (hL : IsLossFunction L)
    (P : ProbabilityMeasure (X × Y)) {f : X → ℝ} (hf : Measurable f) :
    Integrable (fun z : X × Y ↦ L (z.1, z.2, f z.1)) (P : Measure (X × Y)) ↔
      lRisk L P f ≠ ⊤ := by
  have hm : Measurable fun z : X × Y ↦ L (z.1, z.2, f z.1) := hL.measurable_eval hf
  have hen : (fun z : X × Y ↦ ‖L (z.1, z.2, f z.1)‖ₑ) =
      fun z : X × Y ↦ ENNReal.ofReal (L (z.1, z.2, f z.1)) := by
    ext z
    exact Real.eNorm_eq_ofReal (hL.nonneg _)
  rw [Integrable, and_iff_right hm.aestronglyMeasurable, HasFiniteIntegral, hen, ← lRisk_def,
    lt_top_iff_ne_top]

/-- For a loss function `L` and measurable `f`, `realLRisk L P f` is `(lRisk L P f).toReal`. -/
theorem realLRisk_eq_toReal_lRisk {L : X × Y × ℝ → ℝ} (hL : IsLossFunction L)
    (P : ProbabilityMeasure (X × Y)) {f : X → ℝ} (hf : Measurable f) :
    realLRisk L P f = (lRisk L P f).toReal := by
  rw [realLRisk_def, lRisk_def]
  exact integral_eq_lintegral_of_nonneg_ae (.of_forall fun z ↦ hL.nonneg _)
    (hL.measurable_eval hf).aestronglyMeasurable

/-- When `lRisk L P f ≠ ⊤`, `lRisk L P f` equals `ENNReal.ofReal (realLRisk L P f)`. -/
theorem lRisk_eq_ofReal_realLRisk {L : X × Y × ℝ → ℝ} (hL : IsLossFunction L)
    (P : ProbabilityMeasure (X × Y)) {f : X → ℝ} (hf : Measurable f)
    (hfin : lRisk L P f ≠ ⊤) :
    lRisk L P f = ENNReal.ofReal (realLRisk L P f) := by
  rw [realLRisk_eq_toReal_lRisk hL P hf, ENNReal.ofReal_toReal hfin]

/-- Regular conditional probability disintegration of `lRisk` over any nonempty standard Borel
output space `Y`:
$\mathcal{R}_{L, P}(f) = \int_X \int_Y L(x, y, f(x))\,dP(y \mid x)\,dP_X(x)$. -/
theorem lRisk_eq_lintegral_condDistrib [StandardBorelSpace Y] [Nonempty Y]
    {L : X × Y × ℝ → ℝ} (hL : IsLossFunction L) (P : ProbabilityMeasure (X × Y))
    {f : X → ℝ} (hf : Measurable f) :
    lRisk L P f =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (L (x, y, f x))
        ∂(ProbabilityTheory.condDistrib Prod.snd Prod.fst (P : Measure (X × Y)) x)
        ∂((P : Measure (X × Y)).map Prod.fst) := by
  have hdis : ((P : Measure (X × Y)).map Prod.fst) ⊗ₘ
      ProbabilityTheory.condDistrib Prod.snd Prod.fst (P : Measure (X × Y)) =
      (P : Measure (X × Y)) := by
    simpa using ProbabilityTheory.compProd_map_condDistrib
      (μ := (P : Measure (X × Y))) measurable_fst.aemeasurable measurable_snd.aemeasurable
  conv_lhs => rw [lRisk_def, ← hdis]
  exact Measure.lintegral_compProd (hL.measurable_eval hf).ennreal_ofReal

/-- Specialization of regular conditional probability disintegration of `lRisk` to a nonempty
closed subset `Y ⊆ ℝ`, which is Polish and hence a standard Borel space. -/
theorem lRisk_eq_lintegral_condDistrib_closed_real {Y : Set ℝ} (hY_closed : IsClosed Y)
    (hY_ne : Y.Nonempty) {L : X × Y × ℝ → ℝ} (hL : IsLossFunction L)
    (P : ProbabilityMeasure (X × Y)) {f : X → ℝ} (hf : Measurable f) :
    have : StandardBorelSpace Y := hY_closed.measurableSet.standardBorel
    have : Nonempty Y := hY_ne.to_subtype
    lRisk L P f =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (L (x, y, f x))
        ∂(ProbabilityTheory.condDistrib Prod.snd Prod.fst (P : Measure (X × Y)) x)
        ∂((P : Measure (X × Y)).map Prod.fst) := by
  have : StandardBorelSpace Y := hY_closed.measurableSet.standardBorel
  have : Nonempty Y := hY_ne.to_subtype
  exact lRisk_eq_lintegral_condDistrib hL P hf

/-- Bochner-integral disintegration of `realLRisk` when `lRisk L P f ≠ ⊤`. -/
theorem realLRisk_eq_integral_condDistrib [StandardBorelSpace Y] [Nonempty Y]
    {L : X × Y × ℝ → ℝ} (hL : IsLossFunction L) (P : ProbabilityMeasure (X × Y))
    {f : X → ℝ} (hf : Measurable f) (hfin : lRisk L P f ≠ ⊤) :
    realLRisk L P f =
      ∫ x, ∫ y, L (x, y, f x)
        ∂(ProbabilityTheory.condDistrib Prod.snd Prod.fst (P : Measure (X × Y)) x)
        ∂((P : Measure (X × Y)).map Prod.fst) := by
  have hint : Integrable (fun z : X × Y ↦ L (z.1, z.2, f z.1)) (P : Measure (X × Y)) :=
    (integrable_loss_iff_lRisk_ne_top hL P hf).mpr hfin
  have hdis : ((P : Measure (X × Y)).map Prod.fst) ⊗ₘ
      ProbabilityTheory.condDistrib Prod.snd Prod.fst (P : Measure (X × Y)) =
      (P : Measure (X × Y)) := by
    simpa using ProbabilityTheory.compProd_map_condDistrib
      (μ := (P : Measure (X × Y))) measurable_fst.aemeasurable measurable_snd.aemeasurable
  conv_lhs => rw [realLRisk_def, ← hdis]
  rw [← hdis] at hint
  exact Measure.integral_compProd hint

/-- Empirical probability measure $D = \frac{1}{n} \sum_{i=1}^n \delta_{d_i}$ associated with a
nonempty finite sample `d : Fin n → X × Y`. -/
def empiricalMeasure {n : ℕ} [NeZero n] (d : Fin n → X × Y) : ProbabilityMeasure (X × Y) :=
  ⟨(n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, Measure.dirac (d i), by
    refine ⟨?_⟩
    have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hntop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    simp [ENNReal.inv_mul_cancel hn0 hntop]⟩

@[simp, grind =]
theorem empiricalMeasure_toMeasure {n : ℕ} [NeZero n] (d : Fin n → X × Y) :
    (empiricalMeasure d : Measure (X × Y)) =
      (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, Measure.dirac (d i) := by
  rfl

theorem empiricalMeasure_def {n : ℕ} [NeZero n] (d : Fin n → X × Y) :
    (empiricalMeasure d : Measure (X × Y)) =
      (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, Measure.dirac (d i) :=
  empiricalMeasure_toMeasure d

theorem empiricalMeasure_apply {n : ℕ} [NeZero n] (d : Fin n → X × Y) {s : Set (X × Y)}
    (hs : MeasurableSet s) :
    (empiricalMeasure d : Measure (X × Y)) s =
      (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, s.indicator 1 (d i) := by
  simp [empiricalMeasure_toMeasure, Measure.dirac_apply' _ hs]

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- Empirical `L`-risk $\mathcal{R}_{L, D}(f) = \frac{1}{n} \sum_{i=1}^n L(x_i, y_i, f(x_i))$ for a
sample `d : Fin n → X × Y`. -/
def empiricalLRisk {n : ℕ} (L : X × Y × ℝ → ℝ) (d : Fin n → X × Y) (f : X → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, L ((d i).1, (d i).2, f (d i).1)

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem empiricalLRisk_def {n : ℕ} (L : X × Y × ℝ → ℝ) (d : Fin n → X × Y) (f : X → ℝ) :
    empiricalLRisk L d f = (n : ℝ)⁻¹ * ∑ i : Fin n, L ((d i).1, (d i).2, f (d i).1) := by
  rfl

omit [MeasurableSpace X] [MeasurableSpace Y] in
@[simp, grind =]
theorem empiricalLRisk_apply {n : ℕ} (L : X × Y × ℝ → ℝ) (d : Fin n → X × Y) (f : X → ℝ) :
    empiricalLRisk L d f = (n : ℝ)⁻¹ * ∑ i : Fin n, L ((d i).1, (d i).2, f (d i).1) :=
  empiricalLRisk_def L d f

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem empiricalLRisk_nonneg {n : ℕ} {L : X × Y × ℝ → ℝ} (hL : ∀ z, 0 ≤ L z)
    (d : Fin n → X × Y) (f : X → ℝ) :
    0 ≤ empiricalLRisk L d f := by
  rw [empiricalLRisk_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ hL ((d i).1, (d i).2, f (d i).1))

/-- On arbitrary measurable spaces `X, Y`, the `L`-risk of any measurable predictor `f` with
respect to `empiricalMeasure d` equals `ENNReal.ofReal (empiricalLRisk L d f)`. -/
theorem lRisk_empiricalMeasure {n : ℕ} [NeZero n] {L : X × Y × ℝ → ℝ} (hL : IsLossFunction L)
    (d : Fin n → X × Y) {f : X → ℝ} (hf : Measurable f) :
    lRisk L (empiricalMeasure d) f = ENNReal.ofReal (empiricalLRisk L d f) := by
  have hm : Measurable fun z : X × Y ↦ ENNReal.ofReal (L (z.1, z.2, f z.1)) :=
    (hL.measurable_eval hf).ennreal_ofReal
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [lRisk_def, empiricalMeasure_toMeasure, lintegral_smul_measure, lintegral_finsetSum_measure]
  have hsum : (∑ i : Fin n, ∫⁻ z : X × Y, ENNReal.ofReal (L (z.1, z.2, f z.1))
        ∂Measure.dirac (d i)) =
      ∑ i : Fin n, ENNReal.ofReal (L ((d i).1, (d i).2, f (d i).1)) :=
    Finset.sum_congr rfl fun i _ ↦ lintegral_dirac' (d i) hm
  rw [hsum, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hL.nonneg _), empiricalLRisk_def,
    ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le), ENNReal.ofReal_inv_of_pos hn_pos,
    ENNReal.ofReal_natCast, smul_eq_mul]

/-- On measurable spaces with measurable singletons, `lRisk L (empiricalMeasure d) f` equals
`ENNReal.ofReal (empiricalLRisk L d f)` for every nonnegative `L` and arbitrary `f : X → ℝ`. -/
theorem lRisk_empiricalMeasure_of_measurableSingleton [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] {n : ℕ} [NeZero n] {L : X × Y × ℝ → ℝ} (hL : ∀ z, 0 ≤ L z)
    (d : Fin n → X × Y) (f : X → ℝ) :
    lRisk L (empiricalMeasure d) f = ENNReal.ofReal (empiricalLRisk L d f) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [lRisk_def, empiricalMeasure_toMeasure, lintegral_smul_measure, lintegral_finsetSum_measure]
  simp_rw [lintegral_dirac]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hL _), empiricalLRisk_def,
    ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le), ENNReal.ofReal_inv_of_pos hn_pos,
    ENNReal.ofReal_natCast, smul_eq_mul]

/-- Real-valued `L`-risk with respect to `empiricalMeasure d` agrees with `empiricalLRisk L d f`
for every loss function `L` and measurable predictor `f`. -/
theorem realLRisk_empiricalMeasure {n : ℕ} [NeZero n] {L : X × Y × ℝ → ℝ} (hL : IsLossFunction L)
    (d : Fin n → X × Y) {f : X → ℝ} (hf : Measurable f) :
    realLRisk L (empiricalMeasure d) f = empiricalLRisk L d f := by
  rw [realLRisk_eq_toReal_lRisk hL (empiricalMeasure d) hf, lRisk_empiricalMeasure hL d hf,
    ENNReal.toReal_ofReal (empiricalLRisk_nonneg hL.nonneg d f)]

/-- On spaces with measurable singletons, `realLRisk L (empiricalMeasure d) f` equals
`empiricalLRisk L d f` without measurability or sign hypotheses. -/
theorem realLRisk_empiricalMeasure_of_measurableSingleton [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] {n : ℕ} [NeZero n] (L : X × Y × ℝ → ℝ)
    (d : Fin n → X × Y) (f : X → ℝ) :
    realLRisk L (empiricalMeasure d) f = empiricalLRisk L d f := by
  have hint : ∀ i : Fin n,
      Integrable (fun z : X × Y ↦ L (z.1, z.2, f z.1)) (Measure.dirac (d i)) :=
    fun _ ↦ integrable_dirac (by simp)
  rw [realLRisk_def, empiricalMeasure_toMeasure, integral_smul_measure,
    integral_finsetSum_measure fun i _ ↦ hint i]
  simp_rw [integral_dirac]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, empiricalLRisk_def]

/-- A loss function `L : X × Y × ℝ → ℝ` is a `P`-integrable Nemitski loss if there exist a
measurable nonnegative `P`-integrable function `b : X × Y → ℝ` and a monotone nonnegative function
`h : ℝ → ℝ` on `[0, ∞)` such that `L (x, y, t) ≤ b (x, y) + h |t|` for all `(x, y, t)`. -/
def IsNemitskiLoss (L : X × Y × ℝ → ℝ) (P : ProbabilityMeasure (X × Y)) : Prop :=
  IsLossFunction L ∧
    ∃ (b : X × Y → ℝ) (h : ℝ → ℝ),
      Measurable b ∧ (∀ z, 0 ≤ b z) ∧ Integrable b (P : Measure (X × Y)) ∧
        MonotoneOn h (Set.Ici 0) ∧ (∀ r, 0 ≤ r → 0 ≤ h r) ∧
        ∀ x y t, L (x, y, t) ≤ b (x, y) + h |t|

theorem isNemitskiLoss_def (L : X × Y × ℝ → ℝ) (P : ProbabilityMeasure (X × Y)) :
    IsNemitskiLoss L P =
      (IsLossFunction L ∧
        ∃ (b : X × Y → ℝ) (h : ℝ → ℝ),
          Measurable b ∧ (∀ z, 0 ≤ b z) ∧ Integrable b (P : Measure (X × Y)) ∧
            MonotoneOn h (Set.Ici 0) ∧ (∀ r, 0 ≤ r → 0 ≤ h r) ∧
            ∀ x y t, L (x, y, t) ≤ b (x, y) + h |t|) := by
  rfl

@[simp, grind =]
theorem isNemitskiLoss_iff {L : X × Y × ℝ → ℝ} {P : ProbabilityMeasure (X × Y)} :
    IsNemitskiLoss L P ↔
      IsLossFunction L ∧
        ∃ (b : X × Y → ℝ) (h : ℝ → ℝ),
          Measurable b ∧ (∀ z, 0 ≤ b z) ∧ Integrable b (P : Measure (X × Y)) ∧
            MonotoneOn h (Set.Ici 0) ∧ (∀ r, 0 ≤ r → 0 ≤ h r) ∧
            ∀ x y t, L (x, y, t) ≤ b (x, y) + h |t| := by
  rw [isNemitskiLoss_def]

theorem IsNemitskiLoss.isLossFunction {L : X × Y × ℝ → ℝ} {P : ProbabilityMeasure (X × Y)}
    (hL : IsNemitskiLoss L P) : IsLossFunction L :=
  (isNemitskiLoss_iff.mp hL).1

/-- For a `P`-integrable Nemitski loss `L`, every measurable predictor `f : X → ℝ` belonging to
$L^\infty(P_X)$ has `P`-integrable pointwise loss `z ↦ L (z.1, z.2, f z.1)`. -/
theorem integrable_loss_of_memLp_top {L : X × Y × ℝ → ℝ} {P : ProbabilityMeasure (X × Y)}
    (hNem : IsNemitskiLoss L P) {f : X → ℝ} (hf : Measurable f)
    (hf_lp : MemLp f ∞ ((P : Measure (X × Y)).map Prod.fst)) :
    Integrable (fun z : X × Y ↦ L (z.1, z.2, f z.1)) (P : Measure (X × Y)) := by
  rcases isNemitskiLoss_iff.mp hNem with ⟨hL, b, h, -, -, hb_int, hh_mono, -, hbound⟩
  let M : ℝ := (eLpNorm f ∞ ((P : Measure (X × Y)).map Prod.fst)).toReal
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  have hae_map : ∀ᵐ x ∂((P : Measure (X × Y)).map Prod.fst), |f x| ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := ((P : Measure (X × Y)).map Prod.fst))]
      with x hx
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hx
    have hx' : ENNReal.ofReal |f x| ≤ eLpNorm f ∞ ((P : Measure (X × Y)).map Prod.fst) := by
      simpa [Real.eNorm_eq_ofReal_abs] using hx
    exact (ENNReal.ofReal_le_iff_le_toReal hf_lp.eLpNorm_lt_top.ne).mp hx'
  have hae_P : ∀ᵐ z : X × Y ∂(P : Measure (X × Y)), |f z.1| ≤ M :=
    ae_of_ae_map measurable_fst.aemeasurable hae_map
  refine (hb_int.add (integrable_const (h M))).mono' (hL.measurable_eval hf).aestronglyMeasurable
    ?_
  filter_upwards [hae_P] with z hz
  rw [Real.norm_of_nonneg (hL.nonneg _)]
  exact (hbound z.1 z.2 (f z.1)).trans
    (add_le_add_right (hh_mono (abs_nonneg (f z.1)) hM_nonneg hz) (b z))

/-- For a `P`-integrable Nemitski loss `L`, every measurable predictor `f ∈ L^∞(P_X)` has finite
`L`-risk `lRisk L P f < ⊤`. -/
theorem lRisk_lt_top_of_memLp_top {L : X × Y × ℝ → ℝ} {P : ProbabilityMeasure (X × Y)}
    (hNem : IsNemitskiLoss L P) {f : X → ℝ} (hf : Measurable f)
    (hf_lp : MemLp f ∞ ((P : Measure (X × Y)).map Prod.fst)) :
    lRisk L P f < ⊤ :=
  ((integrable_loss_iff_lRisk_ne_top hNem.isLossFunction P hf).mp
    (integrable_loss_of_memLp_top hNem hf hf_lp)).lt_top

/-- Every uniformly bounded measurable predictor `f : X → ℝ` has `P`-integrable loss under a
`P`-integrable Nemitski loss `L`. -/
theorem integrable_loss_of_bounded {L : X × Y × ℝ → ℝ} {P : ProbabilityMeasure (X × Y)}
    (hNem : IsNemitskiLoss L P) {f : X → ℝ} (hf : Measurable f) {C : ℝ}
    (hf_bdd : ∀ x, ‖f x‖ ≤ C) :
    Integrable (fun z : X × Y ↦ L (z.1, z.2, f z.1)) (P : Measure (X × Y)) :=
  integrable_loss_of_memLp_top hNem hf
    (memLp_top_of_bound hf.aestronglyMeasurable C (.of_forall hf_bdd))

/-- Every uniformly bounded measurable predictor `f : X → ℝ` has finite `L`-risk under a
`P`-integrable Nemitski loss `L`. -/
theorem lRisk_lt_top_of_bounded {L : X × Y × ℝ → ℝ} {P : ProbabilityMeasure (X × Y)}
    (hNem : IsNemitskiLoss L P) {f : X → ℝ} (hf : Measurable f) {C : ℝ}
    (hf_bdd : ∀ x, ‖f x‖ ≤ C) :
    lRisk L P f < ⊤ :=
  ((integrable_loss_iff_lRisk_ne_top hNem.isLossFunction P hf).mp
    (integrable_loss_of_bounded hNem hf hf_bdd)).lt_top

end LossAndRisk

/-! ### 2. Product of signed measures and Fubini's theorem on compact metric spaces -/

section SignedProductFubini

/-- Product `ρ ⊗ μ` of two finite signed measures wrapped in `MeasureTheory.RadonSignedMeasure`,
defined via their Jordan decompositions as `(ρ⁺ × μ⁺ + ρ⁻ × μ⁻) - (ρ⁺ × μ⁻ + ρ⁻ × μ⁺)`. -/
def radonSignedMeasureProd {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (ρ : RadonSignedMeasure X) (μ : RadonSignedMeasure Ω) : RadonSignedMeasure (X × Ω) :=
  let ρPos := ρ.toSignedMeasure.toJordanDecomposition.posPart
  let ρNeg := ρ.toSignedMeasure.toJordanDecomposition.negPart
  let μPos := μ.toSignedMeasure.toJordanDecomposition.posPart
  let μNeg := μ.toSignedMeasure.toJordanDecomposition.negPart
  RadonSignedMeasure.ofMeasure (ρPos.prod μPos + ρNeg.prod μNeg) -
    RadonSignedMeasure.ofMeasure (ρPos.prod μNeg + ρNeg.prod μPos)

theorem radonSignedMeasureProd_def {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (ρ : RadonSignedMeasure X) (μ : RadonSignedMeasure Ω) :
    radonSignedMeasureProd ρ μ =
      RadonSignedMeasure.ofMeasure
          (ρ.toSignedMeasure.toJordanDecomposition.posPart.prod
              μ.toSignedMeasure.toJordanDecomposition.posPart +
            ρ.toSignedMeasure.toJordanDecomposition.negPart.prod
              μ.toSignedMeasure.toJordanDecomposition.negPart) -
        RadonSignedMeasure.ofMeasure
          (ρ.toSignedMeasure.toJordanDecomposition.posPart.prod
              μ.toSignedMeasure.toJordanDecomposition.negPart +
            ρ.toSignedMeasure.toJordanDecomposition.negPart.prod
              μ.toSignedMeasure.toJordanDecomposition.posPart) := by
  rfl

private theorem ofMeasure_add_eq {α : Type*} [MeasurableSpace α] (ν₁ ν₂ : Measure α)
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
    RadonSignedMeasure.ofMeasure (ν₁ + ν₂) =
      RadonSignedMeasure.ofMeasure ν₁ + RadonSignedMeasure.ofMeasure ν₂ := by
  ext s hs
  change RadonSignedMeasure.ofMeasure (ν₁ + ν₂) s =
    (RadonSignedMeasure.ofMeasure ν₁ + RadonSignedMeasure.ofMeasure ν₂) s
  rw [RadonSignedMeasure.ofMeasure_apply hs, RadonSignedMeasure.add_apply,
    RadonSignedMeasure.ofMeasure_apply hs, RadonSignedMeasure.ofMeasure_apply hs,
    measureReal_add_apply]

/-- Four-term expansion of `radonSignedMeasureProd ρ μ` into `RadonSignedMeasure.ofMeasure` of the
four Jordan product measures. -/
theorem radonSignedMeasureProd_eq_sub_add {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (ρ : RadonSignedMeasure X) (μ : RadonSignedMeasure Ω) :
    radonSignedMeasureProd ρ μ =
      (RadonSignedMeasure.ofMeasure
          (ρ.toSignedMeasure.toJordanDecomposition.posPart.prod
            μ.toSignedMeasure.toJordanDecomposition.posPart) +
        RadonSignedMeasure.ofMeasure
          (ρ.toSignedMeasure.toJordanDecomposition.negPart.prod
            μ.toSignedMeasure.toJordanDecomposition.negPart)) -
      (RadonSignedMeasure.ofMeasure
          (ρ.toSignedMeasure.toJordanDecomposition.posPart.prod
            μ.toSignedMeasure.toJordanDecomposition.negPart) +
        RadonSignedMeasure.ofMeasure
          (ρ.toSignedMeasure.toJordanDecomposition.negPart.prod
            μ.toSignedMeasure.toJordanDecomposition.posPart)) := by
  rw [radonSignedMeasureProd_def, ofMeasure_add_eq, ofMeasure_add_eq]

/-- On measurable rectangles `s ×ˢ t`, `radonSignedMeasureProd ρ μ` evaluates to `ρ s * μ t`. -/
@[simp]
theorem radonSignedMeasureProd_apply_prod {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (ρ : RadonSignedMeasure X) (μ : RadonSignedMeasure Ω) {s : Set X} {t : Set Ω}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    radonSignedMeasureProd ρ μ (s ×ˢ t) = ρ s * μ t := by
  have hp : ∀ (ν₁ : Measure X) (ν₂ : Measure Ω) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂],
      (ν₁.prod ν₂).real (s ×ˢ t) = ν₁.real s * ν₂.real t := fun ν₁ ν₂ _ _ ↦ by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def]
  rw [radonSignedMeasureProd_eq_sub_add, RadonSignedMeasure.sub_apply,
    RadonSignedMeasure.add_apply, RadonSignedMeasure.add_apply,
    RadonSignedMeasure.ofMeasure_apply (hs.prod ht),
    RadonSignedMeasure.ofMeasure_apply (hs.prod ht),
    RadonSignedMeasure.ofMeasure_apply (hs.prod ht),
    RadonSignedMeasure.ofMeasure_apply (hs.prod ht), hp, hp, hp, hp,
    ← RadonSignedMeasure.coe_toSignedMeasure ρ, ← RadonSignedMeasure.coe_toSignedMeasure μ,
    ρ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real hs,
    μ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real ht]
  ring

@[simp]
theorem radonSignedMeasureProd_ofMeasure {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (ν₁ : Measure X) (ν₂ : Measure Ω) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
    radonSignedMeasureProd (RadonSignedMeasure.ofMeasure ν₁) (RadonSignedMeasure.ofMeasure ν₂) =
      RadonSignedMeasure.ofMeasure (ν₁.prod ν₂) := by
  have hjd₁ : ν₁.toSignedMeasure.toJordanDecomposition =
      ⟨ν₁, 0, Measure.MutuallySingular.zero_right⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  have hjd₂ : ν₂.toSignedMeasure.toJordanDecomposition =
      ⟨ν₂, 0, Measure.MutuallySingular.zero_right⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  ext s hs
  change radonSignedMeasureProd (RadonSignedMeasure.ofMeasure ν₁)
      (RadonSignedMeasure.ofMeasure ν₂) s = RadonSignedMeasure.ofMeasure (ν₁.prod ν₂) s
  rw [radonSignedMeasureProd_def, RadonSignedMeasure.ofMeasure_def ν₁,
    RadonSignedMeasure.ofMeasure_def ν₂, RadonSignedMeasure.toSignedMeasure_ofSignedMeasure,
    RadonSignedMeasure.toSignedMeasure_ofSignedMeasure, hjd₁, hjd₂]
  simp [RadonSignedMeasure.ofMeasure_apply hs]

@[simp]
theorem radonSignedMeasureProd_dirac {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (x : X) (w : Ω) :
    radonSignedMeasureProd (RadonSignedMeasure.dirac x) (RadonSignedMeasure.dirac w) =
      RadonSignedMeasure.dirac (x, w) := by
  ext s hs
  change radonSignedMeasureProd (RadonSignedMeasure.dirac x) (RadonSignedMeasure.dirac w) s =
    RadonSignedMeasure.dirac (x, w) s
  rw [RadonSignedMeasure.dirac_def, RadonSignedMeasure.dirac_def, radonSignedMeasureProd_ofMeasure,
    RadonSignedMeasure.ofMeasure_apply hs, RadonSignedMeasure.dirac_def,
    RadonSignedMeasure.ofMeasure_apply hs, Measure.dirac_prod_dirac]

/-- Total-variation norm submultiplicativity `‖radonSignedMeasureProd ρ μ‖ ≤ ‖ρ‖ * ‖μ‖`. -/
theorem norm_radonSignedMeasureProd_le {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (ρ : RadonSignedMeasure X) (μ : RadonSignedMeasure Ω) :
    ‖radonSignedMeasureProd ρ μ‖ ≤ ‖ρ‖ * ‖μ‖ := by
  set ρPos := ρ.toSignedMeasure.toJordanDecomposition.posPart
  set ρNeg := ρ.toSignedMeasure.toJordanDecomposition.negPart
  set μPos := μ.toSignedMeasure.toJordanDecomposition.posPart
  set μNeg := μ.toSignedMeasure.toJordanDecomposition.negPart
  have hp : ∀ (ν₁ : Measure X) (ν₂ : Measure Ω) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂],
      (ν₁.prod ν₂).real Set.univ = ν₁.real Set.univ * ν₂.real Set.univ := fun ν₁ ν₂ _ _ ↦ by
    rw [← Set.univ_prod_univ, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def]
  have hρ_norm : ‖ρ‖ = ρPos.real Set.univ + ρNeg.real Set.univ := by
    rw [RadonSignedMeasure.norm_def, SignedMeasure.radonNorm_def, SignedMeasure.totalVariation,
      measureReal_add_apply]
  have hμ_norm : ‖μ‖ = μPos.real Set.univ + μNeg.real Set.univ := by
    rw [RadonSignedMeasure.norm_def, SignedMeasure.radonNorm_def, SignedMeasure.totalVariation,
      measureReal_add_apply]
  rw [radonSignedMeasureProd_eq_sub_add]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans_eq ?_)
  simp only [RadonSignedMeasure.norm_ofMeasure, hp, hρ_norm, hμ_norm]
  ring

/-- Continuity of the partial pairing `x ↦ ∫ σ(x, w) dμ(w)` on `X` for `σ : C(X × Ω, ℝ)`. -/
theorem continuous_signedRieszMarkov_slice_left {X Ω : Type*} [TopologicalSpace X]
    [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (μ : RadonSignedMeasure Ω) (σ : C(X × Ω, ℝ)) :
    Continuous fun x : X ↦
      signedRieszMarkovEquiv.symm μ
        ⟨fun w ↦ σ (x, w), σ.continuous.comp (continuous_const.prodMk continuous_id)⟩ :=
  (signedRieszMarkovEquiv.symm μ).continuous.comp σ.curry.continuous

/-- Continuity of the partial pairing `w ↦ ∫ σ(x, w) dρ(x)` on `Ω` for `σ : C(X × Ω, ℝ)`. -/
theorem continuous_signedRieszMarkov_slice_right {X Ω : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Ω]
    (ρ : RadonSignedMeasure X) (σ : C(X × Ω, ℝ)) :
    Continuous fun w : Ω ↦
      signedRieszMarkovEquiv.symm ρ
        ⟨fun x ↦ σ (x, w), σ.continuous.comp (continuous_id.prodMk continuous_const)⟩ := by
  let σSwap : C(Ω × X, ℝ) := ⟨fun p ↦ σ (p.2, p.1), σ.continuous.comp continuous_swap⟩
  exact (signedRieszMarkovEquiv.symm ρ).continuous.comp σSwap.curry.continuous

private theorem integrable_continuous_of_isFiniteMeasure {α : Type*} [TopologicalSpace α]
    [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] (f : C(α, ℝ)) :
    Integrable f ν :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- **Fubini identity for `radonSignedMeasureProd` (outer `X`, inner `Ω`)**: on compact metric Borel
spaces `X` and `Ω`, integrating `σ ∈ C(X × Ω, ℝ)` against `radonSignedMeasureProd ρ μ` equals
iterated Riesz–Markov–Kakutani pairing integrating first in `Ω` against `μ` and then in `X`
against `ρ`. -/
theorem signedRieszMarkovEquiv_symm_radonSignedMeasureProd_left {X Ω : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (ρ : RadonSignedMeasure X) (μ : RadonSignedMeasure Ω) (σ : C(X × Ω, ℝ)) :
    signedRieszMarkovEquiv.symm (radonSignedMeasureProd ρ μ) σ =
      signedRieszMarkovEquiv.symm ρ
        ⟨fun x ↦ signedRieszMarkovEquiv.symm μ
          ⟨fun w ↦ σ (x, w), σ.continuous.comp (continuous_const.prodMk continuous_id)⟩,
          continuous_signedRieszMarkov_slice_left μ σ⟩ := by
  set ρPos := ρ.toSignedMeasure.toJordanDecomposition.posPart
  set ρNeg := ρ.toSignedMeasure.toJordanDecomposition.negPart
  set μPos := μ.toSignedMeasure.toJordanDecomposition.posPart
  set μNeg := μ.toSignedMeasure.toJordanDecomposition.negPart
  have hfub : ∀ (ν₁ : Measure X) (ν₂ : Measure Ω) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂],
      ∫ z, σ z ∂(ν₁.prod ν₂) = ∫ x, (∫ w, σ (x, w) ∂ν₂) ∂ν₁ := fun ν₁ ν₂ _ _ ↦
    integral_prod σ (integrable_continuous_of_isFiniteMeasure (ν₁.prod ν₂) σ)
  let gPos : C(X, ℝ) :=
    ⟨fun x ↦ ∫ w, σ (x, w) ∂μPos, by
      simpa using continuous_signedRieszMarkov_slice_left (RadonSignedMeasure.ofMeasure μPos) σ⟩
  let gNeg : C(X, ℝ) :=
    ⟨fun x ↦ ∫ w, σ (x, w) ∂μNeg, by
      simpa using continuous_signedRieszMarkov_slice_left (RadonSignedMeasure.ofMeasure μNeg) σ⟩
  have hg_eq : (⟨fun x ↦ signedRieszMarkovEquiv.symm μ
      ⟨fun w ↦ σ (x, w), σ.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      continuous_signedRieszMarkov_slice_left μ σ⟩ : C(X, ℝ)) = gPos - gNeg := by
    ext x
    exact signedRieszMarkovEquiv_symm_apply_apply μ
      ⟨fun w ↦ σ (x, w), σ.continuous.comp (continuous_const.prodMk continuous_id)⟩
  rw [radonSignedMeasureProd_eq_sub_add, map_sub, map_add, map_add,
    _root_.sub_apply, _root_.add_apply, _root_.add_apply,
    signedRieszMarkovEquiv_symm_ofMeasure, signedRieszMarkovEquiv_symm_ofMeasure,
    signedRieszMarkovEquiv_symm_ofMeasure, signedRieszMarkovEquiv_symm_ofMeasure,
    hfub, hfub, hfub, hfub, hg_eq, map_sub,
    signedRieszMarkovEquiv_symm_apply_apply ρ gPos,
    signedRieszMarkovEquiv_symm_apply_apply ρ gNeg]
  change ((∫ x, gPos x ∂ρPos) + ∫ x, gNeg x ∂ρNeg) -
      ((∫ x, gNeg x ∂ρPos) + ∫ x, gPos x ∂ρNeg) =
    ((∫ x, gPos x ∂ρPos) - ∫ x, gPos x ∂ρNeg) -
      ((∫ x, gNeg x ∂ρPos) - ∫ x, gNeg x ∂ρNeg)
  ring

/-- **Fubini identity for `radonSignedMeasureProd` (outer `Ω`, inner `X`)**: on compact metric Borel
spaces `X` and `Ω`, integrating `σ ∈ C(X × Ω, ℝ)` against `radonSignedMeasureProd ρ μ` equals
iterated Riesz–Markov–Kakutani pairing integrating first in `X` against `ρ` and then in `Ω`
against `μ`. -/
theorem signedRieszMarkovEquiv_symm_radonSignedMeasureProd_right {X Ω : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (ρ : RadonSignedMeasure X) (μ : RadonSignedMeasure Ω) (σ : C(X × Ω, ℝ)) :
    signedRieszMarkovEquiv.symm (radonSignedMeasureProd ρ μ) σ =
      signedRieszMarkovEquiv.symm μ
        ⟨fun w ↦ signedRieszMarkovEquiv.symm ρ
          ⟨fun x ↦ σ (x, w), σ.continuous.comp (continuous_id.prodMk continuous_const)⟩,
          continuous_signedRieszMarkov_slice_right ρ σ⟩ := by
  set ρPos := ρ.toSignedMeasure.toJordanDecomposition.posPart
  set ρNeg := ρ.toSignedMeasure.toJordanDecomposition.negPart
  set μPos := μ.toSignedMeasure.toJordanDecomposition.posPart
  set μNeg := μ.toSignedMeasure.toJordanDecomposition.negPart
  have hfub : ∀ (ν₁ : Measure X) (ν₂ : Measure Ω) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂],
      ∫ z, σ z ∂(ν₁.prod ν₂) = ∫ w, (∫ x, σ (x, w) ∂ν₁) ∂ν₂ := fun ν₁ ν₂ _ _ ↦
    integral_prod_symm σ (integrable_continuous_of_isFiniteMeasure (ν₁.prod ν₂) σ)
  let hPos : C(Ω, ℝ) :=
    ⟨fun w ↦ ∫ x, σ (x, w) ∂ρPos, by
      simpa using continuous_signedRieszMarkov_slice_right (RadonSignedMeasure.ofMeasure ρPos) σ⟩
  let hNeg : C(Ω, ℝ) :=
    ⟨fun w ↦ ∫ x, σ (x, w) ∂ρNeg, by
      simpa using continuous_signedRieszMarkov_slice_right (RadonSignedMeasure.ofMeasure ρNeg) σ⟩
  have hh_eq : (⟨fun w ↦ signedRieszMarkovEquiv.symm ρ
      ⟨fun x ↦ σ (x, w), σ.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      continuous_signedRieszMarkov_slice_right ρ σ⟩ : C(Ω, ℝ)) = hPos - hNeg := by
    ext w
    exact signedRieszMarkovEquiv_symm_apply_apply ρ
      ⟨fun x ↦ σ (x, w), σ.continuous.comp (continuous_id.prodMk continuous_const)⟩
  rw [radonSignedMeasureProd_eq_sub_add, map_sub, map_add, map_add,
    _root_.sub_apply, _root_.add_apply, _root_.add_apply,
    signedRieszMarkovEquiv_symm_ofMeasure, signedRieszMarkovEquiv_symm_ofMeasure,
    signedRieszMarkovEquiv_symm_ofMeasure, signedRieszMarkovEquiv_symm_ofMeasure,
    hfub, hfub, hfub, hfub, hh_eq, map_sub,
    signedRieszMarkovEquiv_symm_apply_apply μ hPos,
    signedRieszMarkovEquiv_symm_apply_apply μ hNeg]
  change ((∫ w, hPos w ∂μPos) + ∫ w, hNeg w ∂μNeg) -
      ((∫ w, hPos w ∂μNeg) + ∫ w, hNeg w ∂μPos) =
    ((∫ w, hPos w ∂μPos) - ∫ w, hPos w ∂μNeg) -
      ((∫ w, hNeg w ∂μPos) - ∫ w, hNeg w ∂μNeg)
  ring

end SignedProductFubini

/-! ### 3. Isometric invariance of norm-regularized optimization -/

section IsometricMinimizer

variable {V W : Type*} [SeminormedAddCommGroup V] [Module ℝ V]
  [SeminormedAddCommGroup W] [Module ℝ W]

/-- Pulling back a `ℝ≥0∞`-valued objective plus norm regularization along a surjective linear
isometry `T : V ≃ₗᵢ[ℝ] W` preserves the global infimum. -/
theorem iInf_add_norm_comp_linearIsometryEquiv (T : V ≃ₗᵢ[ℝ] W) (J : W → ℝ≥0∞) :
    (⨅ α : W, J α + ENNReal.ofReal ‖α‖) = ⨅ θ : V, J (T θ) + ENNReal.ofReal ‖θ‖ :=
  (T.toEquiv.iInf_congr fun θ ↦ by
    change J (T θ) + ENNReal.ofReal ‖T θ‖ = _
    rw [T.norm_map]).symm

/-- Scaled `ℝ≥0∞`-valued norm-regularized infimum invariance under `T : V ≃ₗᵢ[ℝ] W`. -/
theorem iInf_add_smul_norm_comp_linearIsometryEquiv (T : V ≃ₗᵢ[ℝ] W) (J : W → ℝ≥0∞) (lam : ℝ) :
    (⨅ α : W, J α + ENNReal.ofReal (lam * ‖α‖)) =
      ⨅ θ : V, J (T θ) + ENNReal.ofReal (lam * ‖θ‖) :=
  (T.toEquiv.iInf_congr fun θ ↦ by
    change J (T θ) + ENNReal.ofReal (lam * ‖T θ‖) = _
    rw [T.norm_map]).symm

/-- Pulling back an `EReal`-valued functional $J : W \to [-\infty, +\infty]$ plus `‖·‖` along a
surjective linear isometry `T : V ≃ₗᵢ[ℝ] W` preserves the global infimum. -/
theorem iInf_ereal_add_norm_comp_linearIsometryEquiv (T : V ≃ₗᵢ[ℝ] W) (J : W → EReal) :
    (⨅ α : W, J α + (‖α‖ : EReal)) = ⨅ θ : V, J (T θ) + (‖θ‖ : EReal) :=
  (T.toEquiv.iInf_congr fun θ ↦ by
    change J (T θ) + (‖T θ‖ : EReal) = _
    rw [T.norm_map]).symm

/-- Scaled `EReal`-valued norm-regularized infimum invariance under `T : V ≃ₗᵢ[ℝ] W`. -/
theorem iInf_ereal_add_smul_norm_comp_linearIsometryEquiv (T : V ≃ₗᵢ[ℝ] W) (J : W → EReal)
    (lam : ℝ) :
    (⨅ α : W, J α + ((lam * ‖α‖ : ℝ) : EReal)) =
      ⨅ θ : V, J (T θ) + ((lam * ‖θ‖ : ℝ) : EReal) :=
  (T.toEquiv.iInf_congr fun θ ↦ by
    change J (T θ) + ((lam * ‖T θ‖ : ℝ) : EReal) = _
    rw [T.norm_map]).symm

/-- Range equality for `α ↦ J α + ‖α‖` and `θ ↦ J (T θ) + ‖θ‖` across `T : V ≃ₗᵢ[ℝ] W`. -/
theorem range_add_norm_comp_linearIsometryEquiv (T : V ≃ₗᵢ[ℝ] W) (J : W → ℝ) :
    (Set.range fun α : W ↦ J α + ‖α‖) = Set.range fun θ : V ↦ J (T θ) + ‖θ‖ := by
  have hcomp : (fun θ : V ↦ J (T θ) + ‖θ‖) = (fun α : W ↦ J α + ‖α‖) ∘ T := by
    ext θ; simp [T.norm_map]
  rw [hcomp, T.surjective.range_comp]

/-- Range equality for scaled real objectives `α ↦ J α + lam * ‖α‖` across `T : V ≃ₗᵢ[ℝ] W`. -/
theorem range_add_smul_norm_comp_linearIsometryEquiv (T : V ≃ₗᵢ[ℝ] W) (J : W → ℝ) (lam : ℝ) :
    (Set.range fun α : W ↦ J α + lam * ‖α‖) = Set.range fun θ : V ↦ J (T θ) + lam * ‖θ‖ := by
  have hcomp : (fun θ : V ↦ J (T θ) + lam * ‖θ‖) = (fun α : W ↦ J α + lam * ‖α‖) ∘ T := by
    ext θ; simp [T.norm_map]
  rw [hcomp, T.surjective.range_comp]

/-- Real `sInf` invariance of `α ↦ J α + ‖α‖` across `T : V ≃ₗᵢ[ℝ] W`. -/
theorem sInf_add_norm_comp_linearIsometryEquiv (T : V ≃ₗᵢ[ℝ] W) (J : W → ℝ) :
    sInf (Set.range fun α : W ↦ J α + ‖α‖) = sInf (Set.range fun θ : V ↦ J (T θ) + ‖θ‖) :=
  congrArg sInf (range_add_norm_comp_linearIsometryEquiv T J)

/-- Scaled real `sInf` invariance of `α ↦ J α + lam * ‖α‖` across `T : V ≃ₗᵢ[ℝ] W`. -/
theorem sInf_add_smul_norm_comp_linearIsometryEquiv (T : V ≃ₗᵢ[ℝ] W) (J : W → ℝ) (lam : ℝ) :
    sInf (Set.range fun α : W ↦ J α + lam * ‖α‖) =
      sInf (Set.range fun θ : V ↦ J (T θ) + lam * ‖θ‖) :=
  congrArg sInf (range_add_smul_norm_comp_linearIsometryEquiv T J lam)

/-- A vector `θ₀ : V` globally minimizes `θ ↦ J (T θ) + ‖θ‖` if and only if `T θ₀` globally
minimizes `α ↦ J α + ‖α‖`. -/
@[simp]
theorem isMinOn_add_norm_comp_linearIsometryEquiv_iff (T : V ≃ₗᵢ[ℝ] W) (J : W → ℝ) (θ₀ : V) :
    IsMinOn (fun θ : V ↦ J (T θ) + ‖θ‖) Set.univ θ₀ ↔
      IsMinOn (fun α : W ↦ J α + ‖α‖) Set.univ (T θ₀) := by
  simp only [isMinOn_iff, mem_univ, forall_true_left]
  exact ⟨fun h α ↦ by simpa [T.apply_symm_apply, T.norm_map] using h (T.symm α),
    fun h θ ↦ by simpa [T.norm_map] using h (T θ)⟩

/-- Scaled `IsMinOn` equivalence across `T : V ≃ₗᵢ[ℝ] W` for real-valued objectives. -/
@[simp]
theorem isMinOn_add_smul_norm_comp_linearIsometryEquiv_iff (T : V ≃ₗᵢ[ℝ] W) (J : W → ℝ) (lam : ℝ)
    (θ₀ : V) :
    IsMinOn (fun θ : V ↦ J (T θ) + lam * ‖θ‖) Set.univ θ₀ ↔
      IsMinOn (fun α : W ↦ J α + lam * ‖α‖) Set.univ (T θ₀) := by
  simp only [isMinOn_iff, mem_univ, forall_true_left]
  exact ⟨fun h α ↦ by simpa [T.apply_symm_apply, T.norm_map] using h (T.symm α),
    fun h θ ↦ by simpa [T.norm_map] using h (T θ)⟩

/-- `ℝ≥0∞`-valued `IsMinOn` equivalence across `T : V ≃ₗᵢ[ℝ] W`. -/
@[simp]
theorem isMinOn_ennreal_add_smul_norm_comp_linearIsometryEquiv_iff (T : V ≃ₗᵢ[ℝ] W)
    (J : W → ℝ≥0∞) (lam : ℝ) (θ₀ : V) :
    IsMinOn (fun θ : V ↦ J (T θ) + ENNReal.ofReal (lam * ‖θ‖)) Set.univ θ₀ ↔
      IsMinOn (fun α : W ↦ J α + ENNReal.ofReal (lam * ‖α‖)) Set.univ (T θ₀) := by
  simp only [isMinOn_iff, mem_univ, forall_true_left]
  exact ⟨fun h α ↦ by simpa [T.apply_symm_apply, T.norm_map] using h (T.symm α),
    fun h θ ↦ by simpa [T.norm_map] using h (T θ)⟩

end IsometricMinimizer

/-! ### 4. Sparse Dirac measure representer theorem -/

section SparseDiracRepresenter

/-- Total-variation norm additivity for linear combinations of Dirac point masses at pairwise
distinct points on any measurable space with measurable singletons:
$\left\lVert \sum_{j=1}^K a_j \delta_{w_j} \right\rVert = \sum_{j=1}^K |a_j|$. -/
theorem norm_sum_smul_dirac_of_pairwise {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {K : ℕ} {w : Fin K → α}
    (hw : Pairwise fun j₁ j₂ ↦ w j₁ ≠ w j₂) (a : Fin K → ℝ) :
    ‖∑ j : Fin K, a j • RadonSignedMeasure.dirac (w j)‖ = ∑ j : Fin K, |a j| := by
  classical
  set μ : RadonSignedMeasure α := ∑ j : Fin K, a j • RadonSignedMeasure.dirac (w j)
  refine le_antisymm ?_ ?_
  · refine (norm_sum_le Finset.univ fun j : Fin K ↦ a j • RadonSignedMeasure.dirac (w j)).trans ?_
    refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, RadonSignedMeasure.norm_dirac, mul_one]
  · set ν : Measure α := μ.toSignedMeasure.totalVariation
    have hμ_sing : ∀ j : Fin K, μ {w j} = a j := fun j ↦ by
      have hmap := map_sum (RadonSignedMeasure.evalSingletonCLM (w j))
        (fun k : Fin K ↦ a k • RadonSignedMeasure.dirac (w k)) Finset.univ
      rw [RadonSignedMeasure.evalSingletonCLM_apply] at hmap
      rw [hmap, Finset.sum_eq_single j]
      · simp [RadonSignedMeasure.dirac_apply _ (measurableSet_singleton (w j))]
      · intro k _ hkj
        have hne : w k ≠ w j := hw hkj
        simp [RadonSignedMeasure.dirac_apply _ (measurableSet_singleton (w j)), hne.symm]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have habs_le : ∀ j : Fin K, |a j| ≤ ν.real {w j} := fun j ↦ by
      have hms : MeasurableSet ({w j} : Set α) := measurableSet_singleton (w j)
      have h1 : μ {w j} ≤ |μ| {w j} := RadonSignedMeasure.le_iff.mp (le_abs_self μ) _ hms
      have h2 : (-μ) {w j} ≤ |μ| {w j} := RadonSignedMeasure.le_iff.mp (neg_le_abs μ) _ hms
      rw [RadonSignedMeasure.abs_eq_totalVariation, RadonSignedMeasure.ofMeasure_apply hms]
        at h1 h2
      rw [RadonSignedMeasure.neg_apply, hμ_sing j] at h2
      rw [hμ_sing j] at h1
      exact abs_le.mpr ⟨by linarith, h1⟩
    have hdisj : Pairwise (Function.onFun Disjoint fun j : Fin K ↦ ({w j} : Set α)) :=
      fun _ _ hne ↦ Set.disjoint_singleton.mpr (hw hne)
    calc ∑ j : Fin K, |a j|
        ≤ ∑ j : Fin K, ν.real {w j} := Finset.sum_le_sum fun j _ ↦ habs_le j
      _ = ν.real (⋃ j : Fin K, ({w j} : Set α)) :=
          (measureReal_iUnion_fintype hdisj (fun j ↦ measurableSet_singleton (w j))
            (fun _ ↦ measure_ne_top _ _)).symm
      _ ≤ ν.real Set.univ := measureReal_mono (subset_univ _) (measure_ne_top _ _)
      _ = ‖μ‖ := rfl

/-- Pairwise distinctness of centers `w : Fin K → α` implies that the corresponding Dirac
probability family `j ↦ diracProba (w j)` is mutually singular. -/
theorem isMutuallySingularIndexed_diracProba_of_pairwise {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {K : ℕ} {w : Fin K → α}
    (hw : Pairwise fun j₁ j₂ ↦ w j₁ ≠ w j₂) :
    MeasureTheory.IsMutuallySingularIndexed (fun j ↦ MeasureTheory.diracProba (w j)) := by
  rw [MeasureTheory.isMutuallySingularIndexed_iff]
  intro j₁ j₂ hne
  rw [MeasureTheory.diracProba_mutuallySingular_iff, MeasureTheory.diracProba_toMeasure_apply]
  exact Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (hw hne).symm) _

/-- Feature-space empirical regularized objective on `μ : RadonSignedMeasure Ω`:
$\frac{1}{n} \sum_{i=1}^n L\bigl(y_i, \int_\Omega \varphi_i\,d\mu\bigr) + \lambda \lVert\mu\rVert$.
-/
def measureEmpiricalObjective {Ω Y : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {n : ℕ} (φ : Fin n → C(Ω, ℝ)) (L : Y × ℝ → ℝ)
    (y : Fin n → Y) (lam : ℝ) (μ : RadonSignedMeasure Ω) : ℝ :=
  (n : ℝ)⁻¹ * (∑ i : Fin n, L (y i, signedRieszMarkovEquiv.symm μ (φ i))) + lam * ‖μ‖

theorem measureEmpiricalObjective_def {Ω Y : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {n : ℕ} (φ : Fin n → C(Ω, ℝ)) (L : Y × ℝ → ℝ)
    (y : Fin n → Y) (lam : ℝ) (μ : RadonSignedMeasure Ω) :
    measureEmpiricalObjective φ L y lam μ =
      (n : ℝ)⁻¹ * (∑ i : Fin n, L (y i, signedRieszMarkovEquiv.symm μ (φ i))) + lam * ‖μ‖ := by
  rfl

@[simp, grind =]
theorem measureEmpiricalObjective_apply {Ω Y : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {n : ℕ} (φ : Fin n → C(Ω, ℝ)) (L : Y × ℝ → ℝ)
    (y : Fin n → Y) (lam : ℝ) (μ : RadonSignedMeasure Ω) :
    measureEmpiricalObjective φ L y lam μ =
      (n : ℝ)⁻¹ * (∑ i : Fin n, L (y i, signedRieszMarkovEquiv.symm μ (φ i))) + lam * ‖μ‖ :=
  measureEmpiricalObjective_def φ L y lam μ

theorem measureEmpiricalObjective_zero {Ω Y : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {n : ℕ} (φ : Fin n → C(Ω, ℝ)) (L : Y × ℝ → ℝ)
    (y : Fin n → Y) (lam : ℝ) :
    measureEmpiricalObjective φ L y lam 0 = (n : ℝ)⁻¹ * ∑ i : Fin n, L (y i, 0) := by
  simp

/-- Every convex coercive function `g : ℝ → ℝ` on `Set.univ` is continuous and globally bounded
below. -/
private theorem continuous_and_bddBelow_of_convexOn_coercive {g : ℝ → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_coer : Tendsto g (cocompact ℝ) atTop) :
    Continuous g ∧ ∃ m : ℝ, ∀ t : ℝ, m ≤ g t := by
  have hg_cont : Continuous g := hg_conv.locallyLipschitz.continuous
  refine ⟨hg_cont, ?_⟩
  obtain ⟨K, hK_comp, hK_sub⟩ := mem_cocompact.mp ((tendsto_atTop.mp hg_coer) (g 0))
  obtain ⟨t₀, -, ht₀_min⟩ :=
    (hK_comp.insert 0).exists_isMinOn (Set.insert_nonempty 0 K) hg_cont.continuousOn
  refine ⟨g t₀, fun t ↦ ?_⟩
  by_cases ht : t ∈ insert (0 : ℝ) K
  · exact ht₀_min ht
  · exact (ht₀_min (Set.mem_insert 0 K)).trans
      (hK_sub fun hmem ↦ ht (Set.mem_insert_of_mem 0 hmem))

/-- Weak*-lower-semicontinuity of the dual operator norm `ψ ↦ ‖WeakDual.toStrongDual ψ‖` on
`WeakDual ℝ E`. -/
private theorem lowerSemicontinuous_weakDual_norm {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] :
    LowerSemicontinuous fun ψ : WeakDual ℝ E ↦ ‖WeakDual.toStrongDual ψ‖ := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro r
  have heq : (fun ψ : WeakDual ℝ E ↦ ‖WeakDual.toStrongDual ψ‖) ⁻¹' Set.Iic r =
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) r := by
    ext ψ; simp
  rw [heq]
  exact WeakDual.isClosed_closedBall 0 r

/-- **Carathéodory compactness theorem in `Fin n → ℝ`**: the convex hull of any compact subset of
`Fin n → ℝ` is compact. -/
private theorem isCompact_convexHull_fin_fun {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  let Δ : Set (Fin (n + 1) → ℝ) := {w | (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1}
  have hΔ_closed : IsClosed Δ := by
    have heq : Δ = (⋂ k : Fin (n + 1), {w : Fin (n + 1) → ℝ | 0 ≤ w k}) ∩
        {w : Fin (n + 1) → ℝ | ∑ k, w k = 1} := by ext w; simp [Δ]
    rw [heq]
    exact (isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k)).inter
      (isClosed_eq (continuous_finsetSum _ fun k _ ↦ continuous_apply k) continuous_const)
  have hΔ_comp : IsCompact Δ :=
    (isCompact_univ_pi fun _ : Fin (n + 1) ↦ isCompact_Icc).of_isClosed_subset hΔ_closed
      fun w hw k _ ↦ ⟨hw.1 k, hw.2 ▸ Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ k)⟩
  let P : Set ((Fin (n + 1) → ℝ) × (Fin (n + 1) → Fin n → ℝ)) :=
    Δ ×ˢ Set.pi Set.univ (fun _ : Fin (n + 1) ↦ S)
  let comb : ((Fin (n + 1) → ℝ) × (Fin (n + 1) → Fin n → ℝ)) → (Fin n → ℝ) :=
    fun p ↦ ∑ k : Fin (n + 1), p.1 k • p.2 k
  have hcomb_cont : Continuous comb :=
    continuous_finsetSum _ fun k _ ↦
      ((continuous_apply k).comp continuous_fst).smul ((continuous_apply k).comp continuous_snd)
  have heq_hull : convexHull ℝ S = comb '' P := by
    refine Subset.antisymm ?_ ?_
    · intro z hz
      obtain ⟨ι, hfin, v₀, w₀, hv₀S, haff, hw₀_pos, hw₀_sum, rfl⟩ :=
        eq_pos_convex_span_of_mem_convexHull hz
      have hcard : Fintype.card ι ≤ n + 1 :=
        haff.card_le_finrank_succ.trans
          ((Nat.add_le_add_right (Submodule.finrank_le _) 1).trans_eq
            (by rw [Module.finrank_fin_fun]))
      let emb : ι ↪ Fin (n + 1) := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hcard)
      let zeroW : Fin (n + 1) → ℝ := fun _ ↦ 0
      let baseV : Fin (n + 1) → Fin n → ℝ := fun _ ↦ x₀
      let w : Fin (n + 1) → ℝ := Function.extend emb w₀ zeroW
      let v : Fin (n + 1) → Fin n → ℝ := Function.extend emb v₀ baseV
      have hw_apply : ∀ i : ι, w (emb i) = w₀ i := emb.injective.extend_apply w₀ zeroW
      have hv_apply : ∀ i : ι, v (emb i) = v₀ i := emb.injective.extend_apply v₀ baseV
      have hw_out : ∀ k ∉ Set.range emb, w k = 0 := fun k hk ↦ by
        change Function.extend emb w₀ zeroW k = 0
        rw [Function.extend_apply' w₀ zeroW k hk]
      have hw_nonneg : ∀ k : Fin (n + 1), 0 ≤ w k := fun k ↦ by
        by_cases hk : k ∈ Set.range emb
        · rcases hk with ⟨i, rfl⟩; rw [hw_apply]; exact (hw₀_pos i).le
        · rw [hw_out k hk]
      have hw_sum : ∑ k : Fin (n + 1), w k = 1 := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
        · rw [Finset.sum_map]; simp_rw [hw_apply]; exact hw₀_sum
        · intro k _ hk; exact hw_out k (by simpa using hk)
      have hv_mem : ∀ k : Fin (n + 1), v k ∈ S := fun k ↦ by
        by_cases hk : k ∈ Set.range emb
        · rcases hk with ⟨i, rfl⟩; rw [hv_apply]; exact hv₀S (Set.mem_range_self i)
        · change Function.extend emb v₀ baseV k ∈ S
          rw [Function.extend_apply' v₀ baseV k hk]
          exact hx₀
      refine ⟨(w, v), ⟨⟨hw_nonneg, hw_sum⟩, fun k _ ↦ hv_mem k⟩, ?_⟩
      change ∑ k : Fin (n + 1), w k • v k = ∑ i : ι, w₀ i • v₀ i
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
      · rw [Finset.sum_map]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hw_apply, hv_apply]
      · intro k _ hk; rw [hw_out k (by simpa using hk), zero_smul]
    · rintro _ ⟨⟨w, v⟩, ⟨⟨hw_nonneg, hw_sum⟩, hvS⟩, rfl⟩
      exact (convex_convexHull ℝ S).sum_mem (fun k _ ↦ hw_nonneg k) hw_sum
        fun k _ ↦ subset_convexHull ℝ S (hvS k trivial)
  rw [heq_hull]
  exact (hΔ_comp.prod (isCompact_univ_pi fun _ ↦ hS)).image hcomb_cont

/-- Extreme points of the radius-`r` closed dual ball of `C(Ω, ℝ)` for `0 < r` are the scaled
signed point evaluations `(ζ * r) • ContinuousMap.evalCLM ℝ ω` with `ζ ∈ {1, -1}` and `ω : Ω`. -/
private theorem mem_extremePoints_dual_closedBall_pos_iff {Ω : Type*} [TopologicalSpace Ω]
    [Nonempty Ω] [CompactSpace Ω] [T2Space Ω] {r : ℝ} (hr : 0 < r)
    {φ : StrongDual ℝ C(Ω, ℝ)} :
    φ ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ C(Ω, ℝ)) r) ↔
      ∃ (ω : Ω) (ζ : ℝ), (ζ = 1 ∨ ζ = -1) ∧ φ = (ζ * r) • ContinuousMap.evalCLM ℝ ω := by
  let scaleEquiv : StrongDual ℝ C(Ω, ℝ) ≃ₗ[ℝ] StrongDual ℝ C(Ω, ℝ) :=
    { toFun := fun ψ ↦ r • ψ
      invFun := fun ψ ↦ r⁻¹ • ψ
      left_inv := fun ψ ↦ inv_smul_smul₀ hr.ne' ψ
      right_inv := fun ψ ↦ smul_inv_smul₀ hr.ne' ψ
      map_add' := fun ψ₁ ψ₂ ↦ smul_add r ψ₁ ψ₂
      map_smul' := fun c ψ ↦ smul_comm r c ψ }
  have himg_ball : scaleEquiv '' Metric.closedBall (0 : StrongDual ℝ C(Ω, ℝ)) 1 =
      Metric.closedBall (0 : StrongDual ℝ C(Ω, ℝ)) r := by
    ext ψ
    simp only [mem_image, mem_closedBall_zero_iff]
    refine ⟨?_, fun hψ ↦ ⟨r⁻¹ • ψ, ?_, smul_inv_smul₀ hr.ne' ψ⟩⟩
    · rintro ⟨η, hη, rfl⟩
      change ‖r • η‖ ≤ r
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]; nlinarith
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      exact (inv_mul_le_iff₀ hr).mpr (by linarith)
  have hext_img : Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ C(Ω, ℝ)) r) =
      scaleEquiv '' Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ C(Ω, ℝ)) 1) := by
    rw [← himg_ball, image_extremePoints]
  have hscale_apply : ∀ ψ : StrongDual ℝ C(Ω, ℝ), scaleEquiv ψ = r • ψ := fun _ ↦ rfl
  rw [hext_img, mem_image]
  constructor
  · rintro ⟨η, hη, rfl⟩
    rw [ContinuousMap.mem_extremePoints_dual_closedBall_one_iff] at hη
    rcases hη with ⟨ω, ζ, hζ_norm, rfl⟩
    refine ⟨ω, ζ, (abs_eq zero_le_one).mp (by simpa [Real.norm_eq_abs] using hζ_norm), ?_⟩
    rw [hscale_apply, smul_smul, mul_comm]
  · rintro ⟨ω, ζ, hζ_pm, rfl⟩
    have hζ_norm : ‖ζ‖ = 1 := by rcases hζ_pm with rfl | rfl <;> simp
    refine ⟨ζ • ContinuousMap.evalCLM ℝ ω,
      ContinuousMap.mem_extremePoints_dual_closedBall_one_iff.mpr ⟨ω, ζ, hζ_norm, rfl⟩, ?_⟩
    rw [hscale_apply, smul_smul, mul_comm]

/-- **Sparse Dirac Measure Representer Theorem**: for any compact metric Borel space `Ω`, finite
family of continuous features `φ : Fin n → C(Ω, ℝ)`, loss `L : Y × ℝ → ℝ` convex and coercive in
its second argument, targets `y : Fin n → Y`, and regularization parameter `lam > 0`, the
total-variation regularized empirical objective `measureEmpiricalObjective φ L y lam` admits a
global minimizer of the form $\mu^* = \sum_{j=1}^K a_j \delta_{w_j}$ with pairwise distinct centers
`w j : Ω` (inducing a mutually singular Dirac probability family), nonzero weights `a j ≠ 0`, and
$\lVert \mu^* \rVert = \sum_{j=1}^K |a_j|$. -/
theorem exists_sparse_dirac_minimizer_radonSignedMeasure
    {Ω Y : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {n : ℕ} (φ : Fin n → C(Ω, ℝ)) (L : Y × ℝ → ℝ)
    (hL_conv : ∀ y₀ : Y, ConvexOn ℝ Set.univ (fun t ↦ L (y₀, t)))
    (hL_coer : ∀ y₀ : Y, Tendsto (fun t ↦ L (y₀, t)) (cocompact ℝ) atTop)
    (y : Fin n → Y) {lam : ℝ} (hlam : 0 < lam) :
    ∃ (K : ℕ) (w : Fin K → Ω) (a : Fin K → ℝ),
      Pairwise (fun j₁ j₂ ↦ w j₁ ≠ w j₂) ∧
      MeasureTheory.IsMutuallySingularIndexed (fun j ↦ MeasureTheory.diracProba (w j)) ∧
      (∀ j : Fin K, a j ≠ 0) ∧
      ‖∑ j : Fin K, a j • RadonSignedMeasure.dirac (w j)‖ = ∑ j : Fin K, |a j| ∧
      ∀ μ : RadonSignedMeasure Ω,
        measureEmpiricalObjective φ L y lam (∑ j : Fin K, a j • RadonSignedMeasure.dirac (w j)) ≤
          measureEmpiricalObjective φ L y lam μ := by
  classical
  -- Step 1: Continuity and global lower bound of the empirical loss term on `Fin n → ℝ`.
  have hL_props : ∀ i : Fin n,
      Continuous (fun t ↦ L (y i, t)) ∧ ∃ m : ℝ, ∀ t : ℝ, m ≤ L (y i, t) :=
    fun i ↦ continuous_and_bddBelow_of_convexOn_coercive (hL_conv (y i)) (hL_coer (y i))
  choose m hm_le using fun i : Fin n ↦ (hL_props i).2
  let fitFn : (Fin n → ℝ) → ℝ := fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, L (y i, z i)
  have hfit_cont : Continuous fitFn :=
    continuous_const.mul <|
      continuous_finsetSum _ fun i _ ↦ (hL_props i).1.comp (continuous_apply i)
  let mLow : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, m i
  have hmLow_le : ∀ z : Fin n → ℝ, mLow ≤ fitFn z := fun z ↦
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hm_le i (z i))
      (inv_nonneg.mpr (Nat.cast_nonneg n))
  -- Step 2: Weak* compact sublevel minimization on `WeakDual ℝ C(Ω, ℝ)`.
  let E : WeakDual ℝ C(Ω, ℝ) →L[ℝ] (Fin n → ℝ) :=
    { toFun := fun ψ i ↦ ψ (φ i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_pi fun i ↦ WeakDual.eval_continuous (φ i) }
  let dualObj : WeakDual ℝ C(Ω, ℝ) → ℝ :=
    fun ψ ↦ fitFn (E ψ) + lam * ‖WeakDual.toStrongDual ψ‖
  have hdualObj_eq : ∀ μ : RadonSignedMeasure Ω,
      measureEmpiricalObjective φ L y lam μ =
        dualObj (StrongDual.toWeakDual (signedRieszMarkovEquiv.symm μ)) := fun μ ↦ by
    rw [measureEmpiricalObjective_def]
    change _ + lam * ‖μ‖ =
      fitFn (fun i ↦ signedRieszMarkovEquiv.symm μ (φ i)) +
        lam * ‖signedRieszMarkovEquiv.symm μ‖
    rw [LinearIsometryEquiv.norm_map]
  have hlsc_norm : LowerSemicontinuous fun ψ : WeakDual ℝ C(Ω, ℝ) ↦
      lam * ‖WeakDual.toStrongDual ψ‖ := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro r
    have heq : (fun ψ : WeakDual ℝ C(Ω, ℝ) ↦ lam * ‖WeakDual.toStrongDual ψ‖) ⁻¹' Set.Iic r =
        (fun ψ : WeakDual ℝ C(Ω, ℝ) ↦ ‖WeakDual.toStrongDual ψ‖) ⁻¹' Set.Iic (r / lam) := by
      ext ψ; simp [le_div_iff₀' hlam]
    rw [heq]
    exact lowerSemicontinuous_weakDual_norm.isClosed_preimage (r / lam)
  have hlsc_obj : LowerSemicontinuous dualObj :=
    (hfit_cont.comp E.continuous).lowerSemicontinuous.add hlsc_norm
  let val0 : ℝ := dualObj 0
  let R : ℝ := (val0 - mLow) / lam
  have hval0_eq : val0 = fitFn 0 := by simp [val0, dualObj]
  have hR_nonneg : 0 ≤ R := div_nonneg (sub_nonneg.mpr (hval0_eq ▸ hmLow_le 0)) hlam.le
  let BR : Set (WeakDual ℝ C(Ω, ℝ)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(Ω, ℝ)) R
  have h0_BR : (0 : WeakDual ℝ C(Ω, ℝ)) ∈ BR := by simp [BR, hR_nonneg]
  obtain ⟨ψ₀, -, hψ₀_min_BR⟩ :=
    (hlsc_obj.lowerSemicontinuousOn BR).exists_isMinOn ⟨0, h0_BR⟩
      (WeakDual.isCompact_closedBall 0 R)
  have hψ₀_le_val0 : dualObj ψ₀ ≤ val0 := hψ₀_min_BR h0_BR
  have hψ₀_min : ∀ ψ : WeakDual ℝ C(Ω, ℝ), dualObj ψ₀ ≤ dualObj ψ := fun ψ ↦ by
    by_cases hψ : ψ ∈ BR
    · exact hψ₀_min_BR hψ
    · have hgt : R < ‖WeakDual.toStrongDual ψ‖ := by
        simpa [BR, mem_closedBall_zero_iff, not_le] using hψ
      have hlam_gt : val0 - mLow < lam * ‖WeakDual.toStrongDual ψ‖ := (div_lt_iff₀' hlam).mp hgt
      have hlt : val0 < dualObj ψ := by
        change val0 < fitFn (E ψ) + lam * ‖WeakDual.toStrongDual ψ‖
        linarith [hmLow_le (E ψ)]
      exact hψ₀_le_val0.trans hlt.le
  -- Step 3: Case split on `rStar := ‖WeakDual.toStrongDual ψ₀‖`.
  let rStar : ℝ := ‖WeakDual.toStrongDual ψ₀‖
  let zStar : Fin n → ℝ := E ψ₀
  rcases (norm_nonneg (WeakDual.toStrongDual ψ₀)).eq_or_lt with hr0 | hrStar_pos
  · have hφ0 : WeakDual.toStrongDual ψ₀ = 0 := norm_eq_zero.mp hr0.symm
    have hψ0_eq : ψ₀ = 0 := WeakDual.toStrongDual.injective (by simp [hφ0])
    refine ⟨0, Fin.elim0, Fin.elim0, fun j ↦ Fin.elim0 j,
      isMutuallySingularIndexed_diracProba_of_pairwise fun j ↦ Fin.elim0 j,
      fun j ↦ Fin.elim0 j, by simp, fun μ ↦ ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [hdualObj_eq 0, map_zero, map_zero, ← hψ0_eq, hdualObj_eq μ]
    exact hψ₀_min _
  · have hΩ_ne : Nonempty Ω := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have hsub : Subsingleton C(Ω, ℝ) := ⟨fun f g ↦ ContinuousMap.ext fun ω ↦ hempty.elim ω⟩
      have hzero : WeakDual.toStrongDual ψ₀ = 0 := by
        ext f; rw [Subsingleton.elim f 0, map_zero, _root_.zero_apply]
      have hr0' : rStar = 0 := by change ‖WeakDual.toStrongDual ψ₀‖ = 0; rw [hzero, norm_zero]
      linarith
    -- Step 4: Krein–Milman + Arens–Kelley + Carathéodory on `E '' extremePoints ℝ Br`.
    let Br : Set (WeakDual ℝ C(Ω, ℝ)) :=
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(Ω, ℝ)) rStar
    have hBr_comp : IsCompact Br := WeakDual.isCompact_closedBall 0 rStar
    have hBr_conv : Convex ℝ Br :=
      (convex_closedBall (0 : StrongDual ℝ C(Ω, ℝ)) rStar).linear_preimage
        WeakDual.toStrongDual.toLinearMap
    have hψ₀_Br : ψ₀ ∈ Br := by simp [Br, rStar]
    let Extr : Set (WeakDual ℝ C(Ω, ℝ)) := Set.extremePoints ℝ Br
    have hExtr_eq : Extr =
        StrongDual.toWeakDual ''
          Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ C(Ω, ℝ)) rStar) := by
      have hBr_img : Br =
          StrongDual.toWeakDual '' Metric.closedBall (0 : StrongDual ℝ C(Ω, ℝ)) rStar := by
        ext ψ
        simp only [Br, mem_preimage, mem_image]
        exact ⟨fun h ↦ ⟨WeakDual.toStrongDual ψ, h, WeakDual.toWeakDual_toStrongDual ψ⟩,
          by rintro ⟨η, hη, rfl⟩; simpa using hη⟩
      change Set.extremePoints ℝ Br = _
      rw [hBr_img, image_extremePoints]
    let gAtom : ℝ × Ω → (Fin n → ℝ) := fun p i ↦ (p.1 * rStar) * φ i p.2
    have hgAtom_cont : Continuous gAtom :=
      continuous_pi fun i ↦
        (continuous_fst.mul continuous_const).mul ((φ i).continuous.comp continuous_snd)
    let SParam : Set (ℝ × Ω) := ({1, -1} : Set ℝ) ×ˢ (Set.univ : Set Ω)
    have hSParam_comp : IsCompact SParam :=
      ((Set.toFinite ({1, -1} : Set ℝ)).isCompact).prod isCompact_univ
    have hE_Extr_eq : E '' Extr = gAtom '' SParam := by
      have hE_eval : ∀ (η : StrongDual ℝ C(Ω, ℝ)) (i : Fin n),
          E (StrongDual.toWeakDual η) i = η (φ i) := fun _ _ ↦ rfl
      ext v
      simp only [mem_image, hExtr_eq, SParam, mem_prod, mem_insert_iff, mem_singleton_iff,
        mem_univ, and_true]
      constructor
      · rintro ⟨_, ⟨η, hη, rfl⟩, rfl⟩
        rw [mem_extremePoints_dual_closedBall_pos_iff hrStar_pos] at hη
        rcases hη with ⟨ω, ζ, hζ, rfl⟩
        exact ⟨(ζ, ω), hζ, funext fun i ↦ by rw [hE_eval]; simp [gAtom, rStar]⟩
      · rintro ⟨⟨ζ, ω⟩, hζ, rfl⟩
        let η : StrongDual ℝ C(Ω, ℝ) := (ζ * rStar) • ContinuousMap.evalCLM ℝ ω
        have hη : η ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ C(Ω, ℝ)) rStar) :=
          (mem_extremePoints_dual_closedBall_pos_iff hrStar_pos).mpr ⟨ω, ζ, hζ, rfl⟩
        exact ⟨StrongDual.toWeakDual η, ⟨η, hη, rfl⟩,
          funext fun i ↦ by rw [hE_eval]; simp [gAtom, η]⟩
    have hHull_closed : IsClosed (convexHull ℝ (E '' Extr)) :=
      (isCompact_convexHull_fin_fun (hE_Extr_eq ▸ hSParam_comp.image hgAtom_cont)).isClosed
    have hzStar_mem : zStar ∈ convexHull ℝ (E '' Extr) := by
      have : LocallyConvexSpace ℝ (WeakDual ℝ C(Ω, ℝ)) := WeakBilin.locallyConvexSpace
      have h1 : zStar ∈ E '' closure (convexHull ℝ Extr) := by
        rw [closure_convexHull_extremePoints hBr_comp hBr_conv]
        exact ⟨ψ₀, hψ₀_Br, rfl⟩
      have h2 : zStar ∈ closure (E '' convexHull ℝ Extr) :=
        image_closure_subset_closure_image E.continuous h1
      have hE_hull : E '' convexHull ℝ Extr = convexHull ℝ (E '' Extr) :=
        E.toLinearMap.image_convexHull Extr
      rwa [hE_hull, hHull_closed.closure_eq] at h2
    -- Step 5: Extract finite convex combination and deduplicate/filter nonzero Dirac weights.
    obtain ⟨ι, hfin, u, c, hu_range, -, hc_pos, hc_sum, hc_comb⟩ :=
      eq_pos_convex_span_of_mem_convexHull hzStar_mem
    have hu_atom : ∀ m : ι, ∃ (ζ : ℝ) (ω : Ω),
        (ζ = 1 ∨ ζ = -1) ∧ u m = fun i ↦ (ζ * rStar) * φ i ω := fun m ↦ by
      have hm : u m ∈ gAtom '' SParam := hE_Extr_eq ▸ hu_range (Set.mem_range_self m)
      rcases hm with ⟨⟨ζ, ω⟩, hζ, heq⟩
      exact ⟨ζ, ω, by simpa [SParam] using hζ, heq.symm⟩
    choose sgn ωNode hsgn hu_eq using hu_atom
    let nodes : Finset Ω := Finset.univ.image ωNode
    let weight : Ω → ℝ :=
      fun ω ↦ ∑ m ∈ Finset.univ.filter (fun m : ι ↦ ωNode m = ω), c m * (sgn m * rStar)
    let suppNodes : Finset Ω := nodes.filter fun ω ↦ weight ω ≠ 0
    have hfeat_sum : ∀ i : Fin n, ∑ ω ∈ suppNodes, weight ω * φ i ω = zStar i := fun i ↦ by
      have hsub : ∑ ω ∈ suppNodes, weight ω * φ i ω = ∑ ω ∈ nodes, weight ω * φ i ω := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun ω hω hnot ↦ ?_
        have hw0 : weight ω = 0 := by simpa [suppNodes, hω] using hnot
        rw [hw0, zero_mul]
      have hfib : (∑ ω ∈ nodes, weight ω * φ i ω) =
          ∑ m : ι, (c m * (sgn m * rStar)) * φ i (ωNode m) := by
        have hrew : (∑ ω ∈ nodes, weight ω * φ i ω) =
            ∑ ω ∈ nodes, ∑ m ∈ Finset.univ.filter (fun m : ι ↦ ωNode m = ω),
              (c m * (sgn m * rStar)) * φ i (ωNode m) := by
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [(Finset.mem_filter.mp hm).2]
        rw [hrew]
        exact Finset.sum_fiberwise_of_maps_to
          (fun m _ ↦ Finset.mem_image_of_mem ωNode (Finset.mem_univ m)) _
      have hcomb_i := congr_fun hc_comb i
      rw [Finset.sum_apply] at hcomb_i
      rw [hsub, hfib, ← hcomb_i]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Pi.smul_apply, hu_eq m, smul_eq_mul, mul_assoc]
    have hnorm_bound : ∑ ω ∈ suppNodes, |weight ω| ≤ rStar := by
      calc ∑ ω ∈ suppNodes, |weight ω|
          ≤ ∑ ω ∈ nodes, |weight ω| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
              abs_nonneg _
        _ ≤ ∑ ω ∈ nodes,
              ∑ m ∈ Finset.univ.filter (fun m : ι ↦ ωNode m = ω), |c m * (sgn m * rStar)| :=
            Finset.sum_le_sum fun ω _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ = ∑ m : ι, |c m * (sgn m * rStar)| :=
            Finset.sum_fiberwise_of_maps_to
              (fun m _ ↦ Finset.mem_image_of_mem ωNode (Finset.mem_univ m)) _
        _ = ∑ m : ι, c m * rStar := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            have hsgn_abs : |sgn m| = 1 := by rcases hsgn m with h1 | h1 <;> simp [h1]
            rw [abs_mul, abs_mul, abs_of_pos (hc_pos m), hsgn_abs, one_mul, abs_of_pos hrStar_pos]
        _ = rStar := by rw [← Finset.sum_mul, hc_sum, one_mul]
    let K : ℕ := suppNodes.card
    let eFin : Fin K ≃ suppNodes := suppNodes.equivFin.symm
    let w : Fin K → Ω := fun j ↦ (eFin j).1
    let a : Fin K → ℝ := fun j ↦ weight (eFin j).1
    have hw_pair : Pairwise fun j₁ j₂ ↦ w j₁ ≠ w j₂ := fun j₁ j₂ hne heq ↦
      hne (eFin.injective (Subtype.ext heq))
    have ha_ne : ∀ j : Fin K, a j ≠ 0 := fun j ↦ (Finset.mem_filter.mp (eFin j).2).2
    let μStar : RadonSignedMeasure Ω := ∑ j : Fin K, a j • RadonSignedMeasure.dirac (w j)
    have hμStar_norm : ‖μStar‖ = ∑ j : Fin K, |a j| :=
      norm_sum_smul_dirac_of_pairwise hw_pair a
    have hsum_abs_eq : ∑ j : Fin K, |a j| = ∑ ω ∈ suppNodes, |weight ω| := by
      rw [← suppNodes.sum_coe_sort fun ω ↦ |weight ω|]
      exact eFin.sum_comp fun x : suppNodes ↦ |weight x.1|
    have hμStar_eval : ∀ i : Fin n, signedRieszMarkovEquiv.symm μStar (φ i) = zStar i := fun i ↦ by
      have hmap : signedRieszMarkovEquiv.symm μStar (φ i) = ∑ j : Fin K, a j * φ i (w j) := by
        simp [μStar, map_sum, map_smul]
      rw [hmap, ← hfeat_sum i, ← suppNodes.sum_coe_sort fun ω ↦ weight ω * φ i ω]
      exact eFin.sum_comp fun x : suppNodes ↦ weight x.1 * φ i x.1
    refine ⟨K, w, a, hw_pair, isMutuallySingularIndexed_diracProba_of_pairwise hw_pair, ha_ne,
      hμStar_norm, fun μ ↦ ?_⟩
    have hobj_μStar : measureEmpiricalObjective φ L y lam μStar ≤ dualObj ψ₀ := by
      rw [measureEmpiricalObjective_def]
      simp_rw [hμStar_eval]
      change fitFn zStar + lam * ‖μStar‖ ≤ fitFn zStar + lam * rStar
      have hnorm_le : ‖μStar‖ ≤ rStar := hμStar_norm.trans_le (hsum_abs_eq ▸ hnorm_bound)
      linarith [mul_le_mul_of_nonneg_left hnorm_le hlam.le]
    exact hobj_μStar.trans ((hψ₀_min _).trans_eq (hdualObj_eq μ).symm)

/-! ### 5. Concrete squared-loss benchmarks on `unitInterval` -/

/-- Squared error `(y, t) ↦ (t - y) ^ 2` is convex on `Set.univ` in its prediction argument. -/
theorem convexOn_sq_sub (y₀ : ℝ) : ConvexOn ℝ Set.univ (fun t : ℝ ↦ (t - y₀) ^ 2) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  change (a * t₁ + b * t₂ - y₀) ^ 2 ≤ a * (t₁ - y₀) ^ 2 + b * (t₂ - y₀) ^ 2
  have hlin : a * t₁ + b * t₂ - y₀ = a * (t₁ - y₀) + b * (t₂ - y₀) := by
    linear_combination y₀ * hab
  have hdiff : a * (t₁ - y₀) ^ 2 + b * (t₂ - y₀) ^ 2 - (a * (t₁ - y₀) + b * (t₂ - y₀)) ^ 2 =
      a * b * ((t₁ - y₀) - (t₂ - y₀)) ^ 2 := by
    linear_combination -(a * (t₁ - y₀) ^ 2 + b * (t₂ - y₀) ^ 2) * hab
  rw [hlin]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((t₁ - y₀) - (t₂ - y₀)))]

/-- Squared error `(y, t) ↦ (t - y) ^ 2` is coercive (`Tendsto ... (cocompact ℝ) atTop`) in its
prediction argument. -/
theorem tendsto_sq_sub_cocompact (y₀ : ℝ) :
    Tendsto (fun t : ℝ ↦ (t - y₀) ^ 2) (cocompact ℝ) atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  let M : ℝ := max 0 B + 1
  refine mem_cocompact.mpr ⟨Set.Icc (y₀ - M) (y₀ + M), isCompact_Icc, fun t ht ↦ ?_⟩
  have hM1 : 1 ≤ M := by simp [M]
  have hMB : B ≤ M := le_trans (le_max_right 0 B) (by linarith)
  have hlt : M < |t - y₀| := by
    by_contra hle
    push Not at hle
    have habs := abs_le.mp hle
    exact ht ⟨by linarith, by linarith⟩
  change B ≤ (t - y₀) ^ 2
  nlinarith [sq_abs (t - y₀)]

/-- Concrete non-vacuity benchmark: on the compact metric Borel space `unitInterval = [0, 1]`,
empirical regularized least squares with arbitrary features `φ : Fin n → C(unitInterval, ℝ)` and
real targets `y : Fin n → ℝ` admits a sparse Dirac signed-measure minimizer. -/
theorem exists_sparse_dirac_minimizer_sq_loss_unitInterval {n : ℕ}
    (φ : Fin n → C(unitInterval, ℝ)) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ (K : ℕ) (w : Fin K → unitInterval) (a : Fin K → ℝ),
      Pairwise (fun j₁ j₂ ↦ w j₁ ≠ w j₂) ∧
      MeasureTheory.IsMutuallySingularIndexed (fun j ↦ MeasureTheory.diracProba (w j)) ∧
      (∀ j : Fin K, a j ≠ 0) ∧
      ‖∑ j : Fin K, a j • RadonSignedMeasure.dirac (w j)‖ = ∑ j : Fin K, |a j| ∧
      ∀ μ : RadonSignedMeasure unitInterval,
        measureEmpiricalObjective φ (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 2) y lam
            (∑ j : Fin K, a j • RadonSignedMeasure.dirac (w j)) ≤
          measureEmpiricalObjective φ (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 2) y lam μ :=
  exists_sparse_dirac_minimizer_radonSignedMeasure φ (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 2)
    convexOn_sq_sub tendsto_sq_sub_cocompact y hlam

/-- Concrete non-vacuity benchmark for `IsContinuousLossFunction` and `IsNemitskiLoss`: on
`X × unitInterval`, squared loss `L (x, y, t) = (t - y) ^ 2` is both a continuous loss function and
a `P`-integrable Nemitski loss for every probability distribution `P`. -/
theorem isContinuousAndNemitskiLoss_sq_unitInterval {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure (X × unitInterval)) :
    IsContinuousLossFunction
        (fun z : X × unitInterval × ℝ ↦ (z.2.2 - (z.2.1 : ℝ)) ^ 2) ∧
      IsNemitskiLoss
        (fun z : X × unitInterval × ℝ ↦ (z.2.2 - (z.2.1 : ℝ)) ^ 2) P := by
  let L : X × unitInterval × ℝ → ℝ := fun z ↦ (z.2.2 - (z.2.1 : ℝ)) ^ 2
  have hmeas : Measurable L := by
    refine ((measurable_snd.comp measurable_snd).sub ?_).pow_const 2
    exact measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)
  have hloss : IsLossFunction L := isLossFunction_iff.mpr ⟨hmeas, fun _ ↦ sq_nonneg _⟩
  have hcont : IsContinuousLossFunction L :=
    isContinuousLossFunction_iff.mpr ⟨hloss, fun _ _ ↦ by dsimp [L]; fun_prop⟩
  refine ⟨hcont, isNemitskiLoss_iff.mpr ⟨hloss, fun _ ↦ 2, fun r ↦ 2 * r ^ 2, measurable_const,
    fun _ ↦ by positivity, integrable_const 2, ?_, fun _ _ ↦ by positivity, fun _ y t ↦ ?_⟩⟩
  · intro r₁ hr₁ r₂ _ hle
    have hr₁' : 0 ≤ r₁ := hr₁
    nlinarith
  · have hy0 : (0 : ℝ) ≤ (y : ℝ) := y.2.1
    have hy1 : (y : ℝ) ≤ 1 := y.2.2
    have hsq_abs : |t| ^ 2 = t ^ 2 := sq_abs t
    change (t - (y : ℝ)) ^ 2 ≤ 2 + 2 * |t| ^ 2
    rw [hsq_abs]
    nlinarith [sq_nonneg (t + (y : ℝ))]

end SparseDiracRepresenter

end Papers.arxiv_2409_18132
