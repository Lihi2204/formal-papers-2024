module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Chow, Han Yu, "Simultaneous and
   multiplicative Diophantine approximation on missing-digit fractals", arXiv:2412.12070,
   https://arxiv.org/abs/2412.12070. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.AhlforsRegular
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.DiophantineApproximation.MissingDigitFractals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.MeasureTheory.Constructions.Basic
import PaperLib.MeasureTheory.Geometric.GaugeHausdorff
import Mathlib.Data.Int.Interval
import TauCeti.Analysis.Real.OfDigits

/-!
# Preliminaries, Dimensions, and Ahlfors Regularity for Missing-Digit Fractals

This module formalizes Sections 1.8, 2.1, and the geometric part of Section 2.2 of Chow–Yu,
*Simultaneous and multiplicative Diophantine approximation on missing-digit fractals*
(`arXiv:2412.12070`), proved in Lean with standard axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Notation, unit-cube Lebesgue measure, and the middle-third Cantor example (§1.8, §2.1)**:
   standard additive character `stdAddChar` (`CircleMethod.stdExp`), coordinate pairings
   `dotIntReal` and `dotReal`, unit-cube Lebesgue probability measure `unitCubeLebesgue`, and the
   ternary middle-third Cantor set `middleThirdCantorSet` and Cantor–Lebesgue measure
   `middleThirdCantorMeasure`.
2. **Hausdorff–Cantelli lemma, Ahlfors regularity, and Hausdorff dimension (§2.2)**: hypercube
   and general bounded-set Hausdorff–Cantelli nullity (`hausdorffMeasure_limsup_eq_zero`,
   `dimH_limsup_le`, `hausdorffMeasure_limsup_eq_zero_of_hypercube`,
   `dimH_limsup_le_of_hypercube`), exact missing-digit dimension `missingDigitDim`, explicit
   two-sided ball bounds and Ahlfors $s$-regularity of `cantorLebesgueMeasure`
   (`cantorLebesgueMeasure_closedBall_le`, `cantorLebesgueMeasure_ball_le`,
   `le_cantorLebesgueMeasure_ball`, `isAhlforsRegularUpTo_cantorLebesgueMeasure`,
   `dimH_missingDigitFractal`), plus the general maximal-probability ball bound
   `missingDigitMeasure_closedBall_le_maxProb` and a concrete counterexample
   `not_missingDigitMeasure_ball_le_dimH_support` showing that non-uniform missing-digit measures
   need not satisfy $\mu(B_r(\mathbf{y})) \ll r^{\dim_{\mathrm{H}}(\mathrm{supp}(\mu))}$.

## Main declarations

- `Papers.arxiv_2412_12070.stdAddChar`, `Papers.arxiv_2412_12070.dotIntReal`,
  `Papers.arxiv_2412_12070.dotReal`, `Papers.arxiv_2412_12070.unitCubeLebesgue`,
  `Papers.arxiv_2412_12070.middleThirdCantorSet`,
  `Papers.arxiv_2412_12070.middleThirdCantorMeasure`.
- `Papers.arxiv_2412_12070.IsHypercube`,
  `Papers.arxiv_2412_12070.hausdorffMeasure_limsup_eq_zero`,
  `Papers.arxiv_2412_12070.dimH_limsup_le`,
  `Papers.arxiv_2412_12070.hausdorffMeasure_limsup_eq_zero_of_hypercube`,
  `Papers.arxiv_2412_12070.dimH_limsup_le_of_hypercube`.
- `Papers.arxiv_2412_12070.missingDigitDim`,
  `Papers.arxiv_2412_12070.cantorLebesgueMeasure_closedBall_le`,
  `Papers.arxiv_2412_12070.cantorLebesgueMeasure_ball_le`,
  `Papers.arxiv_2412_12070.le_cantorLebesgueMeasure_ball`,
  `Papers.arxiv_2412_12070.isAhlforsRegularUpTo_cantorLebesgueMeasure`,
  `Papers.arxiv_2412_12070.dimH_missingDigitFractal`,
  `Papers.arxiv_2412_12070.missingDigitMeasure_closedBall_le_maxProb`,
  `Papers.arxiv_2412_12070.not_missingDigitMeasure_ball_le_dimH_support`.

## Source correspondence

Corresponds to `GallagherOnFractals.tex` (`arXiv:2412.12070`), lines 893–1025:
- Notation (§1.8) & §2.1: `stdAddChar`, `dotIntReal`, `dotReal`,
  `unitCubeLebesgue`, `middleThirdCantorSet`, `middleThirdCantorMeasure`.
- §2.2: `\eqref{HausdorffMissing}` (`dimH_missingDigitFractal`),
  Lemma 2.2 `\label{HausdorffCantelli}` (`hausdorffMeasure_limsup_eq_zero`,
  `hausdorffMeasure_limsup_eq_zero_of_hypercube`), Ahlfors $s$-regularity
  (`isAhlforsRegularUpTo_cantorLebesgueMeasure`), and `\eqref{MeasureUpper}`
  (`cantorLebesgueMeasure_ball_le`).
- For Fourier $\ell^t$ dimensions (§2.2) and Section 2.3 (`\label{sec: MTP}`, Lemmas 2.3–2.4), see
  `Papers/arxiv_2412_12070/FourierDim.lean` and `Papers/arxiv_2412_12070/MomentTransference.lean`.

## Formalization Notes

- `GallagherOnFractals.tex` §2.2, equation `\eqref{MeasureUpper}` (`arXiv:2412.12070`,
  lines 1008–1013): states that if $\mu$ is a missing-digit measure and
  $\dim_{\mathrm{H}}(\mathrm{supp}(\mu)) = s$, then $\mu(B_r(\mathbf{y})) \ll r^s$ for
  $\mathbf{y} \in \mathbb{R}^k$ and $0 < r \le 1$. While this holds for every Cantor–Lebesgue
  measure $\mu_{b,\mathcal{D}}$ (`cantorLebesgueMeasure_ball_le`), it fails for general
  non-uniform missing-digit measures (`not_missingDigitMeasure_ball_le_dimH_support`, using $k = 1$,
  $b = 3$, $\mathbb{P}(0) = 3/4$, $\mathbb{P}(2) = 1/4$). The sharp bound for general
  missing-digit measures replaces $s$ by $-\log(\max_{\mathbf{d}} \mathbb{P}(\mathbf{d}))/\log b$
  (`missingDigitMeasure_closedBall_le_maxProb`).
-/

public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_12070

open DiophantineApproximation

/-! ### Notation, unit-cube Lebesgue measure, and the middle-third Cantor example -/

/-- Standard $1$-periodic additive character $e(x) = \exp(2\pi i x)$. -/
noncomputable def stdAddChar (x : ℝ) : ℂ :=
  CircleMethod.stdExp x

/-- Definitional expansion of `stdAddChar`. -/
theorem stdAddChar_def (x : ℝ) : stdAddChar x = CircleMethod.stdExp x := by
  rw [stdAddChar]

/-- Evaluation of `stdAddChar` via `Complex.exp`. -/
@[grind =]
theorem stdAddChar_eq_exp (x : ℝ) :
    stdAddChar x = Complex.exp (2 * Real.pi * Complex.I * x) := by
  rw [stdAddChar, CircleMethod.stdExp_def]

/-- Unit modulus $|e(x)| = 1$ of `stdAddChar`. -/
@[simp, grind =]
theorem norm_stdAddChar (x : ℝ) : ‖stdAddChar x‖ = 1 :=
  CircleMethod.norm_stdExp x

/-- Additivity $e(x + y) = e(x) e(y)$ of `stdAddChar`. -/
theorem stdAddChar_add (x y : ℝ) : stdAddChar (x + y) = stdAddChar x * stdAddChar y :=
  CircleMethod.stdExp_add x y

/-- Inversion $e(-x) = e(x)^{-1}$ of `stdAddChar`. -/
theorem stdAddChar_neg (x : ℝ) : stdAddChar (-x) = (stdAddChar x)⁻¹ :=
  CircleMethod.stdExp_neg x

/-- Integer-periodicity $e(x + m) = e(x)$ of `stdAddChar`. -/
@[simp, grind =]
theorem stdAddChar_add_intCast (x : ℝ) (m : ℤ) : stdAddChar (x + m) = stdAddChar x :=
  CircleMethod.stdExp_add_intCast x m

/-- Evaluation $e(0) = 1$ of `stdAddChar`. -/
@[simp, grind =]
theorem stdAddChar_zero : stdAddChar 0 = 1 :=
  CircleMethod.stdExp_zero

/-- Continuity of `stdAddChar`. -/
@[fun_prop]
theorem continuous_stdAddChar : Continuous stdAddChar := by
  rw [show stdAddChar = CircleMethod.stdExp from funext stdAddChar_def]
  exact CircleMethod.continuous_stdExp

/-- Dot product $\boldsymbol{\xi} \cdot \mathbf{x} = \sum_{j=1}^k \xi_j x_j$ for an integer
vector $\boldsymbol{\xi} \in \mathbb{Z}^k$ and real vector $\mathbf{x} \in \mathbb{R}^k$. -/
def dotIntReal {k : ℕ} (ξ : Fin k → ℤ) (x : Fin k → ℝ) : ℝ :=
  ∑ j : Fin k, (ξ j : ℝ) * x j

/-- Definitional expansion of `dotIntReal`. -/
theorem dotIntReal_def {k : ℕ} (ξ : Fin k → ℤ) (x : Fin k → ℝ) :
    dotIntReal ξ x = ∑ j : Fin k, (ξ j : ℝ) * x j := by
  rw [dotIntReal]

/-- Zero integer vector pairs to $0$. -/
@[simp, grind =]
theorem dotIntReal_zero_left {k : ℕ} (x : Fin k → ℝ) : dotIntReal 0 x = 0 := by
  simp [dotIntReal_def]

/-- Zero real vector pairs to $0$. -/
@[simp, grind =]
theorem dotIntReal_zero_right {k : ℕ} (ξ : Fin k → ℤ) : dotIntReal ξ 0 = 0 := by
  simp [dotIntReal_def]

/-- Additivity in the integer argument of `dotIntReal`. -/
theorem dotIntReal_add_left {k : ℕ} (ξ η : Fin k → ℤ) (x : Fin k → ℝ) :
    dotIntReal (ξ + η) x = dotIntReal ξ x + dotIntReal η x := by
  simp only [dotIntReal_def, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

/-- Euclidean dot product $\mathbf{y} \cdot \mathbf{x} = \sum_{j=1}^k y_j x_j$ on
$\mathbb{R}^k$. -/
def dotReal {k : ℕ} (y x : Fin k → ℝ) : ℝ :=
  ∑ j : Fin k, y j * x j

/-- Definitional expansion of `dotReal`. -/
theorem dotReal_def {k : ℕ} (y x : Fin k → ℝ) :
    dotReal y x = ∑ j : Fin k, y j * x j := by
  rw [dotReal]

/-- Symmetry of `dotReal`. -/
theorem dotReal_comm {k : ℕ} (y x : Fin k → ℝ) : dotReal y x = dotReal x y := by
  simp only [dotReal_def, mul_comm]

/-- Zero left argument of `dotReal`. -/
@[simp, grind =]
theorem dotReal_zero_left {k : ℕ} (x : Fin k → ℝ) : dotReal 0 x = 0 := by
  simp [dotReal_def]

/-- Zero right argument of `dotReal`. -/
@[simp, grind =]
theorem dotReal_zero_right {k : ℕ} (y : Fin k → ℝ) : dotReal y 0 = 0 := by
  simp [dotReal_def]

/-- Compatibility between `dotIntReal` and `dotReal`. -/
theorem dotReal_intCast_left {k : ℕ} (ξ : Fin k → ℤ) (x : Fin k → ℝ) :
    dotReal (fun j ↦ (ξ j : ℝ)) x = dotIntReal ξ x := by
  rw [dotReal_def, dotIntReal_def]

/-- Unit-cube Lebesgue probability measure $\lambda_k = \mathrm{vol}|_{[0, 1]^k}$ on
$\mathbb{R}^k$. -/
noncomputable def unitCubeLebesgue (k : ℕ) : Measure (Fin k → ℝ) :=
  (volume : Measure (Fin k → ℝ)).restrict (Set.Icc (0 : Fin k → ℝ) 1)

/-- Definitional expansion of `unitCubeLebesgue`. -/
theorem unitCubeLebesgue_def (k : ℕ) :
    unitCubeLebesgue k =
      (volume : Measure (Fin k → ℝ)).restrict (Set.Icc (0 : Fin k → ℝ) 1) := by
  rw [unitCubeLebesgue]

/-- Total mass of the closed unit cube $[0, 1]^k$ under `volume` is $1$. -/
theorem volume_unitClosedCube (k : ℕ) :
    (volume : Measure (Fin k → ℝ)) (Set.Icc (0 : Fin k → ℝ) 1) = 1 := by
  rw [Real.volume_Icc_pi]
  simp

/-- `unitCubeLebesgue k` is a Borel probability measure on $\mathbb{R}^k$. -/
instance isProbabilityMeasure_unitCubeLebesgue (k : ℕ) :
    IsProbabilityMeasure (unitCubeLebesgue k) where
  measure_univ := by
    rw [unitCubeLebesgue_def, Measure.restrict_apply_univ, volume_unitClosedCube]

/-- `unitCubeLebesgue k` assigns full mass $1$ to $[0, 1]^k$. -/
theorem unitCubeLebesgue_Icc (k : ℕ) :
    unitCubeLebesgue k (Set.Icc (0 : Fin k → ℝ) 1) = 1 := by
  rw [unitCubeLebesgue_def, Measure.restrict_apply isClosed_Icc.measurableSet, Set.inter_self,
    volume_unitClosedCube]

/-- `unitCubeLebesgue k` assigns zero mass to the complement of $[0, 1]^k$. -/
theorem unitCubeLebesgue_compl_Icc (k : ℕ) :
    unitCubeLebesgue k (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0 := by
  rw [unitCubeLebesgue_def, Measure.restrict_apply isClosed_Icc.measurableSet.compl,
    Set.compl_inter_self, measure_empty]

/-- `unitCubeLebesgue k` assigns full mass $1$ to the half-open unit cube $[0, 1)^k$. -/
@[simp, grind =]
theorem unitCubeLebesgue_unitHalfOpenCube (k : ℕ) :
    unitCubeLebesgue k (unitHalfOpenCube k) = 1 := by
  have heq : unitHalfOpenCube k =
      Set.pi Set.univ (fun _ : Fin k ↦ Set.Ico (0 : ℝ) 1) := by
    ext x
    simp [mem_unitHalfOpenCube]
  have hinter : unitHalfOpenCube k ∩ Set.Icc (0 : Fin k → ℝ) 1 =
      unitHalfOpenCube k := by
    have hsub := unitHalfOpenCube_subset_unitClosedCube k
    rw [unitClosedCube_def] at hsub
    exact Set.inter_eq_left.mpr hsub
  rw [unitCubeLebesgue_def, Measure.restrict_apply (measurableSet_unitHalfOpenCube k),
    hinter, heq, Real.volume_pi_Ico]
  simp

/-- Topological support of `unitCubeLebesgue k` is the closed unit cube $[0, 1]^k$. -/
@[simp, grind =]
theorem support_unitCubeLebesgue (k : ℕ) :
    (unitCubeLebesgue k).support = Set.Icc (0 : Fin k → ℝ) 1 := by
  refine Subset.antisymm ?_ ?_
  · exact Measure.support_subset_of_isClosed isClosed_Icc
      (mem_ae_iff.mpr (unitCubeLebesgue_compl_Icc k))
  · rw [Measure.support_eq_forall_isOpen]
    intro x hx U hxU hU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    let a : Fin k → ℝ := fun j ↦ if x j + δ ≤ 1 then x j else x j - δ
    let b : Fin k → ℝ := fun j ↦ a j + δ
    have hsub_cube : Set.Icc a b ⊆ Set.Icc (0 : Fin k → ℝ) 1 := by
      intro y hy
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · have hyj : a j ≤ y j := hy.1 j
        dsimp only [a] at hyj
        split_ifs at hyj with h
        · exact le_trans (hx.1 j) hyj
        · have h1 : 1 < x j + δ := lt_of_not_ge h
          have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
          have h0 : (0 : Fin k → ℝ) j = 0 := rfl
          rw [h0]
          linarith
      · have hyj : y j ≤ b j := hy.2 j
        have hbj : b j = a j + δ := rfl
        have h1 : (1 : Fin k → ℝ) j = 1 := rfl
        rw [h1]
        rw [hbj] at hyj
        dsimp only [a] at hyj
        split_ifs at hyj with h
        · exact hyj.trans h
        · have hx1 : x j ≤ 1 := hx.2 j
          linarith
    have hsub_ball : Set.Icc a b ⊆ Metric.ball x ε := by
      intro y hy
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro j
      rw [Real.dist_eq]
      have hyj1 : a j ≤ y j := hy.1 j
      have hyj2 : y j ≤ a j + δ := hy.2 j
      dsimp only [a] at hyj1 hyj2
      split_ifs at hyj1 hyj2 with h
      · rw [abs_of_nonneg (sub_nonneg.mpr hyj1)]
        exact (by linarith : y j - x j ≤ δ).trans_lt
          (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))
      · rw [abs_of_nonpos (by linarith : y j - x j ≤ 0)]
        exact (by linarith : -(y j - x j) ≤ δ).trans_lt
          (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))
    have hpos : 0 < (volume : Measure (Fin k → ℝ)) (Set.Icc a b) := by
      rw [Real.volume_Icc_pi]
      refine bot_lt_iff_ne_bot.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
      have hdiff : 0 < b j - a j := by dsimp only [b]; linarith
      exact (ENNReal.ofReal_pos.mpr hdiff).ne'
    rw [unitCubeLebesgue_def, Measure.restrict_apply hU.measurableSet]
    exact lt_of_lt_of_le hpos (measure_mono (Set.subset_inter (hsub_ball.trans hball) hsub_cube))

/-- Digit alphabet `{0, 2} ⊆ {0, 1, 2}` for the middle-third Cantor set. -/
def middleThirdDigits : Finset (Fin 1 → Fin 3) :=
  {![0], ![2]}

/-- Middle-third Cantor set $\mathcal{K}_{3,\{0,2\}} \subseteq [0, 1]^1$. -/
noncomputable def middleThirdCantorSet : Set (Fin 1 → ℝ) :=
  missingDigitFractal middleThirdDigits

/-- Cantor–Lebesgue measure $\mu_{3,\{0,2\}}$ on the middle-third Cantor set. -/
noncomputable def middleThirdCantorMeasure : Measure (Fin 1 → ℝ) :=
  cantorLebesgueMeasure middleThirdDigits

/-- The middle-third digit set has cardinality $2$. -/
@[simp, grind =]
theorem card_middleThirdDigits : middleThirdDigits.card = 2 := by
  decide

/-- The middle-third Cantor set projects onto Mathlib's `cantorSet`. -/
theorem image_middleThirdCantorSet_eq_cantorSet :
    (fun x : Fin 1 → ℝ ↦ x 0) '' middleThirdCantorSet = cantorSet :=
  cantorSet_eq_missingDigitFractal

/-- The middle-third Cantor set is a proper missing-digit fractal. -/
theorem isProperMissingDigitFractal_middleThirdCantorSet :
    IsProperMissingDigitFractal middleThirdCantorSet := by
  rw [middleThirdCantorSet,
    isProperMissingDigitFractal_missingDigitFractal_iff_card (by decide)]
  norm_num

/-- The middle-third Cantor measure is a proper missing-digit measure. -/
theorem isProperMissingDigitMeasure_middleThirdCantorMeasure :
    IsProperMissingDigitMeasure middleThirdCantorMeasure := by
  have hne : middleThirdDigits.Nonempty := ⟨![0], by simp [middleThirdDigits]⟩
  rw [middleThirdCantorMeasure,
    isProperMissingDigitMeasure_cantorLebesgueMeasure_iff (by decide) hne]
  norm_num

/-! ### Hausdorff–Cantelli lemma -/

/-- Predicate asserting that $Q \subseteq \mathbb{R}^k$ is a closed hypercube (closed $\ell^\infty$
ball $\overline{B}(\mathbf{c}, r)$ with $r \ge 0$). -/
def IsHypercube {k : ℕ} (Q : Set (Fin k → ℝ)) : Prop :=
  ∃ (c : Fin k → ℝ) (r : ℝ), 0 ≤ r ∧ Q = Metric.closedBall c r

/-- Definitional expansion of `IsHypercube`. -/
theorem isHypercube_def {k : ℕ} (Q : Set (Fin k → ℝ)) :
    IsHypercube Q ↔ ∃ (c : Fin k → ℝ) (r : ℝ), 0 ≤ r ∧ Q = Metric.closedBall c r := Iff.rfl

/-- Every hypercube is bounded (`Metric.ediam Q ≠ ⊤`). -/
theorem IsHypercube.ediam_ne_top {k : ℕ} {Q : Set (Fin k → ℝ)} (hQ : IsHypercube Q) :
    Metric.ediam Q ≠ ⊤ := by
  obtain ⟨c, r, _, rfl⟩ := hQ
  exact Metric.isBounded_closedBall.ediam_ne_top

private lemma ediam_le_ofReal_diam_plus {X : Type*} [PseudoMetricSpace X] (U : Set X)
    (hU : Metric.ediam U ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    Metric.ediam U ≤ ENNReal.ofReal (Metric.diam U + ε) := by
  calc Metric.ediam U = ENNReal.ofReal (Metric.diam U) :=
        (ENNReal.ofReal_toReal hU).symm
    _ ≤ ENNReal.ofReal (Metric.diam U + ε) :=
        ENNReal.ofReal_le_ofReal (by linarith)

/-- **Hausdorff–Cantelli lemma (general bounded sets)**: if $(E_j)_{j \in \mathbb{N}}$ is a
sequence of bounded subsets of $\mathbb{R}^k$ and $\sum_{j=0}^\infty \mathrm{diam}(E_j)^s < \infty$
for some $s > 0$, then $\mathcal{H}^s(\limsup_{j \to \infty} E_j) = 0$. -/
theorem hausdorffMeasure_limsup_eq_zero {k : ℕ} (E : ℕ → Set (Fin k → ℝ)) {s : ℝ} (hs : 0 < s)
    (hbdd : ∀ j, Metric.ediam (E j) ≠ ⊤)
    (hsum : Summable (fun j : ℕ ↦ Metric.diam (E j) ^ s)) :
    μH[s] (Filter.limsup E Filter.atTop) = 0 := by
  have hf_mono : MonotoneOn (fun r : ℝ ↦ r ^ s) (Set.Ioi 0) := fun a ha b _ hab ↦
    Real.rpow_le_rpow ha.le hab hs.le
  have hf_pos : ∀ t : ℝ, 0 < t → 0 < t ^ s := fun t ht ↦ Real.rpow_pos_of_pos ht s
  let r : ℕ → ℝ := fun j ↦ Metric.diam (E j) + ((2 : ℝ)⁻¹ ^ (j + 1)) ^ (1 / s)
  have hr_pos : ∀ j, 0 < r j := fun j ↦
    add_pos_of_nonneg_of_pos Metric.diam_nonneg (Real.rpow_pos_of_pos (by positivity) _)
  have hdiam_le : ∀ j, Metric.ediam (E j) ≤ ENNReal.ofReal (r j) := fun j ↦
    ediam_le_ofReal_diam_plus (E j) (hbdd j) (Real.rpow_pos_of_pos (by positivity) _)
  have hpow_le : ∀ j, r j ^ s ≤ (2 : ℝ) ^ s * (Metric.diam (E j) ^ s +
      (2 : ℝ)⁻¹ ^ (j + 1)) := fun j ↦ by
    let t : ℝ := ((2 : ℝ)⁻¹ ^ (j + 1)) ^ (1 / s)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
    have ht_pow : t ^ s = (2 : ℝ)⁻¹ ^ (j + 1) := by
      dsimp only [t]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs.ne', Real.rpow_one]
    have hmax : Metric.diam (E j) + t ≤ 2 * max (Metric.diam (E j)) t := by
      linarith [le_max_left (Metric.diam (E j)) t, le_max_right (Metric.diam (E j)) t]
    calc (Metric.diam (E j) + t) ^ s
        ≤ (2 * max (Metric.diam (E j)) t) ^ s :=
          Real.rpow_le_rpow (by positivity) hmax hs.le
      _ = (2 : ℝ) ^ s * (max (Metric.diam (E j)) t) ^ s :=
          Real.mul_rpow zero_le_two (le_max_of_le_right ht_pos.le)
      _ ≤ (2 : ℝ) ^ s * (Metric.diam (E j) ^ s + t ^ s) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two s)
          rcases le_total (Metric.diam (E j)) t with hle | hle
          · rw [max_eq_right hle]
            linarith [Real.rpow_nonneg (Metric.diam_nonneg (s := E j)) s]
          · rw [max_eq_left hle]
            linarith [Real.rpow_nonneg ht_pos.le s]
      _ = (2 : ℝ) ^ s * (Metric.diam (E j) ^ s + (2 : ℝ)⁻¹ ^ (j + 1)) := by
          rw [ht_pow]
  have hgeom : Summable (fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ (j + 1)) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective
      (fun _ _ h ↦ Nat.succ.inj h)
  have hsum_r : Summable (fun j : ℕ ↦ r j ^ s) := by
    refine Summable.of_nonneg_of_le (fun j ↦ Real.rpow_nonneg (hr_pos j).le s) hpow_le ?_
    exact (hsum.add hgeom).mul_left ((2 : ℝ) ^ s)
  have hgauge := MeasureTheory.gaugeHausdorffMeasure_limsup_seq_eq_zero_of_summable
    hf_mono hf_pos E r hr_pos hdiam_le hsum_r
  rw [← MeasureTheory.gaugeHausdorffMeasure_rpow hs]
  exact hgauge

/-- **Hausdorff–Cantelli dimension bound (general bounded sets)**: under the hypotheses of
`hausdorffMeasure_limsup_eq_zero`, $\dim_{\mathrm{H}}(\limsup_{j \to \infty} E_j) \le s$. -/
theorem dimH_limsup_le {k : ℕ} (E : ℕ → Set (Fin k → ℝ)) {s : ℝ} (hs : 0 < s)
    (hbdd : ∀ j, Metric.ediam (E j) ≠ ⊤)
    (hsum : Summable (fun j : ℕ ↦ Metric.diam (E j) ^ s)) :
    dimH (Filter.limsup E Filter.atTop) ≤ ENNReal.ofReal s := by
  let s₀ : ℝ≥0 := ⟨s, hs.le⟩
  have h0 : μH[(s₀ : ℝ)] (Filter.limsup E Filter.atTop) = 0 :=
    hausdorffMeasure_limsup_eq_zero E hs hbdd hsum
  have hne : μH[(s₀ : ℝ)] (Filter.limsup E Filter.atTop) ≠ ⊤ := by simp [h0]
  have hle := dimH_le_of_hausdorffMeasure_ne_top hne
  have hs_eq : (s₀ : ℝ≥0∞) = ENNReal.ofReal s := (ENNReal.ofReal_eq_coe_nnreal hs.le).symm
  exact hle.trans_eq hs_eq

/-- **Hausdorff–Cantelli lemma (hypercubes, Lemma 2.2)**: for a sequence of hypercubes
$(\mathcal{E}_j)_{j \in \mathbb{N}}$ in $\mathbb{R}^k$ and $s > 0$, if
$\sum_{j=0}^\infty |\mathcal{E}_j|^s < \infty$, then $H^s(\mathcal{E}_\infty) = 0$. -/
theorem hausdorffMeasure_limsup_eq_zero_of_hypercube {k : ℕ} (E : ℕ → Set (Fin k → ℝ))
    (hE : ∀ j, IsHypercube (E j)) {s : ℝ} (hs : 0 < s)
    (hsum : Summable (fun j : ℕ ↦ Metric.diam (E j) ^ s)) :
    μH[s] (Filter.limsup E Filter.atTop) = 0 :=
  hausdorffMeasure_limsup_eq_zero E hs (fun j ↦ (hE j).ediam_ne_top) hsum

/-- **Hausdorff–Cantelli dimension bound (hypercubes, Lemma 2.2)**: under the hypotheses of
`hausdorffMeasure_limsup_eq_zero_of_hypercube`, $\dim_{\mathrm{H}}(\mathcal{E}_\infty) \le s$. -/
theorem dimH_limsup_le_of_hypercube {k : ℕ} (E : ℕ → Set (Fin k → ℝ))
    (hE : ∀ j, IsHypercube (E j)) {s : ℝ} (hs : 0 < s)
    (hsum : Summable (fun j : ℕ ↦ Metric.diam (E j) ^ s)) :
    dimH (Filter.limsup E Filter.atTop) ≤ ENNReal.ofReal s :=
  dimH_limsup_le E hs (fun j ↦ (hE j).ediam_ne_top) hsum

/-! ### Ahlfors regularity, ball mass bounds, and Hausdorff dimension of missing-digit fractals -/

/-- Exact similarity/Hausdorff dimension $\frac{\log \#\mathcal{D}}{\log b}$ of the missing-digit
fractal $\mathcal{K}_{b,\mathcal{D}}$. -/
noncomputable def missingDigitDim {k : ℕ} (b : ℕ) (D : Finset (Fin k → Fin b)) : ℝ :=
  Real.log D.card / Real.log b

/-- Definitional expansion of `missingDigitDim`. -/
theorem missingDigitDim_def {k : ℕ} (b : ℕ) (D : Finset (Fin k → Fin b)) :
    missingDigitDim b D = Real.log D.card / Real.log b := by
  rw [missingDigitDim]

/-- Nonnegativity of `missingDigitDim` for $b \ge 2$ and nonempty $\mathcal{D}$. -/
theorem missingDigitDim_nonneg {k b : ℕ} (hb : 2 ≤ b) {D : Finset (Fin k → Fin b)}
    (hD : D.Nonempty) : 0 ≤ missingDigitDim b D := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hD1 : (1 : ℝ) ≤ D.card := by exact_mod_cast hD.card_pos
  exact div_nonneg (Real.log_nonneg hD1) (Real.log_pos hb1).le

/-- Upper bound `missingDigitDim b D ≤ k` for $b \ge 2$ and nonempty $\mathcal{D}$. -/
theorem missingDigitDim_le_dim {k b : ℕ} (hb : 2 ≤ b) {D : Finset (Fin k → Fin b)}
    (hD : D.Nonempty) : missingDigitDim b D ≤ k := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hlogb : 0 < Real.log b := Real.log_pos hb1
  have hcard : (D.card : ℝ) ≤ (b : ℝ) ^ k := by
    have hnat : D.card ≤ b ^ k := by simpa [Fintype.card_fun, Fintype.card_fin] using D.card_le_univ
    exact_mod_cast hnat
  have hDpos : (0 : ℝ) < D.card := by exact_mod_cast hD.card_pos
  rw [missingDigitDim_def, div_le_iff₀ hlogb]
  calc Real.log D.card ≤ Real.log ((b : ℝ) ^ k) := Real.log_le_log hDpos hcard
    _ = (k : ℝ) * Real.log b := Real.log_pow b k

/-- Scaling identity $(b^{-n})^{\mathrm{missingDigitDim}(b, \mathcal{D})} = (\#\mathcal{D})^{-n}$
for $b \ge 2$ and nonempty $\mathcal{D}$. -/
theorem inv_pow_rpow_missingDigitDim {k b : ℕ} (hb : 2 ≤ b) {D : Finset (Fin k → Fin b)}
    (hD : D.Nonempty) (n : ℕ) :
    ((b : ℝ) ^ n)⁻¹ ^ missingDigitDim b D = ((D.card : ℝ) ^ n)⁻¹ := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < b := by positivity
  have hD_pos : (0 : ℝ) < D.card := by exact_mod_cast hD.card_pos
  have hlogb : Real.log b ≠ 0 := (Real.log_pos hb1).ne'
  rw [Real.inv_rpow (by positivity), Real.rpow_def_of_pos (pow_pos hb_pos n), Real.log_pow,
    missingDigitDim_def]
  have hmul : (n : ℝ) * Real.log b * (Real.log D.card / Real.log b) =
      Real.log ((D.card : ℝ) ^ n) := by
    rw [Real.log_pow]; field_simp
  rw [hmul, Real.exp_log (pow_pos hD_pos n)]

private noncomputable def prefixEval {k b : ℕ} (n : ℕ) (w : Fin n → Fin k → Fin b) :
    Fin k → ℝ :=
  fun j ↦ ∑ m : Fin n, ((w m j : ℕ) : ℝ) / (b : ℝ) ^ ((m : ℕ) + 1)

private def prefixNat {b : ℕ} : ∀ {n : ℕ}, (Fin n → Fin b) → ℕ
  | 0, _ => 0
  | n + 1, a => prefixNat (fun i : Fin n ↦ a i.castSucc) * b + (a (Fin.last n) : ℕ)

private lemma prefixNat_inj {b : ℕ} :
    ∀ {n : ℕ}, Function.Injective (prefixNat (b := b) (n := n))
  | 0, _a₁, _a₂, _ => Subsingleton.elim _ _
  | n + 1, a₁, a₂, heq => by
    have hb : 0 < b := Fin.pos (a₁ 0)
    dsimp only [prefixNat] at heq
    have hq : prefixNat (fun i : Fin n ↦ a₁ i.castSucc) =
        prefixNat (fun i : Fin n ↦ a₂ i.castSucc) := by
      have h1 : (prefixNat (fun i : Fin n ↦ a₁ i.castSucc) * b + (a₁ (Fin.last n) : ℕ)) / b =
          prefixNat (fun i : Fin n ↦ a₁ i.castSucc) := by
        rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt (a₁ (Fin.last n)).isLt, add_zero]
      have h2 : (prefixNat (fun i : Fin n ↦ a₂ i.castSucc) * b + (a₂ (Fin.last n) : ℕ)) / b =
          prefixNat (fun i : Fin n ↦ a₂ i.castSucc) := by
        rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt (a₂ (Fin.last n)).isLt, add_zero]
      rw [← h1, ← h2, heq]
    have hprev := prefixNat_inj hq
    have hlast : (a₁ (Fin.last n) : ℕ) = (a₂ (Fin.last n) : ℕ) := by
      rw [hq] at heq; exact Nat.add_left_cancel heq
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · exact congrArg Fin.val (Fin.ext hlast)
    · exact congrArg Fin.val (congrFun hprev j)

private lemma prefixEval_eq_prefixNat_div {k b : ℕ} (hb : 1 ≤ b) :
    ∀ {n : ℕ} (w : Fin n → Fin k → Fin b) (j : Fin k),
      prefixEval n w j = (prefixNat (fun i : Fin n ↦ w i j) : ℝ) / (b : ℝ) ^ n
  | 0, _, _ => by simp [prefixEval, prefixNat]
  | n + 1, w, j => by
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
    have ih := prefixEval_eq_prefixNat_div hb (fun i : Fin n ↦ w i.castSucc) j
    have hsplit : prefixEval (n + 1) w j =
        prefixEval n (fun i : Fin n ↦ w i.castSucc) j +
          ((w (Fin.last n) j : ℕ) : ℝ) / (b : ℝ) ^ (n + 1) := by
      simp only [prefixEval, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    rw [hsplit, ih]
    dsimp only [prefixNat]
    push_cast
    rw [pow_succ]
    field_simp

private noncomputable def prefixBox {k b : ℕ} (n : ℕ) (w : Fin n → Fin k → Fin b) :
    Set (Fin k → ℝ) :=
  {x | ∀ j : Fin k, prefixEval n w j ≤ x j ∧ x j ≤ prefixEval n w j + ((b : ℝ) ^ n)⁻¹}

private lemma missingDigitEval_mem_prefixBox {k b : ℕ} (ω : ℕ → Fin k → Fin b) (n : ℕ) :
    missingDigitEval k b ω ∈ prefixBox n (fun m : Fin n ↦ ω m) := by
  intro j
  rw [missingDigitEval_apply_eq_ofDigits]
  have hsum_eq : ∑ i ∈ Finset.range n, Real.ofDigitsTerm (fun m ↦ ω m j) i =
      prefixEval n (fun m : Fin n ↦ ω m) j := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ Real.ofDigitsTerm (fun m ↦ ω m j) i)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [Real.ofDigitsTerm, div_eq_mul_inv]
  have h1 := Real.sum_ofDigitsTerm_le_ofDigits (fun m ↦ ω m j) n
  have h2 := Real.ofDigits_le_sum_ofDigitsTerm_add (fun m ↦ ω m j) n
  rw [hsum_eq] at h1 h2
  exact ⟨h1, h2⟩

private lemma card_int_Icc_le_four {a c : ℝ} (hac : c - a ≤ 3) :
    (Finset.Icc ⌈a⌉ ⌊c⌋).card ≤ 4 := by
  rw [Int.card_Icc]
  by_cases h : ⌊c⌋ + 1 - ⌈a⌉ ≤ 0
  · rw [Int.toNat_of_nonpos h]; omega
  · have ha_le : a ≤ (⌈a⌉ : ℝ) := Int.le_ceil a
    have hc_ge : (⌊c⌋ : ℝ) ≤ c := Int.floor_le c
    have hdiff : ((⌊c⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) ≤ 4 := by push_cast; linarith
    have hle_int : ⌊c⌋ + 1 - ⌈a⌉ ≤ 4 := by exact_mod_cast hdiff
    omega

private lemma card_prefix_grid_inter_closedBall {k b : ℕ} (hb : 1 ≤ b) (n : ℕ)
    (y : Fin k → ℝ) {r : ℝ} (hr : r ≤ ((b : ℝ) ^ n)⁻¹) :
    let _ : DecidablePred (fun w : Fin n → Fin k → Fin b ↦
        (prefixBox n w ∩ Metric.closedBall y r).Nonempty) := Classical.decPred _
    (Finset.univ.filter (fun w : Fin n → Fin k → Fin b ↦
      (prefixBox n w ∩ Metric.closedBall y r).Nonempty)).card ≤ 4 ^ k := by
  classical
  intro dec
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hbn_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos hb_pos n
  let I : Fin k → Finset ℤ := fun j ↦
    Finset.Icc ⌈(y j - r) * (b : ℝ) ^ n - 1⌉ ⌊(y j + r) * (b : ℝ) ^ n⌋
  have hI_card : ∀ j : Fin k, (I j).card ≤ 4 := fun j ↦ by
    apply card_int_Icc_le_four
    have h2r : 2 * r * (b : ℝ) ^ n ≤ 2 := by
      calc 2 * r * (b : ℝ) ^ n ≤ 2 * ((b : ℝ) ^ n)⁻¹ * (b : ℝ) ^ n := by gcongr
        _ = 2 := by field_simp
    linarith
  let coordMap : (Fin n → Fin k → Fin b) → Fin k → ℤ := fun w j ↦
    (prefixNat (fun i : Fin n ↦ w i j) : ℤ)
  have hcoord_inj : Function.Injective coordMap := by
    intro w₁ w₂ heq
    ext i j
    have hj : (prefixNat (fun m : Fin n ↦ w₁ m j) : ℤ) =
        (prefixNat (fun m : Fin n ↦ w₂ m j) : ℤ) := congrFun heq j
    have hfun := prefixNat_inj (Int.natCast_inj.mp hj)
    exact congrArg Fin.val (congrFun hfun i)
  have hmap_mem : ∀ w : Fin n → Fin k → Fin b,
      (prefixBox n w ∩ Metric.closedBall y r).Nonempty → coordMap w ∈ Fintype.piFinset I := by
    intro w ⟨x, hx_box, hx_ball⟩
    rw [Fintype.mem_piFinset]
    intro j
    have hdist : |x j - y j| ≤ r := by
      rw [← Real.dist_eq]
      exact (dist_le_pi_dist x y j).trans (Metric.mem_closedBall.mp hx_ball)
    have hxj := hx_box j
    have heval := prefixEval_eq_prefixNat_div hb w j
    have h1 : (y j - r) * (b : ℝ) ^ n - 1 ≤ (coordMap w j : ℝ) := by
      have hlo : y j - r - ((b : ℝ) ^ n)⁻¹ ≤ prefixEval n w j := by
        linarith [(abs_le.mp hdist).1, hxj.2]
      have hmul := mul_le_mul_of_nonneg_right hlo hbn_pos.le
      rw [heval, div_mul_cancel₀ _ hbn_pos.ne'] at hmul
      dsimp only [coordMap]
      push_cast
      linarith [show ((b : ℝ) ^ n)⁻¹ * (b : ℝ) ^ n = 1 by field_simp]
    have h2 : (coordMap w j : ℝ) ≤ (y j + r) * (b : ℝ) ^ n := by
      have hhi : prefixEval n w j ≤ y j + r := by linarith [(abs_le.mp hdist).2, hxj.1]
      have hmul := mul_le_mul_of_nonneg_right hhi hbn_pos.le
      rw [heval, div_mul_cancel₀ _ hbn_pos.ne'] at hmul
      exact hmul
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr h1, Int.le_floor.mpr h2⟩
  let F := @Finset.filter _ (fun w : Fin n → Fin k → Fin b ↦
    (prefixBox n w ∩ Metric.closedBall y r).Nonempty) dec Finset.univ
  calc F.card = (F.image coordMap).card := (Finset.card_image_of_injective F hcoord_inj).symm
    _ ≤ (Fintype.piFinset I).card := Finset.card_le_card fun z hz ↦ by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        exact hmap_mem w (Finset.mem_filter.mp hw).2
    _ = ∏ j : Fin k, (I j).card := Fintype.card_piFinset I
    _ ≤ ∏ _j : Fin k, 4 := Finset.prod_le_prod fun j _ ↦ hI_card j
    _ = 4 ^ k := by simp

private lemma missingDigitMeasure_closedBall_le_prefix_sum {k b : ℕ} (P : Measure (Fin k → Fin b))
    [IsProbabilityMeasure P] (n : ℕ) (y : Fin k → ℝ) :
    let _ : DecidablePred (fun w : Fin n → Fin k → Fin b ↦
        (prefixBox n w ∩ Metric.closedBall y (((b : ℝ) ^ n)⁻¹)).Nonempty) := Classical.decPred _
    missingDigitMeasure P (Metric.closedBall y (((b : ℝ) ^ n)⁻¹)) ≤
      ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin k → Fin b ↦
        (prefixBox n w ∩ Metric.closedBall y (((b : ℝ) ^ n)⁻¹)).Nonempty),
        ∏ i : Fin n, P {w i} := by
  classical
  intro dec
  let F := @Finset.filter _ (fun w : Fin n → Fin k → Fin b ↦
    (prefixBox n w ∩ Metric.closedBall y (((b : ℝ) ^ n)⁻¹)).Nonempty) dec Finset.univ
  let cyl : (Fin n → Fin k → Fin b) → Set (ℕ → Fin k → Fin b) := fun w ↦
    PiNat.wordCylinder (List.ofFn w)
  have hpre : missingDigitEval k b ⁻¹' Metric.closedBall y (((b : ℝ) ^ n)⁻¹) ⊆
      ⋃ w ∈ F, cyl w := by
    intro ω hω
    let w : Fin n → Fin k → Fin b := fun i ↦ ω i
    have hmem_box : missingDigitEval k b ω ∈ prefixBox n w :=
      missingDigitEval_mem_prefixBox ω n
    refine Set.mem_iUnion₂.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w,
      ⟨missingDigitEval k b ω, hmem_box, hω⟩⟩, ?_⟩
    rw [PiNat.mem_wordCylinder_iff]
    intro i hi
    rw [List.length_ofFn] at hi
    rw [List.getElem_ofFn]
  have hmeas_cyl : ∀ w : Fin n → Fin k → Fin b,
      (Measure.infinitePi fun _ : ℕ ↦ P) (cyl w) = ∏ i : Fin n, P {w i} := fun w ↦ by
    dsimp only [cyl]
    rw [MeasureTheory.infinitePi_wordCylinder (fun _ : ℕ ↦ P) (List.ofFn w)]
    refine Finset.prod_bij (fun (i : Fin (List.ofFn w).length) _ ↦ ⟨i.1, by
        simpa [List.length_ofFn] using i.2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ a₂ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun b _ ↦ ⟨⟨b.1, by simp [List.length_ofFn]⟩, Finset.mem_univ _, rfl⟩)
      fun i _ ↦ by simp [List.getElem_ofFn]
  rw [missingDigitMeasure_def,
    Measure.map_apply (measurable_missingDigitEval k b) measurableSet_closedBall]
  calc (Measure.infinitePi fun _ : ℕ ↦ P)
        (missingDigitEval k b ⁻¹' Metric.closedBall y (((b : ℝ) ^ n)⁻¹))
      ≤ (Measure.infinitePi fun _ : ℕ ↦ P) (⋃ w ∈ F, cyl w) := measure_mono hpre
    _ ≤ ∑ w ∈ F, (Measure.infinitePi fun _ : ℕ ↦ P) (cyl w) := measure_biUnion_finset_le F cyl
    _ = ∑ w ∈ F, ∏ i : Fin n, P {w i} := Finset.sum_congr rfl fun w _ ↦ hmeas_cyl w

/-- Upper closed-ball bound for any missing-digit measure $\mu_{b,\mathbb{P}}$ in terms of the
maximum single-digit mass $p_{\max} = \max_{\mathbf{d}} \mathbb{P}(\{\mathbf{d}\})$:
for every $\mathbf{y} \in \mathbb{R}^k$ and $0 < r \le 1$,
$\mu_{b,\mathbb{P}}(\overline{B}(\mathbf{y}, r)) \le
4^k p_{\max}^{-1} r^{\log(1/p_{\max})/\log b}$. -/
theorem missingDigitMeasure_closedBall_le_maxProb {k b : ℕ} (hb : 2 ≤ b)
    (P : Measure (Fin k → Fin b)) [IsProbabilityMeasure P] (y : Fin k → ℝ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    let pmax : ℝ := Finset.univ.sup'
      ⟨fun _ ↦ ⟨0, by omega⟩, Finset.mem_univ _⟩ (fun d : Fin k → Fin b ↦ (P {d}).toReal)
    let smax : ℝ := -Real.log pmax / Real.log b
    missingDigitMeasure P (Metric.closedBall y r) ≤
      ENNReal.ofReal ((4 : ℝ) ^ k * pmax⁻¹ * r ^ smax) := by
  classical
  have : Nonempty (Fin k → Fin b) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  intro pmax smax
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < b := by positivity
  have hlogb_pos : 0 < Real.log b := Real.log_pos hb1
  have hpmax_pos : 0 < pmax := by
    by_contra hle
    push Not at hle
    have hall0 : ∀ d : Fin k → Fin b, P {d} = 0 := fun d ↦ by
      have hd_le : (P {d}).toReal ≤ pmax :=
        Finset.le_sup' (fun d ↦ (P {d}).toReal) (Finset.mem_univ d)
      have hto0 : (P {d}).toReal = 0 := le_antisymm (hd_le.trans hle) ENNReal.toReal_nonneg
      exact ((ENNReal.toReal_eq_zero_iff (P {d})).mp hto0).resolve_right (measure_ne_top P {d})
    have huniv0 : P Set.univ = 0 := by
      have heq : (Set.univ : Set (Fin k → Fin b)) = ⋃ d, {d} := by ext d; simp
      rw [heq]
      exact measure_iUnion_null hall0
    exact zero_ne_one (huniv0.symm.trans measure_univ)
  have hpmax_le1 : pmax ≤ 1 := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun d _ ↦ ?_
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using prob_le_one (μ := P) (s := {d}))
  have hsmax_nn : 0 ≤ smax :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos hpmax_pos.le hpmax_le1)) hlogb_pos.le
  let n : ℕ := ⌊-Real.log r / Real.log b⌋₊
  have hn_le : (n : ℝ) ≤ -Real.log r / Real.log b :=
    Nat.floor_le (div_nonneg (neg_nonneg.mpr (Real.log_nonpos hr0.le hr1)) hlogb_pos.le)
  have hlt_n_succ : -Real.log r / Real.log b < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr_le_bn : r ≤ ((b : ℝ) ^ n)⁻¹ := by
    rw [le_inv_comm₀ hr0 (pow_pos hb_pos n), ← Real.rpow_natCast]
    calc (b : ℝ) ^ (n : ℝ) = Real.exp ((n : ℝ) * Real.log b) := by
          rw [Real.rpow_def_of_pos hb_pos, mul_comm]
      _ ≤ Real.exp (-Real.log r) := Real.exp_le_exp.mpr ((le_div_iff₀ hlogb_pos).mp hn_le)
      _ = r⁻¹ := by rw [Real.exp_neg, Real.exp_log hr0]
  have hbn_succ_lt_r : ((b : ℝ) ^ (n + 1))⁻¹ < r := by
    rw [inv_lt_comm₀ (pow_pos hb_pos (n + 1)) hr0, ← Real.rpow_natCast]
    calc r⁻¹ = Real.exp (-Real.log r) := by rw [Real.exp_neg, Real.exp_log hr0]
      _ < Real.exp (((n + 1 : ℕ) : ℝ) * Real.log b) := by
          refine Real.exp_lt_exp.mpr ?_
          push_cast
          exact (div_lt_iff₀ hlogb_pos).mp hlt_n_succ
      _ = (b : ℝ) ^ ((n + 1 : ℕ) : ℝ) := by
          rw [Real.rpow_def_of_pos hb_pos, mul_comm]
  have hpmax_pow_succ : pmax ^ (n + 1) ≤ r ^ smax := by
    have h1 : pmax ^ (n + 1) = ((b : ℝ) ^ (n + 1))⁻¹ ^ smax := by
      rw [Real.inv_rpow (pow_pos hb_pos (n + 1)).le, Real.rpow_def_of_pos (pow_pos hb_pos (n + 1)),
        Real.log_pow]
      have hmul : ((n + 1 : ℕ) : ℝ) * Real.log b * smax =
          -Real.log (pmax ^ (n + 1)) := by
        dsimp only [smax]
        rw [Real.log_pow]; field_simp [hlogb_pos.ne']
      rw [hmul, Real.exp_neg, Real.exp_log (pow_pos hpmax_pos (n + 1)), inv_inv]
    rw [h1]
    exact Real.rpow_le_rpow (by positivity) hbn_succ_lt_r.le hsmax_nn
  have hpmax_n_le : pmax ^ n ≤ pmax⁻¹ * r ^ smax := by
    calc pmax ^ n = pmax⁻¹ * pmax ^ (n + 1) := by rw [pow_succ']; field_simp [hpmax_pos.ne']
      _ ≤ pmax⁻¹ * r ^ smax :=
          mul_le_mul_of_nonneg_left hpmax_pow_succ (inv_nonneg.mpr hpmax_pos.le)
  let F := Finset.univ.filter (fun w : Fin n → Fin k → Fin b ↦
    (prefixBox n w ∩ Metric.closedBall y (((b : ℝ) ^ n)⁻¹)).Nonempty)
  have hF_card : (F.card : ℝ) ≤ (4 : ℝ) ^ k := by
    have hnat := card_prefix_grid_inter_closedBall (by omega : 1 ≤ b) n y le_rfl
    have hcast : ((@Finset.filter _ (fun w : Fin n → Fin k → Fin b ↦
        (prefixBox n w ∩ Metric.closedBall y (((b : ℝ) ^ n)⁻¹)).Nonempty)
        (Classical.decPred _) Finset.univ).card : ℝ) ≤ (4 : ℝ) ^ k := by
      exact_mod_cast hnat
    convert hcast using 2
  have hprod_le : ∀ w : Fin n → Fin k → Fin b,
      (∏ i : Fin n, P {w i}) ≤ ENNReal.ofReal (pmax ^ n) := fun w ↦ by
    calc (∏ i : Fin n, P {w i})
        ≤ ∏ _i : Fin n, ENNReal.ofReal pmax := by
          refine Finset.prod_le_prod fun i _ ↦ ?_
          rw [← ENNReal.ofReal_toReal (measure_ne_top P {w i})]
          exact ENNReal.ofReal_le_ofReal
            (Finset.le_sup' (fun d ↦ (P {d}).toReal) (Finset.mem_univ (w i)))
      _ = ENNReal.ofReal (pmax ^ n) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_pow hpmax_pos.le]
  calc missingDigitMeasure P (Metric.closedBall y r)
      ≤ missingDigitMeasure P (Metric.closedBall y (((b : ℝ) ^ n)⁻¹)) :=
        measure_mono (Metric.closedBall_subset_closedBall hr_le_bn)
    _ ≤ ∑ w ∈ F, ∏ i : Fin n, P {w i} :=
        missingDigitMeasure_closedBall_le_prefix_sum P n y
    _ ≤ ∑ _w ∈ F, ENNReal.ofReal (pmax ^ n) := Finset.sum_le_sum fun w _ ↦ hprod_le w
    _ = ENNReal.ofReal ((F.card : ℝ) * pmax ^ n) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((4 : ℝ) ^ k * (pmax⁻¹ * r ^ smax)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        exact mul_le_mul hF_card hpmax_n_le (pow_nonneg hpmax_pos.le n) (by positivity)
    _ = ENNReal.ofReal ((4 : ℝ) ^ k * pmax⁻¹ * r ^ smax) := by ring_nf

/-- **Ball upper bound `\eqref{MeasureUpper}` for Cantor–Lebesgue measures**: for $b \ge 2$ and
nonempty $\mathcal{D} \subseteq \{0,\dots,b-1\}^k$, every closed ball (and hence every open ball)
satisfies $\mu_{b,\mathcal{D}}(\overline{B}(\mathbf{y}, r)) \le 4^k (\#\mathcal{D}) r^s$ for all
$\mathbf{y} \in \mathbb{R}^k$ and $0 < r \le 1$, where $s = \log(\#\mathcal{D}) / \log b$. -/
theorem cantorLebesgueMeasure_closedBall_le {k b : ℕ} (hb : 2 ≤ b)
    {D : Finset (Fin k → Fin b)} (hD : D.Nonempty) (y : Fin k → ℝ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    cantorLebesgueMeasure D (Metric.closedBall y r) ≤
      ENNReal.ofReal ((4 : ℝ) ^ k * (D.card : ℝ) * r ^ missingDigitDim b D) := by
  let P : Measure (Fin k → Fin b) := uniformDigitMeasure D
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_uniformDigitMeasure hD
  have hbound := missingDigitMeasure_closedBall_le_maxProb hb P y hr0 hr1
  have hpmax_eq : Finset.univ.sup' ⟨fun _ ↦ ⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun d : Fin k → Fin b ↦ (P {d}).toReal) = (D.card : ℝ)⁻¹ := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun d _ ↦ ?_
      classical
      dsimp only [P]
      rw [uniformDigitMeasure_singleton D d]
      split_ifs with hd
      · simp
      · simp
    · obtain ⟨d₀, hd₀⟩ := hD
      have hmem : (P {d₀}).toReal ≤
          Finset.univ.sup' ⟨fun _ ↦ ⟨0, by omega⟩, Finset.mem_univ _⟩
            (fun d : Fin k → Fin b ↦ (P {d}).toReal) :=
        Finset.le_sup' (fun d ↦ (P {d}).toReal) (Finset.mem_univ d₀)
      classical
      dsimp only [P] at hmem
      rw [uniformDigitMeasure_singleton D d₀, ite_eq_left_iff.mpr (fun hnot ↦ absurd hd₀ hnot)]
        at hmem
      simpa using hmem
  have hs_eq : -Real.log ((D.card : ℝ)⁻¹) / Real.log b = missingDigitDim b D := by
    rw [Real.log_inv, neg_neg, missingDigitDim_def]
  dsimp only at hbound
  rw [hpmax_eq, inv_inv, hs_eq] at hbound
  simpa [cantorLebesgueMeasure_def] using hbound

/-- Open-ball form of `cantorLebesgueMeasure_closedBall_le`:
$\mu_{b,\mathcal{D}}(B_r(\mathbf{y})) \le 4^k (\#\mathcal{D}) r^s$ for all
$\mathbf{y} \in \mathbb{R}^k$ and $0 < r \le 1$. -/
theorem cantorLebesgueMeasure_ball_le {k b : ℕ} (hb : 2 ≤ b)
    {D : Finset (Fin k → Fin b)} (hD : D.Nonempty) (y : Fin k → ℝ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    cantorLebesgueMeasure D (Metric.ball y r) ≤
      ENNReal.ofReal ((4 : ℝ) ^ k * (D.card : ℝ) * r ^ missingDigitDim b D) :=
  (measure_mono Metric.ball_subset_closedBall).trans
    (cantorLebesgueMeasure_closedBall_le hb hD y hr0 hr1)

/-- Lower ball bound on the support: for $\mathbf{y} \in \mathcal{K}_{b,\mathcal{D}}$ and
$0 < r \le 1$, $\mu_{b,\mathcal{D}}(\mathcal{K}_{b,\mathcal{D}} \cap B_r(\mathbf{y})) \ge
(\#\mathcal{D})^{-1} r^s$, where $s = \log(\#\mathcal{D}) / \log b$. -/
theorem le_cantorLebesgueMeasure_ball {k b : ℕ} (hb : 2 ≤ b)
    {D : Finset (Fin k → Fin b)} (hD : D.Nonempty) {y : Fin k → ℝ}
    (hy : y ∈ missingDigitFractal D) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ENNReal.ofReal ((D.card : ℝ)⁻¹ * r ^ missingDigitDim b D) ≤
      cantorLebesgueMeasure D (missingDigitFractal D ∩ Metric.ball y r) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < b := by positivity
  have hlogb_pos : 0 < Real.log b := Real.log_pos hb1
  have hD_pos : (0 : ℝ) < D.card := by exact_mod_cast hD.card_pos
  have hs_nn : 0 ≤ missingDigitDim b D := missingDigitDim_nonneg hb hD
  obtain ⟨ω₀, hω₀, rfl⟩ := mem_missingDigitFractal.mp hy
  let n : ℕ := ⌊-Real.log r / Real.log b⌋₊ + 1
  have hlt_n : -Real.log r / Real.log b < (n : ℝ) := by
    dsimp only [n]
    push_cast
    exact Nat.lt_floor_add_one _
  have hn_pred_le : ((n - 1 : ℕ) : ℝ) ≤ -Real.log r / Real.log b := by
    dsimp only [n]
    simp only [Nat.add_sub_cancel]
    exact Nat.floor_le (div_nonneg (neg_nonneg.mpr (Real.log_nonpos hr0.le hr1)) hlogb_pos.le)
  have hbn_lt_r : ((b : ℝ) ^ n)⁻¹ < r := by
    rw [inv_lt_comm₀ (pow_pos hb_pos n) hr0, ← Real.rpow_natCast]
    calc r⁻¹ = Real.exp (-Real.log r) := by rw [Real.exp_neg, Real.exp_log hr0]
      _ < Real.exp ((n : ℝ) * Real.log b) := Real.exp_lt_exp.mpr ((div_lt_iff₀ hlogb_pos).mp hlt_n)
      _ = (b : ℝ) ^ (n : ℝ) := by rw [Real.rpow_def_of_pos hb_pos, mul_comm]
  have hr_le_bn_pred : r ≤ ((b : ℝ) ^ (n - 1))⁻¹ := by
    rw [le_inv_comm₀ hr0 (pow_pos hb_pos (n - 1)), ← Real.rpow_natCast]
    calc (b : ℝ) ^ ((n - 1 : ℕ) : ℝ) = Real.exp (((n - 1 : ℕ) : ℝ) * Real.log b) := by
          rw [Real.rpow_def_of_pos hb_pos, mul_comm]
      _ ≤ Real.exp (-Real.log r) := Real.exp_le_exp.mpr ((le_div_iff₀ hlogb_pos).mp hn_pred_le)
      _ = r⁻¹ := by rw [Real.exp_neg, Real.exp_log hr0]
  have hdim_bound : (D.card : ℝ)⁻¹ * r ^ missingDigitDim b D ≤ ((D.card : ℝ) ^ n)⁻¹ := by
    have hpow_pred : ((D.card : ℝ) ^ (n - 1))⁻¹ = ((b : ℝ) ^ (n - 1))⁻¹ ^ missingDigitDim b D :=
      (inv_pow_rpow_missingDigitDim hb hD (n - 1)).symm
    have hpred_ge : r ^ missingDigitDim b D ≤ ((D.card : ℝ) ^ (n - 1))⁻¹ := by
      rw [hpow_pred]
      exact Real.rpow_le_rpow hr0.le hr_le_bn_pred hs_nn
    have hn1 : n = (n - 1) + 1 := by dsimp only [n]; omega
    calc (D.card : ℝ)⁻¹ * r ^ missingDigitDim b D
        ≤ (D.card : ℝ)⁻¹ * ((D.card : ℝ) ^ (n - 1))⁻¹ := by gcongr
      _ = ((D.card : ℝ) ^ n)⁻¹ := by
          conv_rhs => rw [hn1, pow_succ, mul_inv_rev]
  let P : Measure (Fin k → Fin b) := uniformDigitMeasure D
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_uniformDigitMeasure hD
  let w : List (Fin k → Fin b) := List.ofFn fun i : Fin n ↦ ω₀ i.1
  let good : Set (ℕ → Fin k → Fin b) := {ω | ∀ m, ω m ∈ D}
  let A : Set (ℕ → Fin k → Fin b) := PiNat.wordCylinder w ∩ good
  have hcyl_sub : A ⊆ missingDigitEval k b ⁻¹'
      (missingDigitFractal D ∩ Metric.ball (missingDigitEval k b ω₀) r) := by
    intro ω ⟨hω_cyl, hω_good⟩
    refine ⟨mem_missingDigitFractal.mpr ⟨ω, hω_good, rfl⟩, ?_⟩
    rw [Metric.mem_ball]
    have hagree : ∀ m < n, ω m = ω₀ m := fun m hm ↦ by
      have hm_lt : m < w.length := by rw [List.length_ofFn]; exact hm
      have hmem := (PiNat.mem_wordCylinder_iff.mp hω_cyl) m hm_lt
      have hget : w[m]'hm_lt = ω₀ m := by
        dsimp only [w]
        rw [List.getElem_ofFn]
      exact hmem.trans hget
    exact (dist_missingDigitEval_le_of_eq_lt hagree).trans_lt hbn_lt_r
  have hnull_compl : (Measure.infinitePi fun _ : ℕ ↦ P) goodᶜ = 0 := by
    have heq : good = {ω : ℕ → Fin k → Fin b |
        ∀ m, ω m ∈ Finset.univ.filter fun d ↦ P {d} ≠ 0} := by
      ext ω
      simp [good, P]
    rw [heq]
    exact infinitePi_compl_positiveDigits_eq_zero P
  have hmeas_cyl :
      (Measure.infinitePi fun _ : ℕ ↦ P) A = ENNReal.ofReal (((D.card : ℝ) ^ n)⁻¹) := by
    have hdiff : (Measure.infinitePi fun _ : ℕ ↦ P) (PiNat.wordCylinder w) =
        (Measure.infinitePi fun _ : ℕ ↦ P) A := by
      refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
      calc (Measure.infinitePi fun _ : ℕ ↦ P) (PiNat.wordCylinder w)
          ≤ (Measure.infinitePi fun _ : ℕ ↦ P) A +
              (Measure.infinitePi fun _ : ℕ ↦ P) goodᶜ := by
            have hsub : PiNat.wordCylinder w ⊆ A ∪ goodᶜ := fun ω hω ↦ by
              by_cases hg : ω ∈ good
              · exact Or.inl ⟨hω, hg⟩
              · exact Or.inr hg
            exact (measure_mono hsub).trans (measure_union_le A goodᶜ)
        _ = (Measure.infinitePi fun _ : ℕ ↦ P) A := by rw [hnull_compl, add_zero]
    rw [← hdiff, MeasureTheory.infinitePi_wordCylinder (fun _ : ℕ ↦ P) w]
    have hw_len : w.length = n := List.length_ofFn
    have hterm : ∀ i : Fin w.length, P {w[i.1]'i.2} = (D.card : ℝ≥0∞)⁻¹ := fun i ↦ by
      classical
      have hwi : w[i.1]'i.2 = ω₀ i.1 := by
        dsimp only [w]
        rw [List.getElem_ofFn]
      rw [hwi]
      dsimp only [P]
      rw [uniformDigitMeasure_singleton D (ω₀ i.1),
        ite_eq_left_iff.mpr (fun hnot ↦ absurd (hω₀ i.1) hnot)]
    calc ∏ i : Fin w.length, P {w[i.1]'i.2}
        = ∏ _i : Fin w.length, (D.card : ℝ≥0∞)⁻¹ := Finset.prod_congr rfl fun i _ ↦ hterm i
      _ = ((D.card : ℝ≥0∞)⁻¹) ^ n := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hw_len]
      _ = ENNReal.ofReal ((D.card : ℝ)⁻¹ ^ n) := by
          rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos hD_pos,
            ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal (((D.card : ℝ) ^ n)⁻¹) := by rw [inv_pow]
  have hmeas_target : MeasurableSet
      (missingDigitFractal D ∩ Metric.ball (missingDigitEval k b ω₀) r) :=
    (isClosed_missingDigitFractal D).measurableSet.inter measurableSet_ball
  calc ENNReal.ofReal ((D.card : ℝ)⁻¹ * r ^ missingDigitDim b D)
      ≤ ENNReal.ofReal (((D.card : ℝ) ^ n)⁻¹) := ENNReal.ofReal_le_ofReal hdim_bound
    _ = (Measure.infinitePi fun _ : ℕ ↦ P) A := hmeas_cyl.symm
    _ ≤ (Measure.infinitePi fun _ : ℕ ↦ P)
          (missingDigitEval k b ⁻¹'
            (missingDigitFractal D ∩ Metric.ball (missingDigitEval k b ω₀) r)) :=
        measure_mono hcyl_sub
    _ = cantorLebesgueMeasure D
          (missingDigitFractal D ∩ Metric.ball (missingDigitEval k b ω₀) r) := by
        rw [cantorLebesgueMeasure_def, missingDigitMeasure_def,
          Measure.map_apply (measurable_missingDigitEval k b) hmeas_target]

/-- **Ahlfors $s$-regularity of Cantor–Lebesgue measure**: for $b \ge 2$ and nonempty
$\mathcal{D} \subseteq \{0,\dots,b-1\}^k$, $\mu_{b,\mathcal{D}}$ is Ahlfors
$(s, (\#\mathcal{D})^{-1}, 4^k \#\mathcal{D})$-regular on $\mathcal{K}_{b,\mathcal{D}}$ up to
scale $R_0 = 1$, where $s = \log(\#\mathcal{D}) / \log b$. -/
theorem isAhlforsRegularUpTo_cantorLebesgueMeasure {k b : ℕ} (hb : 2 ≤ b)
    {D : Finset (Fin k → Fin b)} (hD : D.Nonempty) :
    MeasureTheory.IsAhlforsRegularUpTo (cantorLebesgueMeasure D) (missingDigitDim b D)
      (D.card : ℝ)⁻¹ ((4 : ℝ) ^ k * D.card) 1 (missingDigitFractal D) := by
  have hD_pos : (0 : ℝ) < D.card := by exact_mod_cast hD.card_pos
  refine ⟨missingDigitDim_nonneg hb hD, inv_pos.mpr hD_pos, by positivity, zero_lt_one, ?_⟩
  intro x hx r hr0 hr1
  have hr_lt1 : r < 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp (ENNReal.ofReal_one ▸ hr1)
  have hlow := (le_cantorLebesgueMeasure_ball hb hD hx hr0 hr_lt1.le).trans
    (measure_mono (Set.inter_subset_inter_right _ Metric.ball_subset_closedBall))
  have hup := (measure_mono (Set.inter_subset_right (s := missingDigitFractal D))).trans
    (cantorLebesgueMeasure_closedBall_le hb hD x hr0 hr_lt1.le)
  exact ⟨hlow, hup⟩

/-- **Hausdorff dimension of missing-digit fractals (`\eqref{HausdorffMissing}`)**: for $b \ge 2$
and nonempty $\mathcal{D} \subseteq \{0,\dots,b-1\}^k$,
$\dim_{\mathrm{H}}(\mathcal{K}_{b,\mathcal{D}}) = \frac{\log \#\mathcal{D}}{\log b}$. -/
theorem dimH_missingDigitFractal {k b : ℕ} (hb : 2 ≤ b) {D : Finset (Fin k → Fin b)}
    (hD : D.Nonempty) :
    dimH (missingDigitFractal D) = ENNReal.ofReal (missingDigitDim b D) := by
  let _ : IsProbabilityMeasure (cantorLebesgueMeasure D) :=
    isProbabilityMeasure_cantorLebesgueMeasure hD
  exact (isAhlforsRegularUpTo_cantorLebesgueMeasure hb hD).dimH_eq
    (missingDigitFractal_nonempty hD) (measure_ne_top _ _)

/-- **Counterexample to `\eqref{MeasureUpper}` for non-uniform missing-digit measures**:
in dimension $k = 1$, base $b = 3$, with $\mathbb{P}(0) = 3/4$ and $\mathbb{P}(2) = 1/4$,
$\mu_{3,\mathbb{P}}$ is a proper missing-digit measure with support $\mathcal{K}_{3,\{0,2\}}$
of Hausdorff dimension $s = \log 2 / \log 3$, yet for every $C > 0$ there exists $r \in (0, 1]$
such that $\mu_{3,\mathbb{P}}(B_r(0)) > C r^s$. -/
theorem not_missingDigitMeasure_ball_le_dimH_support :
    ∃ (P : Measure (Fin 1 → Fin 3)),
      IsProbabilityMeasure P ∧
      IsProperMissingDigitMeasure (missingDigitMeasure P) ∧
      dimH (missingDigitMeasure P).support =
        ENNReal.ofReal (Real.log 2 / Real.log 3) ∧
      ∀ C > (0 : ℝ), ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
        ENNReal.ofReal (C * r ^ (Real.log 2 / Real.log 3)) <
          missingDigitMeasure P (Metric.ball 0 r) := by
  let d0 : Fin 1 → Fin 3 := ![0]
  let d2 : Fin 1 → Fin 3 := ![2]
  have hd02 : d0 ≠ d2 := by decide
  let P : Measure (Fin 1 → Fin 3) :=
    ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac d0 + ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac d2
  have hP_univ : P Set.univ = 1 := by
    simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hP : IsProbabilityMeasure P := ⟨hP_univ⟩
  have hPd0 : P {d0} = ENNReal.ofReal (3 / 4 : ℝ) := by
    simp [P, d0, d2, Measure.dirac_apply' _ (measurableSet_singleton d0), hd02.symm]
  have hPd2 : P {d2} = ENNReal.ofReal (1 / 4 : ℝ) := by
    simp [P, d0, d2, Measure.dirac_apply' _ (measurableSet_singleton d2), hd02]
  have hsupp_digits :
      (Finset.univ.filter fun d : Fin 1 → Fin 3 ↦ P {d} ≠ 0) = middleThirdDigits := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, middleThirdDigits, Finset.mem_insert,
      Finset.mem_singleton]
    have hd_cases : d = d0 ∨ d = ![1] ∨ d = d2 := by
      have hv : d 0 = 0 ∨ d 0 = 1 ∨ d 0 = 2 := by
        have hlt := (d 0).is_lt
        have hval : (d 0).val = 0 ∨ (d 0).val = 1 ∨ (d 0).val = 2 := by omega
        rcases hval with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      rcases hv with h | h | h
      · exact Or.inl (funext fun i ↦ by fin_cases i; exact h)
      · exact Or.inr (Or.inl (funext fun i ↦ by fin_cases i; exact h))
      · exact Or.inr (Or.inr (funext fun i ↦ by fin_cases i; exact h))
    rcases hd_cases with rfl | rfl | rfl
    · simp only [hPd0, ne_eq, ENNReal.ofReal_eq_zero]
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ by norm_num⟩
    · have hP1 : P {![1]} = 0 := by
        have h10 : (![1] : Fin 1 → Fin 3) ≠ d0 := by decide
        have h12 : (![1] : Fin 1 → Fin 3) ≠ d2 := by decide
        simp [P, Measure.dirac_apply' _ (measurableSet_singleton _), h10.symm, h12.symm]
      have hne0 : (![1] : Fin 1 → Fin 3) ≠ ![0] := by decide
      have hne2 : (![1] : Fin 1 → Fin 3) ≠ ![2] := by decide
      simp [hP1, hne0, hne2]
    · simp only [hPd2, ne_eq, ENNReal.ofReal_eq_zero]
      exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ by norm_num⟩
  have hsupp_eq : (missingDigitMeasure P).support = middleThirdCantorSet := by
    rw [support_missingDigitMeasure P, hsupp_digits, middleThirdCantorSet]
  have hproper : IsProperMissingDigitMeasure (missingDigitMeasure P) := by
    rw [isProperMissingDigitMeasure_def, hsupp_eq]
    exact ⟨(isMissingDigitMeasure_def _).mpr ⟨3, by omega, P, hP, rfl⟩,
      isProperMissingDigitFractal_middleThirdCantorSet⟩
  have hdim : dimH (missingDigitMeasure P).support =
      ENNReal.ofReal (Real.log 2 / Real.log 3) := by
    have hne : middleThirdDigits.Nonempty := ⟨d0, by simp [middleThirdDigits, d0]⟩
    rw [hsupp_eq, middleThirdCantorSet, dimH_missingDigitFractal (by omega) hne,
      missingDigitDim_def, card_middleThirdDigits]
    norm_num
  refine ⟨P, hP, hproper, hdim, fun C hC ↦ ?_⟩
  let s : ℝ := Real.log 2 / Real.log 3
  have hs_eq : (3 : ℝ)⁻¹ ^ s = 2⁻¹ := by
    have := inv_pow_rpow_missingDigitDim (k := 1) (b := 3) (by omega)
      (D := middleThirdDigits) ⟨d0, by simp [middleThirdDigits, d0]⟩ 1
    simpa [missingDigitDim_def, s] using this
  have htend : Filter.Tendsto (fun n : ℕ ↦ C * ((2 : ℝ) / 3) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (2 : ℝ) / 3 < 1)).const_mul C
  obtain ⟨n, hn⟩ := ((tendsto_order.mp htend).2 (2⁻¹ : ℝ) (by norm_num)).exists
  let r : ℝ := (3 : ℝ)⁻¹ ^ n
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hr_pow : r ^ s = (2 : ℝ)⁻¹ ^ n := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
      Real.rpow_mul (by positivity), Real.rpow_natCast, hs_eq]
  have hcyl_sub : PiNat.wordCylinder (List.replicate (n + 1) d0) ⊆
      missingDigitEval 1 3 ⁻¹' Metric.ball 0 r := by
    intro ω hω
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    have hagree : ∀ m < n + 1, ω m = (0 : ℕ → Fin 1 → Fin 3) m := fun m hm ↦ by
      have hm_lt : m < (List.replicate (n + 1) d0).length := by simp [hm]
      have hmem := (PiNat.mem_wordCylinder_iff.mp hω) m hm_lt
      have hget : (List.replicate (n + 1) d0)[m]'hm_lt = d0 := List.getElem_replicate hm_lt
      have h0 : d0 = (0 : ℕ → Fin 1 → Fin 3) m := by
        ext i; fin_cases i; rfl
      exact hmem.trans (hget.trans h0)
    have hdist : dist (missingDigitEval 1 3 ω) 0 ≤ ((3 : ℝ) ^ (n + 1))⁻¹ := by
      have h0 : missingDigitEval 1 3 (0 : ℕ → Fin 1 → Fin 3) = 0 :=
        missingDigitEval_zero 1 3
      rw [← h0]
      exact dist_missingDigitEval_le_of_eq_lt hagree
    have hlt_r : ((3 : ℝ) ^ (n + 1))⁻¹ < r := by
      dsimp only [r]
      rw [← inv_pow]
      exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self n)
    simpa [dist_zero_right] using hdist.trans_lt hlt_r
  have hmass : missingDigitMeasure P (Metric.ball 0 r) ≥
      ENNReal.ofReal ((3 / 4 : ℝ) ^ (n + 1)) := by
    rw [missingDigitMeasure_def,
      Measure.map_apply (measurable_missingDigitEval 1 3) measurableSet_ball]
    refine le_trans ?_ (measure_mono hcyl_sub)
    rw [MeasureTheory.infinitePi_wordCylinder (fun _ : ℕ ↦ P) (List.replicate (n + 1) d0)]
    have hterm : ∀ i : Fin (List.replicate (n + 1) d0).length,
        P {(List.replicate (n + 1) d0)[i.1]'i.2} = ENNReal.ofReal (3 / 4 : ℝ) := fun i ↦ by
      simp [hPd0]
    have hprod_eq : ∏ i : Fin (List.replicate (n + 1) d0).length,
        P {(List.replicate (n + 1) d0)[i.1]'i.2} =
        ∏ _i : Fin (List.replicate (n + 1) d0).length, ENNReal.ofReal (3 / 4 : ℝ) :=
      Finset.prod_congr rfl fun i _ ↦ hterm i
    rw [hprod_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin, List.length_replicate,
      ← ENNReal.ofReal_pow (by norm_num)]
  have hstrict : C * r ^ s < (3 / 4 : ℝ) ^ (n + 1) := by
    rw [hr_pow]
    have h4pow : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have h3n : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
    have hratio : C * ((2 : ℝ) / 3) ^ n < 3 / 4 := hn.trans (by norm_num)
    calc C * ((2 : ℝ)⁻¹) ^ n
        = C * ((2 : ℝ) / 3) ^ n * ((3 : ℝ) ^ n / (4 : ℝ) ^ n) := by
            rw [inv_pow, div_pow, h4pow]; field_simp
      _ < (3 / 4 : ℝ) * ((3 : ℝ) ^ n / (4 : ℝ) ^ n) :=
            mul_lt_mul_of_pos_right hratio (by positivity)
      _ = (3 / 4 : ℝ) ^ (n + 1) := by
            rw [pow_succ', div_pow]
  refine ⟨r, hr0, hr1, ?_⟩
  exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hstrict).trans_le hmass

end Papers.arxiv_2412_12070
