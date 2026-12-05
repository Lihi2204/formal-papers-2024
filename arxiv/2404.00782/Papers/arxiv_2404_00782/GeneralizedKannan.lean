module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ovidiu Popescu, Cristina Maria Păcurar,
   "Fixed point theorem for generalized Chatterjea type mappings", arXiv:2404.00782v1,
   https://arxiv.org/abs/2404.00782v1, DOI: https://doi.org/10.1007/s10474-024-01455-6. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.ClassicalContraction
public import PaperLib.Topology.FixedPoint.TrianglePerimeter

import PaperLib.Topology.FixedPoint.Maia
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Petrov–Bisht Generalized Kannan Three-Point Contractions

Formalization of Petrov and Bisht's (2023) generalized Kannan three-point contractions on
pseudometric and complete metric spaces (`arXiv:2308.05419`, cited in Section 1 of Ovidiu Popescu
and Cristina Maria Păcurar, *Fixed point theorem for generalized Chatterjea type mappings*,
`arXiv:2404.00782v1`), including punctured subsequence extraction for sequences without short
repetitions, equivalence between fixed-point existence and prime-period-two exclusion for
triangle-perimeter contractions, two-step Cauchy orbit envelopes, fixed-point existence with sharp
cardinality bound $|\mathrm{Fix}(T)| \le 2$, and concrete Euclidean witnesses demonstrating
discontinuity, mutual independence from classical Kannan contractions, and necessity of excluding
prime period two.

## Main declarations

- `Papers.arxiv_2404_00782.nonempty_of_three_le_enatCard`,
  `Papers.arxiv_2404_00782.forall_apply_apply_ne_iff_minimalPeriod_ne_two`,
  `Papers.arxiv_2404_00782.exists_ge_ne_ne_of_triple_ne`,
  `Papers.arxiv_2404_00782.exists_strictMono_ne_ne_of_triple_ne`,
  `Papers.arxiv_2404_00782.minimalPeriod_ne_two_of_isTrianglePerimeterContractionWith_isFixedPt`,
  `Papers.arxiv_2404_00782.minimalPeriod_ne_two_of_isTrianglePerimeterContraction_isFixedPt`,
  `Papers.arxiv_2404_00782.exists_isFixedPt_iff_of_isTrianglePerimeterContractionWith`,
  `Papers.arxiv_2404_00782.exists_isFixedPt_iff_of_isTrianglePerimeterContraction`: punctured
  subsequence extraction and fixed-point exclusion of prime period $2$.
- `Papers.arxiv_2404_00782.kannanTripleSum`, `Papers.arxiv_2404_00782.IsGeneralizedKannanWith`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannan`,
  `Papers.arxiv_2404_00782.isGeneralizedKannanWith_iff_dist`,
  `Papers.arxiv_2404_00782.isGeneralizedKannanWith_of_isKannanContraction`,
  `Papers.arxiv_2404_00782.isGeneralizedKannan_of_isKannanContraction`: three-point displacement
  sum, generalized Kannan predicates, and bridge from Kannan contractions ($a < 1/3$).
- `Papers.arxiv_2404_00782.IsGeneralizedKannanWith.dist_iterate_add_two_le`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannanWith.stepEnvelope_succ_le`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannanWith.cauchySeq_iterate_of_not_isFixedPt`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannanWith.isFixedPt_of_tendsto_iterate`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannanWith.exists_isFixedPt_tendsto_iterate`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannanWith.exists_isFixedPt`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannanWith.encard_fixedPoints_le_two`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannanWith.ncard_fixedPoints_le_two`: Petrov–Bisht
  fixed-point theorem.
- `Papers.arxiv_2404_00782.genKannanDiscontinuousMap`,
  `Papers.arxiv_2404_00782.kannanNotGenKannanMap`, `Papers.arxiv_2404_00782.ThreePointReal`,
  `Papers.arxiv_2404_00782.zeroThreePoint`, `Papers.arxiv_2404_00782.oneThreePoint`,
  `Papers.arxiv_2404_00782.tenThreePoint`,
  `Papers.arxiv_2404_00782.threePointGenKannanTwoFixedMap`,
  `Papers.arxiv_2404_00782.threePointPeriodTwoMap`: concrete witnesses on $\mathbb{R}$ and
  $\{0, 1, 10\} \subset \mathbb{R}$.

## Source correspondence

- Paper source: `Chatterjea.tex` (`arXiv:2404.00782v1`)
- Section 1, Theorem 1.1 period-$2$ equivalence and punctured orbit extraction (lines 98–100):
  `Papers.arxiv_2404_00782.nonempty_of_three_le_enatCard`,
  `Papers.arxiv_2404_00782.forall_apply_apply_ne_iff_minimalPeriod_ne_two`,
  `Papers.arxiv_2404_00782.exists_ge_ne_ne_of_triple_ne`,
  `Papers.arxiv_2404_00782.exists_strictMono_ne_ne_of_triple_ne`,
  `Papers.arxiv_2404_00782.minimalPeriod_ne_two_of_isTrianglePerimeterContractionWith_isFixedPt`,
  `Papers.arxiv_2404_00782.minimalPeriod_ne_two_of_isTrianglePerimeterContraction_isFixedPt`,
  `Papers.arxiv_2404_00782.exists_isFixedPt_iff_of_isTrianglePerimeterContractionWith`,
  `Papers.arxiv_2404_00782.exists_isFixedPt_iff_of_isTrianglePerimeterContraction`
- Section 1, Definition 1.2 intended Petrov–Bisht predicate (lines 102–108, `arXiv:2308.05419`):
  `Papers.arxiv_2404_00782.kannanTripleSum`, `Papers.arxiv_2404_00782.kannanTripleSum_def`,
  `Papers.arxiv_2404_00782.kannanTripleSum_nonneg`,
  `Papers.arxiv_2404_00782.kannanTripleSum_comm_left`,
  `Papers.arxiv_2404_00782.kannanTripleSum_comm_right`,
  `Papers.arxiv_2404_00782.kannanTripleSum_comm_outer`,
  `Papers.arxiv_2404_00782.kannanTripleSum_rotate`,
  `Papers.arxiv_2404_00782.kannanTripleSum_of_isFixedPt_triple`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannanWith`,
  `Papers.arxiv_2404_00782.isGeneralizedKannanWith_iff`,
  `Papers.arxiv_2404_00782.isGeneralizedKannanWith_iff_dist`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannan`, `Papers.arxiv_2404_00782.isGeneralizedKannan_iff`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannanWith.lambda_nonneg`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannanWith.lambda_lt_two_thirds`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannanWith.bound`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannanWith.isGeneralizedKannan`,
  `Papers.arxiv_2404_00782.isGeneralizedKannanWith_of_isKannanContraction`,
  `Papers.arxiv_2404_00782.isGeneralizedKannan_of_isKannanContraction`
- Section 1, Theorem 1.2 (lines 112–119, Petrov–Bisht fixed-point theorem):
  `Papers.arxiv_2404_00782.IsGeneralizedKannanWith.dist_iterate_add_two_le`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannanWith.stepEnvelope_succ_le`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannanWith.cauchySeq_iterate_of_not_isFixedPt`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannanWith.isFixedPt_of_tendsto_iterate`,
  `IsGeneralizedKannanWith.isFixedPt_of_tendsto_iterate_of_minimalPeriod_ne_two`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannanWith.exists_isFixedPt_tendsto_iterate`,
  `IsGeneralizedKannanWith.exists_isFixedPt_tendsto_iterate_of_minimalPeriod_ne_two`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannanWith.exists_isFixedPt`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannanWith.exists_isFixedPt_of_minimalPeriod_ne_two`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannanWith.eq_or_eq_or_eq_of_isFixedPt`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannanWith.encard_fixedPoints_le_two`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannanWith.finite_fixedPoints`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannanWith.ncard_fixedPoints_le_two`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannan.isFixedPt_of_tendsto_iterate`,
  `IsGeneralizedKannan.isFixedPt_of_tendsto_iterate_of_minimalPeriod_ne_two`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannan.exists_isFixedPt_tendsto_iterate`,
  `IsGeneralizedKannan.exists_isFixedPt_tendsto_iterate_of_minimalPeriod_ne_two`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannan.exists_isFixedPt`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannan.exists_isFixedPt_of_minimalPeriod_ne_two`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannan.eq_or_eq_or_eq_of_isFixedPt`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannan.encard_fixedPoints_le_two`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannan.finite_fixedPoints`,
  `Papers.arxiv_2404_00782.IsGeneralizedKannan.ncard_fixedPoints_le_two`
- Section 1, line 110 remarks on discontinuity and independence (`arXiv:2308.05419`):
  `Papers.arxiv_2404_00782.genKannanDiscontinuousMap`,
  `Papers.arxiv_2404_00782.genKannanDiscontinuousMap_def`,
  `Papers.arxiv_2404_00782.genKannanDiscontinuousMap_apply`,
  `Papers.arxiv_2404_00782.isGeneralizedKannanWith_genKannanDiscontinuousMap`,
  `Papers.arxiv_2404_00782.isGeneralizedKannan_genKannanDiscontinuousMap`,
  `Papers.arxiv_2404_00782.not_continuous_genKannanDiscontinuousMap`,
  `Papers.arxiv_2404_00782.not_isTrianglePerimeterContraction_genKannanDiscontinuousMap`,
  `Papers.arxiv_2404_00782.kannanNotGenKannanMap`,
  `Papers.arxiv_2404_00782.kannanNotGenKannanMap_def`,
  `Papers.arxiv_2404_00782.kannanNotGenKannanMap_apply`,
  `Papers.arxiv_2404_00782.isKannanContraction_kannanNotGenKannanMap`,
  `Papers.arxiv_2404_00782.not_isGeneralizedKannanWith_kannanNotGenKannanMap`,
  `Papers.arxiv_2404_00782.not_isGeneralizedKannan_kannanNotGenKannanMap`,
  `Papers.arxiv_2404_00782.ThreePointRealSet`, `Papers.arxiv_2404_00782.threePointRealSet_def`,
  `Papers.arxiv_2404_00782.mem_threePointRealSet_iff`,
  `Papers.arxiv_2404_00782.isClosed_threePointRealSet`, `Papers.arxiv_2404_00782.ThreePointReal`,
  `Papers.arxiv_2404_00782.zeroThreePoint`, `Papers.arxiv_2404_00782.zeroThreePoint_def`,
  `Papers.arxiv_2404_00782.coe_zeroThreePoint`, `Papers.arxiv_2404_00782.oneThreePoint`,
  `Papers.arxiv_2404_00782.oneThreePoint_def`, `Papers.arxiv_2404_00782.coe_oneThreePoint`,
  `Papers.arxiv_2404_00782.tenThreePoint`, `Papers.arxiv_2404_00782.tenThreePoint_def`,
  `Papers.arxiv_2404_00782.coe_tenThreePoint`,
  `Papers.arxiv_2404_00782.threePointReal_eq_or_eq_or_eq`,
  `Papers.arxiv_2404_00782.fintypeCard_threePointReal`,
  `Papers.arxiv_2404_00782.enatCard_threePointReal`,
  `Papers.arxiv_2404_00782.threePointGenKannanTwoFixedMap`,
  `Papers.arxiv_2404_00782.threePointGenKannanTwoFixedMap_def`,
  `Papers.arxiv_2404_00782.threePointGenKannanTwoFixedMap_zero`,
  `Papers.arxiv_2404_00782.threePointGenKannanTwoFixedMap_one`,
  `Papers.arxiv_2404_00782.threePointGenKannanTwoFixedMap_ten`,
  `Papers.arxiv_2404_00782.isGeneralizedKannanWith_threePointGenKannanTwoFixedMap`,
  `Papers.arxiv_2404_00782.isGeneralizedKannan_threePointGenKannanTwoFixedMap`,
  `Papers.arxiv_2404_00782.not_isKannanContraction_threePointGenKannanTwoFixedMap`,
  `Papers.arxiv_2404_00782.fixedPoints_threePointGenKannanTwoFixedMap`,
  `Papers.arxiv_2404_00782.encard_fixedPoints_threePointGenKannanTwoFixedMap`,
  `Papers.arxiv_2404_00782.ncard_fixedPoints_threePointGenKannanTwoFixedMap`,
  `Papers.arxiv_2404_00782.threePointPeriodTwoMap`,
  `Papers.arxiv_2404_00782.threePointPeriodTwoMap_def`,
  `Papers.arxiv_2404_00782.threePointPeriodTwoMap_zero`,
  `Papers.arxiv_2404_00782.threePointPeriodTwoMap_one`,
  `Papers.arxiv_2404_00782.threePointPeriodTwoMap_ten`,
  `Papers.arxiv_2404_00782.isGeneralizedKannanWith_threePointPeriodTwoMap`,
  `Papers.arxiv_2404_00782.isGeneralizedKannan_threePointPeriodTwoMap`,
  `Papers.arxiv_2404_00782.minimalPeriod_threePointPeriodTwoMap_zero`,
  `Papers.arxiv_2404_00782.not_isFixedPt_threePointPeriodTwoMap`,
  `Papers.arxiv_2404_00782.fixedPoints_threePointPeriodTwoMap_eq_empty`
-/

@[expose] public section

namespace Papers.arxiv_2404_00782

section PuncturedSubsequenceAndPeriodTwo

open Function

/-- Any type whose `ENat.card` is at least $3$ is nonempty. -/
theorem nonempty_of_three_le_enatCard {X : Type*} (h : 3 ≤ ENat.card X) : Nonempty X := by
  by_contra hne
  have h0 : ENat.card X = 0 := (ENat.card_eq_zero_iff_empty X).mpr (not_nonempty_iff.mp hne)
  rw [h0] at h
  exact absurd h (by decide)

/-- A self-map $f$ satisfies $f(x) \ne x \implies f(f(x)) \ne x$ for every $x$ if and only if $f$
admits no periodic points of minimal period $2$. -/
theorem forall_apply_apply_ne_iff_minimalPeriod_ne_two {α : Type*} {f : α → α} :
    (∀ x : α, f x ≠ x → f (f x) ≠ x) ↔ ∀ x : α, Function.minimalPeriod f x ≠ 2 :=
  forall_congr' fun _ ↦ by rw [Function.minimalPeriod_ne_two_iff, not_imp_not]

/-- If every three consecutive terms $(x_n, x_{n+1}, x_{n+2})$ of $(x_n)_{n \ge 0}$ are pairwise
distinct, then for any point $p$ and threshold $N \in \mathbb{N}$ there exists $n \ge N$ such that
$x_n, x_{n+1}, p$ are pairwise distinct. -/
theorem exists_ge_ne_ne_of_triple_ne {X : Type*} {x : ℕ → X}
    (htri : ∀ n, x n ≠ x (n + 1) ∧ x (n + 1) ≠ x (n + 2) ∧ x n ≠ x (n + 2)) (p : X) (N : ℕ) :
    ∃ n ≥ N, x n ≠ x (n + 1) ∧ x (n + 1) ≠ p ∧ x n ≠ p := by
  by_cases h0 : x N = p
  · obtain ⟨h01, h12, h02⟩ := htri N
    exact ⟨N + 1, Nat.le_succ N, h12, h0 ▸ h02.symm, h0 ▸ h01.symm⟩
  · by_cases h1 : x (N + 1) = p
    · obtain ⟨h12, h23, h13⟩ := htri (N + 1)
      exact ⟨N + 2, Nat.le_add_right N 2, h23, h1 ▸ h13.symm, h1 ▸ h12.symm⟩
    · exact ⟨N, le_rfl, (htri N).1, h1, h0⟩

/-- If every three consecutive terms $(x_n, x_{n+1}, x_{n+2})$ of $(x_n)_{n \ge 0}$ are pairwise
distinct, then for any point $p$ there exists a strictly increasing index sequence
$\varphi : \mathbb{N} \to \mathbb{N}$ such that $x_{\varphi(k)}, x_{\varphi(k)+1}, p$ are pairwise
distinct for all $k \in \mathbb{N}$. -/
theorem exists_strictMono_ne_ne_of_triple_ne {X : Type*} {x : ℕ → X}
    (htri : ∀ n, x n ≠ x (n + 1) ∧ x (n + 1) ≠ x (n + 2) ∧ x n ≠ x (n + 2)) (p : X) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k, x (φ k) ≠ x (φ k + 1) ∧ x (φ k + 1) ≠ p ∧ x (φ k) ≠ p := by
  let φ : ℕ → ℕ :=
    Nat.rec (exists_ge_ne_ne_of_triple_ne htri p 0).choose fun _ prev ↦
      (exists_ge_ne_ne_of_triple_ne htri p (prev + 1)).choose
  have hstep : ∀ k, φ k < φ (k + 1) := fun k ↦
    (exists_ge_ne_ne_of_triple_ne htri p (φ k + 1)).choose_spec.1
  refine ⟨φ, strictMono_nat_of_lt_succ hstep, fun k ↦ ?_⟩
  cases k with
  | zero => exact (exists_ge_ne_ne_of_triple_ne htri p 0).choose_spec.2
  | succ m => exact (exists_ge_ne_ne_of_triple_ne htri p (φ m + 1)).choose_spec.2

/-- If a triangle-perimeter contraction with constant $\alpha$ on a metric space admits a fixed
point $p$, then it admits no periodic points of minimal period $2$. -/
theorem minimalPeriod_ne_two_of_isTrianglePerimeterContractionWith_isFixedPt {X : Type*}
    [MetricSpace X] {α : ℝ} {T : X → X} (hT : IsTrianglePerimeterContractionWith α T) {p : X}
    (hp : IsFixedPt T p) (z : X) : minimalPeriod T z ≠ 2 := by
  rw [Function.minimalPeriod_ne_two_iff]
  intro hz2; by_contra hzne
  have hpz : p ≠ z := fun h ↦ hzne (by rw [← h, hp.eq])
  have hpTz : p ≠ T z := fun h ↦ hpz (by rw [← hz2, ← h, hp.eq])
  have hle := hT.bound hpz (Ne.symm hzne) hpTz
  rw [hp.eq, hz2, trianglePerimeter_comm_right] at hle
  nlinarith [hT.alpha_lt_one, trianglePerimeter_pos_of_ne_left (z := T z) hpz]

/-- On a nonempty complete metric space, a triangle-perimeter contraction with constant $\alpha$
admits a fixed point if and only if it admits no periodic points of minimal period $2$. -/
theorem exists_isFixedPt_iff_of_isTrianglePerimeterContractionWith {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {α : ℝ} {T : X → X}
    (hT : IsTrianglePerimeterContractionWith α T) :
    (∃ p : X, IsFixedPt T p) ↔ ∀ z : X, minimalPeriod T z ≠ 2 :=
  ⟨fun ⟨_, hp⟩ ↦ minimalPeriod_ne_two_of_isTrianglePerimeterContractionWith_isFixedPt hT hp,
    hT.exists_isFixedPt⟩

/-- If a triangle-perimeter contraction on a metric space admits a fixed point $p$, then it admits
no periodic points of minimal period $2$. -/
theorem minimalPeriod_ne_two_of_isTrianglePerimeterContraction_isFixedPt {X : Type*}
    [MetricSpace X] {T : X → X} (hT : IsTrianglePerimeterContraction T) {p : X}
    (hp : IsFixedPt T p) (z : X) : minimalPeriod T z ≠ 2 :=
  let ⟨_, hα⟩ := hT
  minimalPeriod_ne_two_of_isTrianglePerimeterContractionWith_isFixedPt hα hp z

/-- On a nonempty complete metric space, a triangle-perimeter contraction admits a fixed point if
and only if it admits no periodic points of minimal period $2$. -/
theorem exists_isFixedPt_iff_of_isTrianglePerimeterContraction {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {T : X → X} (hT : IsTrianglePerimeterContraction T) :
    (∃ p : X, IsFixedPt T p) ↔ ∀ z : X, minimalPeriod T z ≠ 2 :=
  ⟨fun ⟨_, hp⟩ ↦ minimalPeriod_ne_two_of_isTrianglePerimeterContraction_isFixedPt hT hp,
    hT.exists_isFixedPt⟩

end PuncturedSubsequenceAndPeriodTwo

section GeneralizedKannanFunctional

open Function

/-- Three-point displacement sum $K_T(x, y, z) = d(x, Tx) + d(y, Ty) + d(z, Tz)$ on a pseudometric
space. -/
def kannanTripleSum {X : Type*} [PseudoMetricSpace X] (T : X → X) (x y z : X) : ℝ :=
  dist x (T x) + dist y (T y) + dist z (T z)

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Explicit unfolding formula for `Metric.kannanTripleSum`. -/
lemma kannanTripleSum_def (T : X → X) (x y z : X) :
    kannanTripleSum T x y z = dist x (T x) + dist y (T y) + dist z (T z) := rfl

/-- `Metric.kannanTripleSum` is nonnegative for all triples $(x, y, z)$. -/
theorem kannanTripleSum_nonneg (T : X → X) (x y z : X) : 0 ≤ kannanTripleSum T x y z := by
  rw [kannanTripleSum_def]
  linarith [dist_nonneg (x := x) (y := T x), dist_nonneg (x := y) (y := T y),
    dist_nonneg (x := z) (y := T z)]

/-- Swapping the first two arguments leaves `Metric.kannanTripleSum` unchanged. -/
theorem kannanTripleSum_comm_left (T : X → X) (x y z : X) :
    kannanTripleSum T y x z = kannanTripleSum T x y z := by
  rw [kannanTripleSum_def, kannanTripleSum_def]; ring

/-- Swapping the last two arguments leaves `Metric.kannanTripleSum` unchanged. -/
theorem kannanTripleSum_comm_right (T : X → X) (x y z : X) :
    kannanTripleSum T x z y = kannanTripleSum T x y z := by
  rw [kannanTripleSum_def, kannanTripleSum_def]; ring

/-- Swapping the first and third arguments leaves `Metric.kannanTripleSum` unchanged. -/
theorem kannanTripleSum_comm_outer (T : X → X) (x y z : X) :
    kannanTripleSum T z y x = kannanTripleSum T x y z := by
  rw [kannanTripleSum_def, kannanTripleSum_def]; ring

/-- Cyclically rotating $(x, y, z)$ leaves `Metric.kannanTripleSum` unchanged. -/
theorem kannanTripleSum_rotate (T : X → X) (x y z : X) :
    kannanTripleSum T y z x = kannanTripleSum T x y z := by
  rw [kannanTripleSum_def, kannanTripleSum_def]; ring

/-- `Metric.kannanTripleSum` vanishes on any triple of fixed points of $T$. -/
theorem kannanTripleSum_of_isFixedPt_triple {T : X → X} {x y z : X} (hx : IsFixedPt T x)
    (hy : IsFixedPt T y) (hz : IsFixedPt T z) : kannanTripleSum T x y z = 0 := by
  simp only [kannanTripleSum_def, hx.eq, hy.eq, hz.eq, dist_self, add_zero]

end PseudoMetric

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *generalized Kannan contraction*
(Petrov and Bisht, 2023) with parameter $\lambda \in [0, 2/3)$ if
$p(Tx, Ty, Tz) \le \lambda \, K_T(x, y, z)$ for all pairwise distinct $x, y, z \in X$. -/
def IsGeneralizedKannanWith {X : Type*} [PseudoMetricSpace X] (lam : ℝ) (T : X → X) : Prop :=
  0 ≤ lam ∧ lam < 2 / 3 ∧ ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
    trianglePerimeter (T x) (T y) (T z) ≤ lam * kannanTripleSum T x y z

/-- Unfolding characterization of `Metric.IsGeneralizedKannanWith lam T`. -/
@[grind =]
lemma isGeneralizedKannanWith_iff {X : Type*} [PseudoMetricSpace X] {lam : ℝ} {T : X → X} :
    IsGeneralizedKannanWith lam T ↔ 0 ≤ lam ∧ lam < 2 / 3 ∧
      ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
        trianglePerimeter (T x) (T y) (T z) ≤ lam * kannanTripleSum T x y z := Iff.rfl

/-- Explicit distance characterization of `Metric.IsGeneralizedKannanWith lam T` with cyclic
perimeter $d(Tx, Ty) + d(Ty, Tz) + d(Tz, Tx)$. -/
theorem isGeneralizedKannanWith_iff_dist {X : Type*} [PseudoMetricSpace X] {lam : ℝ} {T : X → X} :
    IsGeneralizedKannanWith lam T ↔ 0 ≤ lam ∧ lam < 2 / 3 ∧
      ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
        dist (T x) (T y) + dist (T y) (T z) + dist (T z) (T x) ≤
          lam * (dist x (T x) + dist y (T y) + dist z (T z)) := by
  simp only [isGeneralizedKannanWith_iff, trianglePerimeter_eq_add_dist_comm, kannanTripleSum_def]

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *generalized Kannan contraction* if
it satisfies `Metric.IsGeneralizedKannanWith lam T` for some $\lambda \in [0, 2/3)$. -/
def IsGeneralizedKannan {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ lam : ℝ, IsGeneralizedKannanWith lam T

/-- Unfolding characterization of `Metric.IsGeneralizedKannan T`. -/
@[grind =]
lemma isGeneralizedKannan_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsGeneralizedKannan T ↔ ∃ lam : ℝ, IsGeneralizedKannanWith lam T := Iff.rfl

/-- Every Kannan contraction with parameter $a \in [0, 1/3)$ is a generalized Kannan contraction
with parameter $2a \in [0, 2/3)$. -/
theorem isGeneralizedKannanWith_of_isKannanContraction {X : Type*} [PseudoMetricSpace X] {a : ℝ}
    {T : X → X} (hT : IsKannanContraction a T) (ha : a < 1 / 3) :
    IsGeneralizedKannanWith (2 * a) T := by
  rw [isKannanContraction_iff] at hT
  refine ⟨by linarith [hT.1], by linarith, fun x y z _ _ _ ↦ ?_⟩
  rw [trianglePerimeter_def, kannanTripleSum_def]
  linarith [hT.2.2 x y, hT.2.2 y z, hT.2.2 x z]

/-- Every Kannan contraction with parameter $a < 1/3$ satisfies `Metric.IsGeneralizedKannan`. -/
theorem isGeneralizedKannan_of_isKannanContraction {X : Type*} [PseudoMetricSpace X] {a : ℝ}
    {T : X → X} (hT : IsKannanContraction a T) (ha : a < 1 / 3) : IsGeneralizedKannan T :=
  ⟨2 * a, isGeneralizedKannanWith_of_isKannanContraction hT ha⟩

end GeneralizedKannanFunctional

section PetrovBishtFixedPoint

open Set Filter Function
open scoped Topology

namespace IsGeneralizedKannanWith

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] {lam : ℝ} {T : X → X}

/-- Nonnegativity of the generalized Kannan parameter $\lambda \ge 0$. -/
theorem lambda_nonneg (hT : IsGeneralizedKannanWith lam T) : 0 ≤ lam := hT.1

/-- Strict upper bound on the generalized Kannan parameter $\lambda < 2 / 3$. -/
theorem lambda_lt_two_thirds (hT : IsGeneralizedKannanWith lam T) : lam < 2 / 3 := hT.2.1

/-- Three-point generalized Kannan contraction bound on pairwise distinct triples. -/
theorem bound (hT : IsGeneralizedKannanWith lam T) {x y z : X} (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) : trianglePerimeter (T x) (T y) (T z) ≤ lam * kannanTripleSum T x y z :=
  hT.2.2 hxy hyz hxz

/-- Forget the explicit parameter $\lambda$ to obtain `Metric.IsGeneralizedKannan T`. -/
theorem isGeneralizedKannan (hT : IsGeneralizedKannanWith lam T) : IsGeneralizedKannan T :=
  ⟨lam, hT⟩

/-- Two-step displacement recurrence along a fixed-point-free Picard orbit when $T$ satisfies
$Tx \ne x \implies T(Tx) \ne x$, with coefficient $\alpha = \frac{\lambda}{2 - \lambda}$. -/
theorem dist_iterate_add_two_le (hT : IsGeneralizedKannanWith lam T) {x₀ : X}
    (hfix : ∀ n, ¬ IsFixedPt T (T^[n] x₀)) (hper : ∀ x : X, T x ≠ x → T (T x) ≠ x) (n : ℕ) :
    dist (T^[n + 2] x₀) (T^[n + 3] x₀) ≤
      lam / (2 - lam) *
        (dist (T^[n] x₀) (T^[n + 1] x₀) + dist (T^[n + 1] x₀) (T^[n + 2] x₀)) := by
  have h01 : T^[n] x₀ ≠ T^[n + 1] x₀ := iterate_ne_iterate_succ_of_not_isFixedPt (hfix n)
  have h12 : T^[n + 1] x₀ ≠ T^[n + 2] x₀ := iterate_ne_iterate_succ_of_not_isFixedPt (hfix (n + 1))
  have h02 : T^[n] x₀ ≠ T^[n + 2] x₀ :=
    Ne.symm (by simpa only [iterate_succ_apply'] using hper (T^[n] x₀) (hfix n))
  have hbd : trianglePerimeter (T^[n + 1] x₀) (T^[n + 2] x₀) (T^[n + 3] x₀) ≤
      lam * (dist (T^[n] x₀) (T^[n + 1] x₀) + dist (T^[n + 1] x₀) (T^[n + 2] x₀) +
        dist (T^[n + 2] x₀) (T^[n + 3] x₀)) := by
    simpa only [kannanTripleSum_def, iterate_succ_apply'] using hT.bound h01 h12 h02
  have hside : 2 * dist (T^[n + 2] x₀) (T^[n + 3] x₀) ≤
      trianglePerimeter (T^[n + 1] x₀) (T^[n + 2] x₀) (T^[n + 3] x₀) :=
    (two_mul_dist_le_trianglePerimeter _ _ _).trans_eq (trianglePerimeter_rotate _ _ _)
  have h2lam : 0 < 2 - lam := by linarith [hT.lambda_lt_two_thirds]
  rw [div_mul_eq_mul_div, le_div_iff₀ h2lam]; linarith

/-- One-step geometric decay of the two-step envelope
$S_n = d(x_n, x_{n+1}) + 2 d(x_{n+1}, x_{n+2})$ with factor
$\frac{1}{2} + \frac{\lambda}{2 - \lambda} \in [1/2, 1)$. -/
theorem stepEnvelope_succ_le (hT : IsGeneralizedKannanWith lam T) {x₀ : X}
    (hfix : ∀ n, ¬ IsFixedPt T (T^[n] x₀)) (hper : ∀ x : X, T x ≠ x → T (T x) ≠ x) (n : ℕ) :
    dist (T^[n + 1] x₀) (T^[n + 2] x₀) + 2 * dist (T^[n + 2] x₀) (T^[n + 3] x₀) ≤
      (1 / 2 + lam / (2 - lam)) *
        (dist (T^[n] x₀) (T^[n + 1] x₀) + 2 * dist (T^[n + 1] x₀) (T^[n + 2] x₀)) := by
  have h2lam : 0 < 2 - lam := by linarith [hT.lambda_lt_two_thirds]
  have hα : lam / (2 - lam) < 1 / 2 :=
    (div_lt_iff₀ h2lam).mpr (by linarith [hT.lambda_lt_two_thirds])
  have hrec := hT.dist_iterate_add_two_le hfix hper n
  have hnonneg : 0 ≤ (1 / 2 - lam / (2 - lam)) * dist (T^[n] x₀) (T^[n + 1] x₀) :=
    mul_nonneg (sub_nonneg.mpr hα.le) dist_nonneg
  linarith

/-- Every fixed-point-free Picard orbit of a generalized Kannan contraction without periodic points
of prime period $2$ is a Cauchy sequence. -/
theorem cauchySeq_iterate_of_not_isFixedPt (hT : IsGeneralizedKannanWith lam T) {x₀ : X}
    (hfix : ∀ n, ¬ IsFixedPt T (T^[n] x₀)) (hper : ∀ x : X, T x ≠ x → T (T x) ≠ x) :
    CauchySeq (fun n ↦ T^[n] x₀) := by
  have h2lam : 0 < 2 - lam := by linarith [hT.lambda_lt_two_thirds]
  have hα0 : 0 ≤ lam / (2 - lam) := div_nonneg hT.lambda_nonneg h2lam.le
  have hα1 : lam / (2 - lam) < 1 / 2 :=
    (div_lt_iff₀ h2lam).mpr (by linarith [hT.lambda_lt_two_thirds])
  exact cauchySeq_of_step_decay
    (s := fun n ↦ dist (T^[n] x₀) (T^[n + 1] x₀) + 2 * dist (T^[n + 1] x₀) (T^[n + 2] x₀))
    (by linarith) (by linarith)
    (fun n ↦ by linarith [dist_nonneg (x := T^[n + 1] x₀) (y := T^[n + 2] x₀)])
    (hT.stepEnvelope_succ_le hfix hper)

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X] {lam : ℝ} {T : X → X}

/-- **Petrov–Bisht limit lemma**: if a Picard orbit $T^{[n]}(x_0)$ of a generalized Kannan
contraction converges to $p$ and $T$ satisfies $Tx \ne x \implies T(Tx) \ne x$, then $p$ is a fixed
point of $T$. -/
theorem isFixedPt_of_tendsto_iterate (hT : IsGeneralizedKannanWith lam T) {x₀ p : X}
    (hp : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p)) (hper : ∀ x : X, T x ≠ x → T (T x) ≠ x) :
    IsFixedPt T p := by
  by_cases hfix : ∃ n : ℕ, IsFixedPt T (T^[n] x₀)
  · obtain ⟨n, hn⟩ := hfix
    have hconst : Tendsto (fun m ↦ T^[m] x₀) atTop (𝓝 (T^[n] x₀)) :=
      tendsto_atTop_of_eventually_const (i₀ := n) fun m hm ↦ by
        rw [show m = (m - n) + n from (Nat.sub_add_cancel hm).symm, iterate_add_apply, hn.iterate]
    exact tendsto_nhds_unique hp hconst ▸ hn
  · push Not at hfix
    have htri : ∀ n, T^[n] x₀ ≠ T^[n + 1] x₀ ∧ T^[n + 1] x₀ ≠ T^[n + 2] x₀ ∧
        T^[n] x₀ ≠ T^[n + 2] x₀ := fun n ↦
      ⟨iterate_ne_iterate_succ_of_not_isFixedPt (hfix n),
        iterate_ne_iterate_succ_of_not_isFixedPt (hfix (n + 1)),
        Ne.symm (by simpa only [iterate_succ_apply'] using hper (T^[n] x₀) (hfix n))⟩
    obtain ⟨φ, hφ, hne⟩ := exists_strictMono_ne_ne_of_triple_ne htri p
    have hle : ∀ k : ℕ, 2 * dist (T^[φ k + 2] x₀) (T p) ≤
        lam * (dist (T^[φ k] x₀) (T^[φ k + 1] x₀) +
          dist (T^[φ k + 1] x₀) (T^[φ k + 2] x₀) + dist p (T p)) := fun k ↦ by
      have hbd := hT.bound (hne k).1 (hne k).2.1 (hne k).2.2
      have hside : 2 * dist (T^[φ k + 2] x₀) (T p) ≤
          trianglePerimeter (T^[φ k + 1] x₀) (T^[φ k + 2] x₀) (T p) :=
        (two_mul_dist_le_trianglePerimeter _ _ _).trans_eq (trianglePerimeter_rotate _ _ _)
      exact hside.trans (by simpa only [kannanTripleSum_def, iterate_succ_apply'] using hbd)
    have hlim0 : Tendsto (fun k ↦ T^[φ k] x₀) atTop (𝓝 p) := hp.comp hφ.tendsto_atTop
    have hlim1 : Tendsto (fun k ↦ T^[φ k + 1] x₀) atTop (𝓝 p) :=
      hp.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
    have hlim2 : Tendsto (fun k ↦ T^[φ k + 2] x₀) atTop (𝓝 p) :=
      hp.comp ((tendsto_add_atTop_nat 2).comp hφ.tendsto_atTop)
    have hd2 : Tendsto (fun k ↦ dist (T^[φ k + 2] x₀) (T p)) atTop (𝓝 (dist p (T p))) :=
      Filter.Tendsto.dist hlim2 tendsto_const_nhds
    have hd01 : Tendsto (fun k ↦ dist (T^[φ k] x₀) (T^[φ k + 1] x₀)) atTop (𝓝 (dist p p)) :=
      Filter.Tendsto.dist hlim0 hlim1
    have hd12 : Tendsto (fun k ↦ dist (T^[φ k + 1] x₀) (T^[φ k + 2] x₀)) atTop (𝓝 (dist p p)) :=
      Filter.Tendsto.dist hlim1 hlim2
    have hlhs := hd2.const_mul 2
    have hrhs := ((hd01.add hd12).add (tendsto_const_nhds (x := dist p (T p)))).const_mul lam
    have hlim_le := le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hle)
    rw [dist_self, add_zero, zero_add] at hlim_le
    have hzero : dist p (T p) ≤ 0 := by
      nlinarith [hT.lambda_lt_two_thirds, dist_nonneg (x := p) (y := T p)]
    exact (dist_le_zero.mp hzero).symm

/-- Variant of `isFixedPt_of_tendsto_iterate` phrased via `Function.minimalPeriod T x ≠ 2`. -/
theorem isFixedPt_of_tendsto_iterate_of_minimalPeriod_ne_two (hT : IsGeneralizedKannanWith lam T)
    {x₀ p : X} (hp : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p))
    (hper : ∀ x : X, minimalPeriod T x ≠ 2) : IsFixedPt T p :=
  hT.isFixedPt_of_tendsto_iterate hp (forall_apply_apply_ne_iff_minimalPeriod_ne_two.mpr hper)

/-- **Petrov–Bisht Fixed-Point Theorem (2023), orbit convergence**: on a complete metric space, if
$T$ is a generalized Kannan contraction satisfying $Tx \ne x \implies T(Tx) \ne x$, then every
Picard orbit converges to a fixed point of $T$. -/
theorem exists_isFixedPt_tendsto_iterate [CompleteSpace X] (hT : IsGeneralizedKannanWith lam T)
    (hper : ∀ x : X, T x ≠ x → T (T x) ≠ x) (x₀ : X) :
    ∃ p : X, IsFixedPt T p ∧ Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p) := by
  by_cases hfix : ∃ n : ℕ, IsFixedPt T (T^[n] x₀)
  · obtain ⟨n, hn⟩ := hfix
    refine ⟨T^[n] x₀, hn, tendsto_atTop_of_eventually_const (i₀ := n) fun m hm ↦ ?_⟩
    rw [show m = (m - n) + n from (Nat.sub_add_cancel hm).symm, iterate_add_apply, hn.iterate]
  · push Not at hfix
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete
      (hT.cauchySeq_iterate_of_not_isFixedPt hfix hper)
    exact ⟨p, hT.isFixedPt_of_tendsto_iterate hp hper, hp⟩

/-- Variant of `exists_isFixedPt_tendsto_iterate` phrased via `Function.minimalPeriod T x ≠ 2`. -/
theorem exists_isFixedPt_tendsto_iterate_of_minimalPeriod_ne_two [CompleteSpace X]
    (hT : IsGeneralizedKannanWith lam T) (hper : ∀ x : X, minimalPeriod T x ≠ 2) (x₀ : X) :
    ∃ p : X, IsFixedPt T p ∧ Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p) :=
  hT.exists_isFixedPt_tendsto_iterate (forall_apply_apply_ne_iff_minimalPeriod_ne_two.mpr hper) x₀

/-- **Petrov–Bisht Fixed-Point Theorem (2023)**: on a nonempty complete metric space, every
generalized Kannan contraction satisfying $Tx \ne x \implies T(Tx) \ne x$ admits a fixed point. -/
theorem exists_isFixedPt [CompleteSpace X] [Nonempty X] (hT : IsGeneralizedKannanWith lam T)
    (hper : ∀ x : X, T x ≠ x → T (T x) ≠ x) : ∃ p : X, IsFixedPt T p :=
  let ⟨x₀⟩ := ‹Nonempty X›
  let ⟨p, hp, _⟩ := hT.exists_isFixedPt_tendsto_iterate hper x₀; ⟨p, hp⟩

/-- Variant of `exists_isFixedPt` phrased via `Function.minimalPeriod T x ≠ 2`. -/
theorem exists_isFixedPt_of_minimalPeriod_ne_two [CompleteSpace X] [Nonempty X]
    (hT : IsGeneralizedKannanWith lam T) (hper : ∀ x : X, minimalPeriod T x ≠ 2) :
    ∃ p : X, IsFixedPt T p :=
  hT.exists_isFixedPt (forall_apply_apply_ne_iff_minimalPeriod_ne_two.mpr hper)

/-- Among any three fixed points of a generalized Kannan contraction on a metric space, at least two
coincide. -/
theorem eq_or_eq_or_eq_of_isFixedPt (hT : IsGeneralizedKannanWith lam T) {x y z : X}
    (hx : IsFixedPt T x) (hy : IsFixedPt T y) (hz : IsFixedPt T z) :
    x = y ∨ y = z ∨ x = z := by
  by_contra h; push Not at h; obtain ⟨hxy, hyz, hxz⟩ := h
  have hle := hT.bound hxy hyz hxz
  rw [hx.eq, hy.eq, hz.eq, kannanTripleSum_of_isFixedPt_triple hx hy hz, mul_zero] at hle
  linarith [trianglePerimeter_pos_of_ne_left (z := z) hxy]

/-- Unconditional fixed-point cardinality bound `(fixedPoints T).encard ≤ 2` for a generalized
Kannan contraction on any metric space. -/
theorem encard_fixedPoints_le_two (hT : IsGeneralizedKannanWith lam T) :
    (fixedPoints T).encard ≤ 2 :=
  encard_le_two_of_forall_eq_or_eq_or_eq fun _ _ _ hx hy hz ↦
    hT.eq_or_eq_or_eq_of_isFixedPt hx hy hz

/-- The fixed-point set of a generalized Kannan contraction on any metric space is finite. -/
theorem finite_fixedPoints (hT : IsGeneralizedKannanWith lam T) : (fixedPoints T).Finite :=
  Set.finite_of_encard_le_coe hT.encard_fixedPoints_le_two

/-- Unconditional natural-number fixed-point cardinality bound `(fixedPoints T).ncard ≤ 2`. -/
theorem ncard_fixedPoints_le_two (hT : IsGeneralizedKannanWith lam T) :
    (fixedPoints T).ncard ≤ 2 := by
  rw [Set.ncard_def]; exact ENat.toNat_le_of_le_natCast hT.encard_fixedPoints_le_two

end Metric

end IsGeneralizedKannanWith

namespace IsGeneralizedKannan

variable {X : Type*} [MetricSpace X] {T : X → X}

/-- If a Picard orbit of a generalized Kannan contraction converges to $p$ and
$Tx \ne x \implies T(Tx) \ne x$, then $p$ is a fixed point of $T$. -/
theorem isFixedPt_of_tendsto_iterate (hT : IsGeneralizedKannan T) {x₀ p : X}
    (hp : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p)) (hper : ∀ x : X, T x ≠ x → T (T x) ≠ x) :
    IsFixedPt T p :=
  let ⟨_, hlam⟩ := hT; hlam.isFixedPt_of_tendsto_iterate hp hper

/-- Variant of `isFixedPt_of_tendsto_iterate` via `Function.minimalPeriod T x ≠ 2`. -/
theorem isFixedPt_of_tendsto_iterate_of_minimalPeriod_ne_two (hT : IsGeneralizedKannan T)
    {x₀ p : X} (hp : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p))
    (hper : ∀ x : X, minimalPeriod T x ≠ 2) : IsFixedPt T p :=
  let ⟨_, hlam⟩ := hT; hlam.isFixedPt_of_tendsto_iterate_of_minimalPeriod_ne_two hp hper

/-- On a complete metric space, if $Tx \ne x \implies T(Tx) \ne x$, every Picard orbit of a
generalized Kannan contraction converges to a fixed point. -/
theorem exists_isFixedPt_tendsto_iterate [CompleteSpace X] (hT : IsGeneralizedKannan T)
    (hper : ∀ x : X, T x ≠ x → T (T x) ≠ x) (x₀ : X) :
    ∃ p : X, IsFixedPt T p ∧ Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p) :=
  let ⟨_, hlam⟩ := hT; hlam.exists_isFixedPt_tendsto_iterate hper x₀

/-- Variant of `exists_isFixedPt_tendsto_iterate` via `Function.minimalPeriod T x ≠ 2`. -/
theorem exists_isFixedPt_tendsto_iterate_of_minimalPeriod_ne_two [CompleteSpace X]
    (hT : IsGeneralizedKannan T) (hper : ∀ x : X, minimalPeriod T x ≠ 2) (x₀ : X) :
    ∃ p : X, IsFixedPt T p ∧ Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p) :=
  let ⟨_, hlam⟩ := hT; hlam.exists_isFixedPt_tendsto_iterate_of_minimalPeriod_ne_two hper x₀

/-- Every generalized Kannan contraction on a nonempty complete metric space satisfying
$Tx \ne x \implies T(Tx) \ne x$ admits a fixed point. -/
theorem exists_isFixedPt [CompleteSpace X] [Nonempty X] (hT : IsGeneralizedKannan T)
    (hper : ∀ x : X, T x ≠ x → T (T x) ≠ x) : ∃ p : X, IsFixedPt T p :=
  let ⟨_, hlam⟩ := hT; hlam.exists_isFixedPt hper

/-- Variant of `exists_isFixedPt` via `Function.minimalPeriod T x ≠ 2`. -/
theorem exists_isFixedPt_of_minimalPeriod_ne_two [CompleteSpace X] [Nonempty X]
    (hT : IsGeneralizedKannan T) (hper : ∀ x : X, minimalPeriod T x ≠ 2) : ∃ p : X, IsFixedPt T p :=
  let ⟨_, hlam⟩ := hT; hlam.exists_isFixedPt_of_minimalPeriod_ne_two hper

/-- Among any three fixed points of a generalized Kannan contraction, at least two coincide. -/
theorem eq_or_eq_or_eq_of_isFixedPt (hT : IsGeneralizedKannan T) {x y z : X}
    (hx : IsFixedPt T x) (hy : IsFixedPt T y) (hz : IsFixedPt T z) : x = y ∨ y = z ∨ x = z :=
  let ⟨_, hlam⟩ := hT; hlam.eq_or_eq_or_eq_of_isFixedPt hx hy hz

/-- Unconditional fixed-point cardinality bound `(fixedPoints T).encard ≤ 2`. -/
theorem encard_fixedPoints_le_two (hT : IsGeneralizedKannan T) : (fixedPoints T).encard ≤ 2 :=
  let ⟨_, hlam⟩ := hT; hlam.encard_fixedPoints_le_two

/-- The fixed-point set of a generalized Kannan contraction on any metric space is finite. -/
theorem finite_fixedPoints (hT : IsGeneralizedKannan T) : (fixedPoints T).Finite :=
  let ⟨_, hlam⟩ := hT; hlam.finite_fixedPoints

/-- Unconditional natural-number fixed-point cardinality bound `(fixedPoints T).ncard ≤ 2`. -/
theorem ncard_fixedPoints_le_two (hT : IsGeneralizedKannan T) : (fixedPoints T).ncard ≤ 2 :=
  let ⟨_, hlam⟩ := hT; hlam.ncard_fixedPoints_le_two

end IsGeneralizedKannan

end PetrovBishtFixedPoint

section GeneralizedKannanWitnesses

open Set Filter Function

/-- Discontinuous generalized Kannan contraction $T_1 : \mathbb{R} \to \mathbb{R}$ defined by
$T_1(1) = 1/5$ and $T_1(x) = 0$ for $x \ne 1$. -/
noncomputable def genKannanDiscontinuousMap (x : ℝ) : ℝ := if x = 1 then 1 / 5 else 0

/-- Explicit unfolding formula for `Metric.genKannanDiscontinuousMap`. -/
lemma genKannanDiscontinuousMap_def :
    genKannanDiscontinuousMap = fun x : ℝ ↦ if x = 1 then 1 / 5 else 0 := rfl

/-- Evaluation formula for `Metric.genKannanDiscontinuousMap x`. -/
@[simp, grind =]
lemma genKannanDiscontinuousMap_apply (x : ℝ) :
    genKannanDiscontinuousMap x = if x = 1 then 1 / 5 else 0 := rfl

private lemma genKannanDiscontinuousMap_bound_at_one {y z : ℝ} (hy : y ≠ 1) (hz : z ≠ 1) :
    trianglePerimeter (genKannanDiscontinuousMap 1) (genKannanDiscontinuousMap y)
      (genKannanDiscontinuousMap z) ≤
      (1 / 2) * kannanTripleSum genKannanDiscontinuousMap 1 y z := by
  rw [trianglePerimeter_def, kannanTripleSum_def]
  simp only [genKannanDiscontinuousMap_apply, ↓reduceIte, hy, hz, Real.dist_eq, sub_zero]
  norm_num; linarith [abs_nonneg y, abs_nonneg z]

/-- `Metric.genKannanDiscontinuousMap` is a generalized Kannan contraction on $\mathbb{R}$ with
parameter $\lambda = 1 / 2 \in [0, 2/3)$. -/
theorem isGeneralizedKannanWith_genKannanDiscontinuousMap :
    IsGeneralizedKannanWith (1 / 2) genKannanDiscontinuousMap := by
  refine ⟨by norm_num, by norm_num, fun x y z hxy hyz hxz ↦ ?_⟩
  by_cases hx : x = 1
  · subst hx; exact genKannanDiscontinuousMap_bound_at_one hxy.symm hxz.symm
  · by_cases hy : y = 1
    · subst hy; rw [trianglePerimeter_comm_left, kannanTripleSum_comm_left]
      exact genKannanDiscontinuousMap_bound_at_one hx hyz.symm
    · by_cases hz : z = 1
      · subst hz; rw [trianglePerimeter_comm_outer, kannanTripleSum_comm_outer]
        exact genKannanDiscontinuousMap_bound_at_one hy hx
      · rw [trianglePerimeter_def]
        simp only [genKannanDiscontinuousMap_apply, hx, hy, hz, ↓reduceIte, dist_self, add_zero]
        exact mul_nonneg (by norm_num) (kannanTripleSum_nonneg _ _ _ _)

/-- `Metric.genKannanDiscontinuousMap` satisfies `Metric.IsGeneralizedKannan`. -/
theorem isGeneralizedKannan_genKannanDiscontinuousMap :
    IsGeneralizedKannan genKannanDiscontinuousMap :=
  isGeneralizedKannanWith_genKannanDiscontinuousMap.isGeneralizedKannan

/-- `Metric.genKannanDiscontinuousMap` is not continuous on $\mathbb{R}$. -/
theorem not_continuous_genKannanDiscontinuousMap : ¬ Continuous genKannanDiscontinuousMap :=
  not_continuous_of_right_seq_eq (x₀ := 1) (y := 0)
    (fun n ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [genKannanDiscontinuousMap_apply]; split_ifs <;> [linarith; rfl])
    (by norm_num [genKannanDiscontinuousMap_apply])

/-- `Metric.genKannanDiscontinuousMap` is not a triangle-perimeter contraction on $\mathbb{R}$. -/
theorem not_isTrianglePerimeterContraction_genKannanDiscontinuousMap :
    ¬ IsTrianglePerimeterContraction genKannanDiscontinuousMap :=
  fun h ↦ not_continuous_genKannanDiscontinuousMap h.continuous

/-- Linear Kannan contraction $T_2(x) = -\frac{4}{5} x$ on $\mathbb{R}$, which fails to be a
generalized Kannan contraction. -/
noncomputable def kannanNotGenKannanMap (x : ℝ) : ℝ := -(4 / 5) * x

/-- Explicit unfolding formula for `Metric.kannanNotGenKannanMap`. -/
lemma kannanNotGenKannanMap_def : kannanNotGenKannanMap = fun x : ℝ ↦ -(4 / 5) * x := rfl

/-- Evaluation formula for `Metric.kannanNotGenKannanMap x`. -/
@[simp, grind =]
lemma kannanNotGenKannanMap_apply (x : ℝ) : kannanNotGenKannanMap x = -(4 / 5) * x := rfl

/-- `Metric.kannanNotGenKannanMap` is a Kannan contraction on $\mathbb{R}$ with parameter
$a = 4 / 9 \in [0, 1/2)$. -/
theorem isKannanContraction_kannanNotGenKannanMap :
    IsKannanContraction (4 / 9) kannanNotGenKannanMap := by
  rw [isKannanContraction_iff]
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  simp only [Real.dist_eq, kannanNotGenKannanMap_apply]
  have h1 : -(4 / 5) * x - -(4 / 5) * y = (-4 / 5 : ℝ) * (x - y) := by ring
  have h2 : x - -(4 / 5) * x = (9 / 5 : ℝ) * x := by ring
  have h3 : y - -(4 / 5) * y = (9 / 5 : ℝ) * y := by ring
  rw [h1, h2, h3, abs_mul, abs_mul, abs_mul, abs_of_neg (by norm_num : (-4 / 5 : ℝ) < 0),
    abs_of_pos (by norm_num : (0 : ℝ) < 9 / 5)]
  have htri : |x - y| ≤ |x| + |y| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le x 0 y
  linarith

/-- `Metric.kannanNotGenKannanMap` fails `Metric.IsGeneralizedKannanWith lam` for every
$\lambda \in \mathbb{R}$ (witnessed on $(-1, 0, 1)$, where the perimeter-to-displacement ratio is
$8/9 > 2/3$). -/
theorem not_isGeneralizedKannanWith_kannanNotGenKannanMap (lam : ℝ) :
    ¬ IsGeneralizedKannanWith lam kannanNotGenKannanMap := by
  intro h
  have hbd := h.bound (x := -1) (y := 0) (z := 1) (by norm_num) (by norm_num) (by norm_num)
  rw [trianglePerimeter_def, kannanTripleSum_def] at hbd
  norm_num [kannanNotGenKannanMap_apply, Real.dist_eq] at hbd
  linarith [h.lambda_lt_two_thirds]

/-- `Metric.kannanNotGenKannanMap` is not a generalized Kannan contraction on $\mathbb{R}$. -/
theorem not_isGeneralizedKannan_kannanNotGenKannanMap :
    ¬ IsGeneralizedKannan kannanNotGenKannanMap :=
  fun ⟨lam, hlam⟩ ↦ not_isGeneralizedKannanWith_kannanNotGenKannanMap lam hlam

/-- Three-element closed subset $\{0, 1, 10\} \subset \mathbb{R}$ used for non-equilateral
three-point independence and sharpness witnesses. -/
def ThreePointRealSet : Set ℝ := {0, 1, 10}

/-- Explicit unfolding formula for `Metric.ThreePointRealSet`. -/
lemma threePointRealSet_def : ThreePointRealSet = ({0, 1, 10} : Set ℝ) := rfl

/-- Membership characterization for `Metric.ThreePointRealSet = {0, 1, 10}`. -/
@[simp, grind =] lemma mem_threePointRealSet_iff {x : ℝ} :
    x ∈ ThreePointRealSet ↔ x = 0 ∨ x = 1 ∨ x = 10 := by simp [threePointRealSet_def]

/-- `Metric.ThreePointRealSet` is closed in $\mathbb{R}$. -/
theorem isClosed_threePointRealSet : IsClosed ThreePointRealSet := by
  rw [threePointRealSet_def]; exact ((Set.finite_singleton _).insert _ |>.insert _).isClosed

/-- Three-point Euclidean metric subspace $\↥(\{0, 1, 10\} : \mathrm{Set}\,\mathbb{R})$. -/
abbrev ThreePointReal : Type := ↥ThreePointRealSet

/-- First point $0 \in \{0, 1, 10\}$ in `Metric.ThreePointReal`. -/
def zeroThreePoint : ThreePointReal := ⟨0, Or.inl rfl⟩

/-- Explicit definition of `Metric.zeroThreePoint`. -/
lemma zeroThreePoint_def : zeroThreePoint = ⟨0, Or.inl rfl⟩ := rfl

/-- Real value of `Metric.zeroThreePoint`. -/
@[simp, grind =] lemma coe_zeroThreePoint : (zeroThreePoint : ℝ) = 0 := rfl

/-- Second point $1 \in \{0, 1, 10\}$ in `Metric.ThreePointReal`. -/
def oneThreePoint : ThreePointReal := ⟨1, Or.inr (Or.inl rfl)⟩

/-- Explicit definition of `Metric.oneThreePoint`. -/
lemma oneThreePoint_def : oneThreePoint = ⟨1, Or.inr (Or.inl rfl)⟩ := rfl

/-- Real value of `Metric.oneThreePoint`. -/
@[simp, grind =] lemma coe_oneThreePoint : (oneThreePoint : ℝ) = 1 := rfl

/-- Third point $10 \in \{0, 1, 10\}$ in `Metric.ThreePointReal`. -/
def tenThreePoint : ThreePointReal := ⟨10, Or.inr (Or.inr rfl)⟩

/-- Explicit definition of `Metric.tenThreePoint`. -/
lemma tenThreePoint_def : tenThreePoint = ⟨10, Or.inr (Or.inr rfl)⟩ := rfl

/-- Real value of `Metric.tenThreePoint`. -/
@[simp, grind =] lemma coe_tenThreePoint : (tenThreePoint : ℝ) = 10 := rfl

/-- Exhaustion of `Metric.ThreePointReal` into `zeroThreePoint`, `oneThreePoint`, and
`tenThreePoint`. -/
theorem threePointReal_eq_or_eq_or_eq (x : ThreePointReal) :
    x = zeroThreePoint ∨ x = oneThreePoint ∨ x = tenThreePoint := by
  rcases mem_threePointRealSet_iff.mp x.2 with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Subtype.ext h))

instance instNonemptyThreePointReal : Nonempty ThreePointReal := ⟨zeroThreePoint⟩

instance instNontrivialThreePointReal : Nontrivial ThreePointReal :=
  ⟨zeroThreePoint, oneThreePoint, fun h ↦ by norm_num [Subtype.ext_iff] at h⟩

instance instCompleteSpaceThreePointReal : CompleteSpace ThreePointReal :=
  isClosed_threePointRealSet.completeSpace_coe

noncomputable instance instFintypeThreePointReal : Fintype ThreePointReal := by
  classical
  refine ⟨{zeroThreePoint, oneThreePoint, tenThreePoint}, fun x ↦ ?_⟩
  rcases threePointReal_eq_or_eq_or_eq x with rfl | rfl | rfl <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

/-- `Metric.ThreePointReal` has `Fintype.card = 3`. -/
theorem fintypeCard_threePointReal : Fintype.card ThreePointReal = 3 := by
  classical
  have h01 : zeroThreePoint ≠ oneThreePoint := fun h ↦ by norm_num [Subtype.ext_iff] at h
  have h010 : zeroThreePoint ≠ tenThreePoint := fun h ↦ by norm_num [Subtype.ext_iff] at h
  have h110 : oneThreePoint ≠ tenThreePoint := fun h ↦ by norm_num [Subtype.ext_iff] at h
  have huniv : (Finset.univ : Finset ThreePointReal) =
      {zeroThreePoint, oneThreePoint, tenThreePoint} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact threePointReal_eq_or_eq_or_eq x
  rw [Fintype.card, huniv, Finset.card_insert_of_notMem (by simp [h01, h010]),
    Finset.card_insert_of_notMem (by simp [h110]), Finset.card_singleton]

/-- `Metric.ThreePointReal` has extended cardinality `ENat.card ThreePointReal = 3`. -/
theorem enatCard_threePointReal : ENat.card ThreePointReal = 3 := by
  rw [ENat.card_eq_coe_fintype_card, fintypeCard_threePointReal]; rfl

private lemma isGeneralizedKannanWith_of_threePointReal {lam : ℝ}
    {T : ThreePointReal → ThreePointReal} (h0 : 0 ≤ lam) (h1 : lam < 2 / 3)
    (hbound : trianglePerimeter (T zeroThreePoint) (T oneThreePoint) (T tenThreePoint) ≤
      lam * kannanTripleSum T zeroThreePoint oneThreePoint tenThreePoint) :
    IsGeneralizedKannanWith lam T := by
  refine ⟨h0, h1, fun x y z hxy hyz hxz ↦ ?_⟩
  rcases threePointReal_eq_or_eq_or_eq x with rfl | rfl | rfl <;>
    rcases threePointReal_eq_or_eq_or_eq y with rfl | rfl | rfl <;>
    rcases threePointReal_eq_or_eq_or_eq z with rfl | rfl | rfl
  all_goals
    first
    | exact absurd rfl hxy | exact absurd rfl hyz | exact absurd rfl hxz | exact hbound
    | (rw [trianglePerimeter_comm_right, kannanTripleSum_comm_right]; exact hbound)
    | (rw [trianglePerimeter_comm_left, kannanTripleSum_comm_left]; exact hbound)
    | (rw [trianglePerimeter_rotate, kannanTripleSum_rotate]; exact hbound)
    | (rw [← trianglePerimeter_rotate, ← kannanTripleSum_rotate]; exact hbound)
    | (rw [trianglePerimeter_comm_outer, kannanTripleSum_comm_outer]; exact hbound)

/-- Self-map $T_3$ on `Metric.ThreePointReal` with $0 \mapsto 0$, $1 \mapsto 1$, and $10 \mapsto 0$,
attaining two fixed points as a generalized Kannan contraction. -/
noncomputable def threePointGenKannanTwoFixedMap (x : ThreePointReal) : ThreePointReal :=
  if (x : ℝ) = 1 then oneThreePoint else zeroThreePoint

/-- Explicit unfolding formula for `Metric.threePointGenKannanTwoFixedMap`. -/
lemma threePointGenKannanTwoFixedMap_def :
    threePointGenKannanTwoFixedMap =
      fun x : ThreePointReal ↦ if (x : ℝ) = 1 then oneThreePoint else zeroThreePoint := rfl

/-- Evaluation of `Metric.threePointGenKannanTwoFixedMap` at `zeroThreePoint`. -/
@[simp, grind =] lemma threePointGenKannanTwoFixedMap_zero :
    threePointGenKannanTwoFixedMap zeroThreePoint = zeroThreePoint := by
  simp [threePointGenKannanTwoFixedMap_def]

/-- Evaluation of `Metric.threePointGenKannanTwoFixedMap` at `oneThreePoint`. -/
@[simp, grind =] lemma threePointGenKannanTwoFixedMap_one :
    threePointGenKannanTwoFixedMap oneThreePoint = oneThreePoint := by
  simp [threePointGenKannanTwoFixedMap_def]

/-- Evaluation of `Metric.threePointGenKannanTwoFixedMap` at `tenThreePoint`. -/
@[simp, grind =] lemma threePointGenKannanTwoFixedMap_ten :
    threePointGenKannanTwoFixedMap tenThreePoint = zeroThreePoint := by
  norm_num [threePointGenKannanTwoFixedMap_def]

/-- `Metric.threePointGenKannanTwoFixedMap` is a generalized Kannan contraction with
$\lambda = 1 / 5$. -/
theorem isGeneralizedKannanWith_threePointGenKannanTwoFixedMap :
    IsGeneralizedKannanWith (1 / 5) threePointGenKannanTwoFixedMap := by
  refine isGeneralizedKannanWith_of_threePointReal (by norm_num) (by norm_num) ?_
  rw [trianglePerimeter_def, kannanTripleSum_def]
  simp only [threePointGenKannanTwoFixedMap_zero, threePointGenKannanTwoFixedMap_one,
    threePointGenKannanTwoFixedMap_ten, Subtype.dist_eq, coe_zeroThreePoint, coe_oneThreePoint,
    coe_tenThreePoint, Real.dist_eq]
  norm_num

/-- `Metric.threePointGenKannanTwoFixedMap` satisfies `Metric.IsGeneralizedKannan`. -/
theorem isGeneralizedKannan_threePointGenKannanTwoFixedMap :
    IsGeneralizedKannan threePointGenKannanTwoFixedMap :=
  isGeneralizedKannanWith_threePointGenKannanTwoFixedMap.isGeneralizedKannan

/-- `Metric.threePointGenKannanTwoFixedMap` is not a Kannan contraction for any $a \in \mathbb{R}$.
-/
theorem not_isKannanContraction_threePointGenKannanTwoFixedMap (a : ℝ) :
    ¬ IsKannanContraction a threePointGenKannanTwoFixedMap := by
  intro h
  have heq : zeroThreePoint = oneThreePoint :=
    h.eq_of_isFixedPt threePointGenKannanTwoFixedMap_zero threePointGenKannanTwoFixedMap_one
  norm_num [Subtype.ext_iff] at heq

/-- The fixed-point set of `Metric.threePointGenKannanTwoFixedMap` is
`{zeroThreePoint, oneThreePoint}`. -/
theorem fixedPoints_threePointGenKannanTwoFixedMap :
    fixedPoints threePointGenKannanTwoFixedMap = {zeroThreePoint, oneThreePoint} := by
  ext x; rcases threePointReal_eq_or_eq_or_eq x with rfl | rfl | rfl <;>
    simp [IsFixedPt, Subtype.ext_iff]

/-- `Metric.threePointGenKannanTwoFixedMap` attains `(fixedPoints _).encard = 2`. -/
theorem encard_fixedPoints_threePointGenKannanTwoFixedMap :
    (fixedPoints threePointGenKannanTwoFixedMap).encard = 2 := by
  have h01 : zeroThreePoint ≠ oneThreePoint := fun h ↦ by norm_num [Subtype.ext_iff] at h
  rw [fixedPoints_threePointGenKannanTwoFixedMap, Set.encard_pair h01]

/-- Natural-number fixed-point cardinality `(fixedPoints _).ncard = 2`. -/
theorem ncard_fixedPoints_threePointGenKannanTwoFixedMap :
    (fixedPoints threePointGenKannanTwoFixedMap).ncard = 2 := by
  rw [Set.ncard_def, encard_fixedPoints_threePointGenKannanTwoFixedMap]; rfl

/-- Self-map $T_4$ on `Metric.ThreePointReal` ($0 \mapsto 1$, $1 \mapsto 0$, $10 \mapsto 0$),
witnessing prime-period-two sharpness with no fixed points. -/
noncomputable def threePointPeriodTwoMap (x : ThreePointReal) : ThreePointReal :=
  if (x : ℝ) = 0 then oneThreePoint else zeroThreePoint

/-- Explicit unfolding formula for `Metric.threePointPeriodTwoMap`. -/
lemma threePointPeriodTwoMap_def :
    threePointPeriodTwoMap =
      fun x : ThreePointReal ↦ if (x : ℝ) = 0 then oneThreePoint else zeroThreePoint := rfl

/-- Evaluation of `Metric.threePointPeriodTwoMap` at `zeroThreePoint`. -/
@[simp, grind =] lemma threePointPeriodTwoMap_zero :
    threePointPeriodTwoMap zeroThreePoint = oneThreePoint := by simp [threePointPeriodTwoMap_def]

/-- Evaluation of `Metric.threePointPeriodTwoMap` at `oneThreePoint`. -/
@[simp, grind =] lemma threePointPeriodTwoMap_one :
    threePointPeriodTwoMap oneThreePoint = zeroThreePoint := by simp [threePointPeriodTwoMap_def]

/-- Evaluation of `Metric.threePointPeriodTwoMap` at `tenThreePoint`. -/
@[simp, grind =] lemma threePointPeriodTwoMap_ten :
    threePointPeriodTwoMap tenThreePoint = zeroThreePoint := by
  norm_num [threePointPeriodTwoMap_def]

/-- `Metric.threePointPeriodTwoMap` is a generalized Kannan contraction with parameter
$\lambda = 1 / 6 \in [0, 2/3)$. -/
theorem isGeneralizedKannanWith_threePointPeriodTwoMap :
    IsGeneralizedKannanWith (1 / 6) threePointPeriodTwoMap := by
  refine isGeneralizedKannanWith_of_threePointReal (by norm_num) (by norm_num) ?_
  rw [trianglePerimeter_def, kannanTripleSum_def]
  simp only [threePointPeriodTwoMap_zero, threePointPeriodTwoMap_one, threePointPeriodTwoMap_ten,
    Subtype.dist_eq, coe_zeroThreePoint, coe_oneThreePoint, coe_tenThreePoint, Real.dist_eq]
  norm_num

/-- `Metric.threePointPeriodTwoMap` satisfies `Metric.IsGeneralizedKannan`. -/
theorem isGeneralizedKannan_threePointPeriodTwoMap :
    IsGeneralizedKannan threePointPeriodTwoMap :=
  isGeneralizedKannanWith_threePointPeriodTwoMap.isGeneralizedKannan

/-- `Metric.zeroThreePoint` has minimal period $2$ under `Metric.threePointPeriodTwoMap`. -/
theorem minimalPeriod_threePointPeriodTwoMap_zero :
    minimalPeriod threePointPeriodTwoMap zeroThreePoint = 2 := by
  rw [Function.minimalPeriod_eq_two_iff]; simp [Subtype.ext_iff]

/-- `Metric.threePointPeriodTwoMap` has no fixed points in `Metric.ThreePointReal`. -/
theorem not_isFixedPt_threePointPeriodTwoMap (x : ThreePointReal) :
    ¬ IsFixedPt threePointPeriodTwoMap x := by
  rcases threePointReal_eq_or_eq_or_eq x with rfl | rfl | rfl <;>
    simp [IsFixedPt, Subtype.ext_iff]

/-- The fixed-point set of `Metric.threePointPeriodTwoMap` is empty. -/
theorem fixedPoints_threePointPeriodTwoMap_eq_empty :
    fixedPoints threePointPeriodTwoMap = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr not_isFixedPt_threePointPeriodTwoMap

end GeneralizedKannanWitnesses

end Papers.arxiv_2404_00782
