module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, "Variance-Reduced Fast
   Krasnoselkii-Mann Methods for Finite-Sum Root-Finding Problems", arXiv:2406.02413 (v4),
   https://arxiv.org/abs/2406.02413. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2406_02413.AlmostSure
public import Papers.arxiv_2406_02413.Complexity
public import Papers.arxiv_2406_02413.InclusionBFS

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Non-Degenerate Intended-Domain Witnesses and Separation Examples

This module establishes non-vacuity and separation results on `EuclideanSpace ℝ (Fin 2)` and an
infinite product Bernoulli space `MeasureTheory.Measure.infinitePi` for the formalization of
Quoc Tran-Dinh, *Variance-Reduced Fast Krasnoselkii-Mann Methods for Finite-Sum Root-Finding
Problems* (`arXiv:2406.02413v4`).

## Main declarations

- Separation examples for averaged cocoercivity:
  `averagedCocoercive_strictly_weaker_than_summand_cocoercive`,
  `cocoercive_finiteSumOp_not_isAveragedCocoercive`.
- Planar finite-sum minimax saddle-point operator ($n = 2$, distinct non-symmetric summands):
  `minimaxSaddleG`, `minimaxSaddleXStar`, `minimaxSaddleG_isAveragedCocoercive`,
  `minimaxSaddleG_isStronglyQuasiMonotoneAt`.
- Maximally $\frac{1}{8}$-co-hypomonotone non-monotone operator for BFS inclusions:
  `cohypoNegEightT`, `cohypoNegEightT_isMaximalCohypomonotone`,
  `minimaxSaddleInclusionUStar`, `minimaxSaddleBfsXStar`, `hasInclusionAssumptions_minimaxSaddle`.
- Infinite product probability space and stochastic sampling witnesses:
  `CoinSpace`, `coinMeasure`, `prodCoinMeasure`, `prodFiltration`, `svrgCoin`, `evalBatch`,
  `refreshBatch`, `isLooplessSVRG_prodCoin`, `isTwoBatchSAGA_prodCoin`.
- Recursive `(VFKM)` iterate constructors and joint convergence witnesses:
  `svrgVfkmIterate`, `sagaVfkmIterate`, `witness_AVFR4NE_sublinear_svrg`,
  `witness_AVFR4NE_sublinear_saga`, `witness_AVFR4SNE_linear_svrg`,
  `witness_AVFR4NI_inclusion_svrg`.

## Source correspondence

- `AVFR4NE_MOR2025_R2.tex` (`arXiv:2406.02413v4`), `subsec:prob_stats` (remark after `as:A1`),
  `subsec:math_model` (`eq:minimax_exam2`), `th:AVFR4NE_convergence`, `th:AVFR4NE_as_convergence`,
  `th:AVFR4SNE_convergence`, and `th:AVFR4NI_convergence`.

## Formalization notes

- None in this module.
-/

namespace Papers.arxiv_2406_02413

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Topology

public section

/-! ### Planar Euclidean Helpers -/

section PlanarHelpers

private lemma euclid2_inner (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma euclid2_norm_sq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, euclid2_inner]
  ring

end PlanarHelpers

/-! ### Separation Witnesses for Averaged Cocoercivity (`as:A1`) -/

section SeparationWitnesses

/-- Averaged $L^{-1}$-cocoercivity is strictly weaker than requiring every summand $G_i$ to be
monotone or cocoercive: on `EuclideanSpace ℝ (Fin 2)` with $G_0(x) = 3x$ and $G_1(x) = -x$,
$G$ satisfies `IsAveragedCocoercive 5 G` with $0 \in \mathrm{zer}(G)$, whereas $G_1$ is neither
monotone nor $c$-cocoercive for any $c \ge 0$. -/
theorem averagedCocoercive_strictly_weaker_than_summand_cocoercive :
    ∃ G : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      G 0 ≠ G 1 ∧
      IsAveragedCocoercive 5 G ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ MonotoneEquation.zeroSet (finiteSumOp G) ∧
      ¬ IsMonotoneOperator (G 1) ∧
      (∀ c : ℝ, 0 ≤ c → ¬ IsCocoercive c (G 1)) ∧
      ¬ ∃ c > 0, IsCocoercive c (G 1) := by
  let G : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
    | 0 => fun x ↦ (3 : ℝ) • x
    | 1 => fun x ↦ -x
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he0_zero : e₀ 0 = 1 := rfl
  have he0_one : e₀ 1 = 0 := rfl
  have hne : G 0 ≠ G 1 := by
    intro h
    have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (congrFun h e₀)
    simp only [G, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, he0_zero] at hc
    norm_num at hc
  have havg : IsAveragedCocoercive 5 G := by
    refine isAveragedCocoercive_iff.mpr ⟨by norm_num, fun x y ↦ ?_⟩
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : G 0 x - G 0 y = (3 : ℝ) • (x - y) := by simp only [G, smul_sub]
    have h1 : G 1 x - G 1 y = -(x - y) := by
      simp only [G, sub_neg_eq_add, neg_add_eq_sub, neg_sub]
    rw [h0, h1, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, norm_neg,
      real_inner_smul_left, inner_neg_left, real_inner_self_eq_norm_sq]
    norm_num
    linarith
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) ∈ MonotoneEquation.zeroSet (finiteSumOp G) := by
    rw [mem_zeroSet_finiteSumOp_iff, finiteSumOp_apply, Fin.sum_univ_two]
    simp [G]
  have hnot_mono : ¬ IsMonotoneOperator (G 1) := by
    intro hmono
    have hle := hmono e₀ 0
    have he0 : ‖e₀‖ ^ 2 = 1 := by
      rw [euclid2_norm_sq, he0_zero, he0_one]
      norm_num
    simp only [G, sub_zero, neg_zero, inner_neg_left, real_inner_self_eq_norm_sq, he0] at hle
    linarith
  have hnot_coc : ∀ c : ℝ, 0 ≤ c → ¬ IsCocoercive c (G 1) :=
    fun c hc hcoc ↦ hnot_mono (hcoc.isMonotoneOperator hc)
  refine ⟨G, hne, havg, hzero, hnot_mono, hnot_coc, ?_⟩
  rintro ⟨c, hc, hcoc⟩
  exact hnot_coc c hc.le hcoc

/-- Averaged $L^{-1}$-cocoercivity is strictly stronger than $L^{-1}$-cocoercivity of the
empirical average $G$: on `EuclideanSpace ℝ (Fin 2)` with $G_0(x) = x$ and $G_1(x) = -x$,
$G = 0$ is $L^{-1}$-cocoercive for every $L > 0$, yet $G$ fails `IsAveragedCocoercive L` for
every $L > 0$. -/
theorem cocoercive_finiteSumOp_not_isAveragedCocoercive :
    ∃ G : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      G 0 ≠ G 1 ∧
      finiteSumOp G = 0 ∧
      (∀ L : ℝ, 0 < L → IsCocoercive L⁻¹ (finiteSumOp G)) ∧
      IsCocoercive 1 (finiteSumOp G) ∧
      ¬ ∃ L : ℝ, IsAveragedCocoercive L G := by
  let G : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
    | 0 => fun x ↦ x
    | 1 => fun x ↦ -x
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he0_zero : e₀ 0 = 1 := rfl
  have he0_one : e₀ 1 = 0 := rfl
  have hne : G 0 ≠ G 1 := by
    intro h
    have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (congrFun h e₀)
    simp only [G, PiLp.neg_apply, he0_zero] at hc
    norm_num at hc
  have hzero : finiteSumOp G = 0 := by
    funext x
    rw [finiteSumOp_apply, Fin.sum_univ_two]
    simp [G]
  have hcoc_all : ∀ L : ℝ, 0 < L → IsCocoercive L⁻¹ (finiteSumOp G) := by
    intro L _ x y
    rw [hzero]
    simp
  have hnot_avg : ¬ ∃ L : ℝ, IsAveragedCocoercive L G := by
    rintro ⟨L, hL⟩
    have hineq := hL.ineq e₀ 0
    have he0 : ‖e₀‖ ^ 2 = 1 := by
      rw [euclid2_norm_sq, he0_zero, he0_one]
      norm_num
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hineq
    simp only [G, sub_zero, neg_zero, norm_neg, real_inner_self_eq_norm_sq, inner_neg_left,
      he0] at hineq
    norm_num at hineq
    have hL_pos : 0 < L := hL.pos
    linarith
  exact ⟨G, hne, hzero, hcoc_all, by simpa using hcoc_all 1 zero_lt_one, hnot_avg⟩

end SeparationWitnesses

/-! ### Non-Degenerate Planar Finite-Sum Minimax Saddle Operator -/

section MinimaxSaddleOperator

/-- Non-symmetric planar $2$-summand minimax saddle-point operator family on
`EuclideanSpace ℝ (Fin 2)`:
$G_0(z, \xi) = (2z + 2\xi - 2, -2z + 2\xi)$ and $G_1(z, \xi) = (2z, 2\xi - 2)$. -/
def minimaxSaddleG : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0 => fun x ↦ WithLp.toLp 2 ![2 * x 0 + 2 * x 1 - 2, -2 * x 0 + 2 * x 1]
  | 1 => fun x ↦ WithLp.toLp 2 ![2 * x 0, 2 * x 1 - 2]

@[simp]
theorem minimaxSaddleG_zero_apply (x : EuclideanSpace ℝ (Fin 2)) :
    minimaxSaddleG 0 x = WithLp.toLp 2 ![2 * x 0 + 2 * x 1 - 2, -2 * x 0 + 2 * x 1] := by rfl

@[simp]
theorem minimaxSaddleG_one_apply (x : EuclideanSpace ℝ (Fin 2)) :
    minimaxSaddleG 1 x = WithLp.toLp 2 ![2 * x 0, 2 * x 1 - 2] := by rfl

/-- Unique saddle-point root $x^\star = (\tfrac{1}{5}, \tfrac{3}{5})$ of
`finiteSumOp minimaxSaddleG`. -/
noncomputable def minimaxSaddleXStar : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / 5, 3 / 5]

theorem minimaxSaddleXStar_def :
    minimaxSaddleXStar = WithLp.toLp 2 ![1 / 5, 3 / 5] := by rfl

theorem minimaxSaddleG_zero_ne_one : minimaxSaddleG 0 ≠ minimaxSaddleG 1 := by
  intro h
  have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (congrFun h 0)
  simp only [minimaxSaddleG_zero_apply, minimaxSaddleG_one_apply, PiLp.zero_apply,
    Matrix.cons_val_zero] at hc
  norm_num at hc

theorem minimaxSaddleG_finiteSumOp_apply (x : EuclideanSpace ℝ (Fin 2)) :
    finiteSumOp minimaxSaddleG x = WithLp.toLp 2 ![2 * x 0 + x 1 - 1, -x 0 + 2 * x 1 - 1] := by
  rw [finiteSumOp_apply, Fin.sum_univ_two, minimaxSaddleG_zero_apply, minimaxSaddleG_one_apply]
  ext i
  fin_cases i <;> simp [PiLp.smul_apply, PiLp.add_apply] <;> ring

/-- The empirical finite-sum saddle operator `finiteSumOp minimaxSaddleG` has non-symmetric
bilinear coupling. -/
theorem minimaxSaddleG_not_symmetric :
    ⟪finiteSumOp minimaxSaddleG (WithLp.toLp 2 ![1, 0]) - finiteSumOp minimaxSaddleG 0,
        WithLp.toLp 2 ![0, 1]⟫_ℝ ≠
      ⟪finiteSumOp minimaxSaddleG (WithLp.toLp 2 ![0, 1]) - finiteSumOp minimaxSaddleG 0,
        WithLp.toLp 2 ![1, 0]⟫_ℝ := by
  simp only [minimaxSaddleG_finiteSumOp_apply, euclid2_inner, PiLp.sub_apply, PiLp.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

theorem minimaxSaddleG_zero_isCocoercive : IsCocoercive (1 / 4 : ℝ) (minimaxSaddleG 0) := by
  intro x y
  rw [euclid2_norm_sq, euclid2_inner]
  simp only [PiLp.sub_apply, minimaxSaddleG_zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

/-- Sharpness of $L_0 = 4$ for the first saddle summand: `minimaxSaddleG 0` is not
$(1/3)$-cocoercive. -/
theorem minimaxSaddleG_zero_not_isCocoercive_third :
    ¬ IsCocoercive (1 / 3 : ℝ) (minimaxSaddleG 0) := by
  intro hcoc
  have h := hcoc (WithLp.toLp 2 ![1, 0]) 0
  rw [euclid2_norm_sq, euclid2_inner] at h
  simp only [PiLp.sub_apply, minimaxSaddleG_zero_apply, PiLp.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  norm_num at h

theorem minimaxSaddleG_one_isCocoercive : IsCocoercive (1 / 4 : ℝ) (minimaxSaddleG 1) := by
  intro x y
  rw [euclid2_norm_sq, euclid2_inner]
  simp only [PiLp.sub_apply, minimaxSaddleG_one_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]

/-- `minimaxSaddleG` satisfies `IsAveragedCocoercive 3 minimaxSaddleG` with averaged constant
$L = 3$, strictly smaller than the worst-case summand constant $L_0 = 4$. -/
theorem minimaxSaddleG_isAveragedCocoercive : IsAveragedCocoercive 3 minimaxSaddleG := by
  refine isAveragedCocoercive_iff.mpr ⟨by norm_num, fun x y ↦ ?_⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  rw [euclid2_norm_sq, euclid2_norm_sq, euclid2_inner, euclid2_inner]
  simp only [PiLp.sub_apply, minimaxSaddleG_zero_apply, minimaxSaddleG_one_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

theorem minimaxSaddleG_isAveragedCocoercive_four : IsAveragedCocoercive 4 minimaxSaddleG :=
  IsAveragedCocoercive.of_isCocoercive (by norm_num) fun i ↦ by
    fin_cases i
    · simpa [one_div] using minimaxSaddleG_zero_isCocoercive
    · simpa [one_div] using minimaxSaddleG_one_isCocoercive

theorem minimaxSaddleXStar_mem_zeroSet :
    minimaxSaddleXStar ∈ MonotoneEquation.zeroSet (finiteSumOp minimaxSaddleG) := by
  rw [mem_zeroSet_finiteSumOp_iff, minimaxSaddleG_finiteSumOp_apply, minimaxSaddleXStar_def]
  ext i
  fin_cases i <;> simp <;> norm_num

theorem minimaxSaddleXStar_ne_zero : (0 : EuclideanSpace ℝ (Fin 2)) ≠ minimaxSaddleXStar := by
  intro h
  have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
  simp only [minimaxSaddleXStar_def, PiLp.zero_apply, Matrix.cons_val_zero] at hc
  norm_num at hc

theorem minimaxSaddleG_isStronglyQuasiMonotoneAt :
    IsStronglyQuasiMonotoneAt 2 (finiteSumOp minimaxSaddleG) minimaxSaddleXStar := by
  refine isStronglyQuasiMonotoneAt_iff.mpr
    ⟨by norm_num, minimaxSaddleXStar_mem_zeroSet, fun x ↦ ?_⟩
  have hxStar : finiteSumOp minimaxSaddleG minimaxSaddleXStar = 0 :=
    MonotoneEquation.mem_zeroSet_iff.mp minimaxSaddleXStar_mem_zeroSet
  rw [show ⟪finiteSumOp minimaxSaddleG x, x - minimaxSaddleXStar⟫_ℝ =
      ⟪finiteSumOp minimaxSaddleG x - finiteSumOp minimaxSaddleG minimaxSaddleXStar,
        x - minimaxSaddleXStar⟫_ℝ by rw [hxStar, sub_zero]]
  rw [euclid2_norm_sq, euclid2_inner]
  simp only [PiLp.sub_apply, minimaxSaddleG_finiteSumOp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  linarith

end MinimaxSaddleOperator

/-! ### Non-Monotone Maximally Co-Hypomonotone Inclusion Witness -/

section InclusionOperatorWitness

/-- Set-valued operator $T(u) = \{-8 u\}$ on `EuclideanSpace ℝ (Fin 2)`, which is non-monotone
yet maximally $\frac{1}{8}$-co-hypomonotone. -/
noncomputable def cohypoNegEightT :
    EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
  MonotoneOperator.ofFun (fun u : EuclideanSpace ℝ (Fin 2) ↦ -(8 : ℝ) • u)

theorem cohypoNegEightT_def :
    cohypoNegEightT =
      MonotoneOperator.ofFun (fun u : EuclideanSpace ℝ (Fin 2) ↦ -(8 : ℝ) • u) := by rfl

@[simp]
theorem cohypoNegEightT_mem_iff (u v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ cohypoNegEightT u ↔ v = -(8 : ℝ) • u := by
  rw [cohypoNegEightT_def, MonotoneOperator.mem_ofFun_iff]

theorem cohypoNegEightT_not_isSetMonotone :
    ¬ MonotoneOperator.IsSetMonotone cohypoNegEightT := by
  intro hmono
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he0_zero : e₀ 0 = 1 := rfl
  have he0_one : e₀ 1 = 0 := rfl
  have hle := hmono (x := e₀) (y := 0) (u := -(8 : ℝ) • e₀) (v := 0)
    ((cohypoNegEightT_mem_iff e₀ _).mpr rfl) ((cohypoNegEightT_mem_iff 0 0).mpr (by simp))
  have he0 : ‖e₀‖ ^ 2 = 1 := by
    rw [euclid2_norm_sq, he0_zero, he0_one]
    norm_num
  simp only [sub_zero, real_inner_smul_right, real_inner_self_eq_norm_sq, he0] at hle
  linarith

theorem cohypoNegEightT_isMaximalCohypomonotone :
    MonotoneOperator.IsMaximalCohypomonotone (1 / 8) cohypoNegEightT := by
  refine MonotoneOperator.isMaximalCohypomonotone_iff.mpr ⟨fun x y u v hu hv ↦ ?_, fun x u h ↦ ?_⟩
  · rw [cohypoNegEightT_mem_iff] at hu hv
    rw [hu, hv, ← smul_sub, norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num), mul_pow,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith
  · rw [cohypoNegEightT_mem_iff]
    let w : EuclideanSpace ℝ (Fin 2) := u + (8 : ℝ) • x
    have hineq := h (y := x - w) (v := -(8 : ℝ) • (x - w)) ((cohypoNegEightT_mem_iff _ _).mpr rfl)
    have hdiff_uv : u - (-(8 : ℝ) • (x - w)) = -(7 : ℝ) • w := by
      dsimp only [w]
      module
    have hdiff_xy : x - (x - w) = w := sub_sub_cancel x w
    rw [hdiff_uv, hdiff_xy, norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num), mul_pow,
      real_inner_smul_left, real_inner_self_eq_norm_sq] at hineq
    have hw0 : ‖w‖ ^ 2 ≤ 0 := by linarith
    have hw_norm : ‖w‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hw0 (sq_nonneg _))
    have hw_zero : w = 0 := norm_eq_zero.mp hw_norm
    dsimp only [w] at hw_zero
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hw_zero

theorem cohypoNegEightT_resolvent_half (x : EuclideanSpace ℝ (Fin 2)) :
    MonotoneOperator.resolvent cohypoNegEightT (1 / 2) x = -(1 / 3 : ℝ) • x := by
  symm
  rw [cohypoNegEightT_isMaximalCohypomonotone.eq_resolvent_iff (by norm_num)]
  refine ⟨-(8 : ℝ) • (-(1 / 3 : ℝ) • x), (cohypoNegEightT_mem_iff _ _).mpr rfl, ?_⟩
  module

/-- Inclusion root $u^\star = (-\tfrac{7}{37}, -\tfrac{5}{37})$ of `finiteSumOp minimaxSaddleG +
cohypoNegEightT`. -/
noncomputable def minimaxSaddleInclusionUStar : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(7 / 37), -(5 / 37)]

theorem minimaxSaddleInclusionUStar_def :
    minimaxSaddleInclusionUStar = WithLp.toLp 2 ![-(7 / 37), -(5 / 37)] := by rfl

/-- Unique BFS root $x^\star = (\tfrac{21}{37}, \tfrac{15}{37})$ satisfying
$J_{\frac{1}{2} T}(x^\star) = u^\star$. -/
noncomputable def minimaxSaddleBfsXStar : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![21 / 37, 15 / 37]

theorem minimaxSaddleBfsXStar_def :
    minimaxSaddleBfsXStar = WithLp.toLp 2 ![21 / 37, 15 / 37] := by rfl

theorem minimaxSaddleInclusionUStar_mem_zeroSet :
    minimaxSaddleInclusionUStar ∈
      MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd
          (MonotoneOperator.ofFun (finiteSumOp minimaxSaddleG)) cohypoNegEightT) := by
  rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
  refine ⟨finiteSumOp minimaxSaddleG minimaxSaddleInclusionUStar,
    MonotoneOperator.mem_ofFun_iff.mpr rfl,
    -(8 : ℝ) • minimaxSaddleInclusionUStar, (cohypoNegEightT_mem_iff _ _).mpr rfl, ?_⟩
  rw [minimaxSaddleG_finiteSumOp_apply, minimaxSaddleInclusionUStar_def]
  ext i
  fin_cases i <;> simp <;> norm_num

theorem minimaxSaddleBfsXStar_mem_zeroSet :
    minimaxSaddleBfsXStar ∈
      MonotoneEquation.zeroSet (bfsFiniteSumOp minimaxSaddleG cohypoNegEightT (1 / 2)) := by
  rw [MonotoneEquation.mem_zeroSet_iff, bfsFiniteSumOp_eq_bfsOp (by norm_num),
    MonotoneOperator.bfsOp_apply, cohypoNegEightT_resolvent_half,
    minimaxSaddleG_finiteSumOp_apply, minimaxSaddleBfsXStar_def]
  ext i
  fin_cases i <;> simp <;> norm_num

theorem minimaxSaddleBfsXStar_ne_zero :
    (0 : EuclideanSpace ℝ (Fin 2)) ≠ minimaxSaddleBfsXStar := by
  intro h
  have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
  simp only [minimaxSaddleBfsXStar_def, PiLp.zero_apply, Matrix.cons_val_zero] at hc
  norm_num at hc

theorem minimaxSaddle_opAdd_not_isSetMonotone :
    ¬ MonotoneOperator.IsSetMonotone
      (MonotoneOperator.opAdd
        (MonotoneOperator.ofFun (finiteSumOp minimaxSaddleG)) cohypoNegEightT) := by
  intro hmono
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he0 : ∀ {x : EuclideanSpace ℝ (Fin 2)},
      finiteSumOp minimaxSaddleG x + (-(8 : ℝ) • x) ∈
        MonotoneOperator.opAdd
          (MonotoneOperator.ofFun (finiteSumOp minimaxSaddleG)) cohypoNegEightT x := fun {x} ↦
    MonotoneOperator.mem_opAdd_iff.mpr
      ⟨finiteSumOp minimaxSaddleG x, MonotoneOperator.mem_ofFun_iff.mpr rfl,
        -(8 : ℝ) • x, (cohypoNegEightT_mem_iff _ _).mpr rfl, rfl⟩
  have hle := hmono (x := e₀) (y := 0) he0 he0
  rw [euclid2_inner] at hle
  simp only [sub_zero, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    minimaxSaddleG_finiteSumOp_apply, PiLp.zero_apply] at hle
  have h0 : e₀ 0 = 1 := rfl
  have h1 : e₀ 1 = 0 := rfl
  simp only [h0, h1, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
  norm_num at hle

/-- Complete `HasInclusionAssumptions` witness for $(G = \mathrm{minimaxSaddleG}, L_g = 4,
T = \mathrm{cohypoNegEightT}, \nu = 1/8)$ with $L_g \nu = 1/2 < 1$. -/
theorem hasInclusionAssumptions_minimaxSaddle :
    HasInclusionAssumptions 4 (1 / 8) minimaxSaddleG cohypoNegEightT where
  zeroSet_nonempty := ⟨minimaxSaddleInclusionUStar, minimaxSaddleInclusionUStar_mem_zeroSet⟩
  lg_pos := by norm_num
  nu_nonneg := by norm_num
  cocoercive_G i := by
    fin_cases i
    · simpa [one_div] using minimaxSaddleG_zero_isCocoercive
    · simpa [one_div] using minimaxSaddleG_one_isCocoercive
  maximal_T := cohypoNegEightT_isMaximalCohypomonotone
  lg_mul_nu_lt_one := by norm_num

end InclusionOperatorWitness

/-! ### Infinite Product Coin Space, Sampling Laws, and Stochastic Iterates -/

section ProductCoinSpace

/-- Infinite sequence space of triples of independent coin outcomes at each iteration
$k \in \mathbb{N}$: coordinate `(k, 0)` drives the SVRG reference switch, `(k, 1)` drives the
evaluation mini-batch, and `(k, 2)` drives the SAGA table-refresh mini-batch. -/
abbrev CoinSpace : Type := (ℕ × Fin 3) → Bool

/-- Fair Bernoulli coin measure on `Bool` with probability $1/2$ for `true` and `false`. -/
noncomputable def coinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

theorem coinMeasure_def :
    coinMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true := by rfl

local instance instIsProbabilityMeasureCoinMeasure : IsProbabilityMeasure coinMeasure := by
  refine ⟨?_⟩
  simp only [coinMeasure_def, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  norm_num [← two_mul, ENNReal.mul_inv_cancel]

private lemma coinMeasure_real_singleton (b : Bool) : coinMeasure.real {b} = 1 / 2 := by
  rw [Measure.real_def, coinMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton b),
    Measure.dirac_apply' _ (measurableSet_singleton b)]
  cases b <;> simp [ENNReal.toReal_inv, ENNReal.toReal_ofNat]

/-- Infinite product probability measure on `CoinSpace` with fair Bernoulli marginals. -/
noncomputable def prodCoinMeasure : Measure CoinSpace :=
  Measure.infinitePi (fun _ : ℕ × Fin 3 ↦ coinMeasure)

theorem prodCoinMeasure_def :
    prodCoinMeasure = Measure.infinitePi (fun _ : ℕ × Fin 3 ↦ coinMeasure) := by rfl

scoped instance instIsProbabilityMeasureProdCoinMeasure :
    IsProbabilityMeasure prodCoinMeasure := by
  rw [prodCoinMeasure_def]
  infer_instance

/-- Natural filtration on `CoinSpace` generated by coordinates with time index `< k`. -/
noncomputable def prodFiltration : Filtration ℕ (inferInstance : MeasurableSpace CoinSpace) where
  seq k := ⨆ q ∈ {q : ℕ × Fin 3 | q.1 < k},
    MeasurableSpace.comap (fun ω : CoinSpace ↦ ω q) inferInstance
  mono' _ _ hij := iSup₂_le fun q hq ↦ le_iSup₂_of_le q (lt_of_lt_of_le hq hij) le_rfl
  le' _ := iSup₂_le fun q _ ↦ (measurable_pi_apply q).comap_le

theorem prodFiltration_seq (k : ℕ) :
    prodFiltration k = ⨆ q ∈ {q : ℕ × Fin 3 | q.1 < k},
      MeasurableSpace.comap (fun ω : CoinSpace ↦ ω q) inferInstance := by rfl

/-- Bernoulli switch sequence $c_k(\omega) = \omega(k, 0)$ for loopless-SVRG. -/
def svrgCoin (k : ℕ) (ω : CoinSpace) : Bool := ω (k, 0)

@[simp]
theorem svrgCoin_apply (k : ℕ) (ω : CoinSpace) : svrgCoin k ω = ω (k, 0) := by rfl

/-- Evaluation mini-batch sequence $\mathcal{B}_k(\omega) : \mathrm{Fin}\, 1 \to \mathrm{Fin}\, 2$
of size $b = 1$ driven by coordinate `(k, 1)`. -/
def evalBatch (k : ℕ) (ω : CoinSpace) : Fin 1 → Fin 2 :=
  fun _ ↦ if ω (k, 1) then (1 : Fin 2) else 0

@[simp]
theorem evalBatch_apply (k : ℕ) (ω : CoinSpace) :
    evalBatch k ω = fun _ ↦ if ω (k, 1) then (1 : Fin 2) else 0 := by rfl

/-- Table-refresh mini-batch sequence $\widehat{\mathcal{B}}_k(\omega) \subseteq \mathrm{Fin}\, 2$
of size $b = 1$ driven by coordinate `(k, 2)`. -/
def refreshBatch (k : ℕ) (ω : CoinSpace) : Finset (Fin 2) :=
  {if ω (k, 2) then (1 : Fin 2) else 0}

@[simp]
theorem refreshBatch_apply (k : ℕ) (ω : CoinSpace) :
    refreshBatch k ω = {if ω (k, 2) then (1 : Fin 2) else 0} := by rfl

private lemma iIndep_coord_prodCoin :
    iIndep (fun q : ℕ × Fin 3 ↦ MeasurableSpace.comap (fun ω : CoinSpace ↦ ω q) inferInstance)
      prodCoinMeasure := by
  have hfun : iIndepFun (fun q (ω : CoinSpace) ↦ ω q) prodCoinMeasure := by
    rw [prodCoinMeasure_def]
    exact iIndepFun_infinitePi (X := fun (_ : ℕ × Fin 3) (b : Bool) ↦ b) (fun _ ↦ measurable_id)
  exact (iIndepFun_iff_iIndep _ _ _).mp hfun

private lemma indep_coord_iSup_of_notMem {q : ℕ × Fin 3} {S : Set (ℕ × Fin 3)} (hq : q ∉ S) :
    Indep (MeasurableSpace.comap (fun ω : CoinSpace ↦ ω q) inferInstance)
      (⨆ r ∈ S, MeasurableSpace.comap (fun ω : CoinSpace ↦ ω r) inferInstance)
      prodCoinMeasure := by
  have hdisj : Disjoint ({q} : Set (ℕ × Fin 3)) S := Set.disjoint_singleton_left.mpr hq
  have hind := indep_iSup_of_disjoint (fun r ↦ (measurable_pi_apply r).comap_le)
    iIndep_coord_prodCoin hdisj
  simpa only [iSup_singleton] using hind

private lemma prodCoinMeasure_real_coord_eq (q : ℕ × Fin 3) (b : Bool) :
    prodCoinMeasure.real {ω : CoinSpace | ω q = b} = 1 / 2 := by
  have hmap : prodCoinMeasure.map (fun ω : CoinSpace ↦ ω q) = coinMeasure := by
    rw [prodCoinMeasure_def]
    exact Measure.infinitePi_map_eval (fun _ : ℕ × Fin 3 ↦ coinMeasure) q
  rw [Measure.real_def,
    show {ω : CoinSpace | ω q = b} = (fun ω : CoinSpace ↦ ω q) ⁻¹' {b} by rfl,
    ← Measure.map_apply (measurable_pi_apply q) (measurableSet_singleton b), hmap]
  simpa [Measure.real_def] using coinMeasure_real_singleton b

private lemma measurable_singleton_bool_batch (j : Fin 3) (k : ℕ) :
    Measurable[prodFiltration (k + 1)]
      (fun ω : CoinSpace ↦ ({if ω (k, j) then (1 : Fin 2) else 0} : Finset (Fin 2))) := by
  have hcoord : Measurable[prodFiltration (k + 1)] (fun ω : CoinSpace ↦ ω (k, j)) :=
    measurable_iff_comap_le.mpr
      (le_iSup₂_of_le (k, j) (show ((k, j) : ℕ × Fin 3).1 < k + 1 from Nat.lt_succ_self k)
        le_rfl)
  exact (Measurable.of_discrete :
    Measurable (fun b : Bool ↦ ({if b then (1 : Fin 2) else 0} : Finset (Fin 2)))).comp hcoord

private lemma comap_singleton_bool_batch_le (j : Fin 3) (k : ℕ) :
    MeasurableSpace.comap
        (fun ω : CoinSpace ↦ ({if ω (k, j) then (1 : Fin 2) else 0} : Finset (Fin 2)))
        inferInstance ≤
      MeasurableSpace.comap (fun ω : CoinSpace ↦ ω (k, j)) inferInstance :=
  measurable_iff_comap_le.mp <|
    (Measurable.of_discrete :
      Measurable (fun b : Bool ↦ ({if b then (1 : Fin 2) else 0} : Finset (Fin 2)))).comp
      (comap_measurable (fun ω : CoinSpace ↦ ω (k, j)))

private lemma singleton_bool_batch_unif (j : Fin 3) (k : ℕ) {s : Finset (Fin 2)}
    (hs : s ∈ (Finset.univ : Finset (Fin 2)).powersetCard 1) :
    prodCoinMeasure.real
        {ω : CoinSpace | ({if ω (k, j) then (1 : Fin 2) else 0} : Finset (Fin 2)) = s} =
      (Nat.choose 2 1 : ℝ)⁻¹ := by
  rcases Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hs).2 with ⟨a, rfl⟩
  fin_cases a <;> dsimp
  · have hset :
        {ω : CoinSpace | ({if ω (k, j) then (1 : Fin 2) else 0} : Finset (Fin 2)) = {0}} =
          {ω : CoinSpace | ω (k, j) = false} := by
      ext ω
      cases ω (k, j) <;> simp
    rw [hset, prodCoinMeasure_real_coord_eq]
    norm_num
  · have hset :
        {ω : CoinSpace | ({if ω (k, j) then (1 : Fin 2) else 0} : Finset (Fin 2)) = {1}} =
          {ω : CoinSpace | ω (k, j) = true} := by
      ext ω
      cases ω (k, j) <;> simp
    rw [hset, prodCoinMeasure_real_coord_eq]
    norm_num

private lemma measurable_const_bool_sample (j : Fin 3) (k : ℕ) :
    Measurable[prodFiltration (k + 1)]
      (fun ω : CoinSpace ↦ fun _ : Fin 1 ↦ if ω (k, j) then (1 : Fin 2) else 0) := by
  have hcoord : Measurable[prodFiltration (k + 1)] (fun ω : CoinSpace ↦ ω (k, j)) :=
    measurable_iff_comap_le.mpr
      (le_iSup₂_of_le (k, j) (show ((k, j) : ℕ × Fin 3).1 < k + 1 from Nat.lt_succ_self k)
        le_rfl)
  exact (Measurable.of_discrete :
    Measurable (fun (b : Bool) (_ : Fin 1) ↦ if b then (1 : Fin 2) else 0)).comp hcoord

private lemma comap_const_bool_sample_le (j : Fin 3) (k : ℕ) :
    MeasurableSpace.comap
        (fun ω : CoinSpace ↦ fun _ : Fin 1 ↦ if ω (k, j) then (1 : Fin 2) else 0)
        inferInstance ≤
      MeasurableSpace.comap (fun ω : CoinSpace ↦ ω (k, j)) inferInstance :=
  measurable_iff_comap_le.mp <|
    (Measurable.of_discrete :
      Measurable (fun (b : Bool) (_ : Fin 1) ↦ if b then (1 : Fin 2) else 0)).comp
      (comap_measurable (fun ω : CoinSpace ↦ ω (k, j)))

private lemma const_bool_sample_unif (j : Fin 3) (k : ℕ) (s : Fin 1 → Fin 2) :
    prodCoinMeasure.real
        {ω : CoinSpace | (fun _ : Fin 1 ↦ if ω (k, j) then (1 : Fin 2) else 0) = s} =
      ((2 : ℝ) ^ 1)⁻¹ := by
  have hs_eq : s = (fun _ ↦ 0) ∨ s = (fun _ ↦ 1) := by
    have h0 : s 0 = 0 ∨ s 0 = 1 := by omega
    rcases h0 with h0 | h0
    · left; exact funext fun m ↦ by rw [Subsingleton.elim m 0]; exact h0
    · right; exact funext fun m ↦ by rw [Subsingleton.elim m 0]; exact h0
  rcases hs_eq with rfl | rfl
  · have hset :
        {ω : CoinSpace |
            (fun _ : Fin 1 ↦ if ω (k, j) then (1 : Fin 2) else 0) = fun _ ↦ 0} =
          {ω : CoinSpace | ω (k, j) = false} := by
      ext ω
      cases h : ω (k, j) <;> simp [funext_iff, h]
    rw [hset, prodCoinMeasure_real_coord_eq]
    norm_num
  · have hset :
        {ω : CoinSpace |
            (fun _ : Fin 1 ↦ if ω (k, j) then (1 : Fin 2) else 0) = fun _ ↦ 1} =
          {ω : CoinSpace | ω (k, j) = true} := by
      ext ω
      cases h : ω (k, j) <;> simp [funext_iff, h]
    rw [hset, prodCoinMeasure_real_coord_eq]
    norm_num

/-- Non-degenerate concrete `IsLooplessSVRG` witness on `CoinSpace` with $n = 2$, $b = 1$,
$p = 1/2$. -/
theorem isLooplessSVRG_prodCoin :
    IsLooplessSVRG prodFiltration prodCoinMeasure 2 1 (1 / 2) svrgCoin evalBatch where
  hn_pos := by decide
  hb_pos := le_rfl
  hp_pos := by norm_num
  hp_lt_one := by norm_num
  c_meas k _ := measurable_iff_comap_le.mpr
    (le_iSup₂_of_le (k, 0) (show ((k, 0) : ℕ × Fin 3).1 < k + 1 from Nat.lt_succ_self k) le_rfl)
  c_indep k _ := indep_coord_iSup_of_notMem (by simp)
  c_prob_true k _ := prodCoinMeasure_real_coord_eq (k, 0) true
  B_meas k := measurable_const_bool_sample 1 k
  B_indep k _ := by
    have hnot : (k, (1 : Fin 3)) ∉ {q : ℕ × Fin 3 | q.1 < k} ∪ {(k, (0 : Fin 3))} := by
      simp
    refine indep_of_indep_of_le (indep_coord_iSup_of_notMem hnot)
      (comap_const_bool_sample_le 1 k) (sup_le ?_ ?_)
    · exact iSup₂_le fun q hq ↦ le_iSup₂_of_le q (Set.mem_union_left _ hq) le_rfl
    · exact le_iSup₂_of_le (k, (0 : Fin 3)) (Set.mem_union_right _ rfl) le_rfl
  B_unif k _ s := const_bool_sample_unif 1 k s

/-- Non-degenerate concrete `IsTwoBatchSAGA` witness on `CoinSpace` with $n = 2$, $b = 1$. -/
theorem isTwoBatchSAGA_prodCoin :
    IsTwoBatchSAGA prodFiltration prodCoinMeasure 2 1 refreshBatch evalBatch where
  hb_pos := le_rfl
  hb_le := by decide
  Bhat_mem k ω := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton _⟩
  Bhat_meas k := measurable_singleton_bool_batch 2 k
  Bhat_indep k _ :=
    indep_of_indep_of_le_left (indep_coord_iSup_of_notMem (by simp))
      (comap_singleton_bool_batch_le 2 k)
  Bhat_unif k _ s hs := singleton_bool_batch_unif 2 k hs
  B_meas k := measurable_const_bool_sample 1 k
  B_indep k _ := by
    have hnot : (k, (1 : Fin 3)) ∉ {q : ℕ × Fin 3 | q.1 < k} ∪ {(k, (2 : Fin 3))} := by
      simp
    refine indep_of_indep_of_le (indep_coord_iSup_of_notMem hnot)
      (comap_const_bool_sample_le 1 k) (sup_le ?_ ?_)
    · exact iSup₂_le fun q hq ↦ le_iSup₂_of_le q (Set.mem_union_left _ hq) le_rfl
    · exact le_iSup₂_of_le (k, (2 : Fin 3)) (Set.mem_union_right _ rfl)
        (comap_singleton_bool_batch_le 2 k)
  B_unif k _ s := const_bool_sample_unif 1 k s

/-! ### Recursive `(VFKM)` Iterate Constructors for SVRG and SAGA -/

private lemma stronglyMeasurable_bool_ite {E : Type*} [NormedAddCommGroup E]
    {m : MeasurableSpace CoinSpace} {c : CoinSpace → Bool} (hc : Measurable[m] c)
    {f₁ f₀ : CoinSpace → E} (hf₁ : StronglyMeasurable[m] f₁) (hf₀ : StronglyMeasurable[m] f₀) :
    StronglyMeasurable[m] (fun ω ↦ if c ω then f₁ ω else f₀ ω) := by
  have hs : MeasurableSet[m] {ω : CoinSpace | c ω = true} := hc (measurableSet_singleton true)
  have heq : (fun ω ↦ if c ω then f₁ ω else f₀ ω) =
      {ω : CoinSpace | c ω = true}.indicator f₁ +
        {ω : CoinSpace | c ω = true}ᶜ.indicator f₀ := by
    ext ω
    by_cases h : c ω = true <;> simp [h]
  rw [heq]
  exact (hf₁.indicator hs).add (hf₀.indicator hs.compl)

private lemma sampleBatchAvg_evalBatch {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : Fin 2 → E) (k : ℕ) (ω : CoinSpace) :
    sampleBatchAvg v (evalBatch k ω) = if ω (k, 1) then v 1 else v 0 := by
  rw [evalBatch_apply, sampleBatchAvg_def]
  cases ω (k, 1) <;> simp

private noncomputable def svrgVfkmState {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : Fin 2 → E → E) (θ γ η : ℕ → ℝ) (x₀ : E) :
    ℕ → (CoinSpace → E) × (CoinSpace → E) × (CoinSpace → E)
  | 0 => (fun _ ↦ x₀, fun _ ↦ x₀, fun _ ↦ x₀)
  | k + 1 =>
      let st := svrgVfkmState G θ γ η x₀ k
      let s := fun ω ↦
        (1 - γ k) • (finiteSumOp G (st.2.2 ω) -
            sampleBatchAvg (fun i ↦ G i (st.2.2 ω)) (evalBatch k ω)) +
          sampleBatchAvg (fun i ↦ G i (st.1 ω)) (evalBatch k ω) -
          γ k • sampleBatchAvg (fun i ↦ G i (st.2.1 ω)) (evalBatch k ω)
      (fun ω ↦ st.1 ω + θ k • (st.1 ω - st.2.1 ω) - η k • s ω,
        st.1,
        fun ω ↦ if svrgCoin (k + 1) ω then st.1 ω else st.2.2 ω)

/-- Recursive `(VFKM)` iterate sequence driven by the loopless-SVRG estimator on `CoinSpace`. -/
noncomputable def svrgVfkmIterate {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : Fin 2 → E → E) (θ γ η : ℕ → ℝ) (x₀ : E) (k : ℕ) : CoinSpace → E :=
  (svrgVfkmState G θ γ η x₀ k).1

@[simp]
theorem svrgVfkmIterate_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : Fin 2 → E → E) (θ γ η : ℕ → ℝ) (x₀ : E) (ω : CoinSpace) :
    svrgVfkmIterate G θ γ η x₀ 0 ω = x₀ := by rfl

private lemma svrgVfkmState_snd_fst_eq_xPrev {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : Fin 2 → E → E) (θ γ η : ℕ → ℝ) (x₀ : E) (k : ℕ) (ω : CoinSpace) :
    (svrgVfkmState G θ γ η x₀ k).2.1 ω = xPrev (svrgVfkmIterate G θ γ η x₀) k ω := by
  cases k with
  | zero => rw [xPrev_apply, xPrev_zero]; rfl
  | succ m => rw [xPrev_apply, xPrev_succ]; rfl

private lemma svrgVfkmState_snd_snd_eq_svrgRef {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : Fin 2 → E → E) (θ γ η : ℕ → ℝ) (x₀ : E) (k : ℕ) (ω : CoinSpace) :
    (svrgVfkmState G θ γ η x₀ k).2.2 ω =
      svrgRef (svrgVfkmIterate G θ γ η x₀) svrgCoin k ω := by
  induction k with
  | zero => rw [svrgRef_zero]; rfl
  | succ m ih =>
    change (if svrgCoin (m + 1) ω then (svrgVfkmState G θ γ η x₀ m).1 ω
      else (svrgVfkmState G θ γ η x₀ m).2.2 ω) = _
    rw [svrgRef_succ, ih]
    rfl

theorem svrgVfkmIterate_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : Fin 2 → E → E) (θ γ η : ℕ → ℝ) (x₀ : E) (k : ℕ) (ω : CoinSpace) :
    svrgVfkmIterate G θ γ η x₀ (k + 1) ω =
      svrgVfkmIterate G θ γ η x₀ k ω +
        θ k • (svrgVfkmIterate G θ γ η x₀ k ω - xPrev (svrgVfkmIterate G θ γ η x₀) k ω) -
        η k • svrgSTilde G γ (svrgVfkmIterate G θ γ η x₀)
          (svrgRef (svrgVfkmIterate G θ γ η x₀) svrgCoin) evalBatch k ω := by
  rw [svrgSTilde_apply]
  simp only [svrgVfkmIterate, svrgVfkmState]
  rw [svrgVfkmState_snd_fst_eq_xPrev, svrgVfkmState_snd_snd_eq_svrgRef]

/-- `svrgVfkmIterate` satisfies `IsVFKM` wrt `prodFiltration` whenever `G` is averaged
cocoercive. -/
theorem isVFKM_svrgVfkmIterate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {G : Fin 2 → E → E} (hG : IsAveragedCocoercive L G) (θ γ η : ℕ → ℝ) (x₀ : E) :
    IsVFKM (finiteSumOp G) θ γ η prodFiltration (svrgVfkmIterate G θ γ η x₀)
      (svrgSTilde G γ (svrgVfkmIterate G θ γ η x₀)
        (svrgRef (svrgVfkmIterate G θ γ η x₀) svrgCoin) evalBatch) := by
  have hstate : ∀ k,
      StronglyMeasurable[prodFiltration k] (svrgVfkmState G θ γ η x₀ k).1 ∧
      StronglyMeasurable[prodFiltration k] (svrgVfkmState G θ γ η x₀ k).2.1 ∧
      StronglyMeasurable[prodFiltration (k + 1)] (svrgVfkmState G θ γ η x₀ k).2.2 := by
    intro k
    induction k with
    | zero => exact ⟨stronglyMeasurable_const, stronglyMeasurable_const, stronglyMeasurable_const⟩
    | succ m ih =>
      have hx1 : StronglyMeasurable[prodFiltration (m + 1)] (svrgVfkmState G θ γ η x₀ m).1 :=
        ih.1.mono (prodFiltration.mono m.le_succ)
      have hp1 : StronglyMeasurable[prodFiltration (m + 1)] (svrgVfkmState G θ γ η x₀ m).2.1 :=
        ih.2.1.mono (prodFiltration.mono m.le_succ)
      have hw1 : StronglyMeasurable[prodFiltration (m + 1)] (svrgVfkmState G θ γ η x₀ m).2.2 :=
        ih.2.2
      have hcoord1 : Measurable[prodFiltration (m + 1)] (fun ω : CoinSpace ↦ ω (m, 1)) :=
        measurable_iff_comap_le.mpr
          (le_iSup₂_of_le (m, (1 : Fin 3))
            (show ((m, (1 : Fin 3)) : ℕ × Fin 3).1 < m + 1 from Nat.lt_succ_self m) le_rfl)
      have hmb_w : StronglyMeasurable[prodFiltration (m + 1)]
          (fun ω ↦ sampleBatchAvg (fun i ↦ G i ((svrgVfkmState G θ γ η x₀ m).2.2 ω))
            (evalBatch m ω)) := by
        simp_rw [sampleBatchAvg_evalBatch]
        exact stronglyMeasurable_bool_ite hcoord1
          (hG.stronglyMeasurable_component 1 hw1) (hG.stronglyMeasurable_component 0 hw1)
      have hmb_x : StronglyMeasurable[prodFiltration (m + 1)]
          (fun ω ↦ sampleBatchAvg (fun i ↦ G i ((svrgVfkmState G θ γ η x₀ m).1 ω))
            (evalBatch m ω)) := by
        simp_rw [sampleBatchAvg_evalBatch]
        exact stronglyMeasurable_bool_ite hcoord1
          (hG.stronglyMeasurable_component 1 hx1) (hG.stronglyMeasurable_component 0 hx1)
      have hmb_p : StronglyMeasurable[prodFiltration (m + 1)]
          (fun ω ↦ sampleBatchAvg (fun i ↦ G i ((svrgVfkmState G θ γ η x₀ m).2.1 ω))
            (evalBatch m ω)) := by
        simp_rw [sampleBatchAvg_evalBatch]
        exact stronglyMeasurable_bool_ite hcoord1
          (hG.stronglyMeasurable_component 1 hp1) (hG.stronglyMeasurable_component 0 hp1)
      have hs_m : StronglyMeasurable[prodFiltration (m + 1)] (fun ω ↦
          (1 - γ m) • (finiteSumOp G ((svrgVfkmState G θ γ η x₀ m).2.2 ω) -
              sampleBatchAvg (fun i ↦ G i ((svrgVfkmState G θ γ η x₀ m).2.2 ω))
                (evalBatch m ω)) +
            sampleBatchAvg (fun i ↦ G i ((svrgVfkmState G θ γ η x₀ m).1 ω)) (evalBatch m ω) -
            γ m • sampleBatchAvg (fun i ↦ G i ((svrgVfkmState G θ γ η x₀ m).2.1 ω))
              (evalBatch m ω)) :=
        ((((hG.stronglyMeasurable_finiteSumOp hw1).sub hmb_w).const_smul (1 - γ m)).add hmb_x).sub
          (hmb_p.const_smul (γ m))
      have hx_next : StronglyMeasurable[prodFiltration (m + 1)]
          (svrgVfkmState G θ γ η x₀ (m + 1)).1 :=
        (hx1.add ((hx1.sub hp1).const_smul (θ m))).sub (hs_m.const_smul (η m))
      have hw_next : StronglyMeasurable[prodFiltration (m + 2)]
          (svrgVfkmState G θ γ η x₀ (m + 1)).2.2 :=
        stronglyMeasurable_bool_ite (isLooplessSVRG_prodCoin.c_meas (m + 1) (by omega))
          (hx1.mono (prodFiltration.mono (m + 1).le_succ))
          (hw1.mono (prodFiltration.mono (m + 1).le_succ))
      exact ⟨hx_next, hx1, hw_next⟩
  have hx_meas : ∀ k, StronglyMeasurable[prodFiltration k] (svrgVfkmIterate G θ γ η x₀ k) :=
    fun k ↦ (hstate k).1
  have hw_meas : ∀ k, StronglyMeasurable[prodFiltration (k + 1)]
      (svrgRef (svrgVfkmIterate G θ γ η x₀) svrgCoin k) :=
    stronglyMeasurable_svrgRef hx_meas isLooplessSVRG_prodCoin.c_meas
  refine
    { adapted_x := hx_meas
      adapted_sTilde := stronglyMeasurable_svrgSTilde hG γ hx_meas hw_meas
        isLooplessSVRG_prodCoin.B_meas
      init_sTilde := svrgSTilde_zero G γ _ svrgCoin evalBatch
      step := svrgVfkmIterate_succ G θ γ η x₀ }

private noncomputable def sagaVfkmState {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : Fin 2 → E → E) (θ γ η : ℕ → ℝ) (x₀ : E) :
    ℕ → (CoinSpace → E) × (CoinSpace → E) × (CoinSpace → Fin 2 → E)
  | 0 => (fun _ ↦ x₀, fun _ ↦ x₀, fun _ i ↦ G i x₀)
  | k + 1 =>
      let st := sagaVfkmState G θ γ η x₀ k
      let s := fun ω ↦
        ((1 - γ k) * (2 : ℝ)⁻¹) • ∑ i : Fin 2, st.2.2 ω i +
          sampleBatchAvg (fun i ↦ G i (st.1 ω)) (evalBatch k ω) -
          γ k • sampleBatchAvg (fun i ↦ G i (st.2.1 ω)) (evalBatch k ω) -
          (1 - γ k) • sampleBatchAvg (fun i ↦ st.2.2 ω i) (evalBatch k ω)
      (fun ω ↦ st.1 ω + θ k • (st.1 ω - st.2.1 ω) - η k • s ω,
        st.1,
        fun ω i ↦ if i ∈ refreshBatch (k + 1) ω then G i (st.1 ω) else st.2.2 ω i)

/-- Recursive `(VFKM)` iterate sequence driven by the repaired two-batch SAGA estimator on
`CoinSpace`. -/
noncomputable def sagaVfkmIterate {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : Fin 2 → E → E) (θ γ η : ℕ → ℝ) (x₀ : E) (k : ℕ) : CoinSpace → E :=
  (sagaVfkmState G θ γ η x₀ k).1

@[simp]
theorem sagaVfkmIterate_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : Fin 2 → E → E) (θ γ η : ℕ → ℝ) (x₀ : E) (ω : CoinSpace) :
    sagaVfkmIterate G θ γ η x₀ 0 ω = x₀ := by rfl

private lemma sagaVfkmState_snd_fst_eq_xPrev {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : Fin 2 → E → E) (θ γ η : ℕ → ℝ) (x₀ : E) (k : ℕ) (ω : CoinSpace) :
    (sagaVfkmState G θ γ η x₀ k).2.1 ω = xPrev (sagaVfkmIterate G θ γ η x₀) k ω := by
  cases k with
  | zero => rw [xPrev_apply, xPrev_zero]; rfl
  | succ m => rw [xPrev_apply, xPrev_succ]; rfl

private lemma sagaVfkmState_snd_snd_eq_sagaTable {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : Fin 2 → E → E) (θ γ η : ℕ → ℝ) (x₀ : E) (k : ℕ) (ω : CoinSpace) (i : Fin 2) :
    (sagaVfkmState G θ γ η x₀ k).2.2 ω i =
      sagaTable G (sagaVfkmIterate G θ γ η x₀) refreshBatch k ω i := by
  induction k with
  | zero => rw [sagaTable_zero]; rfl
  | succ m ih =>
    change (if i ∈ refreshBatch (m + 1) ω then G i ((sagaVfkmState G θ γ η x₀ m).1 ω)
      else (sagaVfkmState G θ γ η x₀ m).2.2 ω i) = _
    rw [sagaTable_succ, ih]
    rfl

theorem sagaVfkmIterate_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : Fin 2 → E → E) (θ γ η : ℕ → ℝ) (x₀ : E) (k : ℕ) (ω : CoinSpace) :
    sagaVfkmIterate G θ γ η x₀ (k + 1) ω =
      sagaVfkmIterate G θ γ η x₀ k ω +
        θ k • (sagaVfkmIterate G θ γ η x₀ k ω - xPrev (sagaVfkmIterate G θ γ η x₀) k ω) -
        η k • sagaSTilde G γ (sagaVfkmIterate G θ γ η x₀)
          (sagaTable G (sagaVfkmIterate G θ γ η x₀) refreshBatch) evalBatch k ω := by
  rw [sagaSTilde_apply]
  simp only [sagaVfkmIterate, sagaVfkmState]
  rw [sagaVfkmState_snd_fst_eq_xPrev]
  simp_rw [sagaVfkmState_snd_snd_eq_sagaTable]
  rfl

/-- `sagaVfkmIterate` satisfies `IsVFKM` wrt `prodFiltration` whenever `G` is averaged
cocoercive. -/
theorem isVFKM_sagaVfkmIterate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {G : Fin 2 → E → E} (hG : IsAveragedCocoercive L G) (θ γ η : ℕ → ℝ) (x₀ : E) :
    IsVFKM (finiteSumOp G) θ γ η prodFiltration (sagaVfkmIterate G θ γ η x₀)
      (sagaSTilde G γ (sagaVfkmIterate G θ γ η x₀)
        (sagaTable G (sagaVfkmIterate G θ γ η x₀) refreshBatch) evalBatch) := by
  have hstate : ∀ k,
      StronglyMeasurable[prodFiltration k] (sagaVfkmState G θ γ η x₀ k).1 ∧
      StronglyMeasurable[prodFiltration k] (sagaVfkmState G θ γ η x₀ k).2.1 ∧
      ∀ i : Fin 2, StronglyMeasurable[prodFiltration (k + 1)]
        (fun ω ↦ (sagaVfkmState G θ γ η x₀ k).2.2 ω i) := by
    intro k
    induction k with
    | zero =>
      exact ⟨stronglyMeasurable_const, stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const⟩
    | succ m ih =>
      have hx1 : StronglyMeasurable[prodFiltration (m + 1)] (sagaVfkmState G θ γ η x₀ m).1 :=
        ih.1.mono (prodFiltration.mono m.le_succ)
      have hp1 : StronglyMeasurable[prodFiltration (m + 1)] (sagaVfkmState G θ γ η x₀ m).2.1 :=
        ih.2.1.mono (prodFiltration.mono m.le_succ)
      have ht1 : ∀ i : Fin 2, StronglyMeasurable[prodFiltration (m + 1)]
          (fun ω ↦ (sagaVfkmState G θ γ η x₀ m).2.2 ω i) := ih.2.2
      have hcoord1 : Measurable[prodFiltration (m + 1)] (fun ω : CoinSpace ↦ ω (m, 1)) :=
        measurable_iff_comap_le.mpr
          (le_iSup₂_of_le (m, (1 : Fin 3))
            (show ((m, (1 : Fin 3)) : ℕ × Fin 3).1 < m + 1 from Nat.lt_succ_self m) le_rfl)
      have hsum_t : StronglyMeasurable[prodFiltration (m + 1)]
          (fun ω ↦ ∑ i : Fin 2, (sagaVfkmState G θ γ η x₀ m).2.2 ω i) :=
        Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ht1 i
      have hmb_x : StronglyMeasurable[prodFiltration (m + 1)]
          (fun ω ↦ sampleBatchAvg (fun i ↦ G i ((sagaVfkmState G θ γ η x₀ m).1 ω))
            (evalBatch m ω)) := by
        simp_rw [sampleBatchAvg_evalBatch]
        exact stronglyMeasurable_bool_ite hcoord1
          (hG.stronglyMeasurable_component 1 hx1) (hG.stronglyMeasurable_component 0 hx1)
      have hmb_p : StronglyMeasurable[prodFiltration (m + 1)]
          (fun ω ↦ sampleBatchAvg (fun i ↦ G i ((sagaVfkmState G θ γ η x₀ m).2.1 ω))
            (evalBatch m ω)) := by
        simp_rw [sampleBatchAvg_evalBatch]
        exact stronglyMeasurable_bool_ite hcoord1
          (hG.stronglyMeasurable_component 1 hp1) (hG.stronglyMeasurable_component 0 hp1)
      have hmb_t : StronglyMeasurable[prodFiltration (m + 1)]
          (fun ω ↦ sampleBatchAvg (fun i ↦ (sagaVfkmState G θ γ η x₀ m).2.2 ω i)
            (evalBatch m ω)) := by
        simp_rw [sampleBatchAvg_evalBatch]
        exact stronglyMeasurable_bool_ite hcoord1 (ht1 1) (ht1 0)
      have hs_m : StronglyMeasurable[prodFiltration (m + 1)] (fun ω ↦
          ((1 - γ m) * (2 : ℝ)⁻¹) • ∑ i : Fin 2, (sagaVfkmState G θ γ η x₀ m).2.2 ω i +
            sampleBatchAvg (fun i ↦ G i ((sagaVfkmState G θ γ η x₀ m).1 ω)) (evalBatch m ω) -
            γ m • sampleBatchAvg (fun i ↦ G i ((sagaVfkmState G θ γ η x₀ m).2.1 ω))
              (evalBatch m ω) -
            (1 - γ m) • sampleBatchAvg (fun i ↦ (sagaVfkmState G θ γ η x₀ m).2.2 ω i)
              (evalBatch m ω)) :=
        (((hsum_t.const_smul _).add hmb_x).sub (hmb_p.const_smul (γ m))).sub
          (hmb_t.const_smul (1 - γ m))
      have hx_next : StronglyMeasurable[prodFiltration (m + 1)]
          (sagaVfkmState G θ γ η x₀ (m + 1)).1 :=
        (hx1.add ((hx1.sub hp1).const_smul (θ m))).sub (hs_m.const_smul (η m))
      have ht_next : ∀ i : Fin 2, StronglyMeasurable[prodFiltration (m + 2)]
          (fun ω ↦ (sagaVfkmState G θ γ η x₀ (m + 1)).2.2 ω i) := fun i ↦ by
        have hdec : Measurable[prodFiltration (m + 2)]
            (fun ω ↦ decide (i ∈ refreshBatch (m + 1) ω)) :=
          (Measurable.of_discrete : Measurable (fun s : Finset (Fin 2) ↦ decide (i ∈ s))).comp
            (isTwoBatchSAGA_prodCoin.Bhat_meas (m + 1))
        change StronglyMeasurable[prodFiltration (m + 2)]
          (fun ω ↦ if i ∈ refreshBatch (m + 1) ω then G i ((sagaVfkmState G θ γ η x₀ m).1 ω)
            else (sagaVfkmState G θ γ η x₀ m).2.2 ω i)
        simpa only [decide_eq_true_eq] using stronglyMeasurable_bool_ite hdec
          (hG.stronglyMeasurable_component i (hx1.mono (prodFiltration.mono (m + 1).le_succ)))
          ((ht1 i).mono (prodFiltration.mono (m + 1).le_succ))
      exact ⟨hx_next, hx1, ht_next⟩
  have hx_meas : ∀ k, StronglyMeasurable[prodFiltration k] (sagaVfkmIterate G θ γ η x₀ k) :=
    fun k ↦ (hstate k).1
  have ht_meas : ∀ k i, StronglyMeasurable[prodFiltration (k + 1)]
      (fun ω ↦ sagaTable G (sagaVfkmIterate G θ γ η x₀) refreshBatch k ω i) :=
    stronglyMeasurable_sagaTable hG hx_meas isTwoBatchSAGA_prodCoin.Bhat_mem
      isTwoBatchSAGA_prodCoin.Bhat_meas
  refine
    { adapted_x := hx_meas
      adapted_sTilde := stronglyMeasurable_sagaSTilde hG γ hx_meas ht_meas
        isTwoBatchSAGA_prodCoin.B_meas
      init_sTilde := sagaSTilde_zero G γ _ refreshBatch evalBatch
      step := sagaVfkmIterate_succ G θ γ η x₀ }

end ProductCoinSpace

/-! ### Joint Non-Degenerate Witnesses for All Main Convergence Theorems -/

section MainTheoremWitnesses

private lemma sublinearGamma_three_prop (k : ℕ) :
    sublinearGamma 3 k ≠ 1 ∧ |sublinearGamma 3 k| ≤ 1 := by
  refine ⟨sublinearGamma_ne_one (by norm_num) k, ?_⟩
  rw [sublinearGamma_apply, abs_of_nonneg (by positivity), div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma minimaxSaddle_svrg_sublinear_betaBar :
    betaBarSublinear 3 (svrgRho (1 / 2)) (svrgTheta 1 (1 / 2)) (svrgThetaHat 1 (1 / 2)) 3 =
      1 / 315 := by
  rw [betaBarSublinear_def, svrgRho_apply, svrgTheta_apply, svrgThetaHat_apply]
  norm_num

private lemma minimaxSaddle_saga_sublinear_betaBar :
    betaBarSublinear 3 (sagaRho 2 1) (sagaTheta 2 1) (sagaThetaHat 2 1) 3 = 1 / 507 := by
  rw [betaBarSublinear_def, sagaRho_apply, sagaTheta_apply, sagaThetaHat_apply]
  norm_num

private lemma minimaxSaddle_bfs_sublinear_betaBar :
    betaBarSublinear 3 (svrgRho (1 / 2)) (svrgTheta 1 (1 / 2)) (svrgThetaHat 1 (1 / 2))
        (bfsLipschitzConst 4 (1 / 8) (1 / 2)) =
      1 / 420 := by
  rw [betaBarSublinear_def, bfsLipschitzConst_def, svrgRho_apply, svrgTheta_apply,
    svrgThetaHat_apply]
  norm_num

private lemma exists_coin_pair_ne_of_coord_zero_ne
    {f : CoinSpace → EuclideanSpace ℝ (Fin 2)}
    (h : f (fun _ ↦ false) 0 ≠ f (fun _ ↦ true) 0) :
    ∃ ω₀ ω₁ : CoinSpace, f ω₀ ≠ f ω₁ :=
  ⟨fun _ ↦ false, fun _ ↦ true, fun heq ↦ h (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq)⟩

private lemma svrgVfkmIterate_one_eq_neg_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {G : Fin 2 → E → E} (hG : IsAveragedCocoercive L G)
    (θ : ℕ → ℝ) {γ : ℕ → ℝ} (hγ0 : γ 0 = 0) (η : ℕ → ℝ) (ω : CoinSpace) :
    svrgVfkmIterate G θ γ η 0 1 ω = -(η 0 • finiteSumOp G 0) := by
  have h0 := (isVFKM_svrgVfkmIterate hG θ γ η 0).step_zero hγ0 ω
  rwa [svrgVfkmIterate_zero, sub_zero] at h0

private lemma svrgVfkmIterate_two_exists_ne
    (G : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (θ γ η : ℕ → ℝ) {v : EuclideanSpace ℝ (Fin 2)}
    (hx1 : ∀ ω, svrgVfkmIterate G θ γ η 0 1 ω = v)
    (hne : (v + θ 1 • v - η 1 • ((1 - γ 1) • (finiteSumOp G 0 - G 0 0) +
        G 0 v - γ 1 • G 0 0)) 0 ≠
      (v + θ 1 • v - η 1 • ((1 - γ 1) • (finiteSumOp G 0 - G 1 0) +
        G 1 v - γ 1 • G 1 0)) 0) :
    ∃ ω₀ ω₁ : CoinSpace,
      svrgVfkmIterate G θ γ η 0 2 ω₀ ≠ svrgVfkmIterate G θ γ η 0 2 ω₁ := by
  refine exists_coin_pair_ne_of_coord_zero_ne fun hc ↦ hne ?_
  rw [svrgVfkmIterate_succ _ _ _ _ _ 1, svrgVfkmIterate_succ _ _ _ _ _ 1] at hc
  simp only [svrgSTilde_apply, svrgRef_succ, svrgRef_zero, xPrev_apply, xPrev_succ,
    svrgVfkmIterate_zero, svrgCoin_apply, evalBatch_apply, Bool.false_eq_true, ↓reduceIte,
    sampleBatchAvg_apply, Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul, sub_zero] at hc
  rwa [hx1, hx1] at hc

private lemma sagaVfkmIterate_one_eq_neg_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {G : Fin 2 → E → E} (hG : IsAveragedCocoercive L G)
    (θ : ℕ → ℝ) {γ : ℕ → ℝ} (hγ0 : γ 0 = 0) (η : ℕ → ℝ) (ω : CoinSpace) :
    sagaVfkmIterate G θ γ η 0 1 ω = -(η 0 • finiteSumOp G 0) := by
  have h0 := (isVFKM_sagaVfkmIterate hG θ γ η 0).step_zero hγ0 ω
  rwa [sagaVfkmIterate_zero, sub_zero] at h0

/-- Joint non-degenerate witness for `th_AVFR4NE_convergence` and `th_AVFR4NE_as_convergence`
with loopless-SVRG on the planar saddle operator `minimaxSaddleG` ($n = 2$, $L = 3$, $r = 3$,
$\beta = 1/400$, $x_0 = 0 \ne x^\star$). -/
theorem witness_AVFR4NE_sublinear_svrg :
    let beta : ℝ := 1 / 400
    let x := svrgVfkmIterate minimaxSaddleG (sublinearTheta 3) (sublinearGamma 3)
      (sublinearEta 3 beta) 0
    let sTilde := svrgSTilde minimaxSaddleG (sublinearGamma 3) x (svrgRef x svrgCoin) evalBatch
    let delta := svrgDelta minimaxSaddleG (sublinearGamma 3) x (svrgRef x svrgCoin) 1
    (0 : EuclideanSpace ℝ (Fin 2)) ≠ minimaxSaddleXStar ∧
    (∃ ω₀ ω₁ : CoinSpace, x 2 ω₀ ≠ x 2 ω₁) ∧
    IsAveragedCocoercive 3 minimaxSaddleG ∧
    IsLooplessSVRG prodFiltration prodCoinMeasure 2 1 (1 / 2) svrgCoin evalBatch ∧
    IsVFKM (finiteSumOp minimaxSaddleG) (sublinearTheta 3) (sublinearGamma 3)
      (sublinearEta 3 beta) prodFiltration x sTilde ∧
    IsVarianceReducedEstimator minimaxSaddleG (sublinearGamma 3) prodFiltration prodCoinMeasure x
      sTilde (svrgRho (1 / 2)) (svrgTheta 1 (1 / 2)) (svrgThetaHat 1 (1 / 2)) delta ∧
    (Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖finiteSumOp minimaxSaddleG (x k ω)‖ ^ 2
        ∂prodCoinMeasure) atTop (𝓝 0) ∧
      (∀ ε > 0, ∀ k : ℕ,
        Real.sqrt (sublinearC3 3 (svrgRho (1 / 2)) (svrgTheta 1 (1 / 2))
            (svrgThetaHat 1 (1 / 2)) 3 beta) *
          ‖(0 : EuclideanSpace ℝ (Fin 2)) - minimaxSaddleXStar‖ / (beta * ε) ≤ (k : ℝ) + 2 →
          ∫ ω, ‖finiteSumOp minimaxSaddleG (x k ω)‖ ^ 2 ∂prodCoinMeasure ≤ ε ^ 2)) ∧
    (∃ xLim : CoinSpace → EuclideanSpace ℝ (Fin 2), Measurable xLim ∧
      (∀ ω, xLim ω ∈ MonotoneEquation.zeroSet (finiteSumOp minimaxSaddleG)) ∧
      ∀ᵐ ω ∂prodCoinMeasure, Tendsto (fun k ↦ x k ω) atTop (𝓝 (xLim ω))) := by
  intro beta x sTilde delta
  have hVFKM : IsVFKM (finiteSumOp minimaxSaddleG) (sublinearTheta 3) (sublinearGamma 3)
      (sublinearEta 3 beta) prodFiltration x sTilde :=
    isVFKM_svrgVfkmIterate minimaxSaddleG_isAveragedCocoercive _ _ _ 0
  have hVR : IsVarianceReducedEstimator minimaxSaddleG (sublinearGamma 3) prodFiltration
      prodCoinMeasure x sTilde (svrgRho (1 / 2)) (svrgTheta 1 (1 / 2)) (svrgThetaHat 1 (1 / 2))
      delta :=
    isVarianceReducedEstimator_svrg minimaxSaddleG_isAveragedCocoercive sublinearGamma_three_prop
      isLooplessSVRG_prodCoin hVFKM (memLp_const (0 : EuclideanSpace ℝ (Fin 2)))
  have hβ_lt : beta <
      betaBarSublinear 3 (svrgRho (1 / 2)) (svrgTheta 1 (1 / 2)) (svrgThetaHat 1 (1 / 2)) 3 := by
    rw [minimaxSaddle_svrg_sublinear_betaBar]
    norm_num [beta]
  have hΔ0 : delta 0 =ᵐ[prodCoinMeasure] 0 :=
    Eventually.of_forall (svrgDelta_zero minimaxSaddleG (sublinearGamma 3) x svrgCoin 1)
  obtain ⟨_, _, ⟨_, hG_tend⟩, hcomp⟩ := th_AVFR4NE_convergence
    (x₀ := (0 : EuclideanSpace ℝ (Fin 2))) Nat.two_pos minimaxSaddleG_isAveragedCocoercive
    minimaxSaddleXStar_mem_zeroSet (by norm_num) (by norm_num [beta]) hβ_lt (fun _ ↦ rfl)
    hVFKM hVR hΔ0
  obtain ⟨_, _, xLim, hxLim_meas, hxLim_zero, hxLim_tend⟩ := th_AVFR4NE_as_convergence
    Nat.two_pos minimaxSaddleG_isAveragedCocoercive
    ⟨minimaxSaddleXStar, minimaxSaddleXStar_mem_zeroSet⟩
    (by norm_num) (by norm_num [beta]) hβ_lt hVFKM hVR
  have hnondeg : ∃ ω₀ ω₁ : CoinSpace, x 2 ω₀ ≠ x 2 ω₁ :=
    svrgVfkmIterate_two_exists_ne _ _ _ _
      (svrgVfkmIterate_one_eq_neg_smul minimaxSaddleG_isAveragedCocoercive (sublinearTheta 3)
        (by simp [sublinearGamma_apply]) (sublinearEta 3 beta)) <| by
      intro hc
      simp only [minimaxSaddleG_finiteSumOp_apply, minimaxSaddleG_zero_apply,
        minimaxSaddleG_one_apply, sublinearTheta_apply, sublinearGamma_apply, sublinearEta_apply,
        PiLp.zero_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
        smul_eq_mul, Matrix.cons_val_zero, beta] at hc
      norm_num at hc
  refine ⟨minimaxSaddleXStar_ne_zero, hnondeg, minimaxSaddleG_isAveragedCocoercive,
    isLooplessSVRG_prodCoin, hVFKM, hVR, ⟨hG_tend, fun ε hε k hk ↦ hcomp ε hε k (by linarith)⟩,
    ⟨xLim, hxLim_meas, hxLim_zero, hxLim_tend⟩⟩

/-- Joint non-degenerate witness for `th_AVFR4NE_convergence` and `th_AVFR4NE_as_convergence`
with two-batch SAGA on the planar saddle operator `minimaxSaddleG` ($n = 2$, $b = 1$, $L = 3$,
$r = 3$, $\beta = 1/600$, $x_0 = 0 \ne x^\star$). -/
theorem witness_AVFR4NE_sublinear_saga :
    let beta : ℝ := 1 / 600
    let x := sagaVfkmIterate minimaxSaddleG (sublinearTheta 3) (sublinearGamma 3)
      (sublinearEta 3 beta) 0
    let sTilde := sagaSTilde minimaxSaddleG (sublinearGamma 3) x
      (sagaTable minimaxSaddleG x refreshBatch) evalBatch
    let delta := sagaDelta minimaxSaddleG (sublinearGamma 3) x
      (sagaTable minimaxSaddleG x refreshBatch) 1
    (∃ ω₀ ω₁ : CoinSpace, x 2 ω₀ ≠ x 2 ω₁) ∧
    IsTwoBatchSAGA prodFiltration prodCoinMeasure 2 1 refreshBatch evalBatch ∧
    IsVFKM (finiteSumOp minimaxSaddleG) (sublinearTheta 3) (sublinearGamma 3)
      (sublinearEta 3 beta) prodFiltration x sTilde ∧
    IsVarianceReducedEstimator minimaxSaddleG (sublinearGamma 3) prodFiltration prodCoinMeasure x
      sTilde (sagaRho 2 1) (sagaTheta 2 1) (sagaThetaHat 2 1) delta ∧
    (Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖finiteSumOp minimaxSaddleG (x k ω)‖ ^ 2
        ∂prodCoinMeasure) atTop (𝓝 0) ∧
      (∀ ε > 0, ∀ k : ℕ,
        Real.sqrt (sublinearC3 3 (sagaRho 2 1) (sagaTheta 2 1) (sagaThetaHat 2 1) 3 beta) *
          ‖(0 : EuclideanSpace ℝ (Fin 2)) - minimaxSaddleXStar‖ / (beta * ε) ≤ (k : ℝ) + 2 →
          ∫ ω, ‖finiteSumOp minimaxSaddleG (x k ω)‖ ^ 2 ∂prodCoinMeasure ≤ ε ^ 2)) ∧
    (∃ xLim : CoinSpace → EuclideanSpace ℝ (Fin 2), Measurable xLim ∧
      (∀ ω, xLim ω ∈ MonotoneEquation.zeroSet (finiteSumOp minimaxSaddleG)) ∧
      ∀ᵐ ω ∂prodCoinMeasure, Tendsto (fun k ↦ x k ω) atTop (𝓝 (xLim ω))) := by
  intro beta x sTilde delta
  have hVFKM : IsVFKM (finiteSumOp minimaxSaddleG) (sublinearTheta 3) (sublinearGamma 3)
      (sublinearEta 3 beta) prodFiltration x sTilde :=
    isVFKM_sagaVfkmIterate minimaxSaddleG_isAveragedCocoercive _ _ _ 0
  have hVR : IsVarianceReducedEstimator minimaxSaddleG (sublinearGamma 3) prodFiltration
      prodCoinMeasure x sTilde (sagaRho 2 1) (sagaTheta 2 1) (sagaThetaHat 2 1) delta :=
    isVarianceReducedEstimator_saga minimaxSaddleG_isAveragedCocoercive sublinearGamma_three_prop
      isTwoBatchSAGA_prodCoin hVFKM (memLp_const (0 : EuclideanSpace ℝ (Fin 2)))
  have hβ_lt : beta < betaBarSublinear 3 (sagaRho 2 1) (sagaTheta 2 1) (sagaThetaHat 2 1) 3 := by
    rw [minimaxSaddle_saga_sublinear_betaBar]
    norm_num [beta]
  have hΔ0 : delta 0 =ᵐ[prodCoinMeasure] 0 :=
    Eventually.of_forall (sagaDelta_zero minimaxSaddleG (sublinearGamma 3) x refreshBatch 1)
  obtain ⟨_, _, ⟨_, hG_tend⟩, hcomp⟩ := th_AVFR4NE_convergence
    (x₀ := (0 : EuclideanSpace ℝ (Fin 2))) Nat.two_pos minimaxSaddleG_isAveragedCocoercive
    minimaxSaddleXStar_mem_zeroSet (by norm_num) (by norm_num [beta]) hβ_lt (fun _ ↦ rfl)
    hVFKM hVR hΔ0
  obtain ⟨_, _, xLim, hxLim_meas, hxLim_zero, hxLim_tend⟩ := th_AVFR4NE_as_convergence
    Nat.two_pos minimaxSaddleG_isAveragedCocoercive
    ⟨minimaxSaddleXStar, minimaxSaddleXStar_mem_zeroSet⟩
    (by norm_num) (by norm_num [beta]) hβ_lt hVFKM hVR
  have hnondeg : ∃ ω₀ ω₁ : CoinSpace, x 2 ω₀ ≠ x 2 ω₁ := by
    refine exists_coin_pair_ne_of_coord_zero_ne fun hc ↦ ?_
    have hx1 := sagaVfkmIterate_one_eq_neg_smul minimaxSaddleG_isAveragedCocoercive
      (sublinearTheta 3) (by simp [sublinearGamma_apply] : sublinearGamma 3 0 = 0)
      (sublinearEta 3 beta)
    dsimp only [x] at hc
    rw [sagaVfkmIterate_succ _ _ _ _ _ 1, sagaVfkmIterate_succ _ _ _ _ _ 1] at hc
    simp only [sagaSTilde_apply, sagaTable_succ, sagaTable_zero, xPrev_apply, xPrev_succ,
      sagaVfkmIterate_zero, refreshBatch_apply, evalBatch_apply, Bool.false_eq_true, ↓reduceIte,
      Finset.mem_singleton, Fin.sum_univ_two, sampleBatchAvg_apply, Fin.sum_univ_one,
      Nat.cast_one, inv_one, one_smul] at hc
    rw [hx1, hx1] at hc
    simp only [minimaxSaddleG_finiteSumOp_apply, minimaxSaddleG_zero_apply,
      minimaxSaddleG_one_apply, sublinearTheta_apply, sublinearGamma_apply, sublinearEta_apply,
      PiLp.zero_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul, Matrix.cons_val_zero, beta] at hc
    norm_num at hc
  refine ⟨hnondeg, isTwoBatchSAGA_prodCoin, hVFKM, hVR,
    ⟨hG_tend, fun ε hε k hk ↦ hcomp ε hε k (by linarith)⟩,
    ⟨xLim, hxLim_meas, hxLim_zero, hxLim_tend⟩⟩

/-- Joint non-degenerate witness for `th_AVFR4SNE_convergence` with loopless-SVRG on the planar
strongly quasi-monotone saddle operator `minimaxSaddleG` ($L = 3$, $\sigma = 2$, $x_0 = 0 \ne
x^\star$). -/
theorem witness_AVFR4SNE_linear_svrg :
    let beta : ℝ :=
      betaBarLinear 3 2 (svrgRho (1 / 2)) (svrgTheta 1 (1 / 2)) (svrgThetaHat 1 (1 / 2))
    let x := svrgVfkmIterate minimaxSaddleG (fun _ ↦ (1 / 3 : ℝ)) (fun _ ↦ (1 / 2 : ℝ))
      (fun _ ↦ beta) 0
    let sTilde := svrgSTilde minimaxSaddleG (fun _ ↦ (1 / 2 : ℝ)) x (svrgRef x svrgCoin)
      evalBatch
    let delta := svrgDelta minimaxSaddleG (fun _ ↦ (1 / 2 : ℝ)) x (svrgRef x svrgCoin) 1
    0 < beta ∧
    (∃ ω₀ ω₁ : CoinSpace, x 2 ω₀ ≠ x 2 ω₁) ∧
    IsStronglyQuasiMonotoneAt 2 (finiteSumOp minimaxSaddleG) minimaxSaddleXStar ∧
    IsVFKM (finiteSumOp minimaxSaddleG) (fun _ ↦ (1 / 3 : ℝ)) (fun _ ↦ (1 / 2 : ℝ))
      (fun _ ↦ beta) prodFiltration x sTilde ∧
    IsVarianceReducedEstimator minimaxSaddleG (fun _ ↦ (1 / 2 : ℝ)) prodFiltration prodCoinMeasure
      x sTilde (svrgRho (1 / 2)) (svrgTheta 1 (1 / 2)) (svrgThetaHat 1 (1 / 2)) delta ∧
    (∀ k : ℕ,
      ∫ ω, ‖x k ω - minimaxSaddleXStar‖ ^ 2 ∂prodCoinMeasure ≤
        4 * (1 + 2 * 3 ^ 2 * beta ^ 2) * (1 - omegaLinConst beta 2) ^ k *
          ‖(0 : EuclideanSpace ℝ (Fin 2)) - minimaxSaddleXStar‖ ^ 2) ∧
    (∀ ε > 0, ∀ k : ℕ,
      (2 + 3 / (2 * beta * 2)) *
          max 0 (Real.log
            (4 * (1 + 2 * 3 ^ 2 * beta ^ 2) *
              ‖(0 : EuclideanSpace ℝ (Fin 2)) - minimaxSaddleXStar‖ ^ 2 / ε ^ 2)) ≤ (k : ℝ) →
        ∫ ω, ‖x k ω - minimaxSaddleXStar‖ ^ 2 ∂prodCoinMeasure ≤ ε ^ 2) := by
  intro beta x sTilde delta
  have hρ_pos : 0 < svrgRho (1 / 2) := svrgRho_pos (by norm_num)
  have h2ρ : 2 * svrgRho (1 / 2) < 1 := two_mul_svrgRho_lt_one (by norm_num)
  have hθ_pos : 0 < svrgTheta 1 (1 / 2) := svrgTheta_pos le_rfl (by norm_num)
  have hθHat_nn : 0 ≤ svrgThetaHat 1 (1 / 2) := svrgThetaHat_nonneg (by norm_num) (by norm_num)
  have hdisc : 0 ≤ nLinConst 3 2 (svrgRho (1 / 2)) (svrgTheta 1 (1 / 2))
        (svrgThetaHat 1 (1 / 2)) ^ 2 +
      12 * svrgRho (1 / 2) * mLinConst 3 2 (svrgRho (1 / 2)) (svrgTheta 1 (1 / 2))
        (svrgThetaHat 1 (1 / 2)) :=
    linDisc_nonneg (by norm_num) (by norm_num) hρ_pos.le (add_nonneg hθ_pos.le hθHat_nn)
  have hβ_pos : 0 < beta :=
    betaBarLinear_pos (by norm_num) (by norm_num) hρ_pos h2ρ hθ_pos.le hθHat_nn
  have hVFKM : IsVFKM (finiteSumOp minimaxSaddleG) (fun _ ↦ (1 / 3 : ℝ)) (fun _ ↦ (1 / 2 : ℝ))
      (fun _ ↦ beta) prodFiltration x sTilde :=
    isVFKM_svrgVfkmIterate minimaxSaddleG_isAveragedCocoercive _ _ _ 0
  have hVR : IsVarianceReducedEstimator minimaxSaddleG (fun _ ↦ (1 / 2 : ℝ)) prodFiltration
      prodCoinMeasure x sTilde (svrgRho (1 / 2)) (svrgTheta 1 (1 / 2)) (svrgThetaHat 1 (1 / 2))
      delta :=
    isVarianceReducedEstimator_svrg minimaxSaddleG_isAveragedCocoercive
      (fun _ ↦ ⟨by norm_num, by norm_num⟩) isLooplessSVRG_prodCoin hVFKM
      (memLp_const (0 : EuclideanSpace ℝ (Fin 2)))
  have hΔ0 : delta 0 =ᵐ[prodCoinMeasure] 0 :=
    Eventually.of_forall (svrgDelta_zero minimaxSaddleG _ x svrgCoin 1)
  obtain ⟨hmse, hcomp⟩ := th_AVFR4SNE_convergence (x₀ := (0 : EuclideanSpace ℝ (Fin 2)))
    Nat.two_pos minimaxSaddleG_isAveragedCocoercive minimaxSaddleG_isStronglyQuasiMonotoneAt h2ρ
    hdisc hβ_pos le_rfl hVFKM hVR (fun _ ↦ rfl) hΔ0
  have hnondeg : ∃ ω₀ ω₁ : CoinSpace, x 2 ω₀ ≠ x 2 ω₁ := by
    have hx1 : ∀ ω, svrgVfkmIterate minimaxSaddleG (fun _ ↦ (1 / 3 : ℝ)) (fun _ ↦ (1 / 2 : ℝ))
        (fun _ ↦ beta) 0 1 ω = -(beta • ((1 - (1 / 2 : ℝ)) • finiteSumOp minimaxSaddleG 0)) :=
      fun ω ↦ by
        have hs := hVFKM.step 0 ω
        rw [xPrev_apply, xPrev_zero, sub_self, smul_zero, add_zero, hVFKM.init_sTilde ω,
          exactSOp_zero] at hs
        change x 1 ω = x 0 ω - _ at hs
        rw [show x 0 ω = 0 from rfl, zero_sub] at hs
        exact hs
    refine svrgVfkmIterate_two_exists_ne _ _ _ _ hx1 fun hc ↦ ?_
    simp only [minimaxSaddleG_finiteSumOp_apply, minimaxSaddleG_zero_apply,
      minimaxSaddleG_one_apply, PiLp.zero_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.neg_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    exact hβ_pos.ne' (sq_eq_zero_iff.mp (by linarith : beta ^ 2 = 0))
  exact ⟨hβ_pos, hnondeg, minimaxSaddleG_isStronglyQuasiMonotoneAt, hVFKM, hVR, hmse, hcomp⟩

/-- Joint non-degenerate witness for `th_AVFR4NI_convergence_expectation`,
`th_AVFR4NI_convergence_ae`, and `th_AVFR4NI_svrg_convergence` on the non-monotone finite-sum
inclusion $0 \in G u + T u$ with $G = \mathrm{minimaxSaddleG}$ ($L_g = 4$),
$T = \mathrm{cohypoNegEightT}$ ($\nu = 1/8$), $\lambda = 1/2$, $r = 3$, and $\beta = 1/500$. -/
theorem witness_AVFR4NI_inclusion_svrg :
    let beta : ℝ := 1 / 500
    let G_bfs := bfsSummand minimaxSaddleG cohypoNegEightT (1 / 2)
    let x := svrgVfkmIterate G_bfs (sublinearTheta 3) (sublinearGamma 3) (sublinearEta 3 beta) 0
    let u : ℕ → CoinSpace → EuclideanSpace ℝ (Fin 2) :=
      fun k ω ↦ MonotoneOperator.resolvent cohypoNegEightT (1 / 2) (x k ω)
    let sTildeU := svrgSTilde minimaxSaddleG (sublinearGamma 3) u (svrgRef u svrgCoin) evalBatch
    HasInclusionAssumptions 4 (1 / 8) minimaxSaddleG cohypoNegEightT ∧
    ¬ MonotoneOperator.IsSetMonotone cohypoNegEightT ∧
    ¬ MonotoneOperator.IsSetMonotone
        (MonotoneOperator.opAdd
          (MonotoneOperator.ofFun (finiteSumOp minimaxSaddleG)) cohypoNegEightT) ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ≠ minimaxSaddleBfsXStar ∧
    (∃ ω₀ ω₁ : CoinSpace, x 2 ω₀ ≠ x 2 ω₁ ∧ u 2 ω₀ ≠ u 2 ω₁) ∧
    IsVRKM4NI minimaxSaddleG cohypoNegEightT (1 / 2) (sublinearTheta 3) (sublinearGamma 3)
      (sublinearEta 3 beta) prodFiltration x u sTildeU ∧
    (Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖bfsFiniteSumOp minimaxSaddleG cohypoNegEightT
        (1 / 2) (x k ω)‖ ^ 2 ∂prodCoinMeasure) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖fbsResidualOp minimaxSaddleG cohypoNegEightT
        (1 / 2) (u k ω)‖ ^ 2 ∂prodCoinMeasure) atTop (𝓝 0) ∧
      (∀ ε > 0, ∀ k : ℕ,
        Real.sqrt (sublinearC3 3 (svrgRho (1 / 2)) (svrgTheta 1 (1 / 2))
            (svrgThetaHat 1 (1 / 2)) (bfsLipschitzConst 4 (1 / 8) (1 / 2)) beta) *
          ‖(0 : EuclideanSpace ℝ (Fin 2)) - minimaxSaddleBfsXStar‖ / (beta * ε) ≤
            (k : ℝ) + 2 →
          ∫ ω, ‖fbsResidualOp minimaxSaddleG cohypoNegEightT (1 / 2) (u k ω)‖ ^ 2
            ∂prodCoinMeasure ≤ ε ^ 2)) ∧
    (∃ xLim uLim : CoinSpace → EuclideanSpace ℝ (Fin 2), Measurable xLim ∧ Measurable uLim ∧
      (∀ ω, xLim ω ∈ MonotoneEquation.zeroSet
        (bfsFiniteSumOp minimaxSaddleG cohypoNegEightT (1 / 2))) ∧
      (∀ ω, uLim ω = MonotoneOperator.resolvent cohypoNegEightT (1 / 2) (xLim ω)) ∧
      (∀ ω, uLim ω ∈ MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd
          (MonotoneOperator.ofFun (finiteSumOp minimaxSaddleG)) cohypoNegEightT)) ∧
      (∀ᵐ ω ∂prodCoinMeasure, Tendsto (fun k ↦ x k ω) atTop (𝓝 (xLim ω))) ∧
      (∀ᵐ ω ∂prodCoinMeasure, Tendsto (fun k ↦ u k ω) atTop (𝓝 (uLim ω)))) := by
  intro beta G_bfs x u sTildeU
  have hlam_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have h2ν : 2 * (1 / 8 : ℝ) ≤ 1 / 2 := by norm_num
  have hhi : (1 / 2 : ℝ) < 2 * (1 + Real.sqrt (1 - 4 * (1 / 8))) / 4 := by
    have hsqrt : 0 < Real.sqrt (1 - 4 * (1 / 8 : ℝ)) := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hBFS : IsAveragedCocoercive (bfsLipschitzConst 4 (1 / 8) (1 / 2)) G_bfs :=
    (le_BFS_oper_properties_c_of_two_mul_le hasInclusionAssumptions_minimaxSaddle hlam_pos h2ν
      hhi).2.2
  have hVFKM : IsVFKM (bfsFiniteSumOp minimaxSaddleG cohypoNegEightT (1 / 2))
      (sublinearTheta 3) (sublinearGamma 3) (sublinearEta 3 beta) prodFiltration x
      (svrgSTilde G_bfs (sublinearGamma 3) x (svrgRef x svrgCoin) evalBatch) := by
    rw [bfsFiniteSumOp_def]
    exact isVFKM_svrgVfkmIterate hBFS _ _ _ 0
  have hest : bfsTransferredEstimator (1 / 2) (sublinearGamma 3) x u sTildeU =
      svrgSTilde G_bfs (sublinearGamma 3) x (svrgRef x svrgCoin) evalBatch := by
    funext k ω
    exact bfsTransferredEstimator_svrg_eq Nat.two_pos le_rfl minimaxSaddleG cohypoNegEightT
      (1 / 2) (sublinearGamma 3) svrgCoin (fun _ _ ↦ rfl) k ω
  have hVRKM : IsVRKM4NI minimaxSaddleG cohypoNegEightT (1 / 2) (sublinearTheta 3)
      (sublinearGamma 3) (sublinearEta 3 beta) prodFiltration x u sTildeU :=
    { u_eq := fun _ _ ↦ rfl
      vfkm_x := by rw [hest]; exact hVFKM }
  have hβ_lt : beta < betaBarSublinear 3 (svrgRho (1 / 2)) (svrgTheta 1 (1 / 2))
      (svrgThetaHat 1 (1 / 2)) (bfsLipschitzConst 4 (1 / 8) (1 / 2)) := by
    rw [minimaxSaddle_bfs_sublinear_betaBar]
    norm_num [beta]
  have hVR := isVarianceReducedEstimator_bfs_svrg_of_two_mul_le Nat.two_pos
    hasInclusionAssumptions_minimaxSaddle hlam_pos h2ν hhi sublinearGamma_three_prop
    isLooplessSVRG_prodCoin hVRKM (memLp_const (0 : EuclideanSpace ℝ (Fin 2)))
  have hΔ0 : svrgDelta G_bfs (sublinearGamma 3) x (svrgRef x svrgCoin) 1 0 =ᵐ[prodCoinMeasure] 0 :=
    Eventually.of_forall (svrgDelta_zero G_bfs (sublinearGamma 3) x svrgCoin 1)
  obtain ⟨_, _, ⟨_, _, hG_tend, _⟩, _⟩ := th_AVFR4NI_convergence_expectation
    (x₀ := (0 : EuclideanSpace ℝ (Fin 2))) Nat.two_pos hasInclusionAssumptions_minimaxSaddle
    hlam_pos h2ν hhi minimaxSaddleBfsXStar_mem_zeroSet (by norm_num) (by norm_num [beta]) hβ_lt
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) hVFKM hVR hΔ0
  obtain ⟨_, _, _, _, xLim, uLim, hxLim_meas, huLim_meas, hxLim_zero, huLim_res, huLim_zero,
      hxLim_tend, huLim_tend⟩ := th_AVFR4NI_convergence_ae Nat.two_pos
    hasInclusionAssumptions_minimaxSaddle hlam_pos h2ν hhi (by norm_num) (by norm_num [beta]) hβ_lt
    (fun _ _ ↦ rfl) hVFKM hVR
  obtain ⟨⟨_, _, ⟨_, _, _, hF_tend⟩, ⟨_, hcompF⟩⟩, _⟩ := th_AVFR4NI_svrg_convergence
    (x₀ := (0 : EuclideanSpace ℝ (Fin 2))) Nat.two_pos hasInclusionAssumptions_minimaxSaddle
    hlam_pos h2ν hhi minimaxSaddleBfsXStar_mem_zeroSet (by norm_num) (by norm_num [beta]) hβ_lt
    (fun _ ↦ rfl) isLooplessSVRG_prodCoin hVRKM
  have hnondeg : ∃ ω₀ ω₁ : CoinSpace, x 2 ω₀ ≠ x 2 ω₁ ∧ u 2 ω₀ ≠ u 2 ω₁ := by
    obtain ⟨ω₀, ω₁, hx_ne⟩ : ∃ ω₀ ω₁ : CoinSpace, x 2 ω₀ ≠ x 2 ω₁ :=
      svrgVfkmIterate_two_exists_ne _ _ _ _
        (svrgVfkmIterate_one_eq_neg_smul hBFS (sublinearTheta 3) (by simp [sublinearGamma_apply])
          (sublinearEta 3 beta)) <| by
        intro hc
        simp only [finiteSumOp_apply, Fin.sum_univ_two, G_bfs, bfsSummand_apply,
          cohypoNegEightT_resolvent_half, minimaxSaddleG_zero_apply, minimaxSaddleG_one_apply,
          sublinearTheta_apply, sublinearGamma_apply, sublinearEta_apply, PiLp.zero_apply,
          PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
          Matrix.cons_val_zero, beta] at hc
        norm_num at hc
    refine ⟨ω₀, ω₁, hx_ne, fun heq ↦ hx_ne ?_⟩
    have hres : -(1 / 3 : ℝ) • x 2 ω₀ = -(1 / 3 : ℝ) • x 2 ω₁ := by
      dsimp only [u] at heq
      rwa [cohypoNegEightT_resolvent_half, cohypoNegEightT_resolvent_half] at heq
    have hmul := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ -(3 : ℝ) • z) hres
    simp only [smul_smul] at hmul
    norm_num at hmul
    exact hmul
  exact ⟨hasInclusionAssumptions_minimaxSaddle, cohypoNegEightT_not_isSetMonotone,
    minimaxSaddle_opAdd_not_isSetMonotone, minimaxSaddleBfsXStar_ne_zero, hnondeg, hVRKM,
    ⟨hG_tend, hF_tend, fun ε hε k hk ↦ hcompF ε hε k (by linarith)⟩,
    ⟨xLim, uLim, hxLim_meas, huLim_meas, hxLim_zero, huLim_res, huLim_zero, hxLim_tend,
      huLim_tend⟩⟩

end MainTheoremWitnesses

end

end Papers.arxiv_2406_02413
