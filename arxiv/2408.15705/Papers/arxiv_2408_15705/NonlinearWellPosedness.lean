module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Gonzalez Martinez, Juan Ricardo
   Muñoz, "Feedback boundary stabilization for the Hirota-Satsuma system with time-delay",
   arXiv:2408.15705, https://arxiv.org/abs/2408.15705. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15705.InhomogeneousWellPosedness
public import Papers.arxiv_2408_15705.NonlinearForcing

import PaperLib.Analysis.Sobolev.IntervalDirichletCalculus
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Local and Global Nonlinear Well-Posedness for the Hirota–Satsuma System (`Theorem th:NLinSol`)

This module establishes local fixed-point well-posedness in the Kato smoothing space
`KatoSpace L T` (`arXiv:2408.15705v2`, Section 2.2, Theorem `th:NLinSol`) and extends small-data
solutions globally in time via nonlinear energy dissipation (Remark 2, `main.tex:530–532`):

1. **Contraction mapping on closed balls (`Theorem th:NLinSol`)**: defines
   `hsContractionMap ... U₀ w := inhomKatoCLM ... (U₀, katoHSForcing hL w)` and proves it maps
   `Metric.closedBall (0 : KatoSpace L T) (nonlinearBallRadius L α β T)` into itself as a
   `1 / 2`-contraction whenever `‖U₀‖ ≤ nonlinearSmallRadius L α β T`. Extracts unique fixed
   points `localNonlinearKato` and `localNonlinearTraj`, norm bound `norm_localNonlinearKato_le`,
   and `local_nonlinear_wellPosedness`.
2. **Nonlinear energy dissipation (Remark 2)**: proves
   `inner_hsForcing_spatialH1PairValueCLM_eq_zero` on `[H_0^1(0, L)]^2` using
   `IntervalSobolev.setIntegral_value_sq_mul_gradient_eq_zero`, deduces vanishing of the nonlinear
   source pairing along `localNonlinearTraj`, and proves `totalEnergy_localNonlinearTraj_antitone`
   and `norm_localNonlinearTraj_le`.
3. **Global mild solutions (Remark 2)**: iterates the time-`T` solution operator on the invariant
   closed ball `closedBall 0 (nonlinearSmallRadius L α β T)` to construct `globalNonlinearState`
   on `[0, ∞)`, proving continuity (`continuousOn_globalNonlinearState`), block local-Duhamel
   reproduction (`globalNonlinearState_block_eq`), global energy monotonicity
   (`totalEnergy_globalNonlinearState_antitone`), and `global_nonlinear_wellPosedness`.

## Main declarations

* `Papers.«arxiv-2408.15705».nonlinearBallRadius`,
  `Papers.«arxiv-2408.15705».nonlinearSmallRadius`,
  `Papers.«arxiv-2408.15705».hsContractionMap`: contraction radius, small-data radius, and
  fixed-point map in `KatoSpace L T`.
* `Papers.«arxiv-2408.15705».localNonlinearKato`,
  `Papers.«arxiv-2408.15705».localNonlinearTraj`,
  `Papers.«arxiv-2408.15705».local_nonlinear_wellPosedness`: unique local mild solution on `[0, T]`
  and Theorem `th:NLinSol`.
* `Papers.«arxiv-2408.15705».inner_hsForcing_spatialH1PairValueCLM_eq_zero`,
  `Papers.«arxiv-2408.15705».totalEnergy_localNonlinearTraj_add_traces_le`,
  `Papers.«arxiv-2408.15705».totalEnergy_localNonlinearTraj_antitone`: nonlinear energy dissipation
  on `[0, T]`.
* `Papers.«arxiv-2408.15705».globalNonlinearState`,
  `Papers.«arxiv-2408.15705».continuousOn_globalNonlinearState`,
  `Papers.«arxiv-2408.15705».totalEnergy_globalNonlinearState_antitone`,
  `Papers.«arxiv-2408.15705».global_nonlinear_wellPosedness`: global mild solution and energy
  non-increase (Remark 2).

## Source correspondence

* `main.tex` (`arXiv:2408.15705v2`):
  * Section 2.2, Theorem `th:NLinSol` (`main.tex:501–528`).
  * Section 2.2, Remark 2 (`main.tex:530–532`).

## Formalization notes

* In `arXiv:2408.15705v2` (`main.tex:515, 527`), the contraction proof of Theorem `th:NLinSol` omits
  the inhomogeneous Kato constant `C` in front of `K` in `2 K R < 1, with C < 2 K`; using the exact
  Lipschitz product `2 * inhomKatoConst L α β * (3 * katoNonlinearityConst L T) * R ≤ 1 / 2`
  proves Theorem `th:NLinSol` unconditionally without requiring `C < 2 K`.
-/

public section

noncomputable section

open Filter IntervalSobolev MeasureTheory Set TauCeti
open scoped ENNReal InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2408_15705

/-! ### 1. Contraction mapping and local nonlinear well-posedness (`Theorem th:NLinSol`) -/

section Radii

/-- Kato-space ball radius `R = 1 / (4 * C_K * K_nl)` on which `hsContractionMap` is a `1 / 2`
contraction for small initial data (`Theorem th:NLinSol`). -/
def nonlinearBallRadius (L α β T : ℝ) : ℝ :=
  1 / (4 * inhomKatoConst L α β * (3 * katoNonlinearityConst L T))

/-- Small-data initial-state radius `r₀ = 1 / (8 * C_K ^ 2 * K_nl)` ensuring `hsContractionMap`
maps `closedBall 0 (nonlinearBallRadius L α β T)` into itself (`Theorem th:NLinSol`). -/
def nonlinearSmallRadius (L α β T : ℝ) : ℝ :=
  1 / (8 * (inhomKatoConst L α β) ^ 2 * (3 * katoNonlinearityConst L T))

/-- Positivity of `nonlinearBallRadius L α β T`. -/
theorem nonlinearBallRadius_pos {L α β T : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < T)]
    (hcond : IsAdmissibleGain α β) : 0 < nonlinearBallRadius L α β T := by
  have hL : 0 < L := Fact.out
  have hβ : 0 < β := Fact.out
  have hC := inhomKatoConst_pos hL hβ hcond
  have hK := katoNonlinearityConst_pos hL (T := T)
  unfold nonlinearBallRadius; positivity

/-- Positivity of `nonlinearSmallRadius L α β T`. -/
theorem nonlinearSmallRadius_pos {L α β T : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < T)]
    (hcond : IsAdmissibleGain α β) : 0 < nonlinearSmallRadius L α β T := by
  have hL : 0 < L := Fact.out
  have hβ : 0 < β := Fact.out
  have hC := inhomKatoConst_pos hL hβ hcond
  have hK := katoNonlinearityConst_pos hL (T := T)
  unfold nonlinearSmallRadius; positivity

end Radii

section LocalWellPosedness

variable (L α β h : ℝ) [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
  (hcond : IsAdmissibleGain α β) (T : ℝ) [Fact (0 < T)]

/-- Fixed-point operator `Γ_{U₀}(w) = inhomKatoCLM (U₀, katoHSForcing hL w)` on `KatoSpace L T`
corresponding to `\eqref{eq:HS}` (`Theorem th:NLinSol`). -/
def hsContractionMap (U₀ : HirotaSatsumaState L β h) (w : KatoSpace L T) : KatoSpace L T :=
  inhomKatoCLM L α β h hcond T (U₀, katoHSForcing (Fact.out : 0 < L) w)

private lemma norm_hsContractionMap_le (U₀ : HirotaSatsumaState L β h) (w : KatoSpace L T) :
    ‖hsContractionMap L α β h hcond T U₀ w‖ ≤
      inhomKatoConst L α β * (‖U₀‖ + 3 * katoNonlinearityConst L T * ‖w‖ ^ 2) := by
  have hL : 0 < L := Fact.out
  have hβ : 0 < β := Fact.out
  have hC := (inhomKatoConst_pos hL hβ hcond).le
  have h1 := norm_inhomKatoCLM_le L α β h hcond T U₀ (katoHSForcing hL w)
  have h2 := norm_katoHSForcing_le hL (T := T) w
  unfold hsContractionMap
  exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) hC)

private lemma norm_hsContractionMap_sub_le (U₀ : HirotaSatsumaState L β h)
    (w₁ w₂ : KatoSpace L T) :
    ‖hsContractionMap L α β h hcond T U₀ w₁ - hsContractionMap L α β h hcond T U₀ w₂‖ ≤
      inhomKatoConst L α β * (3 * katoNonlinearityConst L T) *
        (‖w₁‖ + ‖w₂‖) * ‖w₁ - w₂‖ := by
  have hL : 0 < L := Fact.out
  have hβ : 0 < β := Fact.out
  have hC := (inhomKatoConst_pos hL hβ hcond).le
  have hdiff : hsContractionMap L α β h hcond T U₀ w₁ - hsContractionMap L α β h hcond T U₀ w₂ =
      inhomKatoCLM L α β h hcond T (0, katoHSForcing hL w₁ - katoHSForcing hL w₂) := by
    unfold hsContractionMap
    rw [← map_sub]
    congr 1; ext <;> simp
  rw [hdiff]
  have h1 := norm_inhomKatoCLM_le L α β h hcond T 0 (katoHSForcing hL w₁ - katoHSForcing hL w₂)
  rw [norm_zero, zero_add] at h1
  have h2 := norm_katoHSForcing_sub_le hL (T := T) w₁ w₂
  calc
    ‖inhomKatoCLM L α β h hcond T (0, katoHSForcing hL w₁ - katoHSForcing hL w₂)‖
        ≤ inhomKatoConst L α β * ‖katoHSForcing hL w₁ - katoHSForcing hL w₂‖ := h1
    _ ≤ inhomKatoConst L α β *
          (3 * katoNonlinearityConst L T * (‖w₁‖ + ‖w₂‖) * ‖w₁ - w₂‖) :=
        mul_le_mul_of_nonneg_left h2 hC
    _ = inhomKatoConst L α β * (3 * katoNonlinearityConst L T) *
          (‖w₁‖ + ‖w₂‖) * ‖w₁ - w₂‖ := by ring

include hcond in
private lemma mul_nonlinearBallRadius_eq :
    inhomKatoConst L α β * (3 * katoNonlinearityConst L T) * nonlinearBallRadius L α β T =
      1 / 4 := by
  have hL : 0 < L := Fact.out
  have hβ : 0 < β := Fact.out
  have hC : inhomKatoConst L α β ≠ 0 := (inhomKatoConst_pos hL hβ hcond).ne'
  have hK : katoNonlinearityConst L T ≠ 0 := (katoNonlinearityConst_pos hL (T := T)).ne'
  dsimp only [nonlinearBallRadius]
  field_simp [hC, hK]

include hcond in
private lemma mul_nonlinearSmallRadius_eq :
    inhomKatoConst L α β * nonlinearSmallRadius L α β T =
      nonlinearBallRadius L α β T / 2 := by
  have hL : 0 < L := Fact.out
  have hβ : 0 < β := Fact.out
  have hC : inhomKatoConst L α β ≠ 0 := (inhomKatoConst_pos hL hβ hcond).ne'
  have hK : katoNonlinearityConst L T ≠ 0 := (katoNonlinearityConst_pos hL (T := T)).ne'
  dsimp only [nonlinearSmallRadius, nonlinearBallRadius]
  field_simp [hC, hK]; norm_num

private lemma mapsTo_hsContractionMap_closedBall {U₀ : HirotaSatsumaState L β h}
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) :
    MapsTo (hsContractionMap L α β h hcond T U₀)
      (Metric.closedBall (0 : KatoSpace L T) (nonlinearBallRadius L α β T))
      (Metric.closedBall (0 : KatoSpace L T) (nonlinearBallRadius L α β T)) := by
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right] at hw ⊢
  have hL : 0 < L := Fact.out
  have hβ : 0 < β := Fact.out
  have hC : 0 ≤ inhomKatoConst L α β := (inhomKatoConst_pos hL hβ hcond).le
  have hK : 0 ≤ 3 * katoNonlinearityConst L T :=
    mul_nonneg (by norm_num) (katoNonlinearityConst_pos hL (T := T)).le
  set R := nonlinearBallRadius L α β T
  have hCKR := mul_nonlinearBallRadius_eq L α β hcond T
  have hU_bd : inhomKatoConst L α β * ‖U₀‖ ≤ R / 2 :=
    (mul_le_mul_of_nonneg_left hU₀ hC).trans_eq (mul_nonlinearSmallRadius_eq L α β hcond T)
  have hsq_bd : inhomKatoConst L α β * (3 * katoNonlinearityConst L T) * ‖w‖ ^ 2 ≤ R / 4 := by
    calc inhomKatoConst L α β * (3 * katoNonlinearityConst L T) * ‖w‖ ^ 2
        ≤ inhomKatoConst L α β * (3 * katoNonlinearityConst L T) * R ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw 2) (mul_nonneg hC hK)
      _ = (inhomKatoConst L α β * (3 * katoNonlinearityConst L T) * R) * R := by ring
      _ = R / 4 := by rw [hCKR]; ring
  have hmap := norm_hsContractionMap_le L α β h hcond T U₀ w
  rw [mul_add, ← mul_assoc] at hmap
  have hRnn : 0 ≤ R := (nonlinearBallRadius_pos hcond).le
  linarith

private lemma contractingWith_hsBallContractionFun {U₀ : HirotaSatsumaState L β h}
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) :
    ContractingWith (1 / 2 : ℝ≥0)
      ((mapsTo_hsContractionMap_closedBall L α β h hcond T hU₀).restrict
        (hsContractionMap L α β h hcond T U₀)
        (Metric.closedBall (0 : KatoSpace L T) (nonlinearBallRadius L α β T))
        (Metric.closedBall (0 : KatoSpace L T) (nonlinearBallRadius L α β T))) := by
  refine ⟨by norm_num, ?_⟩
  have hKeq : (Real.toNNReal (1 / 2 : ℝ) : ℝ≥0) = (1 / 2 : ℝ≥0) := by ext; simp
  rw [← hKeq]
  refine LipschitzWith.of_dist_le' fun w₁ w₂ ↦ ?_
  have hL : 0 < L := Fact.out
  have hβ : 0 < β := Fact.out
  have hCK_nn : 0 ≤ inhomKatoConst L α β * (3 * katoNonlinearityConst L T) :=
    mul_nonneg (inhomKatoConst_pos hL hβ hcond).le
      (mul_nonneg (by norm_num) (katoNonlinearityConst_pos hL (T := T)).le)
  have hw1 : ‖w₁.1‖ ≤ nonlinearBallRadius L α β T := mem_closedBall_zero_iff.mp w₁.2
  have hw2 : ‖w₂.1‖ ≤ nonlinearBallRadius L α β T := mem_closedBall_zero_iff.mp w₂.2
  have hle : inhomKatoConst L α β * (3 * katoNonlinearityConst L T) *
      (‖w₁.1‖ + ‖w₂.1‖) ≤ 1 / 2 := by
    calc inhomKatoConst L α β * (3 * katoNonlinearityConst L T) * (‖w₁.1‖ + ‖w₂.1‖)
        ≤ inhomKatoConst L α β * (3 * katoNonlinearityConst L T) *
            (2 * nonlinearBallRadius L α β T) :=
          mul_le_mul_of_nonneg_left (by linarith) hCK_nn
      _ = 2 * (inhomKatoConst L α β * (3 * katoNonlinearityConst L T) *
            nonlinearBallRadius L α β T) := by ring
      _ = 1 / 2 := by rw [mul_nonlinearBallRadius_eq L α β hcond T]; norm_num
  rw [Subtype.dist_eq, dist_eq_norm]
  dsimp only [MapsTo.restrict]
  calc ‖hsContractionMap L α β h hcond T U₀ w₁.1 -
          hsContractionMap L α β h hcond T U₀ w₂.1‖
      ≤ inhomKatoConst L α β * (3 * katoNonlinearityConst L T) *
          (‖w₁.1‖ + ‖w₂.1‖) * ‖w₁.1 - w₂.1‖ :=
        norm_hsContractionMap_sub_le L α β h hcond T U₀ w₁.1 w₂.1
    _ ≤ (1 / 2 : ℝ) * ‖w₁.1 - w₂.1‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ = (1 / 2 : ℝ) * dist w₁ w₂ := by rw [Subtype.dist_eq, dist_eq_norm]

/-- Unique local nonlinear Kato-space solution `w ∈ B(0, nonlinearBallRadius) ⊂ KatoSpace L T`
constructed by the Banach fixed-point theorem (`Theorem th:NLinSol`). -/
def localNonlinearKato {U₀ : HirotaSatsumaState L β h}
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) : KatoSpace L T :=
  (contractingWith_hsBallContractionFun L α β h hcond T hU₀).efixedPoint'
    (hsContractionMap L α β h hcond T U₀)
    Metric.isClosed_closedBall.isComplete
    (mapsTo_hsContractionMap_closedBall L α β h hcond T hU₀)
    0
    (Metric.mem_closedBall_self (nonlinearBallRadius_pos hcond).le)
    (edist_ne_top _ _)

/-- Ball membership `‖localNonlinearKato ... hU₀‖ ≤ nonlinearBallRadius L α β T`. -/
theorem norm_localNonlinearKato_le_radius {U₀ : HirotaSatsumaState L β h}
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) :
    ‖localNonlinearKato L α β h hcond T hU₀‖ ≤ nonlinearBallRadius L α β T :=
  mem_closedBall_zero_iff.mp <|
    (contractingWith_hsBallContractionFun L α β h hcond T hU₀).efixedPoint_mem'
      Metric.isClosed_closedBall.isComplete
      (mapsTo_hsContractionMap_closedBall L α β h hcond T hU₀)
      (Metric.mem_closedBall_self (nonlinearBallRadius_pos hcond).le)
      (edist_ne_top _ _)

/-- Fixed-point equation `hsContractionMap ... U₀ w = w` (`Theorem th:NLinSol`). -/
theorem localNonlinearKato_isFixedPt {U₀ : HirotaSatsumaState L β h}
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) :
    hsContractionMap L α β h hcond T U₀ (localNonlinearKato L α β h hcond T hU₀) =
      localNonlinearKato L α β h hcond T hU₀ :=
  (contractingWith_hsBallContractionFun L α β h hcond T hU₀).efixedPoint_isFixedPt'
    Metric.isClosed_closedBall.isComplete
    (mapsTo_hsContractionMap_closedBall L α β h hcond T hU₀)
    (Metric.mem_closedBall_self (nonlinearBallRadius_pos hcond).le)
    (edist_ne_top _ _)

/-- Uniqueness of fixed points of `hsContractionMap ... U₀` in
`Metric.closedBall (0 : KatoSpace L T) (nonlinearBallRadius L α β T)` (`Theorem th:NLinSol`). -/
theorem localNonlinearKato_unique {U₀ : HirotaSatsumaState L β h}
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) {w : KatoSpace L T}
    (hw_ball : w ∈ Metric.closedBall (0 : KatoSpace L T) (nonlinearBallRadius L α β T))
    (hw_fix : hsContractionMap L α β h hcond T U₀ w = w) :
    w = localNonlinearKato L α β h hcond T hU₀ := by
  have hw_mem : localNonlinearKato L α β h hcond T hU₀ ∈
      Metric.closedBall (0 : KatoSpace L T) (nonlinearBallRadius L α β T) :=
    mem_closedBall_zero_iff.mpr (norm_localNonlinearKato_le_radius L α β h hcond T hU₀)
  have hcw := contractingWith_hsBallContractionFun L α β h hcond T hU₀
  have huniq : (⟨w, hw_ball⟩ :
      Metric.closedBall (0 : KatoSpace L T) (nonlinearBallRadius L α β T)) =
      ⟨localNonlinearKato L α β h hcond T hU₀, hw_mem⟩ :=
    hcw.fixedPoint_unique' (Subtype.ext hw_fix)
      (Subtype.ext (localNonlinearKato_isFixedPt L α β h hcond T hU₀))
  exact congrArg Subtype.val huniq

/-- Linear-in-`‖U₀‖` Kato bound `‖localNonlinearKato ... hU₀‖ ≤ (4 / 3) * inhomKatoConst * ‖U₀‖`.
-/
theorem norm_localNonlinearKato_le {U₀ : HirotaSatsumaState L β h}
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) :
    ‖localNonlinearKato L α β h hcond T hU₀‖ ≤ (4 / 3 : ℝ) * inhomKatoConst L α β * ‖U₀‖ := by
  set w := localNonlinearKato L α β h hcond T hU₀
  have hL : 0 < L := Fact.out
  have hβ : 0 < β := Fact.out
  have hCK_nn : 0 ≤ inhomKatoConst L α β * (3 * katoNonlinearityConst L T) :=
    mul_nonneg (inhomKatoConst_pos hL hβ hcond).le
      (mul_nonneg (by norm_num) (katoNonlinearityConst_pos hL (T := T)).le)
  have hfix : hsContractionMap L α β h hcond T U₀ w = w :=
    localNonlinearKato_isFixedPt L α β h hcond T hU₀
  have hbd := norm_hsContractionMap_le L α β h hcond T U₀ w
  rw [hfix, mul_add] at hbd
  have hwR := norm_localNonlinearKato_le_radius L α β h hcond T hU₀
  have hquad : inhomKatoConst L α β * (3 * katoNonlinearityConst L T * ‖w‖ ^ 2) ≤
      (1 / 4 : ℝ) * ‖w‖ := by
    calc inhomKatoConst L α β * (3 * katoNonlinearityConst L T * ‖w‖ ^ 2)
        = (inhomKatoConst L α β * (3 * katoNonlinearityConst L T) * ‖w‖) * ‖w‖ := by ring
      _ ≤ (inhomKatoConst L α β * (3 * katoNonlinearityConst L T) *
            nonlinearBallRadius L α β T) * ‖w‖ := by
          gcongr
      _ = (1 / 4 : ℝ) * ‖w‖ := by rw [mul_nonlinearBallRadius_eq L α β hcond T]
  linarith

/-- Homogeneous Dirichlet boundary conditions `(u, v) ∈ [H_0^1(0, L)]^2` a.e. on `(0, T)` for
`localNonlinearKato`. -/
theorem localNonlinearKato_isZeroBoundary {U₀ : HirotaSatsumaState L β h}
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) :
    (localNonlinearKato L α β h hcond T hU₀).IsZeroBoundary := by
  rw [← localNonlinearKato_isFixedPt L α β h hcond T hU₀, hsContractionMap]
  exact inhomKatoCLM_isZeroBoundary L α β h hcond T U₀ _

/-- Full local nonlinear state trajectory `U ∈ C([0, T], H)` associated with `localNonlinearKato`.
-/
def localNonlinearTraj {U₀ : HirotaSatsumaState L β h}
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) :
    C(Icc 0 T, HirotaSatsumaState L β h) :=
  inhomStateTrajCLM L α β h hcond T
    (U₀, katoHSForcing (Fact.out : 0 < L) (localNonlinearKato L α β h hcond T hU₀))

/-- Initial condition `localNonlinearTraj ... ⟨0, ...⟩ = U₀`. -/
@[simp] theorem localNonlinearTraj_zero {U₀ : HirotaSatsumaState L β h}
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) :
    localNonlinearTraj L α β h hcond T hU₀
        ⟨0, left_mem_Icc.2 (Fact.out : 0 < T).le⟩ = U₀ := by
  unfold localNonlinearTraj
  exact (inhomogeneous_kato_wellPosedness L α β h hcond T U₀ _).1

/-- Pointwise compatibility
`(localNonlinearKato ...).traj t = spatialPairCLM (localNonlinearTraj ... t)`. -/
@[simp] theorem localNonlinearKato_traj_apply {U₀ : HirotaSatsumaState L β h}
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) (t : Icc 0 T) :
    (localNonlinearKato L α β h hcond T hU₀).traj t =
      HirotaSatsumaState.spatialPairCLM (localNonlinearTraj L α β h hcond T hU₀ t) := by
  have h1 := inhomKatoCLM_traj_apply L α β h hcond T U₀
    (katoHSForcing (Fact.out : 0 < L) (localNonlinearKato L α β h hcond T hU₀)) t
  change (hsContractionMap L α β h hcond T U₀
    (localNonlinearKato L α β h hcond T hU₀)).traj t =
    HirotaSatsumaState.spatialPairCLM (localNonlinearTraj L α β h hcond T hU₀ t) at h1
  rwa [localNonlinearKato_isFixedPt L α β h hcond T hU₀] at h1

/-- Bochner–Duhamel variation-of-constants formula satisfied by `localNonlinearTraj` on `[0, T]`.
-/
theorem localNonlinearTraj_eq_bochnerDuhamel {U₀ : HirotaSatsumaState L β h}
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) (t : Icc 0 T) :
    localNonlinearTraj L α β h hcond T hU₀ t =
      hsInhomDuhamelState L α β h hcond U₀
        (katoHSForcing (Fact.out : 0 < L) (localNonlinearKato L α β h hcond T hU₀)) t.1 :=
  inhomStateTrajCLM_apply_eq_bochnerDuhamel L α β h hcond T U₀ _ t

/-- **Theorem `th:NLinSol` (`arXiv:2408.15705v2`, Section 2.2, `main.tex:501–503`)**:
for any `L, T > 0` and admissible gains `α, β`, there exist radii `R, r > 0` such that whenever
`‖U₀‖ ≤ r`, `hsContractionMap ... U₀` preserves `Metric.closedBall (0 : KatoSpace L T) R`, is
a `1 / 2`-contraction on that closed ball, and admits a unique fixed point `w` with associated
Bochner–Duhamel state trajectory `U ∈ C([0, T], H)`. -/
theorem local_nonlinear_wellPosedness :
    ∃ R > 0, ∃ r > 0, ∀ U₀ : HirotaSatsumaState L β h, ‖U₀‖ ≤ r →
      MapsTo (hsContractionMap L α β h hcond T U₀)
        (Metric.closedBall (0 : KatoSpace L T) R)
        (Metric.closedBall (0 : KatoSpace L T) R) ∧
      (∀ w₁ ∈ Metric.closedBall (0 : KatoSpace L T) R,
        ∀ w₂ ∈ Metric.closedBall (0 : KatoSpace L T) R,
          ‖hsContractionMap L α β h hcond T U₀ w₁ -
              hsContractionMap L α β h hcond T U₀ w₂‖ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖) ∧
      ∃! w : KatoSpace L T, w ∈ Metric.closedBall (0 : KatoSpace L T) R ∧
        hsContractionMap L α β h hcond T U₀ w = w := by
  refine ⟨nonlinearBallRadius L α β T, nonlinearBallRadius_pos hcond,
    nonlinearSmallRadius L α β T, nonlinearSmallRadius_pos hcond, fun U₀ hU₀ ↦ ?_⟩
  refine ⟨mapsTo_hsContractionMap_closedBall L α β h hcond T hU₀, fun w₁ hw₁ w₂ hw₂ ↦ ?_, ?_⟩
  · have hcw := (contractingWith_hsBallContractionFun L α β h hcond T hU₀).dist_le_mul
      ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm] at hcw
    exact hcw
  · refine ⟨localNonlinearKato L α β h hcond T hU₀,
      ⟨mem_closedBall_zero_iff.mpr (norm_localNonlinearKato_le_radius L α β h hcond T hU₀),
        localNonlinearKato_isFixedPt L α β h hcond T hU₀⟩,
      fun w ⟨hw_ball, hw_fix⟩ ↦ localNonlinearKato_unique L α β h hcond T hU₀ hw_ball hw_fix⟩

end LocalWellPosedness

/-! ### 2. Nonlinear energy dissipation (`Remark 2`, `main.tex:530–532`) -/

section NonlinearEnergyDissipation

variable {L α β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
  (hcond : IsAdmissibleGain α β) {T : ℝ} [Fact (0 < T)]

/-- Exact cancellation of the nonlinear Hirota–Satsuma forcing against the state on
`[H_0^1(0, L)]^2`: `⟪(3(u u_x + v v_x), -3 u v_x), (u, v)⟫_{X₀} = 0`. -/
theorem inner_hsForcing_spatialH1PairValueCLM_eq_zero {p : SpatialH1Pair L}
    (hu : SpatialH1Pair.fst p ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2) :
    ⟪hsForcing (Fact.out : 0 < L) p, spatialH1PairValueCLM L p⟫_ℝ = 0 := by
  have hL : 0 < L := Fact.out
  let u := SpatialH1Pair.fst p
  let v := SpatialH1Pair.snd p
  rw [spatialH1PairValueCLM_apply, SpatialPairL2.inner_eq, SpatialPairL2.fst_mkPair,
    SpatialPairL2.snd_mkPair]
  have hf : ⟪SpatialPairL2.fst (hsForcing hL p), TauCeti.W1p.value u⟫_ℝ =
      ∫ x in Ioo 0 L, 3 * (TauCeti.W1p.value u x * TauCeti.W1p.gradient u x +
        TauCeti.W1p.value v x * TauCeti.W1p.gradient v x) * TauCeti.W1p.value u x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [fst_hsForcing_ae hL p] with x hx
    rw [RCLike.inner_apply, conj_trivial, mul_comm, hx]
  have hs : ⟪SpatialPairL2.snd (hsForcing hL p), TauCeti.W1p.value v⟫_ℝ =
      ∫ x in Ioo 0 L, (-3 * (TauCeti.W1p.value u x * TauCeti.W1p.gradient v x)) *
        TauCeti.W1p.value v x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [snd_hsForcing_ae hL p] with x hx
    rw [RCLike.inner_apply, conj_trivial, mul_comm, hx]
  have hi1 : Integrable (fun x ↦ 3 * (TauCeti.W1p.value u x * TauCeti.W1p.gradient u x +
        TauCeti.W1p.value v x * TauCeti.W1p.gradient v x) * TauCeti.W1p.value u x)
      (volume.restrict (Ioo 0 L)) := by
    have hi0 := (Lp.memLp (SpatialPairL2.fst (hsForcing hL p))).integrable_mul
      (Lp.memLp (TauCeti.W1p.value u))
    refine hi0.congr ?_
    filter_upwards [fst_hsForcing_ae hL p] with x hx
    dsimp only [Pi.mul_apply]; rw [hx]
  have hi2 : Integrable (fun x ↦ (-3 * (TauCeti.W1p.value u x * TauCeti.W1p.gradient v x)) *
        TauCeti.W1p.value v x) (volume.restrict (Ioo 0 L)) := by
    have hi0 := (Lp.memLp (SpatialPairL2.snd (hsForcing hL p))).integrable_mul
      (Lp.memLp (TauCeti.W1p.value v))
    refine hi0.congr ?_
    filter_upwards [snd_hsForcing_ae hL p] with x hx
    dsimp only [Pi.mul_apply]; rw [hx]
  rw [hf, hs, ← integral_add hi1 hi2]
  have hcongr : ∫ x in Ioo 0 L,
      ((3 * (TauCeti.W1p.value u x * TauCeti.W1p.gradient u x +
          TauCeti.W1p.value v x * TauCeti.W1p.gradient v x) * TauCeti.W1p.value u x) +
        (-3 * (TauCeti.W1p.value u x * TauCeti.W1p.gradient v x)) * TauCeti.W1p.value v x) =
      3 * ∫ x in Ioo 0 L, (TauCeti.W1p.value u x) ^ 2 * TauCeti.W1p.gradient u x := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    ring
  rw [hcongr, IntervalSobolev.setIntegral_value_sq_mul_gradient_eq_zero hL hu, mul_zero]

/-- Vanishing of the time-integrated nonlinear source pairing along any `w : KatoSpace L T` with
homogeneous Dirichlet boundary conditions. -/
theorem integral_inner_katoHSForcing_eq_zero {w : KatoSpace L T} (hw : w.IsZeroBoundary)
    {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) :
    ∫ r in Ioo s t, ⟪katoHSForcing (Fact.out : 0 < L) w r,
      w.traj (Set.projIcc 0 T (Fact.out : 0 < T).le r)⟫_ℝ = 0 := by
  have hL : 0 < L := Fact.out
  have hae_T : ∀ᵐ r ∂volume.restrict (Ioo 0 T),
      ⟪katoHSForcing hL w r, w.traj (Set.projIcc 0 T (Fact.out : 0 < T).le r)⟫_ℝ = 0 := by
    filter_upwards [katoHSForcing_apply_ae hL w, w.spatialValue_ae_eq_traj,
      (KatoSpace.isZeroBoundary_iff w).mp hw] with r hf hv h0
    rw [hf, ← hv]
    exact inner_hsForcing_spatialH1PairValueCLM_eq_zero h0.1
  have hae_st : ∀ᵐ r ∂volume.restrict (Ioo s t),
      ⟪katoHSForcing hL w r, w.traj (Set.projIcc 0 T (Fact.out : 0 < T).le r)⟫_ℝ = 0 :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs ht) hae_T
  exact integral_eq_zero_of_ae hae_st

/-- **Nonlinear energy dissipation inequality on `[s, t] ⊆ [0, T]`**: along the local nonlinear
solution `U = localNonlinearTraj ... hU₀`, the boundary trace dissipation is controlled by the
energy drop `E(U(s)) - E(U(t))` with zero nonlinear interior source contribution. -/
theorem totalEnergy_localNonlinearTraj_add_traces_le {U₀ : HirotaSatsumaState L β h}
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    HirotaSatsumaState.totalEnergy
        (localNonlinearTraj L α β h hcond T hU₀ ⟨t, hs.trans hst, ht⟩) +
      dissipationConst α β *
        ((∫ r in Ioo s t,
            (inhomTraceUxRCLM L α β h hcond T
              (U₀, katoHSForcing (Fact.out : 0 < L)
                (localNonlinearKato L α β h hcond T hU₀)) r) ^ 2) +
          (∫ r in Ioo s t,
            (inhomTraceZ1RCLM L α β h hcond T
              (U₀, katoHSForcing (Fact.out : 0 < L)
                (localNonlinearKato L α β h hcond T hU₀)) r) ^ 2) +
          (∫ r in Ioo s t,
            (inhomTraceVx0RCLM L α β h hcond T
              (U₀, katoHSForcing (Fact.out : 0 < L)
                (localNonlinearKato L α β h hcond T hU₀)) r) ^ 2)) ≤
      HirotaSatsumaState.totalEnergy
        (localNonlinearTraj L α β h hcond T hU₀ ⟨s, hs, hst.trans ht⟩) := by
  have hL : 0 < L := Fact.out
  have hT : 0 < T := Fact.out
  set w := localNonlinearKato L α β h hcond T hU₀
  set f := katoHSForcing hL w
  have hen := totalEnergy_inhomStateTraj_sub_le L α β h hcond T U₀ f hs hst ht
  have hcongr : ∫ r in Ioo s t, ⟪f r, HirotaSatsumaState.spatialPairCLM
        (inhomStateTrajCLM L α β h hcond T (U₀, f) (Set.projIcc 0 T hT.le r))⟫_ℝ =
      ∫ r in Ioo s t, ⟪f r, w.traj (Set.projIcc 0 T hT.le r)⟫_ℝ := by
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    have hpt := localNonlinearKato_traj_apply L α β h hcond T hU₀ (Set.projIcc 0 T hT.le r)
    change ⟪f r, HirotaSatsumaState.spatialPairCLM
        (localNonlinearTraj L α β h hcond T hU₀ (Set.projIcc 0 T hT.le r))⟫_ℝ =
      ⟪f r, w.traj (Set.projIcc 0 T hT.le r)⟫_ℝ
    rw [← hpt]
  have hzero := integral_inner_katoHSForcing_eq_zero
    (localNonlinearKato_isZeroBoundary L α β h hcond T hU₀) hs ht
  rw [hcongr, hzero] at hen
  change HirotaSatsumaState.totalEnergy
      (localNonlinearTraj L α β h hcond T hU₀ ⟨t, hs.trans hst, ht⟩) -
    HirotaSatsumaState.totalEnergy
      (localNonlinearTraj L α β h hcond T hU₀ ⟨s, hs, hst.trans ht⟩) + _ ≤ 0 at hen
  linarith

/-- Non-increasing energy `E(U(t)) ≤ E(U(s))` along the local nonlinear mild solution for
`0 ≤ s ≤ t ≤ T` (`Remark 2`). -/
theorem totalEnergy_localNonlinearTraj_antitone {U₀ : HirotaSatsumaState L β h}
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    HirotaSatsumaState.totalEnergy
        (localNonlinearTraj L α β h hcond T hU₀ ⟨t, hs.trans hst, ht⟩) ≤
      HirotaSatsumaState.totalEnergy
        (localNonlinearTraj L α β h hcond T hU₀ ⟨s, hs, hst.trans ht⟩) := by
  have hβ : 0 < β := Fact.out
  have hK := (dissipationConst_pos hβ hcond).le
  have hdiss := totalEnergy_localNonlinearTraj_add_traces_le hcond hU₀ hs hst ht
  have htr : 0 ≤ dissipationConst α β *
      ((∫ r in Ioo s t,
          (inhomTraceUxRCLM L α β h hcond T
            (U₀, katoHSForcing (Fact.out : 0 < L)
              (localNonlinearKato L α β h hcond T hU₀)) r) ^ 2) +
        (∫ r in Ioo s t,
          (inhomTraceZ1RCLM L α β h hcond T
            (U₀, katoHSForcing (Fact.out : 0 < L)
              (localNonlinearKato L α β h hcond T hU₀)) r) ^ 2) +
        (∫ r in Ioo s t,
          (inhomTraceVx0RCLM L α β h hcond T
            (U₀, katoHSForcing (Fact.out : 0 < L)
              (localNonlinearKato L α β h hcond T hU₀)) r) ^ 2)) := by
    refine mul_nonneg hK (add_nonneg (add_nonneg ?_ ?_) ?_) <;>
      exact setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  linarith

/-- Norm monotonicity `‖U(t)‖ ≤ ‖U(s)‖` along the local nonlinear mild solution for `0 ≤ s ≤ t ≤ T`.
-/
theorem norm_localNonlinearTraj_le_of_le {U₀ : HirotaSatsumaState L β h}
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ‖localNonlinearTraj L α β h hcond T hU₀ ⟨t, hs.trans hst, ht⟩‖ ≤
      ‖localNonlinearTraj L α β h hcond T hU₀ ⟨s, hs, hst.trans ht⟩‖ := by
  have hen := totalEnergy_localNonlinearTraj_antitone hcond hU₀ hs hst ht
  rw [HirotaSatsumaState.totalEnergy_eq_half_norm_sq,
    HirotaSatsumaState.totalEnergy_eq_half_norm_sq] at hen
  have hsq : ‖localNonlinearTraj L α β h hcond T hU₀ ⟨t, hs.trans hst, ht⟩‖ ^ 2 ≤
      ‖localNonlinearTraj L α β h hcond T hU₀ ⟨s, hs, hst.trans ht⟩‖ ^ 2 := by linarith
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Invariance of initial-data balls `‖U(t)‖ ≤ ‖U₀‖` along the local nonlinear mild solution
for all `t ∈ [0, T]`. -/
theorem norm_localNonlinearTraj_le {U₀ : HirotaSatsumaState L β h}
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) (t : Icc 0 T) :
    ‖localNonlinearTraj L α β h hcond T hU₀ t‖ ≤ ‖U₀‖ := by
  have h1 := norm_localNonlinearTraj_le_of_le hcond hU₀ le_rfl t.2.1 t.2.2
  rwa [localNonlinearTraj_zero] at h1

end NonlinearEnergyDissipation

/-! ### 3. Global mild solutions via energy non-increase (`Remark 2`, `main.tex:530–532`) -/

section GlobalWellPosedness

variable (L α β h : ℝ) [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
  (hcond : IsAdmissibleGain α β) (T : ℝ) [Fact (0 < T)]

private lemma localNonlinearTraj_congr {U₁ U₂ : HirotaSatsumaState L β h}
    (h₁ : ‖U₁‖ ≤ nonlinearSmallRadius L α β T)
    (h₂ : ‖U₂‖ ≤ nonlinearSmallRadius L α β T)
    (hU : U₁ = U₂) {t₁ t₂ : Icc 0 T} (ht : t₁ = t₂) :
    localNonlinearTraj L α β h hcond T h₁ t₁ = localNonlinearTraj L α β h hcond T h₂ t₂ := by
  subst hU; subst ht; rfl

private def nonlinearTimeStep :
    Metric.closedBall (0 : HirotaSatsumaState L β h) (nonlinearSmallRadius L α β T) →
      Metric.closedBall (0 : HirotaSatsumaState L β h) (nonlinearSmallRadius L α β T) :=
  fun U ↦
    ⟨localNonlinearTraj L α β h hcond T (mem_closedBall_zero_iff.mp U.2)
        ⟨T, right_mem_Icc.2 (Fact.out : 0 < T).le⟩,
      mem_closedBall_zero_iff.mpr <|
        (norm_localNonlinearTraj_le hcond (mem_closedBall_zero_iff.mp U.2) _).trans
          (mem_closedBall_zero_iff.mp U.2)⟩

private def nonlinearIterateState {U₀ : HirotaSatsumaState L β h}
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) (m : ℕ) : HirotaSatsumaState L β h :=
  ((nonlinearTimeStep L α β h hcond T)^[m] ⟨U₀, mem_closedBall_zero_iff.mpr hU₀⟩).1

private lemma norm_nonlinearIterateState_le_radius {U₀ : HirotaSatsumaState L β h}
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) (m : ℕ) :
    ‖nonlinearIterateState L α β h hcond T hU₀ m‖ ≤ nonlinearSmallRadius L α β T :=
  mem_closedBall_zero_iff.mp
    ((nonlinearTimeStep L α β h hcond T)^[m] ⟨U₀, mem_closedBall_zero_iff.mpr hU₀⟩).2

private lemma nonlinearIterateState_succ {U₀ : HirotaSatsumaState L β h}
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) (m : ℕ) :
    nonlinearIterateState L α β h hcond T hU₀ (m + 1) =
      localNonlinearTraj L α β h hcond T
        (norm_nonlinearIterateState_le_radius L α β h hcond T hU₀ m)
        ⟨T, right_mem_Icc.2 (Fact.out : 0 < T).le⟩ := by
  unfold nonlinearIterateState
  rw [Function.iterate_succ_apply']
  rfl

private lemma nonlinearIterateState_norm_le {U₀ : HirotaSatsumaState L β h}
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) (m : ℕ) :
    ‖nonlinearIterateState L α β h hcond T hU₀ m‖ ≤ ‖U₀‖ := by
  induction m with
  | zero => simp [nonlinearIterateState]
  | succ m ih =>
    rw [nonlinearIterateState_succ]
    exact (norm_localNonlinearTraj_le hcond _ _).trans ih

private lemma totalEnergy_nonlinearIterateState_succ_le {U₀ : HirotaSatsumaState L β h}
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) (m : ℕ) :
    HirotaSatsumaState.totalEnergy (nonlinearIterateState L α β h hcond T hU₀ (m + 1)) ≤
      HirotaSatsumaState.totalEnergy (nonlinearIterateState L α β h hcond T hU₀ m) := by
  rw [nonlinearIterateState_succ]
  have hen := totalEnergy_localNonlinearTraj_antitone hcond
    (norm_nonlinearIterateState_le_radius L α β h hcond T hU₀ m)
    le_rfl (Fact.out : 0 < T).le le_rfl
  simpa only [localNonlinearTraj_zero] using hen

private lemma totalEnergy_nonlinearIterateState_mono {U₀ : HirotaSatsumaState L β h}
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    HirotaSatsumaState.totalEnergy (nonlinearIterateState L α β h hcond T hU₀ m₂) ≤
      HirotaSatsumaState.totalEnergy (nonlinearIterateState L α β h hcond T hU₀ m₁) := by
  induction hm with
  | refl => exact le_rfl
  | step _ ih =>
    exact (totalEnergy_nonlinearIterateState_succ_le L α β h hcond T hU₀ _).trans ih

/-- Global nonlinear mild state trajectory `U : ℝ → H` obtained by iterating the local Kato
solution operator across `[m * T, (m + 1) * T]` (`Remark 2`, `main.tex:530–532`). -/
def globalNonlinearState {U₀ : HirotaSatsumaState L β h}
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) (t : ℝ) :
    HirotaSatsumaState L β h :=
  if _ht : 0 ≤ t then
    let m : ℕ := Nat.floor (t / T)
    localNonlinearTraj L α β h hcond T
      (norm_nonlinearIterateState_le_radius L α β h hcond T hU₀ m)
      (Set.projIcc 0 T (Fact.out : 0 < T).le (t - (m : ℝ) * T))
  else U₀

private lemma globalNonlinearState_block_apply {U₀ : HirotaSatsumaState L β h}
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) (m : ℕ) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) :
    globalNonlinearState L α β h hcond T hU₀ ((m : ℝ) * T + τ) =
      localNonlinearTraj L α β h hcond T
        (norm_nonlinearIterateState_le_radius L α β h hcond T hU₀ m)
        ⟨τ, hτ0, hτT⟩ := by
  have hT : 0 < T := Fact.out
  have hm_nn : 0 ≤ (m : ℝ) * T + τ := by positivity
  rcases eq_or_lt_of_le hτT with hτ_eq | hτ_lt
  · have hdiv : ((m : ℝ) * T + τ) / T = ((m + 1 : ℕ) : ℝ) := by
      rw [hτ_eq]; push_cast; field_simp [hT.ne']
    have hfl : Nat.floor (((m : ℝ) * T + τ) / T) = m + 1 := by
      rw [hdiv, Nat.floor_natCast]
    unfold globalNonlinearState
    simp only [hm_nn, ↓reduceDIte]
    have htau : Set.projIcc 0 T hT.le (((m : ℝ) * T + τ) -
        (Nat.floor (((m : ℝ) * T + τ) / T) : ℝ) * T) =
        ⟨0, left_mem_Icc.2 hT.le⟩ := by
      rw [hfl, hτ_eq]; push_cast
      rw [show (m : ℝ) * T + T - ((m : ℝ) + 1) * T = 0 by ring]
      exact Set.projIcc_of_mem hT.le (left_mem_Icc.2 hT.le)
    rw [localNonlinearTraj_congr L α β h hcond T _
        (norm_nonlinearIterateState_le_radius L α β h hcond T hU₀ (m + 1))
        (by rw [hfl]) htau,
      localNonlinearTraj_zero, nonlinearIterateState_succ]
    exact localNonlinearTraj_congr L α β h hcond T _ _ rfl (Subtype.ext hτ_eq.symm)
  · have hdiv_ge : (m : ℝ) ≤ ((m : ℝ) * T + τ) / T := by
      rw [le_div_iff₀ hT]; linarith
    have hdiv_lt : ((m : ℝ) * T + τ) / T < ((m + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hT]; push_cast; linarith
    have hfl : Nat.floor (((m : ℝ) * T + τ) / T) = m :=
      (Nat.floor_eq_iff (div_nonneg hm_nn hT.le)).2 ⟨hdiv_ge, by simpa using hdiv_lt⟩
    unfold globalNonlinearState
    simp only [hm_nn, ↓reduceDIte]
    have htau : Set.projIcc 0 T hT.le (((m : ℝ) * T + τ) -
        (Nat.floor (((m : ℝ) * T + τ) / T) : ℝ) * T) =
        ⟨τ, hτ0, hτ_lt.le⟩ := by
      rw [hfl, show (m : ℝ) * T + τ - (m : ℝ) * T = τ by ring]
      exact Set.projIcc_of_mem hT.le ⟨hτ0, hτ_lt.le⟩
    exact localNonlinearTraj_congr L α β h hcond T _ _ (by rw [hfl]) htau

/-- Initial value `globalNonlinearState ... hU₀ 0 = U₀`. -/
@[simp] theorem globalNonlinearState_zero {U₀ : HirotaSatsumaState L β h}
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) :
    globalNonlinearState L α β h hcond T hU₀ 0 = U₀ := by
  have h1 := globalNonlinearState_block_apply L α β h hcond T hU₀ 0 le_rfl (Fact.out : 0 < T).le
  rw [Nat.cast_zero, zero_mul, zero_add] at h1
  refine h1.trans ?_
  have h0 : nonlinearIterateState L α β h hcond T hU₀ 0 = U₀ := rfl
  rw [localNonlinearTraj_congr L α β h hcond T _ hU₀ h0 rfl, localNonlinearTraj_zero]

/-- Block-step characterization of `globalNonlinearState`: on `[m * T, (m + 1) * T]`,
`globalNonlinearState ... (m * T + τ)` coincides with the local nonlinear Bochner–Duhamel
trajectory issued from `globalNonlinearState ... (m * T)`. -/
theorem globalNonlinearState_block_eq {U₀ : HirotaSatsumaState L β h}
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) (m : ℕ) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) :
    ∃ hm_bd : ‖globalNonlinearState L α β h hcond T hU₀ ((m : ℝ) * T)‖ ≤
        nonlinearSmallRadius L α β T,
      globalNonlinearState L α β h hcond T hU₀ ((m : ℝ) * T + τ) =
        localNonlinearTraj L α β h hcond T hm_bd ⟨τ, hτ0, hτT⟩ := by
  have hT : 0 < T := Fact.out
  have hm0 := globalNonlinearState_block_apply L α β h hcond T hU₀ m le_rfl hT.le
  rw [add_zero, localNonlinearTraj_zero] at hm0
  have hm_bd : ‖globalNonlinearState L α β h hcond T hU₀ ((m : ℝ) * T)‖ ≤
      nonlinearSmallRadius L α β T := by
    rw [hm0]
    exact norm_nonlinearIterateState_le_radius L α β h hcond T hU₀ m
  refine ⟨hm_bd, ?_⟩
  exact (globalNonlinearState_block_apply L α β h hcond T hU₀ m hτ0 hτT).trans
    (localNonlinearTraj_congr L α β h hcond T _ hm_bd hm0.symm rfl)

/-- Agreement on `[0, T]` with the local fixed-point trajectory `localNonlinearTraj`. -/
theorem globalNonlinearState_eq_localNonlinearTraj {U₀ : HirotaSatsumaState L β h}
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    globalNonlinearState L α β h hcond T hU₀ t =
      localNonlinearTraj L α β h hcond T hU₀ ⟨t, ht0, htT⟩ := by
  have h1 := globalNonlinearState_block_apply L α β h hcond T hU₀ 0 ht0 htT
  rw [Nat.cast_zero, zero_mul, zero_add] at h1
  exact h1.trans (localNonlinearTraj_congr L α β h hcond T _ hU₀ rfl rfl)

/-- Continuity of the global nonlinear mild state trajectory on `[0, ∞)`. -/
theorem continuousOn_globalNonlinearState {U₀ : HirotaSatsumaState L β h}
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) :
    ContinuousOn (globalNonlinearState L α β h hcond T hU₀) (Ici 0) := by
  have hT : 0 < T := Fact.out
  have hblock_cont : ∀ m : ℕ, ContinuousOn (globalNonlinearState L α β h hcond T hU₀)
      (Icc ((m : ℝ) * T) (((m + 1 : ℕ) : ℝ) * T)) := fun m ↦ by
    let shift : ℝ → Icc 0 T := fun t ↦ Set.projIcc 0 T hT.le (t - (m : ℝ) * T)
    have hshift : Continuous shift :=
      continuous_projIcc.comp (continuous_id.sub continuous_const)
    refine ((localNonlinearTraj L α β h hcond T
        (norm_nonlinearIterateState_le_radius L α β h hcond T hU₀ m)).continuous.comp
          hshift).continuousOn.congr
      fun t ht ↦ ?_
    have hτ0 : 0 ≤ t - (m : ℝ) * T := sub_nonneg.mpr ht.1
    have hτT : t - (m : ℝ) * T ≤ T := by
      have : t ≤ ((m : ℝ) + 1) * T := by simpa using ht.2
      linarith
    have hbl := globalNonlinearState_block_apply L α β h hcond T hU₀ m hτ0 hτT
    rw [show (m : ℝ) * T + (t - (m : ℝ) * T) = t by ring] at hbl
    rw [hbl]
    refine localNonlinearTraj_congr L α β h hcond T _ _ rfl ?_
    dsimp only [shift]
    exact (Set.projIcc_of_mem hT.le ⟨hτ0, hτT⟩).symm
  have hprefix_cont : ∀ n : ℕ, ContinuousOn (globalNonlinearState L α β h hcond T hU₀)
      (Icc 0 ((n : ℝ) * T)) := fun n ↦ by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, Icc_self]
      exact continuousOn_singleton _ 0
    | succ n ih =>
      have hunion : Icc (0 : ℝ) (((n + 1 : ℕ) : ℝ) * T) =
          Icc 0 ((n : ℝ) * T) ∪ Icc ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T) :=
        (Icc_union_Icc_eq_Icc (by positivity) (by push_cast; linarith)).symm
      rw [hunion]
      exact ih.union_of_isClosed (hblock_cont n) isClosed_Icc isClosed_Icc
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (t / T)
  have hlt : t < (n : ℝ) * T := (div_lt_iff₀ hT).mp hn
  have hcont_n := hprefix_cont n t ⟨ht, hlt.le⟩
  exact hcont_n.mono_of_mem_nhdsWithin <|
    mem_nhdsWithin.2 ⟨Iio ((n : ℝ) * T), isOpen_Iio, hlt, fun _ hx ↦ ⟨hx.2, hx.1.le⟩⟩

private lemma floor_sub_mem {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t - (Nat.floor (t / T) : ℝ) * T ∧
      t - (Nat.floor (t / T) : ℝ) * T ≤ T := by
  have hT : 0 < T := Fact.out
  have hle : (Nat.floor (t / T) : ℝ) * T ≤ t :=
    (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le))
  have hlt : t < ((Nat.floor (t / T) : ℝ) + 1) * T :=
    (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))
  exact ⟨sub_nonneg.2 hle, by linarith⟩

/-- Global norm monotonicity `‖U(t)‖ ≤ ‖U₀‖` for all `t ≥ 0`. -/
theorem norm_globalNonlinearState_le {U₀ : HirotaSatsumaState L β h}
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) {t : ℝ} (ht : 0 ≤ t) :
    ‖globalNonlinearState L α β h hcond T hU₀ t‖ ≤ ‖U₀‖ := by
  let m : ℕ := Nat.floor (t / T)
  obtain ⟨hτ0, hτT⟩ := floor_sub_mem T ht
  have hbl := globalNonlinearState_block_apply L α β h hcond T hU₀ m hτ0 hτT
  rw [show (m : ℝ) * T + (t - (m : ℝ) * T) = t by ring] at hbl
  rw [hbl]
  exact (norm_localNonlinearTraj_le hcond
      (norm_nonlinearIterateState_le_radius L α β h hcond T hU₀ m) _).trans
    (nonlinearIterateState_norm_le L α β h hcond T hU₀ m)

/-- Global energy monotonicity `E(U(t)) ≤ E(U(s))` along `globalNonlinearState` for all
`0 ≤ s ≤ t` (`Remark 2`). -/
theorem totalEnergy_globalNonlinearState_antitone {U₀ : HirotaSatsumaState L β h}
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    HirotaSatsumaState.totalEnergy (globalNonlinearState L α β h hcond T hU₀ t) ≤
      HirotaSatsumaState.totalEnergy (globalNonlinearState L α β h hcond T hU₀ s) := by
  have hT : 0 < T := Fact.out
  set ms : ℕ := Nat.floor (s / T)
  set mt : ℕ := Nat.floor (t / T)
  obtain ⟨hτs0, hτsT⟩ := floor_sub_mem T hs
  obtain ⟨hτt0, hτtT⟩ := floor_sub_mem T (hs.trans hst)
  have hbl_s := globalNonlinearState_block_apply L α β h hcond T hU₀ ms hτs0 hτsT
  rw [show (ms : ℝ) * T + (s - (ms : ℝ) * T) = s by ring] at hbl_s
  have hbl_t := globalNonlinearState_block_apply L α β h hcond T hU₀ mt hτt0 hτtT
  rw [show (mt : ℝ) * T + (t - (mt : ℝ) * T) = t by ring] at hbl_t
  have hms_mt : ms ≤ mt := Nat.floor_mono (div_le_div_of_nonneg_right hst hT.le)
  rcases eq_or_lt_of_le hms_mt with h_eq | h_lt
  · have hτtT' : t - (ms : ℝ) * T ≤ T := by
      rw [show (ms : ℝ) = (mt : ℝ) from congrArg Nat.cast h_eq]
      exact hτtT
    have hbl_t' : globalNonlinearState L α β h hcond T hU₀ t =
        localNonlinearTraj L α β h hcond T
          (norm_nonlinearIterateState_le_radius L α β h hcond T hU₀ ms)
          ⟨t - (ms : ℝ) * T, hτs0.trans (sub_le_sub_right hst _), hτtT'⟩ := by
      refine hbl_t.trans (localNonlinearTraj_congr L α β h hcond T _ _
        (by rw [h_eq]) ?_)
      ext1; dsimp only; rw [show (ms : ℝ) = (mt : ℝ) from congrArg Nat.cast h_eq]
    rw [hbl_s, hbl_t']
    exact totalEnergy_localNonlinearTraj_antitone hcond
      (norm_nonlinearIterateState_le_radius L α β h hcond T hU₀ ms)
      hτs0 (sub_le_sub_right hst _) hτtT'
  · have ht_le_mt : HirotaSatsumaState.totalEnergy
        (globalNonlinearState L α β h hcond T hU₀ t) ≤
        HirotaSatsumaState.totalEnergy (nonlinearIterateState L α β h hcond T hU₀ mt) := by
      rw [hbl_t]
      simpa only [localNonlinearTraj_zero] using
        totalEnergy_localNonlinearTraj_antitone hcond
          (norm_nonlinearIterateState_le_radius L α β h hcond T hU₀ mt)
          le_rfl hτt0 hτtT
    have hmt_le_ms1 : HirotaSatsumaState.totalEnergy
          (nonlinearIterateState L α β h hcond T hU₀ mt) ≤
        HirotaSatsumaState.totalEnergy
          (nonlinearIterateState L α β h hcond T hU₀ (ms + 1)) :=
      totalEnergy_nonlinearIterateState_mono L α β h hcond T hU₀ h_lt
    have hms1_le_s : HirotaSatsumaState.totalEnergy
          (nonlinearIterateState L α β h hcond T hU₀ (ms + 1)) ≤
        HirotaSatsumaState.totalEnergy (globalNonlinearState L α β h hcond T hU₀ s) := by
      rw [hbl_s, nonlinearIterateState_succ]
      exact totalEnergy_localNonlinearTraj_antitone hcond
        (norm_nonlinearIterateState_le_radius L α β h hcond T hU₀ ms)
        hτs0 hτsT le_rfl
    exact ht_le_mt.trans (hmt_le_ms1.trans hms1_le_s)

/-- **Remark 2 (`arXiv:2408.15705v2`, `main.tex:530–532`)**: global well-posedness and energy
non-increase on `[0, ∞)` for small initial data `‖U₀‖ ≤ nonlinearSmallRadius L α β T`. -/
theorem global_nonlinear_wellPosedness :
    ∃ r > 0, ∀ U₀ : HirotaSatsumaState L β h, ‖U₀‖ ≤ r →
      ∃ U : ℝ → HirotaSatsumaState L β h,
        U 0 = U₀ ∧ ContinuousOn U (Ici 0) ∧
        (∀ t ≥ 0, ‖U t‖ ≤ ‖U₀‖) ∧
        (∀ s t, 0 ≤ s → s ≤ t →
          HirotaSatsumaState.totalEnergy (U t) ≤ HirotaSatsumaState.totalEnergy (U s)) ∧
        (∀ m : ℕ, ∃ hm : ‖U ((m : ℝ) * T)‖ ≤ nonlinearSmallRadius L α β T,
          ∀ τ : ℝ, ∀ hτ0 : 0 ≤ τ, ∀ hτT : τ ≤ T,
            U ((m : ℝ) * T + τ) = localNonlinearTraj L α β h hcond T hm ⟨τ, hτ0, hτT⟩) := by
  refine ⟨nonlinearSmallRadius L α β T, nonlinearSmallRadius_pos hcond,
    fun U₀ hU₀ ↦ ⟨globalNonlinearState L α β h hcond T hU₀,
      globalNonlinearState_zero L α β h hcond T hU₀,
      continuousOn_globalNonlinearState L α β h hcond T hU₀,
      fun t ht ↦ norm_globalNonlinearState_le L α β h hcond T hU₀ ht,
      fun s t hs hst ↦ totalEnergy_globalNonlinearState_antitone L α β h hcond T hU₀ hs hst,
      fun m ↦ by
        obtain ⟨hm, _⟩ := globalNonlinearState_block_eq L α β h hcond T hU₀ m le_rfl
          (Fact.out : 0 < T).le
        exact ⟨hm, fun τ hτ0 hτT ↦ (globalNonlinearState_block_eq L α β h hcond T hU₀ m
          hτ0 hτT).2⟩⟩⟩

end GlobalWellPosedness

end Papers.arxiv_2408_15705

end
