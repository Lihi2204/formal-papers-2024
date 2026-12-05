module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Yu, Minheng Xiao, Lei Ying, "On the
   Approximation and Convergence of Distributional Policy Gradient Algorithms for Risk-Sensitive
   Reinforcement Learning", arXiv:2405.14749 (v3), https://arxiv.org/abs/2405.14749. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.CramerDistance
public import PaperLib.Probability.Decision.MarkovDecisionProcess.DistributionalBellman
public import Papers.arxiv_2405_14749.MDPSetup

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
import TauCeti.Probability.Distributions.Dirac

/-!
# Categorical Approximation, Projected Bellman Contraction, and Optimality Gap

Formalization of Section 4.1 and Appendix B of Yu, Xiao, and Ying (`arXiv:2405.14749v3`):

1. **Wasserstein and Cramér metrics** (`def:Wasserstein`, `def:CramerDistance`): bridges
   connecting `TauCeti.wassersteinEDist`, `ProbabilityTheory.supWassersteinEDist`,
   `MeasureTheory.cramerDist`, and `ProbabilityTheory.supCramerDist`, plus exact identification
   of `actionReturnMeasure` and `stateReturnMeasure` with `distReturnLaw` and `distStateLaw`.
2. **Categorical projection operator** (`def:ProjOperator`): `catProj` via `gridProjMeasure`, the
   exact three-case Dirac projection formula on `Measure.dirac y`, and affine extension to finite
   mixtures and `discreteProbProj`.
3. **Projected distributional Bellman operator** (`def:ProjDistrBellmanOperator`,
   `prop:ProjDistBellmanOperatorContractionMapping`, `lemma:ProjDistBellmanEquation`):
   `projBellmanOp`, its $\sqrt{\gamma}$-contraction in `supCramerDist`, fixed-point measures
   `catActionReturnMeasure` and `catStateReturnMeasure`, exposed probability vectors
   `catActionProbs` and `catStateProbs`, the projected Bellman equation, and uniqueness.
4. **Approximation error, Cauchy–Schwarz, mixture bound, and optimality gap**
   (`lemma:CramerDistanceLemma`, `lemma:CauchySchwarz`, `lemma:MixtureCramerDist`,
   `lemma:OptimGap`): Rowland's $1 / (4(1-\gamma)(N-1))$ Cramér bound, interval-integral
   Cauchy–Schwarz, mixture Cramér bound, automatic `BddBelow` from `IsL1LipschitzRisk`, and the
   verbatim optimality gap under $N \ge L_1^2 (z_{\max} - z_{\min})^2 / ((1 - \gamma)\varepsilon^2)$
   via $4(N - 1) \ge N$ for $N \ge 2$.
5. **Non-degenerate witness**: joint verification on `twoStateMDP`, `twoStateSoftmaxPolicy`, and
   `upperTailCVaR · (1 / 2)`.

## Main declarations

- `Papers.«arxiv-2405.14749».catProj`, `Papers.«arxiv-2405.14749».gridProjMeasure_dirac_of_le`,
  `Papers.«arxiv-2405.14749».gridProjMeasure_dirac_of_mem_Ioc`,
  `Papers.«arxiv-2405.14749».gridProjMeasure_dirac_of_gt`.
- `Papers.«arxiv-2405.14749».projBellmanOp`,
  `Papers.«arxiv-2405.14749».supCramerDist_projBellmanOp_le`,
  `Papers.«arxiv-2405.14749».catActionReturnMeasure`,
  `Papers.«arxiv-2405.14749».catStateReturnMeasure`,
  `Papers.«arxiv-2405.14749».catActionProbs`, `Papers.«arxiv-2405.14749».catStateProbs`,
  `Papers.«arxiv-2405.14749».catActionReturnMeasure_eq_sum_catProj_affinePushforward`.
- `Papers.«arxiv-2405.14749».cramerDistSq_actionReturnMeasure_catActionReturnMeasure_le`,
  `Papers.«arxiv-2405.14749».intervalIntegral_cauchySchwarz`,
  `Papers.«arxiv-2405.14749».cramerDist_distStateLaw_le`,
  `Papers.«arxiv-2405.14749».pointwise_risk_error_le`,
  `Papers.«arxiv-2405.14749».optimalityGap_sInf_le`,
  `Papers.«arxiv-2405.14749».optimalityGap_isMinOn_le`.

## Source correspondence

Corresponds to `root.tex` (`arXiv:2405.14749v3`): Sections 2.3
and 4.1 (`root.tex:247–255, 360–433`) and Appendix B (`root.tex:893–1005`, `def:Wasserstein`,
`def:CramerDistance`, `def:ProjOperator`, `def:ProjDistrBellmanOperator`,
`prop:ProjDistBellmanOperatorContractionMapping`, `lemma:ProjDistBellmanEquation`,
`lemma:CramerDistanceLemma`, `lemma:CauchySchwarz`, `lemma:MixtureCramerDist`, `lemma:OptimGap`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_14749

open Filter MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology Papers.arxiv_2405_14749

universe u

/-! ### 1. Wasserstein and Cramér Metrics and Return-Law Bridges -/

section MetricsAndBridges

/-- Identification of `TauCeti.wassersteinEDist` at exponent `p ≥ 1` on `ℝ` with the
Kantorovich infimum `⨅ λ ∈ Λ(ν₁, ν₂), (∫ |x - y|^p dλ)^{1/p}` (`def:Wasserstein`,
`root.tex:247–255`). -/
theorem wassersteinEDist_eq_iInf_lintegral {p : ℝ} (hp : 1 ≤ p) (ν₁ ν₂ : Measure ℝ) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) ν₁ ν₂ =
      (⨅ (lam : Measure (ℝ × ℝ)) (_ : TauCeti.IsCoupling lam ν₁ ν₂),
        ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (|z.1 - z.2| ^ p) ∂lam) ^ (1 / p) := by
  have hp0_r : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0_r).ne'
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0_r.le
  rw [TauCeti.wassersteinEDist_eq_transportCost_rpow measurable_edist hp0 hp_top ν₁ ν₂,
    TauCeti.transportCost_def, htoReal]
  congr 2 with lam
  congr 2 with _
  refine lintegral_congr fun z ↦ ?_
  rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0_r.le]

/-- Supremum `p`-Wasserstein distance $\bar{d}_p$ (`def:Wasserstein`, `root.tex:247–255`). -/
theorem supWassersteinEDist_eq_iSup {S A : Type*} (p : ℝ≥0∞) (η ν : S × A → Measure ℝ) :
    supWassersteinEDist p η ν = ⨆ sa : S × A, TauCeti.wassersteinEDist p (η sa) (ν sa) :=
  supWassersteinEDist_def p η ν

/-- Explicit integral formula for the Cramér distance $l_2$ (`def:CramerDistance`,
`root.tex:393–399`). -/
theorem cramerDist_eq_sqrt_integral (ν₁ ν₂ : Measure ℝ) :
    cramerDist ν₁ ν₂ = Real.sqrt (∫ x : ℝ, (cdf ν₁ x - cdf ν₂ x) ^ 2) := by
  rw [cramerDist_def, cramerDistSq_def]

/-- Supremum Cramér distance $\bar{l}_2$ on finite nonempty `S, A` (`def:CramerDistance`,
`root.tex:393–399`). -/
theorem supCramerDist_eq_finset_sup' {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] (η ν : S × A → Measure ℝ) :
    supCramerDist η ν =
      Finset.univ.sup' Finset.univ_nonempty (fun sa : S × A ↦ cramerDist (η sa) (ν sa)) :=
  supCramerDist_eq_sup' η ν

/-- Supremum $W_1$-vs-$\bar{l}_2$ bound on `[a, b]` (`a ≤ b`). -/
theorem supWassersteinEDist_one_le_supCramerDist {S A : Type*} [Finite S] [Finite A]
    {η ν : S × A → Measure ℝ} [∀ sa, IsProbabilityMeasure (η sa)]
    [∀ sa, IsProbabilityMeasure (ν sa)] {a b : ℝ} (_hab : a ≤ b)
    (hη : ∀ sa, η sa (Icc a b)ᶜ = 0) (hν : ∀ sa, ν sa (Icc a b)ᶜ = 0) :
    supWassersteinEDist 1 η ν ≤ ENNReal.ofReal (Real.sqrt (b - a) * supCramerDist η ν) := by
  rw [supWassersteinEDist_def]
  refine iSup_le fun sa ↦ (wassersteinEDist_one_le_cramerDist (hη sa) (hν sa)).trans ?_
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (cramerDist_le_supCramerDist η ν sa) (Real.sqrt_nonneg _))

/-- Exact identification of `MDPSetup.actionReturnMeasure` with
`ProbabilityTheory.distReturnLaw`. -/
theorem actionReturnMeasure_eq_distReturnLaw {S A : Type u} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (M : FiniteMDP S A) (π : S → PMF A) (s : S) (a : A) :
    actionReturnMeasure M π s a = distReturnLaw M.trans M.cost M.gamma π (s, a) := by
  rw [actionReturnMeasure_def, distReturnLaw_eq_bind M.trans M.cost M.gamma_nonneg M.gamma_lt_one]
  congr 1; funext s'
  rw [stateReturnMeasure_def]
  have hrv : stateReturnRV M = MDP.discountedReturn M.cost M.gamma :=
    funext (stateReturnRV_apply M)
  rw [hrv]

/-- Exact identification of `MDPSetup.stateReturnMeasure` with
`ProbabilityTheory.distStateLaw π (fun sa ↦ actionReturnMeasure M π sa.1 sa.2)`. -/
theorem stateReturnMeasure_eq_distStateLaw {S A : Type u} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (M : FiniteMDP S A) (π : S → PMF A) (s : S) :
    stateReturnMeasure M π s =
      distStateLaw π (fun sa ↦ actionReturnMeasure M π sa.1 sa.2) s := by
  rw [stateReturnMeasure_def]
  have hrv : stateReturnRV M = MDP.discountedReturn M.cost M.gamma :=
    funext (stateReturnRV_apply M)
  rw [hrv, map_discountedReturn_trajMeasure_eq_distStateLaw M.trans M.cost M.gamma_nonneg
    M.gamma_lt_one π s]
  rw [distStateLaw_apply, distStateLaw_apply]
  exact Finset.sum_congr rfl fun a _ ↦
    congrArg (fun ν : Measure ℝ ↦ π s a • ν) (actionReturnMeasure_eq_distReturnLaw M π s a).symm

end MetricsAndBridges

/-! ### 2. Categorical Projection Operator (`def:ProjOperator`) -/

section ProjectionOperator

/-- Categorical projection operator $\Pi_{\mathcal{C}}$ onto `N` uniform grid points over
`[M.zMin, M.zMax]` (`Definition 4`, `def:ProjOperator`, `root.tex:368–382`). -/
def catProj {S A : Type u} [Fintype S] [Fintype A] (M : FiniteMDP S A) (N : ℕ)
    (μ : Measure ℝ) : Measure ℝ :=
  gridProjMeasure M.zMin M.zMax N μ

/-- Definitional equation for `catProj`. -/
theorem catProj_def {S A : Type u} [Fintype S] [Fintype A] (M : FiniteMDP S A) (N : ℕ) :
    catProj M N = gridProjMeasure M.zMin M.zMax N := by rfl

/-- Pointwise evaluation of `catProj`. -/
@[simp, grind =]
lemma catProj_apply {S A : Type u} [Fintype S] [Fintype A] (M : FiniteMDP S A) (N : ℕ)
    (μ : Measure ℝ) : catProj M N μ = gridProjMeasure M.zMin M.zMax N μ := by rfl

private lemma gridNode_sub_gridNode_eq (zMin zMax : ℝ) (N : ℕ) (i j : Fin N) :
    gridNode zMin zMax N j - gridNode zMin zMax N i =
      ((j.1 : ℝ) - (i.1 : ℝ)) * gridSpacing zMin zMax N := by
  simp only [gridNode_apply]; ring

private lemma gridProjPointWeight_of_le_zMin {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) {y : ℝ} (hy : y ≤ zMin) (j : Fin N) :
    gridProjPointWeight zMin zMax N y j = if j = ⟨0, by omega⟩ then 1 else 0 := by
  have hsp := gridSpacing_pos hN hz
  by_cases hj0 : j.1 = 0
  · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [ite_eq_left hj_eq, gridProjPointWeight_apply, ite_eq_right (by omega : ¬ N ≤ 1),
      ite_eq_left hj0, hj_eq, gridNode_zero zMin zMax (by omega)]
    exact min_eq_left (le_max_of_le_left
      (by linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hy) hsp.le]))
  · rw [ite_eq_right (fun h ↦ hj0 (congrArg Fin.val h))]
    have hge : zMin + gridSpacing zMin zMax N ≤ gridNode zMin zMax N j := by
      have h1 : (1 : ℝ) ≤ (j.1 : ℝ) := Nat.one_le_cast.2 (by omega)
      have hs := gridNode_sub_gridNode_eq zMin zMax N ⟨0, by omega⟩ j
      rw [gridNode_zero zMin zMax (by omega), Fin.val_mk, Nat.cast_zero, sub_zero] at hs
      nlinarith
    have hdiv : 1 ≤ (gridNode zMin zMax N j - y) / gridSpacing zMin zMax N :=
      (one_le_div hsp).2 (by linarith)
    rw [gridProjPointWeight_apply, ite_eq_right (by omega : ¬ N ≤ 1), ite_eq_right hj0]
    by_cases hj1 : j.1 + 1 = N
    · rw [ite_eq_left hj1, max_eq_right (by linarith), min_eq_right zero_le_one]
    · rw [ite_eq_right hj1, abs_sub_comm, abs_of_nonneg (by linarith), max_eq_right (by linarith)]

private lemma gridProjPointWeight_of_zMax_le {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) {y : ℝ} (hy : zMax ≤ y) (j : Fin N) :
    gridProjPointWeight zMin zMax N y j = if j = ⟨N - 1, by omega⟩ then 1 else 0 := by
  have hsp := gridSpacing_pos hN hz
  by_cases hj1 : j.1 + 1 = N
  · have hj_eq : j = ⟨N - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [ite_eq_left hj_eq, gridProjPointWeight_apply, ite_eq_right (by omega : ¬ N ≤ 1),
      ite_eq_right (by omega : j.1 ≠ 0), ite_eq_left hj1, hj_eq, gridNode_last zMin zMax hN]
    exact min_eq_left (le_max_of_le_left
      (by linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hy) hsp.le]))
  · rw [ite_eq_right (fun h ↦ hj1 (by rw [h]; simp; omega))]
    have hle : gridNode zMin zMax N j + gridSpacing zMin zMax N ≤ zMax := by
      have h1 : (j.1 : ℝ) + 1 ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j.1 + 1 ≤ N - 1)
      have hs := gridNode_sub_gridNode_eq zMin zMax N j ⟨N - 1, by omega⟩
      rw [gridNode_last zMin zMax hN, Fin.val_mk] at hs
      nlinarith
    have hdiv : 1 ≤ (y - gridNode zMin zMax N j) / gridSpacing zMin zMax N :=
      (one_le_div hsp).2 (by linarith)
    rw [gridProjPointWeight_apply, ite_eq_right (by omega : ¬ N ≤ 1)]
    by_cases hj0 : j.1 = 0
    · rw [ite_eq_left hj0, max_eq_right (by linarith), min_eq_right zero_le_one]
    · rw [ite_eq_right hj0, ite_eq_right hj1, abs_of_nonneg (by linarith),
        max_eq_right (by linarith)]

private lemma gridProjPointWeight_of_mem_gridIcc {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) {i : Fin N} (hi : i.1 + 1 < N) {y : ℝ}
    (hlo : gridNode zMin zMax N i ≤ y) (hhi : y ≤ gridNode zMin zMax N ⟨i.1 + 1, hi⟩)
    (j : Fin N) :
    gridProjPointWeight zMin zMax N y j =
      if j = i then (gridNode zMin zMax N ⟨i.1 + 1, hi⟩ - y) / gridSpacing zMin zMax N
      else if j = ⟨i.1 + 1, hi⟩ then
        (y - gridNode zMin zMax N i) / gridSpacing zMin zMax N
      else 0 := by
  have hsp := gridSpacing_pos hN hz
  have hstep : gridNode zMin zMax N ⟨i.1 + 1, hi⟩ - gridNode zMin zMax N i =
      gridSpacing zMin zMax N := by
    have := gridNode_succ zMin zMax hi; linarith
  by_cases hji : j = i
  · subst hji
    have heq : 1 - (y - gridNode zMin zMax N j) / gridSpacing zMin zMax N =
        (gridNode zMin zMax N ⟨j.1 + 1, hi⟩ - y) / gridSpacing zMin zMax N := by
      field_simp [hsp.ne']; linarith
    have hnn := div_nonneg (sub_nonneg.2 hhi) hsp.le
    rw [ite_eq_left rfl, gridProjPointWeight_apply, ite_eq_right (by omega : ¬ N ≤ 1)]
    by_cases hj0 : j.1 = 0
    · rw [ite_eq_left hj0, heq, max_eq_left hnn, min_eq_right ((div_le_one hsp).2 (by linarith))]
    · rw [ite_eq_right hj0, ite_eq_right (by omega), abs_of_nonneg (sub_nonneg.2 hlo), heq,
        max_eq_left hnn]
  · rw [ite_eq_right hji]
    by_cases hji1 : j = ⟨i.1 + 1, hi⟩
    · subst hji1
      have heq : 1 - (gridNode zMin zMax N ⟨i.1 + 1, hi⟩ - y) / gridSpacing zMin zMax N =
          (y - gridNode zMin zMax N i) / gridSpacing zMin zMax N := by
        field_simp [hsp.ne']; linarith
      have hnn := div_nonneg (sub_nonneg.2 hlo) hsp.le
      rw [ite_eq_left rfl, gridProjPointWeight_apply, ite_eq_right (by omega : ¬ N ≤ 1),
        ite_eq_right (by simp : (⟨i.1 + 1, hi⟩ : Fin N).1 ≠ 0)]
      by_cases hiN : i.1 + 1 + 1 = N
      · rw [ite_eq_left (by simp [hiN]), heq, max_eq_left hnn,
          min_eq_right ((div_le_one hsp).2 (by linarith))]
      · rw [ite_eq_right (by simp [hiN]), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hhi), heq,
          max_eq_left hnn]
    · rw [ite_eq_right hji1]
      rcases lt_or_gt_of_ne (fun h : j.1 = i.1 ↦ hji (Fin.ext h)) with hlt | hgt
      · have hle : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast (by omega : j.1 + 1 ≤ i.1)
        have hs := gridNode_sub_gridNode_eq zMin zMax N j i
        have hdiv : 1 ≤ (y - gridNode zMin zMax N j) / gridSpacing zMin zMax N :=
          (one_le_div hsp).2 (by nlinarith)
        rw [gridProjPointWeight_apply, ite_eq_right (by omega : ¬ N ≤ 1)]
        by_cases hj0 : j.1 = 0
        · rw [ite_eq_left hj0, max_eq_right (by linarith), min_eq_right zero_le_one]
        · rw [ite_eq_right hj0, ite_eq_right (by omega), abs_of_nonneg (by nlinarith),
            max_eq_right (by linarith)]
      · have hne2 : j.1 ≠ i.1 + 1 := fun h ↦ hji1 (Fin.ext h)
        have hle : (i.1 : ℝ) + 1 + 1 ≤ (j.1 : ℝ) := by
          exact_mod_cast (by omega : i.1 + 1 + 1 ≤ j.1)
        have hs : gridNode zMin zMax N j - gridNode zMin zMax N ⟨i.1 + 1, hi⟩ =
            ((j.1 : ℝ) - ((i.1 : ℝ) + 1)) * gridSpacing zMin zMax N := by
          rw [gridNode_sub_gridNode_eq, Fin.val_mk, Nat.cast_add, Nat.cast_one]
        have hsp_le : gridSpacing zMin zMax N ≤ gridNode zMin zMax N j - y := by nlinarith
        have hdiv : 1 ≤ (gridNode zMin zMax N j - y) / gridSpacing zMin zMax N :=
          (one_le_div hsp).2 hsp_le
        rw [gridProjPointWeight_apply, ite_eq_right (by omega : ¬ N ≤ 1),
          ite_eq_right (by omega : j.1 ≠ 0)]
        by_cases hj1 : j.1 + 1 = N
        · rw [ite_eq_left hj1, max_eq_right (by linarith), min_eq_right zero_le_one]
        · rw [ite_eq_right hj1, abs_sub_comm, abs_of_nonneg (by linarith),
            max_eq_right (by linarith)]

/-- **Exact projection Case 1 (`def:ProjOperator`, `root.tex:375`)**:
for `y ≤ zMin`, `gridProjMeasure zMin zMax N (Measure.dirac y) = Measure.dirac zMin`. -/
theorem gridProjMeasure_dirac_of_le {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax)
    {y : ℝ} (hy : y ≤ zMin) :
    gridProjMeasure zMin zMax N (Measure.dirac y) = Measure.dirac zMin := by
  have hN0 : 0 < N := by omega
  rw [gridProjMeasure_def, finiteProbMeasure_def]
  simp_rw [gridProjWeights_dirac, gridProjPointWeight_of_le_zMin hN hz hy]
  rw [Finset.sum_eq_single (⟨0, hN0⟩ : Fin N)]
  · rw [ite_eq_left rfl, ENNReal.ofReal_one, one_smul, gridNode_zero zMin zMax hN0]
  · intro j _ hj; simp [ite_eq_right hj]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Exact projection Case 2 (`def:ProjOperator`, `root.tex:376`)**:
for `z_i < y ≤ z_{i+1}`, `gridProjMeasure zMin zMax N (Measure.dirac y)` equals
`((z_{i+1} - y) / (z_{i+1} - z_i)) • δ_{z_i} + ((y - z_i) / (z_{i+1} - z_i)) • δ_{z_{i+1}}`. -/
theorem gridProjMeasure_dirac_of_mem_Ioc {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax)
    {i : Fin N} (hi : i.1 + 1 < N) {y : ℝ}
    (hlo : gridNode zMin zMax N i < y) (hhi : y ≤ gridNode zMin zMax N ⟨i.1 + 1, hi⟩) :
    let z := gridNode zMin zMax N
    let i' : Fin N := ⟨i.1 + 1, hi⟩
    gridProjMeasure zMin zMax N (Measure.dirac y) =
      ENNReal.ofReal ((z i' - y) / (z i' - z i)) • Measure.dirac (z i) +
      ENNReal.ofReal ((y - z i) / (z i' - z i)) • Measure.dirac (z i') := by
  intro z i'
  have hstep : z i' - z i = gridSpacing zMin zMax N := by
    have := gridNode_succ zMin zMax hi; linarith
  have hne : i ≠ i' := fun h ↦ by have := congrArg Fin.val h; dsimp [i'] at this; omega
  rw [gridProjMeasure_def, finiteProbMeasure_def]
  simp_rw [gridProjWeights_dirac, gridProjPointWeight_of_mem_gridIcc hN hz hi hlo.le hhi, ← hstep]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ i'⟩)]
  have hzero : ∑ j ∈ (Finset.univ.erase i).erase i',
      ENNReal.ofReal (if j = i then (z i' - y) / (z i' - z i)
        else if j = i' then (y - z i) / (z i' - z i) else 0) • Measure.dirac (z j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hj1 : j ≠ i' := (Finset.mem_erase.1 hj).1
      have hj0 : j ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
      simp [hj0, hj1]
  rw [hzero, add_zero, ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_left rfl]

/-- Exact projection weights at grid nodes in Case 2 (`def:ProjOperator`, `root.tex:376`). -/
theorem gridProjWeights_dirac_of_mem_Ioc {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax)
    {i : Fin N} (hi : i.1 + 1 < N) {y : ℝ}
    (hlo : gridNode zMin zMax N i < y) (hhi : y ≤ gridNode zMin zMax N ⟨i.1 + 1, hi⟩)
    (j : Fin N) :
    gridProjWeights zMin zMax N (Measure.dirac y) j =
      if j = i then (gridNode zMin zMax N ⟨i.1 + 1, hi⟩ - y) / gridSpacing zMin zMax N
      else if j = ⟨i.1 + 1, hi⟩ then
        (y - gridNode zMin zMax N i) / gridSpacing zMin zMax N
      else 0 := by
  rw [gridProjWeights_dirac]
  exact gridProjPointWeight_of_mem_gridIcc hN hz hi hlo.le hhi j

/-- **Exact projection Case 3 (`def:ProjOperator`, `root.tex:377`)**:
for `zMax < y`, `gridProjMeasure zMin zMax N (Measure.dirac y) = Measure.dirac zMax`. -/
theorem gridProjMeasure_dirac_of_gt {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax)
    {y : ℝ} (hy : zMax < y) :
    gridProjMeasure zMin zMax N (Measure.dirac y) = Measure.dirac zMax := by
  rw [gridProjMeasure_def, finiteProbMeasure_def]
  simp_rw [gridProjWeights_dirac, gridProjPointWeight_of_zMax_le hN hz hy.le]
  rw [Finset.sum_eq_single (⟨N - 1, by omega⟩ : Fin N)]
  · rw [ite_eq_left rfl, ENNReal.ofReal_one, one_smul, gridNode_last zMin zMax hN]
  · intro j _ hj; simp [ite_eq_right hj]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Exact 3-case `def:ProjOperator` formula for `catProj M N (Measure.dirac y)`. -/
theorem catProj_dirac_cases {S A : Type u} [Fintype S] [Fintype A] (M : FiniteMDP S A) {N : ℕ}
    (hN : 2 ≤ N) (hz : M.zMin < M.zMax) (y : ℝ) :
    (y ≤ M.zMin → catProj M N (Measure.dirac y) = Measure.dirac M.zMin) ∧
    (∀ (i : Fin N) (hi : i.1 + 1 < N),
      gridNode M.zMin M.zMax N i < y → y ≤ gridNode M.zMin M.zMax N ⟨i.1 + 1, hi⟩ →
      catProj M N (Measure.dirac y) =
        ENNReal.ofReal ((gridNode M.zMin M.zMax N ⟨i.1 + 1, hi⟩ - y) /
          (gridNode M.zMin M.zMax N ⟨i.1 + 1, hi⟩ - gridNode M.zMin M.zMax N i)) •
            Measure.dirac (gridNode M.zMin M.zMax N i) +
        ENNReal.ofReal ((y - gridNode M.zMin M.zMax N i) /
          (gridNode M.zMin M.zMax N ⟨i.1 + 1, hi⟩ - gridNode M.zMin M.zMax N i)) •
            Measure.dirac (gridNode M.zMin M.zMax N ⟨i.1 + 1, hi⟩)) ∧
    (M.zMax < y → catProj M N (Measure.dirac y) = Measure.dirac M.zMax) :=
  ⟨fun hy ↦ gridProjMeasure_dirac_of_le hN hz hy,
   fun _ hi hlo hhi ↦ gridProjMeasure_dirac_of_mem_Ioc hN hz hi hlo hhi,
   fun hy ↦ gridProjMeasure_dirac_of_gt hN hz hy⟩

/-- Affine extension of `gridProjMeasure` onto finite discrete mixtures `∑ i, w i • δ_{y i}`
(`root.tex:381–382`). -/
theorem gridProjMeasure_finset_sum_smul_dirac {ι : Type*} [Fintype ι] {zMin zMax : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hz : zMin < zMax) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (y : ι → ℝ) :
    gridProjMeasure zMin zMax N (∑ i : ι, ENNReal.ofReal (w i) • Measure.dirac (y i)) =
      ∑ i : ι, ENNReal.ofReal (w i) • gridProjMeasure zMin zMax N (Measure.dirac (y i)) :=
  gridProjMeasure_finset_sum_smul hN hz hw (fun i ↦ Measure.dirac (y i))

/-- Bridge identifying `gridProjMeasure zMin zMax N (finiteProbMeasure y w)` with
`MDPSetup.discreteProbProj` for nonnegative weights `w ≥ 0`. -/
theorem gridProjMeasure_finiteProbMeasure_eq_discreteProbProj {ι : Type*} [Fintype ι]
    {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N) (hz : zMin < zMax) (y : ι → ℝ)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    gridProjMeasure zMin zMax N (finiteProbMeasure y w) =
      discreteProbProj (gridNode zMin zMax N) (gridProjPointWeight zMin zMax N) y w := by
  rw [finiteProbMeasure_def, gridProjMeasure_finset_sum_smul_dirac hN hz hw y,
    discreteProbProj_def, finiteProbMeasure_def]
  simp only [gridProjMeasure_def, finiteProbMeasure_def, gridProjWeights_dirac]
  have heq : ∀ j : Fin N, ENNReal.ofReal (discreteProjWeights (gridProjPointWeight zMin zMax N)
      y w j) • Measure.dirac (gridNode zMin zMax N j) =
      ∑ i : ι, ENNReal.ofReal (w i) • (ENNReal.ofReal (gridProjPointWeight zMin zMax N (y i) j) •
        Measure.dirac (gridNode zMin zMax N j)) := fun j ↦ by
    rw [discreteProjWeights_apply, ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        mul_nonneg (hw i) (gridProjPointWeight_nonneg _ _ _ _ _)]
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_mul (hw i), mul_smul]
  simp_rw [heq]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.smul_sum

end ProjectionOperator

/-! ### 3. Projected Bellman Operator, Contraction, and Equation -/

section ProjectedBellman

variable {S A : Type u} [Fintype S] [Fintype A]

/-- Projected distributional Bellman operator $\Pi_{\mathcal{C}}\mathcal{T}^\pi$ on `FiniteMDP`
(`Definition 5`, `def:ProjDistrBellmanOperator`, `root.tex:384–391`). -/
def projBellmanOp (M : FiniteMDP S A) (N : ℕ) (π : S → PMF A) (η : S × A → Measure ℝ)
    (sa : S × A) : Measure ℝ :=
  projDistBellmanOp M.zMin M.zMax N M.trans M.cost M.gamma π η sa

/-- Definitional equation for `projBellmanOp`. -/
theorem projBellmanOp_def (M : FiniteMDP S A) (N : ℕ) (π : S → PMF A)
    (η : S × A → Measure ℝ) :
    projBellmanOp M N π η = projDistBellmanOp M.zMin M.zMax N M.trans M.cost M.gamma π η := by
  rfl

/-- Pointwise evaluation of `projBellmanOp`. -/
@[simp, grind =]
lemma projBellmanOp_apply (M : FiniteMDP S A) (N : ℕ) (π : S → PMF A)
    (η : S × A → Measure ℝ) (sa : S × A) :
    projBellmanOp M N π η sa =
      projDistBellmanOp M.zMin M.zMax N M.trans M.cost M.gamma π η sa := by rfl

/-- Explicit expansion of `projBellmanOp` via `catProj` and `affinePushforward`
(`root.tex:388–390`). -/
theorem projBellmanOp_eq (M : FiniteMDP S A) (N : ℕ) (π : S → PMF A)
    (η : S × A → Measure ℝ) (s : S) (a : A) :
    projBellmanOp M N π η (s, a) =
      catProj M N (∑ s' : S, M.trans s a s' • ∑ a' : A, π s' a' •
        affinePushforward (M.cost s a) M.gamma (η (s', a'))) := by
  rw [projBellmanOp_apply, projDistBellmanOp_apply, distBellmanOp_apply, catProj_apply]
  congr 1
  refine Finset.sum_congr rfl fun s' _ ↦ congrArg (M.trans s a s' • ·) ?_
  refine Finset.sum_congr rfl fun a' _ ↦ congrArg (π s' a' • ·) ?_
  rw [affinePushforward_def]
  congr 1
  ext z
  exact (affineBootstrap_apply (M.cost s a) M.gamma z).symm

/-- **Projected distributional Bellman contraction** (`Proposition 2`,
`prop:ProjDistBellmanOperatorContractionMapping`, `root.tex:402–406`): `projBellmanOp M N π` is a
$\sqrt{\gamma}$-contraction under `supCramerDist`. -/
theorem supCramerDist_projBellmanOp_le (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) (π : S → PMF A) {η ν : S × A → Measure ℝ}
    [∀ sa, IsProbabilityMeasure (η sa)] [∀ sa, IsProbabilityMeasure (ν sa)]
    (hint : ∀ sa, Integrable (fun x : ℝ ↦ (cdf (η sa) x - cdf (ν sa) x) ^ 2)) :
    supCramerDist (projBellmanOp M N π η) (projBellmanOp M N π ν) ≤
      Real.sqrt M.gamma * supCramerDist η ν :=
  supCramerDist_projDistBellmanOp_le hN hz M.trans M.cost M.gamma_nonneg π hint

/-- **Compactly supported projected Bellman contraction** (`Proposition 2`). -/
theorem supCramerDist_projBellmanOp_le_of_compl_Icc_eq_zero (M : FiniteMDP S A) {N : ℕ}
    (hN : 2 ≤ N) (hz : M.zMin < M.zMax) (π : S → PMF A) {η ν : S × A → Measure ℝ}
    [∀ sa, IsProbabilityMeasure (η sa)] [∀ sa, IsProbabilityMeasure (ν sa)]
    {a b : ℝ} (hη : ∀ sa, η sa (Icc a b)ᶜ = 0) (hν : ∀ sa, ν sa (Icc a b)ᶜ = 0) :
    supCramerDist (projBellmanOp M N π η) (projBellmanOp M N π ν) ≤
      Real.sqrt M.gamma * supCramerDist η ν :=
  supCramerDist_projDistBellmanOp_le_of_compl_Icc_eq_zero hN hz M.trans M.cost M.gamma_nonneg π
    hη hν

/-- Unique categorical state-action fixed-point return law $\eta_{N,\infty}^{(s,a)}$ on `M`. -/
def catActionReturnMeasure (M : FiniteMDP S A) (N : ℕ) (π : S → PMF A) (s : S) (a : A) :
    Measure ℝ :=
  projDistReturnLaw M.zMin M.zMax N M.trans M.cost M.gamma π (s, a)

/-- Pointwise evaluation of `catActionReturnMeasure`. -/
@[simp, grind =]
lemma catActionReturnMeasure_apply (M : FiniteMDP S A) (N : ℕ) (π : S → PMF A) (s : S) (a : A) :
    catActionReturnMeasure M N π s a =
      projDistReturnLaw M.zMin M.zMax N M.trans M.cost M.gamma π (s, a) := by rfl

/-- Categorical state return law $\eta_{N,\infty}^s = \sum_a \pi(a \mid s)\,\eta_{N,\infty}^{(s,a)}$
(`root.tex:421`). -/
def catStateReturnMeasure (M : FiniteMDP S A) (N : ℕ) (π : S → PMF A) (s : S) : Measure ℝ :=
  distStateLaw π (fun sa ↦ catActionReturnMeasure M N π sa.1 sa.2) s

/-- Pointwise evaluation of `catStateReturnMeasure`. -/
@[simp, grind =]
lemma catStateReturnMeasure_apply (M : FiniteMDP S A) (N : ℕ) (π : S → PMF A) (s : S) :
    catStateReturnMeasure M N π s =
      distStateLaw π (fun sa ↦ catActionReturnMeasure M N π sa.1 sa.2) s := by rfl

scoped instance instIsProbabilityMeasureCatActionReturnMeasure (M : FiniteMDP S A) (N : ℕ)
    (π : S → PMF A) (s : S) (a : A) :
    IsProbabilityMeasure (catActionReturnMeasure M N π s a) := by
  rw [catActionReturnMeasure_apply]
  exact isProbabilityMeasure_projDistReturnLaw M.zMin M.zMax N M.trans M.cost M.gamma π (s, a)

theorem isProbabilityMeasure_catActionReturnMeasure (M : FiniteMDP S A) (N : ℕ)
    (π : S → PMF A) (s : S) (a : A) :
    IsProbabilityMeasure (catActionReturnMeasure M N π s a) := inferInstance

scoped instance instIsProbabilityMeasureCatStateReturnMeasure (M : FiniteMDP S A) (N : ℕ)
    (π : S → PMF A) (s : S) : IsProbabilityMeasure (catStateReturnMeasure M N π s) := by
  rw [catStateReturnMeasure_apply]
  exact isProbabilityMeasure_distStateLaw π (fun sa ↦ catActionReturnMeasure M N π sa.1 sa.2) s

theorem isProbabilityMeasure_catStateReturnMeasure (M : FiniteMDP S A) (N : ℕ)
    (π : S → PMF A) (s : S) : IsProbabilityMeasure (catStateReturnMeasure M N π s) :=
  inferInstance

theorem catActionReturnMeasure_compl_range_eq_zero (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) (π : S → PMF A) (s : S) (a : A) :
    catActionReturnMeasure M N π s a (Set.range (gridNode M.zMin M.zMax N))ᶜ = 0 :=
  projDistReturnLaw_compl_range_eq_zero hN hz M.gamma_nonneg M.gamma_lt_one M.trans M.cost π (s, a)

theorem catActionReturnMeasure_compl_Icc_eq_zero (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) (π : S → PMF A) (s : S) (a : A) :
    catActionReturnMeasure M N π s a (Icc M.zMin M.zMax)ᶜ = 0 :=
  projDistReturnLaw_compl_Icc_eq_zero hN hz M.gamma_nonneg M.gamma_lt_one M.trans M.cost π (s, a)

theorem catStateReturnMeasure_compl_Icc_eq_zero (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) (π : S → PMF A) (s : S) :
    catStateReturnMeasure M N π s (Icc M.zMin M.zMax)ᶜ = 0 :=
  distStateLaw_compl_Icc_eq_zero π
    (fun sa ↦ catActionReturnMeasure_compl_Icc_eq_zero M hN hz π sa.1 sa.2) s

theorem catStateReturnMeasure_ae_mem_Icc (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) (π : S → PMF A) (s : S) :
    ∀ᵐ z ∂catStateReturnMeasure M N π s, z ∈ Icc M.zMin M.zMax :=
  ae_iff.2 (catStateReturnMeasure_compl_Icc_eq_zero M hN hz π s)

/-- `Fin N` grid probability weights of `catActionReturnMeasure M N π s a`. -/
def catActionProbs (M : FiniteMDP S A) (N : ℕ) (π : S → PMF A) (s : S) (a : A) (i : Fin N) :
    ℝ :=
  (catActionReturnMeasure M N π s a {gridNode M.zMin M.zMax N i}).toReal

@[simp, grind =]
lemma catActionProbs_apply (M : FiniteMDP S A) (N : ℕ) (π : S → PMF A) (s : S) (a : A)
    (i : Fin N) :
    catActionProbs M N π s a i =
      (catActionReturnMeasure M N π s a {gridNode M.zMin M.zMax N i}).toReal := by rfl

/-- `Fin N` grid probability weights of `catStateReturnMeasure M N π s`. -/
def catStateProbs (M : FiniteMDP S A) (N : ℕ) (π : S → PMF A) (s : S) (i : Fin N) : ℝ :=
  (catStateReturnMeasure M N π s {gridNode M.zMin M.zMax N i}).toReal

@[simp, grind =]
lemma catStateProbs_apply (M : FiniteMDP S A) (N : ℕ) (π : S → PMF A) (s : S) (i : Fin N) :
    catStateProbs M N π s i =
      (catStateReturnMeasure M N π s {gridNode M.zMin M.zMax N i}).toReal := by rfl

theorem catActionProbs_nonneg (M : FiniteMDP S A) (N : ℕ) (π : S → PMF A) (s : S) (a : A)
    (i : Fin N) : 0 ≤ catActionProbs M N π s a i := ENNReal.toReal_nonneg

theorem catStateProbs_nonneg (M : FiniteMDP S A) (N : ℕ) (π : S → PMF A) (s : S) (i : Fin N) :
    0 ≤ catStateProbs M N π s i := ENNReal.toReal_nonneg

theorem catStateProbs_eq_sum (M : FiniteMDP S A) (N : ℕ) (π : S → PMF A) (s : S) (i : Fin N) :
    catStateProbs M N π s i = ∑ a : A, (π s a).toReal * catActionProbs M N π s a i := by
  rw [catStateProbs_apply, catStateReturnMeasure_apply, distStateLaw_apply,
    sum_apply]
  simp only [smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum fun a _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top (π s) a) (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ENNReal.toReal_mul, catActionProbs_apply]

private lemma grid_measure_eq_finiteProbMeasure {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ (Set.range (gridNode zMin zMax N))ᶜ = 0) :
    μ = finiteProbMeasure (gridNode zMin zMax N) (fun i ↦ (μ {gridNode zMin zMax N i}).toReal) := by
  let z := gridNode zMin zMax N
  have hae : ∀ᵐ x ∂μ, x ∈ Finset.univ.image z := by
    rw [ae_iff]
    convert hsupp using 2
    ext x
    simp [z, gridNode_apply]
  have hsum := Measure.ae_mem_finset_iff.1 hae
  conv_lhs =>
    rw [hsum, Finset.sum_image (f := fun x ↦ μ {x} • Measure.dirac x)
      fun i _ j _ h ↦ (strictMono_gridNode hN hz).injective h]
  rw [finiteProbMeasure_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [ENNReal.ofReal_toReal (measure_ne_top μ _)]

/-- Representation of `catActionReturnMeasure` as `finiteProbMeasure` on `gridNode` weights
`catActionProbs`. -/
theorem catActionReturnMeasure_eq_finiteProbMeasure (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) (π : S → PMF A) (s : S) (a : A) :
    catActionReturnMeasure M N π s a =
      finiteProbMeasure (gridNode M.zMin M.zMax N) (catActionProbs M N π s a) :=
  grid_measure_eq_finiteProbMeasure hN hz _
    (catActionReturnMeasure_compl_range_eq_zero M hN hz π s a)

/-- Representation of `catStateReturnMeasure` as `finiteProbMeasure` on `gridNode` weights
`catStateProbs`. -/
theorem catStateReturnMeasure_eq_finiteProbMeasure (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) (π : S → PMF A) (s : S) :
    catStateReturnMeasure M N π s =
      finiteProbMeasure (gridNode M.zMin M.zMax N) (catStateProbs M N π s) := by
  refine grid_measure_eq_finiteProbMeasure hN hz _ ?_
  rw [catStateReturnMeasure_apply, distStateLaw_apply, sum_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [smul_apply, smul_eq_mul, catActionReturnMeasure_compl_range_eq_zero M hN hz π s a, mul_zero]

private lemma isWeightVec_of_grid_measure {zMin zMax : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hz : zMin < zMax) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ (Set.range (gridNode zMin zMax N))ᶜ = 0) :
    IsWeightVec (fun i : Fin N ↦ (μ {gridNode zMin zMax N i}).toReal) := by
  refine ⟨fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  have heq := grid_measure_eq_finiteProbMeasure hN hz μ hsupp
  have h1 : (finiteProbMeasure (gridNode zMin zMax N)
      (fun i ↦ (μ {gridNode zMin zMax N i}).toReal)) Set.univ = 1 := by
    rw [← heq]; exact measure_univ
  rw [finiteProbMeasure_apply _ _ MeasurableSet.univ] at h1
  simp only [indicator_univ, Pi.one_apply, mul_one] at h1
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg),
    ENNReal.ofReal_eq_one] at h1
  exact h1

theorem isWeightVec_catActionProbs (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) (π : S → PMF A) (s : S) (a : A) :
    IsWeightVec (catActionProbs M N π s a) :=
  isWeightVec_of_grid_measure hN hz _ (catActionReturnMeasure_compl_range_eq_zero M hN hz π s a)

theorem isWeightVec_catStateProbs (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) (π : S → PMF A) (s : S) :
    IsWeightVec (catStateProbs M N π s) := by
  refine ⟨catStateProbs_nonneg M N π s, ?_⟩
  simp_rw [catStateProbs_eq_sum]
  rw [Finset.sum_comm]
  calc ∑ a : A, ∑ i : Fin N, (π s a).toReal * catActionProbs M N π s a i
      = ∑ a : A, (π s a).toReal * ∑ i : Fin N, catActionProbs M N π s a i :=
        Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ a : A, (π s a).toReal := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [(isWeightVec_catActionProbs M hN hz π s a).sum_eq_one, mul_one]
    _ = 1 := (π s).sum_toReal_eq_one

/-- Fixed-point property of `catActionReturnMeasure` under `projBellmanOp`. -/
theorem projBellmanOp_catActionReturnMeasure (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) (π : S → PMF A) :
    projBellmanOp M N π (fun sa ↦ catActionReturnMeasure M N π sa.1 sa.2) =
      fun sa ↦ catActionReturnMeasure M N π sa.1 sa.2 := by
  have heq : (fun sa : S × A ↦ catActionReturnMeasure M N π sa.1 sa.2) =
      projDistReturnLaw M.zMin M.zMax N M.trans M.cost M.gamma π := by
    funext sa; rfl
  rw [projBellmanOp_def, heq]
  exact projDistBellmanOp_projDistReturnLaw hN hz M.gamma_nonneg M.gamma_lt_one M.trans M.cost π

/-- **Projected distributional Bellman equation (`Lemma 2`, `lemma:ProjDistBellmanEquation`,
`root.tex:408–414, 893–907`)**:
`η_{N,∞}^{(s, a)} = ∑ s' P(s'|s, a) Π_C (b_{C(s,a), γ})_# η_{N,∞}^{s'}`. -/
theorem catActionReturnMeasure_eq_sum_catProj_affinePushforward (M : FiniteMDP S A) {N : ℕ}
    (hN : 2 ≤ N) (hz : M.zMin < M.zMax) (π : S → PMF A) (s : S) (a : A) :
    catActionReturnMeasure M N π s a =
      ∑ s' : S, M.trans s a s' •
        catProj M N (affinePushforward (M.cost s a) M.gamma (catStateReturnMeasure M N π s')) := by
  have hfix := congrFun (projBellmanOp_catActionReturnMeasure M hN hz π) (s, a)
  rw [projBellmanOp_apply,
    projDistBellmanOp_eq_sum_gridProjMeasure hN hz M.trans M.cost M.gamma π] at hfix
  rw [← hfix]
  refine Finset.sum_congr rfl fun s' _ ↦ congrArg (M.trans s a s' • ·) ?_
  have _hprob : ∀ a' : A, IsProbabilityMeasure
      ((catActionReturnMeasure M N π s' a').map (fun z : ℝ ↦ M.cost s a + M.gamma * z)) :=
    fun a' ↦ (Measure.isProbabilityMeasure_map_iff (by fun_prop : Continuous _).aemeasurable).2
      inferInstance
  rw [← gridProjMeasure_pmf_sum_smul hN hz (π s'), catProj_apply]
  congr 1
  rw [affinePushforward_def, catStateReturnMeasure_apply, distStateLaw_apply,
    pmf_sum_smul_eq_ofReal, pmf_sum_smul_eq_ofReal]
  have heq : (∑ a' : A, ENNReal.ofReal (π s' a').toReal •
      catActionReturnMeasure M N π s' a').map (affineBootstrap (M.cost s a) M.gamma) =
      ∑ a' : A, ENNReal.ofReal (π s' a').toReal •
        (catActionReturnMeasure M N π s' a').map (affineBootstrap (M.cost s a) M.gamma) := by
    ext E hE
    rw [Measure.map_apply (measurable_affineBootstrap _ _) hE, sum_apply, sum_apply]
    simp only [smul_apply, smul_eq_mul, Measure.map_apply (measurable_affineBootstrap _ _) hE]
  rw [heq]
  refine Finset.sum_congr rfl fun a' _ ↦
    congrArg (fun ν : Measure ℝ ↦ ENNReal.ofReal (π s' a').toReal • ν) ?_
  congr 1
  ext z
  exact (affineBootstrap_apply (M.cost s a) M.gamma z).symm

/-- Uniqueness of the categorical fixed point `catActionReturnMeasure` among probability-measure
fixed points of `projBellmanOp`. -/
theorem catActionReturnMeasure_unique (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) (π : S → PMF A) {ν : S × A → Measure ℝ}
    [∀ sa, IsProbabilityMeasure (ν sa)] (hfix : projBellmanOp M N π ν = ν) (s : S) (a : A) :
    ν (s, a) = catActionReturnMeasure M N π s a := by
  have hu := projDistReturnLaw_unique hN hz M.gamma_nonneg M.gamma_lt_one M.trans M.cost π hfix
  exact congrFun hu (s, a)

end ProjectedBellman

/-! ### 4. Cramér Bounds, Cauchy–Schwarz, Mixture Bound, and Optimality Gap -/

section OptimalityBounds

variable {S A : Type u} [Fintype S] [Fintype A]

/-- **Cramér distance approximation bound (supremum form)** (`lemma:CramerDistanceLemma`,
`root.tex:910–916`, Rowland et al. Proposition 3). -/
theorem supCramerDistSq_actionReturnMeasure_catActionReturnMeasure_le
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) (π : S → PMF A) :
    supCramerDist (fun sa ↦ actionReturnMeasure M π sa.1 sa.2)
        (fun sa ↦ catActionReturnMeasure M N π sa.1 sa.2) ^ 2 ≤
      (M.zMax - M.zMin) / (4 * (1 - M.gamma) * (N - 1 : ℝ)) := by
  have h1 : (fun sa : S × A ↦ actionReturnMeasure M π sa.1 sa.2) =
      distReturnLaw M.trans M.cost M.gamma π := by
    funext sa; exact actionReturnMeasure_eq_distReturnLaw M π sa.1 sa.2
  have h2 : (fun sa : S × A ↦ catActionReturnMeasure M N π sa.1 sa.2) =
      projDistReturnLaw M.zMin M.zMax N M.trans M.cost M.gamma π := by funext sa; rfl
  rw [h1, h2]
  exact projDistReturnLaw_supCramerDistSq_le_of_cost_bounds hN hz M.trans M.gamma_nonneg
    M.gamma_lt_one M.cMin_le_cost M.cost_le_cMax M.zMin_def.le M.zMax_def.symm.le π

/-- **Cramér distance approximation bound (`lemma:CramerDistanceLemma`, `root.tex:910–916`)**
with the sharp factor `1/4` from Rowland et al. -/
theorem cramerDistSq_actionReturnMeasure_catActionReturnMeasure_le
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) (π : S → PMF A) (s : S) (a : A) :
    cramerDistSq (actionReturnMeasure M π s a) (catActionReturnMeasure M N π s a) ≤
      (M.zMax - M.zMin) / (4 * (1 - M.gamma) * (N - 1 : ℝ)) := by
  have hle := pow_le_pow_left₀ (cramerDist_nonneg _ _)
    (cramerDist_le_supCramerDist (fun sa ↦ actionReturnMeasure M π sa.1 sa.2)
      (fun sa ↦ catActionReturnMeasure M N π sa.1 sa.2) (s, a)) 2
  rw [cramerDist_def, Real.sq_sqrt (cramerDistSq_nonneg _ _)] at hle
  exact hle.trans (supCramerDistSq_actionReturnMeasure_catActionReturnMeasure_le M hN hz π)

/-- Weakened Cramér bound `(M.zMax - M.zMin) / ((1 - M.gamma) * (N - 1))` verbatim from
`lemma:CramerDistanceLemma` (`root.tex:914`). -/
theorem cramerDistSq_actionReturnMeasure_catActionReturnMeasure_le_paper
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) (π : S → PMF A) (s : S) (a : A) :
    cramerDistSq (actionReturnMeasure M π s a) (catActionReturnMeasure M N π s a) ≤
      (M.zMax - M.zMin) / ((1 - M.gamma) * (N - 1 : ℝ)) := by
  have hN1 : 0 < (N - 1 : ℝ) := by linarith [show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
  have hsharp := cramerDistSq_actionReturnMeasure_catActionReturnMeasure_le M hN hz π s a
  have hdiv : (M.zMax - M.zMin) / (4 * (1 - M.gamma) * (N - 1 : ℝ)) ≤
      (M.zMax - M.zMin) / ((1 - M.gamma) * (N - 1 : ℝ)) := by
    rw [show 4 * (1 - M.gamma) * (N - 1 : ℝ) = 4 * ((1 - M.gamma) * (N - 1 : ℝ)) by ring]
    exact div_le_div_of_nonneg_left (sub_pos.2 hz).le
      (mul_pos M.one_sub_gamma_pos hN1) (by nlinarith [M.one_sub_gamma_pos])
  exact hsharp.trans hdiv

/-- **Interval-integral Cauchy–Schwarz inequality** (`lemma:CauchySchwarz`, `root.tex:921–927`)
via the quadratic discriminant argument. -/
theorem intervalIntegral_cauchySchwarz_of_integrable {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b)
    (hg2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun x ↦ f x * g x) volume a b) :
    |∫ x in a..b, f x * g x| ^ 2 ≤
      (∫ x in a..b, |f x| ^ 2) * (∫ x in a..b, |g x| ^ 2) := by
  simp_rw [sq_abs]
  set A := ∫ x in a..b, g x ^ 2
  set B := ∫ x in a..b, f x * g x
  set C := ∫ x in a..b, f x ^ 2
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hquad : ∀ α : ℝ, 0 ≤ C - 2 * α * B + α ^ 2 * A := fun α ↦ by
    have hnn : 0 ≤ ∫ x in a..b, (f x - α * g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hexp : (fun x ↦ (f x - α * g x) ^ 2) =
        fun x ↦ f x ^ 2 - (2 * α) * (f x * g x) + α ^ 2 * g x ^ 2 := by ext x; ring
    rwa [hexp, intervalIntegral.integral_add (hf2.sub (hfg.const_mul _)) (hg2.const_mul _),
      intervalIntegral.integral_sub hf2 (hfg.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hnn
  rcases hA.eq_or_lt with hA0 | hApos
  · have hB0 : B = 0 := by
      by_contra hB
      have hq := hquad ((C + 1) / (2 * B))
      rw [← hA0, mul_zero, add_zero] at hq
      have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hB
      have hsimp : C - 2 * ((C + 1) / (2 * B)) * B = -1 := by field_simp [h2B]; ring
      linarith
    rw [hB0, ← hA0]; norm_num
  · have hq := hquad (B / A)
    have hsimp : C - 2 * (B / A) * B + (B / A) ^ 2 * A = C - B ^ 2 / A := by
      field_simp [hApos.ne']; ring
    rw [hsimp, sub_nonneg, div_le_iff₀ hApos] at hq
    exact hq

/-- **Interval-integral Cauchy–Schwarz inequality** (`lemma:CauchySchwarz`) from
`AEStronglyMeasurable` and square-integrability. -/
theorem intervalIntegral_cauchySchwarz {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioc a b)))
    (hgm : AEStronglyMeasurable g (volume.restrict (Ioc a b)))
    (hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b)
    (hg2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b) :
    |∫ x in a..b, f x * g x| ^ 2 ≤
      (∫ x in a..b, |f x| ^ 2) * (∫ x in a..b, |g x| ^ 2) := by
  have hfg : IntervalIntegrable (fun x ↦ f x * g x) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hdom : IntegrableOn (fun x ↦ (f x ^ 2 + g x ^ 2) / 2) (Ioc a b) volume :=
      ((hf2.1.add hg2.1).div_const 2)
    refine hdom.mono' (hfm.mul hgm) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]
  exact intervalIntegral_cauchySchwarz_of_integrable hab hf2 hg2 hfg

/-- Squared `L¹`-CDF vs `l₂²` bound `(∫_{Icc a b} |F_μ - F_ν|)^2 ≤ (b - a) * cramerDistSq μ ν`
(`root.tex:987`). -/
theorem setIntegral_abs_cdf_sub_sq_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a b : ℝ} (hμ : μ (Icc a b)ᶜ = 0) (hν : ν (Icc a b)ᶜ = 0) :
    (∫ x in Icc a b, |cdf μ x - cdf ν x|) ^ 2 ≤ (b - a) * cramerDistSq μ ν := by
  have hab := le_of_measure_compl_Icc_eq_zero hμ
  have hcs := setIntegral_abs_cdf_sub_le hμ hν
  have hpow := pow_le_pow_left₀ (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _) hcs 2
  rwa [mul_pow, Real.sq_sqrt (sub_nonneg.2 hab), cramerDist_def,
    Real.sq_sqrt (cramerDistSq_nonneg μ ν)] at hpow

omit [Fintype S] in
/-- **Mixture Cramér squared bound**: convexity of `cramerDistSq` under `distStateLaw`. -/
theorem cramerDistSq_distStateLaw_le (π : S → PMF A) (η₁ η₂ : S × A → Measure ℝ)
    [∀ sa, IsProbabilityMeasure (η₁ sa)] [∀ sa, IsProbabilityMeasure (η₂ sa)]
    (hint : ∀ sa, Integrable (fun x : ℝ ↦ (cdf (η₁ sa) x - cdf (η₂ sa) x) ^ 2)) (s : S) :
    cramerDistSq (distStateLaw π η₁ s) (distStateLaw π η₂ s) ≤
      ∑ a : A, (π s a).toReal * cramerDistSq (η₁ (s, a)) (η₂ (s, a)) := by
  rw [distStateLaw_apply, distStateLaw_apply, pmf_sum_smul_eq_ofReal, pmf_sum_smul_eq_ofReal]
  exact cramerDistSq_finset_sum_le (isWeightVec_pmf_toReal (π s))
    (fun a ↦ η₁ (s, a)) (fun a ↦ η₂ (s, a)) fun a ↦ hint (s, a)

omit [Fintype S] in
/-- **Mixture Cramér bound (`lemma:MixtureCramerDist`, `root.tex:931–964`)**:
if `l₂(η₁^{(s,a)}, η₂^{(s,a)}) ≤ ε` for all `a`, then `l₂(η₁^s, η₂^s) ≤ ε`. -/
theorem cramerDist_distStateLaw_le (π : S → PMF A) (η₁ η₂ : S × A → Measure ℝ) (s : S)
    [∀ sa, IsProbabilityMeasure (η₁ sa)] [∀ sa, IsProbabilityMeasure (η₂ sa)]
    (hint : ∀ a : A, Integrable (fun x : ℝ ↦ (cdf (η₁ (s, a)) x - cdf (η₂ (s, a)) x) ^ 2))
    {ε : ℝ} (hε : ∀ a : A, cramerDist (η₁ (s, a)) (η₂ (s, a)) ≤ ε) :
    cramerDist (distStateLaw π η₁ s) (distStateLaw π η₂ s) ≤ ε := by
  obtain ⟨a₀, _⟩ := (π s).support_nonempty
  have hε_nn : 0 ≤ ε := (cramerDist_nonneg _ _).trans (hε a₀)
  have hsq : cramerDistSq (distStateLaw π η₁ s) (distStateLaw π η₂ s) ≤ ε ^ 2 := by
    rw [distStateLaw_apply, distStateLaw_apply, pmf_sum_smul_eq_ofReal, pmf_sum_smul_eq_ofReal]
    refine (cramerDistSq_finset_sum_le (isWeightVec_pmf_toReal (π s))
      (fun a ↦ η₁ (s, a)) (fun a ↦ η₂ (s, a)) hint).trans ?_
    calc ∑ a : A, (π s a).toReal * cramerDistSq (η₁ (s, a)) (η₂ (s, a))
        ≤ ∑ a : A, (π s a).toReal * ε ^ 2 := Finset.sum_le_sum fun a _ ↦ by
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hp := pow_le_pow_left₀ (cramerDist_nonneg _ _) (hε a) 2
          rwa [cramerDist_def, Real.sq_sqrt (cramerDistSq_nonneg _ _)] at hp
      _ = ε ^ 2 := by rw [← Finset.sum_mul, (π s).sum_toReal_eq_one, one_mul]
  rw [cramerDist_def]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hε_nn)

/-- **State-level squared Cramér approximation bound** combining `lemma:CramerDistanceLemma` and
`lemma:MixtureCramerDist` (`root.tex:977–980`). -/
theorem cramerDistSq_stateReturnMeasure_catStateReturnMeasure_le
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N)
    (hz : M.zMin < M.zMax) (π : S → PMF A) (s : S) :
    cramerDistSq (stateReturnMeasure M π s) (catStateReturnMeasure M N π s) ≤
      (M.zMax - M.zMin) / (4 * (1 - M.gamma) * (N - 1 : ℝ)) := by
  have hint : ∀ sa : S × A, Integrable (fun x : ℝ ↦
      (cdf (actionReturnMeasure M π sa.1 sa.2) x -
        cdf (catActionReturnMeasure M N π sa.1 sa.2) x) ^ 2) := fun sa ↦
    integrable_cdf_sub_sq_of_compl_Icc_eq_zero
      (ae_iff.1 (actionReturnMeasure_ae_mem_Icc M π sa.1 sa.2))
      (catActionReturnMeasure_compl_Icc_eq_zero M hN hz π sa.1 sa.2)
  rw [stateReturnMeasure_eq_distStateLaw, catStateReturnMeasure_apply]
  refine (cramerDistSq_distStateLaw_le π _ _ hint s).trans ?_
  calc ∑ a : A, (π s a).toReal * cramerDistSq (actionReturnMeasure M π s a)
        (catActionReturnMeasure M N π s a)
      ≤ ∑ a : A, (π s a).toReal * ((M.zMax - M.zMin) / (4 * (1 - M.gamma) * (N - 1 : ℝ))) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
          (cramerDistSq_actionReturnMeasure_catActionReturnMeasure_le M hN hz π s a)
          ENNReal.toReal_nonneg
    _ = (M.zMax - M.zMin) / (4 * (1 - M.gamma) * (N - 1 : ℝ)) := by
        rw [← Finset.sum_mul, (π s).sum_toReal_eq_one, one_mul]

/-- Uniform bound on `|ρ μ - ρ (Measure.dirac zMin)|` for any `IsL1LipschitzRisk zMin zMax L₁ ρ`
probability measure `μ` supported in `[zMin, zMax]`. -/
theorem IsL1LipschitzRisk.abs_sub_dirac_le {zMin zMax L₁ : ℝ} {ρ : Measure ℝ → ℝ}
    (hLip : IsL1LipschitzRisk zMin zMax L₁ ρ) (hz : zMin ≤ zMax)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ Icc zMin zMax) :
    |ρ μ - ρ (Measure.dirac zMin)| ≤ L₁ * (zMax - zMin) := by
  have hLip' := isL1LipschitzRisk_iff.mp hLip
  have hdirac : ∀ᵐ x ∂Measure.dirac zMin, x ∈ Icc zMin zMax :=
    ae_iff.2 (by simp [Set.mem_Icc, hz])
  refine (hLip'.2 hμ hdirac).trans (mul_le_mul_of_nonneg_left ?_ hLip'.1)
  have hint : IntegrableOn (fun x : ℝ ↦ |cdf μ x - cdf (Measure.dirac zMin) x|)
      (Icc zMin zMax) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
      (continuous_abs.measurable.comp ((monotone_cdf μ).measurable.sub
        (monotone_cdf _).measurable)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _), abs_sub_le_iff]
    constructor <;> linarith [cdf_nonneg μ x, cdf_le_one μ x,
      cdf_nonneg (Measure.dirac zMin) x, cdf_le_one (Measure.dirac zMin) x]
  refine (setIntegral_mono hint (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))
    fun x ↦ ?_).trans_eq (by simp [hz])
  rw [abs_sub_le_iff]
  constructor <;> linarith [cdf_nonneg μ x, cdf_le_one μ x,
    cdf_nonneg (Measure.dirac zMin) x, cdf_le_one (Measure.dirac zMin) x]

/-- **Pointwise categorical risk approximation error (`Lemma 3` / `lemma:OptimGap`,
`root.tex:424–432`)**: since `4 * (N - 1) ≥ N` for `2 ≤ N`, the paper's threshold
`N ≥ L₁^2 (zMax - zMin)^2 / ((1 - γ) ε_opt^2)` implies `|ρ(Z^s) - ρ(Z_N^s)| ≤ ε_opt`. -/
theorem pointwise_risk_error_le {Θ : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (M : FiniteMDP S A) (π : ParamPolicy Θ S A) (s : S) {L₁ ε_opt : ℝ}
    {ρ : Measure ℝ → ℝ} (hLip : IsL1LipschitzRisk M.zMin M.zMax L₁ ρ)
    (hε : 0 < ε_opt) (hz : M.zMin < M.zMax) {N : ℕ} (hN : 2 ≤ N)
    (hN_bound : (L₁ ^ 2 * (M.zMax - M.zMin) ^ 2) / ((1 - M.gamma) * ε_opt ^ 2) ≤ (N : ℝ))
    (θ : Θ) :
    |ρ (stateReturnMeasure M (π.policy θ) s) -
      ρ (catStateReturnMeasure M N (π.policy θ) s)| ≤ ε_opt := by
  let μ := stateReturnMeasure M (π.policy θ) s
  let ν := catStateReturnMeasure M N (π.policy θ) s
  have hμ_ae := stateReturnMeasure_ae_mem_Icc M (π.policy θ) s
  have hν_ae := catStateReturnMeasure_ae_mem_Icc M hN hz (π.policy θ) s
  have h1 : |ρ μ - ρ ν| ≤ L₁ * ∫ x in Icc M.zMin M.zMax, |cdf μ x - cdf ν x| :=
    (isL1LipschitzRisk_iff.mp hLip).2 hμ_ae hν_ae
  have h2 := setIntegral_abs_cdf_sub_sq_le (ae_iff.1 hμ_ae) (ae_iff.1 hν_ae)
  have h3 := cramerDistSq_stateReturnMeasure_catStateReturnMeasure_le M hN hz (π.policy θ) s
  have hN_ge : (N : ℝ) ≤ 4 * (N - 1 : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hN1 : 0 < (N - 1 : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hden : 0 < 4 * (1 - M.gamma) * (N - 1 : ℝ) := by
    have := M.one_sub_gamma_pos; positivity
  have hthr : (L₁ ^ 2 * (M.zMax - M.zMin) ^ 2) / (4 * (1 - M.gamma) * (N - 1 : ℝ)) ≤
      ε_opt ^ 2 := by
    have h4 : (L₁ ^ 2 * (M.zMax - M.zMin) ^ 2) / ((1 - M.gamma) * ε_opt ^ 2) ≤
        4 * (N - 1 : ℝ) := hN_bound.trans hN_ge
    rw [div_le_iff₀ (mul_pos M.one_sub_gamma_pos (sq_pos_of_pos hε))] at h4
    rw [div_le_iff₀ hden]
    nlinarith
  have hsq : |ρ μ - ρ ν| ^ 2 ≤ ε_opt ^ 2 := by
    have hpow := pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc |ρ μ - ρ ν| ^ 2
        ≤ L₁ ^ 2 * (∫ x in Icc M.zMin M.zMax, |cdf μ x - cdf ν x|) ^ 2 := by
          rwa [mul_pow] at hpow
      _ ≤ L₁ ^ 2 * ((M.zMax - M.zMin) * cramerDistSq μ ν) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ ≤ L₁ ^ 2 * ((M.zMax - M.zMin) *
            ((M.zMax - M.zMin) / (4 * (1 - M.gamma) * (N - 1 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (sub_pos.2 hz).le) (sq_nonneg _)
      _ = (L₁ ^ 2 * (M.zMax - M.zMin) ^ 2) / (4 * (1 - M.gamma) * (N - 1 : ℝ)) := by ring
      _ ≤ ε_opt ^ 2 := hthr
  exact abs_le_of_sq_le_sq' hsq hε.le |>.2

/-- **Finite-support optimality guarantee (`Lemma 3`, `lemma:OptimGap`, `sInf` form,
`root.tex:424–432, 968–1005`)**: automatically derives `BddBelow` from `IsL1LipschitzRisk`. -/
theorem optimalityGap_sInf_le {Θ : Type*} [Nonempty Θ] [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (M : FiniteMDP S A) (π : ParamPolicy Θ S A) (s : S) {L₁ ε_opt : ℝ}
    {ρ : Measure ℝ → ℝ} (hLip : IsL1LipschitzRisk M.zMin M.zMax L₁ ρ)
    (hε : 0 < ε_opt) (hz : M.zMin < M.zMax) {N : ℕ} (hN : 2 ≤ N)
    (hN_bound : (L₁ ^ 2 * (M.zMax - M.zMin) ^ 2) / ((1 - M.gamma) * ε_opt ^ 2) ≤ (N : ℝ)) :
    |sInf (Set.range fun θ : Θ ↦ ρ (stateReturnMeasure M (π.policy θ) s)) -
      sInf (Set.range fun θ : Θ ↦ ρ (catStateReturnMeasure M N (π.policy θ) s))| ≤ ε_opt := by
  let f : Θ → ℝ := fun θ ↦ ρ (stateReturnMeasure M (π.policy θ) s)
  let g : Θ → ℝ := fun θ ↦ ρ (catStateReturnMeasure M N (π.policy θ) s)
  have hpt : ∀ θ, |f θ - g θ| ≤ ε_opt :=
    pointwise_risk_error_le M π s hLip hε hz hN hN_bound
  have hbdd_f : BddBelow (Set.range f) :=
    ⟨ρ (Measure.dirac M.zMin) - L₁ * (M.zMax - M.zMin), by
      rintro _ ⟨θ, rfl⟩
      linarith [(abs_sub_le_iff.1 (hLip.abs_sub_dirac_le hz.le
        (stateReturnMeasure_ae_mem_Icc M (π.policy θ) s))).2]⟩
  have hbdd_g : BddBelow (Set.range g) :=
    ⟨ρ (Measure.dirac M.zMin) - L₁ * (M.zMax - M.zMin), by
      rintro _ ⟨θ, rfl⟩
      linarith [(abs_sub_le_iff.1 (hLip.abs_sub_dirac_le hz.le
        (catStateReturnMeasure_ae_mem_Icc M hN hz (π.policy θ) s))).2]⟩
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have hle : sInf (Set.range f) - ε_opt ≤ sInf (Set.range g) := by
      refine le_csInf (Set.range_nonempty g) ?_
      rintro _ ⟨θ, rfl⟩
      have hfθ : sInf (Set.range f) ≤ f θ := csInf_le hbdd_f ⟨θ, rfl⟩
      linarith [(abs_sub_le_iff.1 (hpt θ)).1]
    linarith
  · have hle : sInf (Set.range g) - ε_opt ≤ sInf (Set.range f) := by
      refine le_csInf (Set.range_nonempty f) ?_
      rintro _ ⟨θ, rfl⟩
      have hgθ : sInf (Set.range g) ≤ g θ := csInf_le hbdd_g ⟨θ, rfl⟩
      linarith [(abs_sub_le_iff.1 (hpt θ)).2]
    linarith

/-- **Finite-support optimality guarantee (`Lemma 3`, `lemma:OptimGap`, `IsMinOn` / `argmin`
form, `root.tex:997–1003`)**. -/
theorem optimalityGap_isMinOn_le {Θ : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (M : FiniteMDP S A) (π : ParamPolicy Θ S A) (s : S) {L₁ ε_opt : ℝ}
    {ρ : Measure ℝ → ℝ} (hLip : IsL1LipschitzRisk M.zMin M.zMax L₁ ρ)
    (hε : 0 < ε_opt) (hz : M.zMin < M.zMax) {N : ℕ} (hN : 2 ≤ N)
    (hN_bound : (L₁ ^ 2 * (M.zMax - M.zMin) ^ 2) / ((1 - M.gamma) * ε_opt ^ 2) ≤ (N : ℝ))
    {θStar θNStar : Θ}
    (hmin : IsMinOn (fun θ ↦ ρ (stateReturnMeasure M (π.policy θ) s)) Set.univ θStar)
    (hminN : IsMinOn (fun θ ↦ ρ (catStateReturnMeasure M N (π.policy θ) s)) Set.univ θNStar) :
    |ρ (stateReturnMeasure M (π.policy θStar) s) -
      ρ (catStateReturnMeasure M N (π.policy θNStar) s)| ≤ ε_opt := by
  have hpt := pointwise_risk_error_le M π s hLip hε hz hN hN_bound
  have hf : ρ (stateReturnMeasure M (π.policy θStar) s) ≤
      ρ (stateReturnMeasure M (π.policy θNStar) s) := hmin (Set.mem_univ θNStar)
  have hg : ρ (catStateReturnMeasure M N (π.policy θNStar) s) ≤
      ρ (catStateReturnMeasure M N (π.policy θStar) s) := hminN (Set.mem_univ θStar)
  rw [abs_sub_le_iff]
  exact ⟨by linarith [(abs_sub_le_iff.1 (hpt θNStar)).1],
    by linarith [(abs_sub_le_iff.1 (hpt θStar)).2]⟩

end OptimalityBounds

/-! ### 5. Non-Degenerate Concrete Witness on `twoStateMDP` -/

section ConcreteWitness

/-- Non-degenerate 3-case verification of `catProj twoStateMDP 3` (`z₀ = 20`, `z₁ = 40`, `z₂ = 60`)
on Dirac measures below, inside, and above `[20, 60]`. -/
theorem twoStateMDP_catProj_dirac_witness :
    catProj twoStateMDP 3 (Measure.dirac 10) = Measure.dirac 20 ∧
      catProj twoStateMDP 3 (Measure.dirac 25) =
        ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac 20 +
        ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac 40 ∧
      catProj twoStateMDP 3 (Measure.dirac 70) = Measure.dirac 60 := by
  have hN : (2 : ℕ) ≤ 3 := by decide
  have hz : twoStateMDP.zMin < twoStateMDP.zMax := by
    rw [twoStateMDP_zMin, twoStateMDP_zMax]; norm_num
  have h0 : gridNode twoStateMDP.zMin twoStateMDP.zMax 3 0 = 20 := by
    rw [gridNode_apply, twoStateMDP_zMin]; norm_num
  have h1 : gridNode twoStateMDP.zMin twoStateMDP.zMax 3 1 = 40 := by
    rw [gridNode_apply, gridSpacing_def, twoStateMDP_zMin, twoStateMDP_zMax]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [catProj_apply]
    simpa only [twoStateMDP_zMin] using gridProjMeasure_dirac_of_le hN hz
      (by rw [twoStateMDP_zMin]; norm_num : (10 : ℝ) ≤ twoStateMDP.zMin)
  · have hlo : gridNode twoStateMDP.zMin twoStateMDP.zMax 3 0 < (25 : ℝ) := by rw [h0]; norm_num
    have hhi : (25 : ℝ) ≤ gridNode twoStateMDP.zMin twoStateMDP.zMax 3 ⟨(0 : Fin 3).1 + 1, by
        decide⟩ := by
      change (25 : ℝ) ≤ gridNode twoStateMDP.zMin twoStateMDP.zMax 3 1; rw [h1]; norm_num
    have hcase := gridProjMeasure_dirac_of_mem_Ioc hN hz (i := (0 : Fin 3)) (by decide) hlo hhi
    have hi1 : (⟨(0 : Fin 3).1 + 1, (by decide : (0 : Fin 3).1 + 1 < 3)⟩ : Fin 3) = 1 := rfl
    rw [catProj_apply, hcase]
    rw [hi1, h0, h1]
    norm_num
  · rw [catProj_apply]
    simpa only [twoStateMDP_zMax] using gridProjMeasure_dirac_of_gt hN hz
      (by rw [twoStateMDP_zMax]; norm_num : twoStateMDP.zMax < (70 : ℝ))

/-- Joint non-degenerate witness on `twoStateMDP`, `twoStateSoftmaxPolicy`, and
`upperTailCVaR · (1 / 2)` with `N = 200` atoms and `ε_opt = 8`, verifying
`lemma:ProjDistBellmanEquation`, `lemma:CramerDistanceLemma`, `lemma:MixtureCramerDist`,
pointwise risk error, and `lemma:OptimGap` simultaneously. -/
theorem twoStateMDP_categoricalApprox_witness (θ : EuclideanSpace ℝ (Fin 2)) (s a : Bool) :
    let N : ℕ := 200
    let π := twoStateSoftmaxPolicy.policy θ
    catActionReturnMeasure twoStateMDP N π s a =
      ∑ s' : Bool, twoStateMDP.trans s a s' •
        catProj twoStateMDP N
          (affinePushforward (twoStateMDP.cost s a) twoStateMDP.gamma
            (catStateReturnMeasure twoStateMDP N π s')) ∧
    cramerDistSq (actionReturnMeasure twoStateMDP π s a)
      (catActionReturnMeasure twoStateMDP N π s a) ≤ 20 / 199 ∧
    cramerDistSq (stateReturnMeasure twoStateMDP π s)
      (catStateReturnMeasure twoStateMDP N π s) ≤ 20 / 199 ∧
    |upperTailCVaR (stateReturnMeasure twoStateMDP π s) (1 / 2) -
      upperTailCVaR (catStateReturnMeasure twoStateMDP N π s) (1 / 2)| ≤ 8 ∧
    |sInf (Set.range fun θ' ↦ upperTailCVaR
        (stateReturnMeasure twoStateMDP (twoStateSoftmaxPolicy.policy θ') s) (1 / 2)) -
      sInf (Set.range fun θ' ↦
        upperTailCVaR (catStateReturnMeasure twoStateMDP N (twoStateSoftmaxPolicy.policy θ') s)
          (1 / 2))| ≤ 8 := by
  intro N π
  have hN : 2 ≤ N := by norm_num [N]
  have hz : twoStateMDP.zMin < twoStateMDP.zMax := by
    rw [twoStateMDP_zMin, twoStateMDP_zMax]; norm_num
  have hgamma : twoStateMDP.gamma = 1 / 2 := twoStateMDP_gamma
  have hval : (twoStateMDP.zMax - twoStateMDP.zMin) /
      (4 * (1 - twoStateMDP.gamma) * ((N : ℝ) - 1)) = 20 / 199 := by
    rw [twoStateMDP_zMin, twoStateMDP_zMax, hgamma]; norm_num [N]
  have hLip : IsL1LipschitzRisk twoStateMDP.zMin twoStateMDP.zMax 2
      (fun ν ↦ upperTailCVaR ν (1 / 2)) := by
    simpa only [inv_div, div_one] using isL1LipschitzRisk_upperTailCVaR
      (zMin := twoStateMDP.zMin) (zMax := twoStateMDP.zMax) (α := (1 / 2 : ℝ))
      ⟨by norm_num, by norm_num⟩
  have hbound : (2 ^ 2 * (twoStateMDP.zMax - twoStateMDP.zMin) ^ 2) /
      ((1 - twoStateMDP.gamma) * 8 ^ 2) ≤ (N : ℝ) := by
    rw [twoStateMDP_zMin, twoStateMDP_zMax, hgamma]; norm_num [N]
  refine ⟨catActionReturnMeasure_eq_sum_catProj_affinePushforward twoStateMDP hN hz π s a, ?_, ?_,
    ?_, ?_⟩
  · exact (cramerDistSq_actionReturnMeasure_catActionReturnMeasure_le twoStateMDP hN hz π s a
      ).trans_eq hval
  · exact (cramerDistSq_stateReturnMeasure_catStateReturnMeasure_le twoStateMDP hN hz π s
      ).trans_eq hval
  · exact pointwise_risk_error_le twoStateMDP twoStateSoftmaxPolicy s hLip
      (by norm_num) hz hN hbound θ
  · exact optimalityGap_sInf_le twoStateMDP twoStateSoftmaxPolicy s hLip
      (by norm_num) hz hN hbound

end ConcreteWitness

end Papers.arxiv_2405_14749

end
