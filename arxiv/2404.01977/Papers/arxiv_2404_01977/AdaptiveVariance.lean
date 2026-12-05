module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Lei, Kehui Chen, Haeun Moon, "Least
   Squares Inference for Data with Network Dependency", arXiv:2404.01977 (v1),
   https://arxiv.org/abs/2404.01977v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01977.Assumptions
public import Papers.arxiv_2404_01977.ContrastInference
public import Papers.arxiv_2404_01977.ContrastVariance
public import Papers.arxiv_2404_01977.EmpiricalCLT
public import Papers.arxiv_2404_01977.NetworkAutoregressive
public import Papers.arxiv_2404_01977.PopulationCLT
public import Papers.arxiv_2404_01977.SandwichConsistency
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Adaptive Permutation Variance Selector and End-to-End NAR CLTs

Formalization of the Section 3 permutation-calibrated truncation-radius selector for scalar
contrasts and multi-column contrast matrices, together with
end-to-end network autoregressive (NAR) OLS and contrast central limit theorems from Jing Lei,
Kehui Chen, and Haeun Moon, "Least Squares Inference for Data with Network Dependency"
(`arXiv:2404.01977v1`).

## Main declarations

- `Papers.arxiv_2404_01977.contrastVarInc`, `Papers.arxiv_2404_01977.permContrastVar`,
  `Papers.arxiv_2404_01977.permContrastVarInc`, `Papers.arxiv_2404_01977.permTailFraction`,
  `Papers.arxiv_2404_01977.adaptiveTruncOrder`: permutation-calibrated adaptive neighborhood
  truncation order $\hat{m}_a$ for scalar contrasts $a \in \mathbb{R}^p$.
- `Papers.arxiv_2404_01977.matrixContrastWeight`,
  `Papers.arxiv_2404_01977.empMatrixContrastCov`,
  `Papers.arxiv_2404_01977.matrixContrastVarInc`,
  `Papers.arxiv_2404_01977.adaptiveMatrixTruncOrder`,
  `Papers.arxiv_2404_01977.adaptiveMatrixTruncOrder_finOne_eq`: operator-norm selector for a
  multi-column contrast matrix $A \in \mathbb{R}^{p \times q}$ and exact reduction to
  `adaptiveTruncOrder` for $q = 1$.
- `Papers.arxiv_2404_01977.nar_tendstoInDistribution_popOlsPivot`,
  `Papers.arxiv_2404_01977.nar_tendstoInDistribution_empOlsPivot`,
  `Papers.arxiv_2404_01977.nar_tendstoInDistribution_empContrastPivot`: end-to-end central
  limit theorems combining `pro:NAR_condition` with `CLTmixing-reg` and `\label{eq:var_a}`.

## Source correspondence

From `OLSnetwork.tex` (`arXiv:2404.01977v1`), Section 2 and
Section 3:

- `\label{mselection}` (lines 415--422): `contrastVarInc`, `permContrastVar`,
  `permContrastVarInc`, `permTailFraction`, `adaptiveTruncOrder`, `matrixContrastWeight`,
  `empMatrixContrastCov`, `matrixContrastVarInc`, `adaptiveMatrixTruncOrder`,
  `adaptiveMatrixTruncOrder_finOne_eq`.
- `\label{pro:NAR_condition}` + `\label{CLTmixing-reg}` + `\label{eq:var_a}` (lines 307--366):
  `nar_tendstoInDistribution_popOlsPivot`, `nar_tendstoInDistribution_empOlsPivot`,
  `nar_tendstoInDistribution_empContrastPivot`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2404_01977

/-! ### 1. Permutation-Calibrated Adaptive Truncation Selector -/

section AdaptiveSelector

/-- Radius-$m$ off-diagonal contrast variance increment
$\Delta_a(m) = \hat{\sigma}_a^2(m) - \hat{\sigma}_a^2(0)$. -/
noncomputable def contrastVarInc {p n : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (m : ℝ≥0∞) (a : Fin p → ℝ) (ω : Ω n) : ℝ :=
  empContrastVar d X Y m a ω - empContrastVar d X Y 0 a ω

lemma contrastVarInc_def {p n : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (m : ℝ≥0∞) (a : Fin p → ℝ) (ω : Ω n) :
    contrastVarInc d X Y m a ω =
      empContrastVar d X Y m a ω - empContrastVar d X Y 0 a ω := rfl

@[simp]
theorem contrastVarInc_zero {p n : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (a : Fin p → ℝ) (ω : Ω n) :
    contrastVarInc (n := n) d X Y 0 a ω = 0 :=
  sub_self _

/-- Off-diagonal shell representation of $\Delta_a(m)$ when $d(i, j) = 0 \iff i = j$:
$\Delta_a(m) = \sum_{i} \sum_{j \in B_m(i) \setminus \{i\}} \gamma_{a,i} \gamma_{a,j}
\hat{\epsilon}_i \hat{\epsilon}_j$. -/
theorem contrastVarInc_eq_offDiag_sum {p n : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (hdSelf : ∀ i : Fin n, d n i i = 0)
    (hdEqZero : ∀ i j : Fin n, d n i j = 0 → i = j) (m : ℝ≥0∞) (a : Fin p → ℝ) (ω : Ω n) :
    contrastVarInc d X Y m a ω =
      ∑ i : Fin n, ∑ j ∈ (neighborhoodBall (d n) m i).erase i,
        contrastWeightVec (X n) a i * contrastWeightVec (X n) a j *
          ProbabilityTheory.multipleOlsResidual (X n) (Y n ω) i *
          ProbabilityTheory.multipleOlsResidual (X n) (Y n ω) j := by
  have hBall0 : ∀ i : Fin n, neighborhoodBall (d n) 0 i = {i} := fun i ↦ by
    ext j
    simp only [mem_neighborhoodBall, Finset.mem_singleton, nonpos_iff_eq_zero]
    exact ⟨fun h ↦ (hdEqZero i j h).symm, fun h ↦ h ▸ hdSelf i⟩
  rw [contrastVarInc_def, empContrastVar_def, empContrastVar_def]
  simp_rw [hBall0, Finset.sum_singleton]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hiMem : i ∈ neighborhoodBall (d n) m i := by
    rw [mem_neighborhoodBall, hdSelf i]
    exact bot_le
  rw [← Finset.add_sum_erase _ _ hiMem, add_sub_cancel_left]

/-- Permuted-residual truncated variance $\hat{\sigma}_a^{2*}(m)$ obtained by permuting the fitted
OLS residuals $\hat{\epsilon}$ via $\pi \in S_n$. -/
noncomputable def permContrastVar {p n : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (π : Equiv.Perm (Fin n))
    (m : ℝ≥0∞) (a : Fin p → ℝ) (ω : Ω n) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ neighborhoodBall (d n) m i,
    contrastWeightVec (X n) a i * contrastWeightVec (X n) a j *
      ProbabilityTheory.multipleOlsResidual (X n) (Y n ω) (π i) *
      ProbabilityTheory.multipleOlsResidual (X n) (Y n ω) (π j)

lemma permContrastVar_def {p n : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (π : Equiv.Perm (Fin n))
    (m : ℝ≥0∞) (a : Fin p → ℝ) (ω : Ω n) :
    permContrastVar d X Y π m a ω =
      ∑ i : Fin n, ∑ j ∈ neighborhoodBall (d n) m i,
        contrastWeightVec (X n) a i * contrastWeightVec (X n) a j *
          ProbabilityTheory.multipleOlsResidual (X n) (Y n ω) (π i) *
          ProbabilityTheory.multipleOlsResidual (X n) (Y n ω) (π j) := rfl

@[simp]
theorem permContrastVar_one {p n : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (m : ℝ≥0∞) (a : Fin p → ℝ) (ω : Ω n) :
    permContrastVar d X Y 1 m a ω = empContrastVar d X Y m a ω := rfl

/-- Permuted contrast variance increment
$\Delta_a^*(m) = \hat{\sigma}_a^{2*}(m) - \hat{\sigma}_a^{2*}(0)$. -/
noncomputable def permContrastVarInc {p n : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (π : Equiv.Perm (Fin n))
    (m : ℝ≥0∞) (a : Fin p → ℝ) (ω : Ω n) : ℝ :=
  permContrastVar d X Y π m a ω - permContrastVar d X Y π 0 a ω

lemma permContrastVarInc_def {p n : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (π : Equiv.Perm (Fin n))
    (m : ℝ≥0∞) (a : Fin p → ℝ) (ω : Ω n) :
    permContrastVarInc d X Y π m a ω =
      permContrastVar d X Y π m a ω - permContrastVar d X Y π 0 a ω := rfl

@[simp]
theorem permContrastVarInc_one {p n : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (m : ℝ≥0∞) (a : Fin p → ℝ) (ω : Ω n) :
    permContrastVarInc (n := n) d X Y 1 m a ω = contrastVarInc d X Y m a ω := rfl

/-- Empirical permutation tail fraction
$T^{-1} \sum_{t=1}^T \mathbf{1}(|\Delta_a(m+1)| \ge |\Delta_a^{*t}(m+1)|)$. -/
noncomputable def permTailFraction {p n T : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (perms : Fin T → Equiv.Perm (Fin n))
    (m : ℕ) (a : Fin p → ℝ) (ω : Ω n) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T,
    if |contrastVarInc d X Y ((m + 1 : ℕ) : ℝ≥0∞) a ω| ≥
        |permContrastVarInc d X Y (perms t) ((m + 1 : ℕ) : ℝ≥0∞) a ω| then (1 : ℝ) else 0

lemma permTailFraction_def {p n T : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (perms : Fin T → Equiv.Perm (Fin n))
    (m : ℕ) (a : Fin p → ℝ) (ω : Ω n) :
    permTailFraction d X Y perms m a ω =
      (T : ℝ)⁻¹ * ∑ t : Fin T,
        if |contrastVarInc d X Y ((m + 1 : ℕ) : ℝ≥0∞) a ω| ≥
            |permContrastVarInc d X Y (perms t) ((m + 1 : ℕ) : ℝ≥0∞) a ω| then 1 else 0 := rfl

/-- When $T > 0$, `permTailFraction` lies in $[0, 1]$. -/
theorem permTailFraction_mem_Icc {p n T : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (perms : Fin T → Equiv.Perm (Fin n))
    (hT : 0 < T) (m : ℕ) (a : Fin p → ℝ) (ω : Ω n) :
    permTailFraction d X Y perms m a ω ∈ Set.Icc (0 : ℝ) 1 := by
  have hTPos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [permTailFraction_def]
  constructor
  · exact mul_nonneg (inv_nonneg.mpr hTPos.le)
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
  · calc (T : ℝ)⁻¹ * ∑ t : Fin T,
          (if |contrastVarInc d X Y ((m + 1 : ℕ) : ℝ≥0∞) a ω| ≥
              |permContrastVarInc d X Y (perms t) ((m + 1 : ℕ) : ℝ≥0∞) a ω| then (1 : ℝ) else 0)
        ≤ (T : ℝ)⁻¹ * ∑ _t : Fin T, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ ?_)
            (inv_nonneg.mpr hTPos.le)
          split_ifs <;> norm_num
      _ = 1 := by simp [inv_mul_cancel₀ hTPos.ne']

/-- Adaptive permutation-calibrated truncation radius selector
$\hat{m}_a = \min \{ m \ge 0 : T^{-1} \sum_{t=1}^T \mathbf{1}(|\Delta_a(m+1)| \ge
|\Delta_a^{*t}(m+1)|) \le 1 - \alpha \}$. -/
noncomputable def adaptiveTruncOrder {p n T : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (perms : Fin T → Equiv.Perm (Fin n))
    (α : ℝ) (a : Fin p → ℝ) (ω : Ω n) : ℕ :=
  sInf {m : ℕ | permTailFraction d X Y perms m a ω ≤ 1 - α}

lemma adaptiveTruncOrder_def {p n T : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (perms : Fin T → Equiv.Perm (Fin n))
    (α : ℝ) (a : Fin p → ℝ) (ω : Ω n) :
    adaptiveTruncOrder d X Y perms α a ω =
      sInf {m : ℕ | permTailFraction d X Y perms m a ω ≤ 1 - α} := rfl

/-- Specification of `adaptiveTruncOrder`: whenever the selection set is nonempty (e.g.
$T^{-1} \sum \mathbf{1}(|\Delta_a(m_0 + 1)| \ge |\Delta_a^{*t}(m_0 + 1)|) \le 1 - \alpha$
for some $m_0$), $\hat{m}_a$ achieves $\le 1 - \alpha$ and is minimal among all such $m \ge 0$. -/
theorem adaptiveTruncOrder_spec {p n T : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (perms : Fin T → Equiv.Perm (Fin n))
    (α : ℝ) (a : Fin p → ℝ) (ω : Ω n)
    (hNe : ∃ m : ℕ, permTailFraction d X Y perms m a ω ≤ 1 - α) :
    permTailFraction d X Y perms (adaptiveTruncOrder d X Y perms α a ω) a ω ≤ 1 - α ∧
      ∀ m : ℕ, permTailFraction d X Y perms m a ω ≤ 1 - α →
        adaptiveTruncOrder d X Y perms α a ω ≤ m := by
  have hSet : ({m : ℕ | permTailFraction d X Y perms m a ω ≤ 1 - α} : Set ℕ).Nonempty := hNe
  exact ⟨Nat.sInf_mem hSet, fun _ hm ↦ Nat.sInf_le hm⟩

/-- Measurability of `contrastVarInc` and `permContrastVarInc`. -/
theorem measurable_permContrastVarInc {p n : ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    {Y : ∀ k, Ω k → Fin k → ℝ} (hY : ∀ i, Measurable (fun ω ↦ Y n ω i))
    (π : Equiv.Perm (Fin n)) (m : ℝ≥0∞) (a : Fin p → ℝ) :
    Measurable (permContrastVarInc d X Y π m a) := by
  have hResCont : Continuous (fun y : Fin n → ℝ ↦
      ProbabilityTheory.multipleOlsResidual (X n) y) := by
    refine continuous_pi fun i ↦ (continuous_apply i).sub ?_
    simp only [ProbabilityTheory.multipleOlsEstimate_def, Matrix.mulVec, dotProduct]
    refine continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul ?_
    refine continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul ?_
    exact continuous_finsetSum Finset.univ fun l _ ↦ continuous_const.mul (continuous_apply l)
  have hResMeas : ∀ i : Fin n,
      Measurable (fun ω ↦ ProbabilityTheory.multipleOlsResidual (X n) (Y n ω) i) := fun i ↦
    ((continuous_apply i).comp hResCont).measurable.comp (measurable_pi_iff.mpr hY)
  have hPermMeas : ∀ r : ℝ≥0∞, Measurable (permContrastVar (n := n) d X Y π r a) := fun r ↦
    Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum (neighborhoodBall (d n) r i) fun j _ ↦ by
        have hEq : (fun ω ↦ contrastWeightVec (X n) a i * contrastWeightVec (X n) a j *
            ProbabilityTheory.multipleOlsResidual (X n) (Y n ω) (π i) *
            ProbabilityTheory.multipleOlsResidual (X n) (Y n ω) (π j)) =
            fun ω ↦ (contrastWeightVec (X n) a i * contrastWeightVec (X n) a j) *
              (ProbabilityTheory.multipleOlsResidual (X n) (Y n ω) (π i) *
                ProbabilityTheory.multipleOlsResidual (X n) (Y n ω) (π j)) :=
          funext fun ω ↦ by ring
        rw [hEq]
        exact measurable_const.mul ((hResMeas (π i)).mul (hResMeas (π j)))
  exact (hPermMeas m).sub (hPermMeas 0)

/-- Measurability of `adaptiveTruncOrder` with respect to the discrete σ-algebra on `ℕ`. -/
theorem measurable_adaptiveTruncOrder {p n T : ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    {Y : ∀ k, Ω k → Fin k → ℝ} (hY : ∀ i, Measurable (fun ω ↦ Y n ω i))
    (perms : Fin T → Equiv.Perm (Fin n)) (α : ℝ) (a : Fin p → ℝ) :
    Measurable (adaptiveTruncOrder d X Y perms α a) := by
  have hFracMeas : ∀ m : ℕ, Measurable (fun ω ↦ permTailFraction d X Y perms m a ω) := by
    intro m
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun t _ ↦ ?_)
    have hL : Measurable (fun ω ↦ |contrastVarInc d X Y ((m + 1 : ℕ) : ℝ≥0∞) a ω|) :=
      continuous_abs.measurable.comp
        (measurable_permContrastVarInc d X hY 1 ((m + 1 : ℕ) : ℝ≥0∞) a)
    have hR : Measurable (fun ω ↦
        |permContrastVarInc d X Y (perms t) ((m + 1 : ℕ) : ℝ≥0∞) a ω|) :=
      continuous_abs.measurable.comp
        (measurable_permContrastVarInc d X hY (perms t) ((m + 1 : ℕ) : ℝ≥0∞) a)
    exact Measurable.ite (measurableSet_le hR hL) measurable_const measurable_const
  refine measurable_to_countable' fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk
    have hEq : adaptiveTruncOrder d X Y perms α a ⁻¹' {0} =
        {ω | permTailFraction d X Y perms 0 a ω ≤ 1 - α} ∪
          ⋂ m : ℕ, {ω | 1 - α < permTailFraction d X Y perms m a ω} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_iInter, adaptiveTruncOrder_def]
      constructor
      · intro hs
        by_cases hNe : ∃ m : ℕ, permTailFraction d X Y perms m a ω ≤ 1 - α
        · left
          have hSet : ({m : ℕ | permTailFraction d X Y perms m a ω ≤ 1 - α} : Set ℕ).Nonempty := hNe
          rw [← hs]
          exact Nat.sInf_mem hSet
        · right
          intro m
          exact lt_of_not_ge fun hm ↦ hNe ⟨m, hm⟩
      · rintro (h0 | hEmpty)
        · exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)
        · have hSet : {m : ℕ | permTailFraction d X Y perms m a ω ≤ 1 - α} = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun m hm ↦ not_le_of_gt (hEmpty m) hm
          simp [hSet]
    rw [hEq]
    exact ((hFracMeas 0) measurableSet_Iic).union
      (MeasurableSet.iInter fun m ↦ (hFracMeas m) measurableSet_Ioi)
  · have hEq : adaptiveTruncOrder d X Y perms α a ⁻¹' {k} =
        {ω | permTailFraction d X Y perms k a ω ≤ 1 - α} ∩
          ⋂ m < k, {ω | 1 - α < permTailFraction d X Y perms m a ω} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iInter, adaptiveTruncOrder_def]
      constructor
      · intro hs
        have hMem : permTailFraction d X Y perms k a ω ≤ 1 - α := by
          have hNe : ({m : ℕ | permTailFraction d X Y perms m a ω ≤ 1 - α} : Set ℕ).Nonempty := by
            by_contra hEmp
            rw [Set.not_nonempty_iff_eq_empty] at hEmp
            rw [hEmp, Nat.sInf_empty] at hs
            exact hk hs.symm
          exact hs ▸ Nat.sInf_mem hNe
        refine ⟨hMem, fun m hm ↦ lt_of_not_ge fun hle ↦ ?_⟩
        exact not_le_of_gt hm (hs ▸ Nat.sInf_le hle)
      · rintro ⟨hkMem, hPrev⟩
        exact le_antisymm (Nat.sInf_le hkMem)
          (le_csInf ⟨k, hkMem⟩ fun m hm ↦ le_of_not_gt fun hlt ↦ not_le_of_gt (hPrev m hlt) hm)
    rw [hEq]
    exact ((hFracMeas k) measurableSet_Iic).inter
      (MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ (hFracMeas m) measurableSet_Ioi)

/-- Multi-column contrast weight matrix
$\Gamma_A = \sqrt{n} X (X^{\mathsf{T}} X)^{-1} A \in \mathbb{R}^{n \times q}$. -/
noncomputable def matrixContrastWeight {p q n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (A : Matrix (Fin p) (Fin q) ℝ) : Matrix (Fin n) (Fin q) ℝ :=
  Real.sqrt n • (X * (ProbabilityTheory.gramMatrix X)⁻¹ * A)

lemma matrixContrastWeight_def {p q n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (A : Matrix (Fin p) (Fin q) ℝ) :
    matrixContrastWeight X A =
      Real.sqrt n • (X * (ProbabilityTheory.gramMatrix X)⁻¹ * A) := rfl

theorem matrixContrastWeight_finOne_apply {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (a : Fin p → ℝ) (i : Fin n) :
    matrixContrastWeight X (Matrix.of fun r (_ : Fin 1) ↦ a r) i 0 =
      contrastWeightVec X a i := by
  simp only [matrixContrastWeight_def, contrastWeightVec_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc]

/-- Truncated empirical covariance matrix $\hat{\Sigma}_A(m) \in \mathbb{R}^{q \times q}$ for a
multi-column contrast matrix $A \in \mathbb{R}^{p \times q}$. -/
noncomputable def empMatrixContrastCov {p q n : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (π : Equiv.Perm (Fin n)) (m : ℝ≥0∞)
    (A : Matrix (Fin p) (Fin q) ℝ) (ω : Ω n) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun u v ↦
    ∑ i : Fin n, ∑ j ∈ neighborhoodBall (d n) m i,
      matrixContrastWeight (X n) A i u * matrixContrastWeight (X n) A j v *
        ProbabilityTheory.multipleOlsResidual (X n) (Y n ω) (π i) *
        ProbabilityTheory.multipleOlsResidual (X n) (Y n ω) (π j)

lemma empMatrixContrastCov_def {p q n : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (π : Equiv.Perm (Fin n)) (m : ℝ≥0∞)
    (A : Matrix (Fin p) (Fin q) ℝ) (ω : Ω n) :
    empMatrixContrastCov d X Y π m A ω =
      Matrix.of fun u v ↦
        ∑ i : Fin n, ∑ j ∈ neighborhoodBall (d n) m i,
          matrixContrastWeight (X n) A i u * matrixContrastWeight (X n) A j v *
            ProbabilityTheory.multipleOlsResidual (X n) (Y n ω) (π i) *
            ProbabilityTheory.multipleOlsResidual (X n) (Y n ω) (π j) := rfl

/-- Exact matrix identity relating `empMatrixContrastCov` at $\pi = 1$ with `sandwichMatrix`. -/
theorem empMatrixContrastCov_one_eq_sandwich {p q n : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (m : ℝ≥0∞) (A : Matrix (Fin p) (Fin q) ℝ) (ω : Ω n) :
    empMatrixContrastCov d X Y 1 m A ω =
      (n : ℝ) • (Aᵀ * (ProbabilityTheory.gramMatrix (X n))⁻¹ * sandwichMatrix d X Y n m ω *
        (ProbabilityTheory.gramMatrix (X n))⁻¹ * A) := by
  have hGramInvT : ((ProbabilityTheory.gramMatrix (X n))⁻¹)ᵀ =
      (ProbabilityTheory.gramMatrix (X n))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      (ProbabilityTheory.gramMatrix_posSemidef (X n)).isHermitian.eq]
  ext u v
  rw [empMatrixContrastCov_def, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Equiv.Perm.coe_one, id_eq]
  let a₁ : Fin p → ℝ := fun r ↦ A r u
  let a₂ : Fin p → ℝ := fun s ↦ A s v
  let z₁ : Fin p → ℝ := (ProbabilityTheory.gramMatrix (X n))⁻¹ *ᵥ a₁
  let z₂ : Fin p → ℝ := (ProbabilityTheory.gramMatrix (X n))⁻¹ *ᵥ a₂
  let res : Fin n → ℝ := ProbabilityTheory.multipleOlsResidual (X n) (Y n ω)
  have hW₁ : ∀ i : Fin n, matrixContrastWeight (X n) A i u = Real.sqrt n * (X n *ᵥ z₁) i := by
    intro i
    simp only [matrixContrastWeight_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, z₁, a₁]
    congr 1
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc]
  have hW₂ : ∀ j : Fin n, matrixContrastWeight (X n) A j v = Real.sqrt n * (X n *ᵥ z₂) j := by
    intro j
    simp only [matrixContrastWeight_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, z₂, a₂]
    congr 1
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc]
  have hLHS : (∑ i : Fin n, ∑ j ∈ neighborhoodBall (d n) m i,
        matrixContrastWeight (X n) A i u * matrixContrastWeight (X n) A j v * res i * res j) =
      (n : ℝ) * ∑ i : Fin n, ∑ j ∈ neighborhoodBall (d n) m i,
        (X n *ᵥ z₁) i * (X n *ᵥ z₂) j * res i * res j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hW₁ i, hW₂ j]
    calc Real.sqrt n * (X n *ᵥ z₁) i * (Real.sqrt n * (X n *ᵥ z₂) j) * res i * res j
        = (Real.sqrt n * Real.sqrt n) * ((X n *ᵥ z₁) i * (X n *ᵥ z₂) j * res i * res j) := by
          ring
      _ = (n : ℝ) * ((X n *ᵥ z₁) i * (X n *ᵥ z₂) j * res i * res j) := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
  have hRHS : (Aᵀ * (ProbabilityTheory.gramMatrix (X n))⁻¹ * sandwichMatrix d X Y n m ω *
        (ProbabilityTheory.gramMatrix (X n))⁻¹ * A) u v =
      z₁ ⬝ᵥ (sandwichMatrix d X Y n m ω *ᵥ z₂) := by
    have hMat : Aᵀ * (ProbabilityTheory.gramMatrix (X n))⁻¹ * sandwichMatrix d X Y n m ω *
        (ProbabilityTheory.gramMatrix (X n))⁻¹ * A =
        ((ProbabilityTheory.gramMatrix (X n))⁻¹ * A)ᵀ * (sandwichMatrix d X Y n m ω *
          ((ProbabilityTheory.gramMatrix (X n))⁻¹ * A)) := by
      rw [Matrix.transpose_mul, hGramInvT]
      simp only [Matrix.mul_assoc]
    have hCol : ∀ (s : Fin p) (w : Fin q),
        ((ProbabilityTheory.gramMatrix (X n))⁻¹ * A) s w =
          ((ProbabilityTheory.gramMatrix (X n))⁻¹ *ᵥ fun r ↦ A r w) s := fun s w ↦ by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hMat, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.mul_apply, hCol, z₁, z₂, a₁, a₂,
      dotProduct, Matrix.mulVec]
  change (∑ i : Fin n, ∑ j ∈ neighborhoodBall (d n) m i,
      matrixContrastWeight (X n) A i u * matrixContrastWeight (X n) A j v * res i * res j) = _
  rw [hLHS, hRHS]
  congr 1
  have hQuad : z₁ ⬝ᵥ (sandwichMatrix d X Y n m ω *ᵥ z₂) =
      ∑ r : Fin p, ∑ s : Fin p, z₁ r * z₂ s * sandwichMatrix d X Y n m ω r s := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hQuad]
  simp_rw [sandwichMatrix_apply, Finset.mul_sum]
  calc ∑ i : Fin n, ∑ j ∈ neighborhoodBall (d n) m i,
        (X n *ᵥ z₁) i * (X n *ᵥ z₂) j * res i * res j
      = ∑ i : Fin n, ∑ j ∈ neighborhoodBall (d n) m i,
          ∑ r : Fin p, ∑ s : Fin p, z₁ r * z₂ s * (X n i r * X n j s * res i * res j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
    _ = ∑ i : Fin n, ∑ r : Fin p, ∑ s : Fin p, ∑ j ∈ neighborhoodBall (d n) m i,
          z₁ r * z₂ s * (X n i r * X n j s * res i * res j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
    _ = ∑ r : Fin p, ∑ s : Fin p, ∑ i : Fin n, ∑ j ∈ neighborhoodBall (d n) m i,
          z₁ r * z₂ s * (X n i r * X n j s * res i * res j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm

/-- Multi-column contrast variance increment matrix
$\Delta_A(m) = \hat{\Sigma}_A(m) - \hat{\Sigma}_A(0) \in \mathbb{R}^{q \times q}$. -/
noncomputable def matrixContrastVarInc {p q n : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (π : Equiv.Perm (Fin n)) (m : ℝ≥0∞)
    (A : Matrix (Fin p) (Fin q) ℝ) (ω : Ω n) : Matrix (Fin q) (Fin q) ℝ :=
  empMatrixContrastCov d X Y π m A ω - empMatrixContrastCov d X Y π 0 A ω

@[simp]
theorem matrixContrastVarInc_finOne_apply {p n : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (π : Equiv.Perm (Fin n)) (m : ℝ≥0∞)
    (a : Fin p → ℝ) (ω : Ω n) :
    matrixContrastVarInc d X Y π m (Matrix.of fun r (_ : Fin 1) ↦ a r) ω 0 0 =
      permContrastVarInc d X Y π m a ω := by
  simp only [matrixContrastVarInc, Matrix.sub_apply, empMatrixContrastCov_def, Matrix.of_apply,
    matrixContrastWeight_finOne_apply, permContrastVarInc_def, permContrastVar_def]

/-- Matrix permutation tail fraction using the $\ell^2$ operator norm `‖Δ_A(m+1)‖`. -/
noncomputable def permMatrixTailFraction {p q n T : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (perms : Fin T → Equiv.Perm (Fin n))
    (m : ℕ) (A : Matrix (Fin p) (Fin q) ℝ) (ω : Ω n) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T,
    if ‖matrixContrastVarInc d X Y 1 ((m + 1 : ℕ) : ℝ≥0∞) A ω‖ ≥
        ‖matrixContrastVarInc d X Y (perms t) ((m + 1 : ℕ) : ℝ≥0∞) A ω‖ then
      (1 : ℝ) else 0

/-- Multi-column permutation-calibrated adaptive truncation order replacing `|Δ_a(m+1)|` with the
$\ell^2$ operator norm `‖Δ_A(m+1)‖`. -/
noncomputable def adaptiveMatrixTruncOrder {p q n T : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (perms : Fin T → Equiv.Perm (Fin n))
    (α : ℝ) (A : Matrix (Fin p) (Fin q) ℝ) (ω : Ω n) : ℕ :=
  sInf {m : ℕ | permMatrixTailFraction d X Y perms m A ω ≤ 1 - α}

/-- When $q = 1$, the operator-norm selector `adaptiveMatrixTruncOrder` coincides with the scalar
contrast selector `adaptiveTruncOrder`. -/
theorem adaptiveMatrixTruncOrder_finOne_eq {p n T : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (perms : Fin T → Equiv.Perm (Fin n))
    (α : ℝ) (a : Fin p → ℝ) (ω : Ω n) :
    adaptiveMatrixTruncOrder d X Y perms α (Matrix.of fun r (_ : Fin 1) ↦ a r) ω =
      adaptiveTruncOrder d X Y perms α a ω := by
  have hOpNorm : ∀ B : Matrix (Fin 1) (Fin 1) ℝ, ‖B‖ = |B 0 0| := fun B ↦ by
    apply le_antisymm
    · have hDiag : B = Matrix.diagonal (fun _ : Fin 1 ↦ B 0 0) := by
        ext i j; fin_cases i; fin_cases j; simp
      conv_lhs => rw [hDiag, Matrix.l2_opNorm_diagonal]
      rw [Pi.norm_def]
      simp [Real.norm_eq_abs]
    · simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm B 0 0
  have hFrac : ∀ m : ℕ,
      permMatrixTailFraction d X Y perms m (Matrix.of fun r (_ : Fin 1) ↦ a r) ω =
        permTailFraction d X Y perms m a ω := fun m ↦ by
    simp only [permMatrixTailFraction, permTailFraction_def, hOpNorm,
      matrixContrastVarInc_finOne_apply, permContrastVarInc_one]
  simp only [adaptiveMatrixTruncOrder, adaptiveTruncOrder_def, hFrac]

end AdaptiveSelector

/-! ### 2. End-to-End NAR + OLS Central Limit Theorems -/

section EndToEndNAR

private lemma isBoundedDesignAndMoment_mono {p : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X : ∀ n, Matrix (Fin n) (Fin p) ℝ}
    {ε : ∀ n, Ω n → Fin n → ℝ} {c c' : ℝ}
    (hc : 0 < c) (hle : c ≤ c') (hB : IsBoundedDesignAndMoment P X ε c) :
    IsBoundedDesignAndMoment P X ε c' := by
  refine ⟨hB.1, hB.2.1, fun n i j ↦ (hB.2.2.1 n i j).trans hle, hB.2.2.2.1,
    fun n i ↦ (hB.2.2.2.2.1 n i).trans (pow_le_pow_left₀ hc.le hle 4), fun n hn ↦ ?_⟩
  obtain ⟨hLo, hHi⟩ := hB.2.2.2.2.2 n hn
  have hInvLe : c'⁻¹ ≤ c⁻¹ := inv_anti₀ hc hle
  have hLo' : c'⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ c⁻¹ • 1 := by
    rw [Matrix.le_iff, ← sub_smul]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hInvLe)
  have hHi' : c • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ c' • 1 := by
    rw [Matrix.le_iff, ← sub_smul]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hle)
  exact ⟨hLo'.trans hLo, hHi.trans hHi'⟩

private lemma isExpCorrDecay_mono {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {d : ∀ n, Fin n → Fin n → ℝ≥0∞}
    {ε : ∀ n, Ω n → Fin n → ℝ} {ρ c c' : ℝ}
    (hρ : 0 ≤ ρ) (hle : c ≤ c') (hD : IsExpCorrDecay P d ε ρ c) :
    IsExpCorrDecay P d ε ρ c' := by
  refine ⟨fun n i j ↦ ⟨(hD.1 n i j).1.trans (mul_le_mul_of_nonneg_right hle
      (decayPow_nonneg hρ _)),
    (hD.1 n i j).2.trans (mul_le_mul_of_nonneg_right hle (decayPow_nonneg hρ _))⟩,
    fun n i j k l ↦ (hD.2.1 n i j k l).trans
      (mul_le_mul_of_nonneg_right hle (decayPow_nonneg hρ _)),
    fun n i U w M hM hw t h B₀ B₁ hh hB₀ hB₁ ↦ ?_⟩
  have hB₀Nn : 0 ≤ B₀ := (abs_nonneg (h 0)).trans (hB₀ 0)
  have hB₁Nn : 0 ≤ B₁ := (abs_nonneg (deriv h 0)).trans (hB₁ 0)
  have hFacNn : 0 ≤ (B₀ + B₁) * (1 + |t| * M * (U.card : ℝ)) * decayPow ρ (setDist (d n) i U) :=
    mul_nonneg (mul_nonneg (add_nonneg hB₀Nn hB₁Nn) (by positivity)) (decayPow_nonneg hρ _)
  calc |ProbabilityTheory.covariance (fun ω ↦ ε n ω i)
        (fun ω ↦ h (t * ∑ j ∈ U, w j * ε n ω j)) (P n)|
      ≤ c * (B₀ + B₁) * (1 + |t| * M * (U.card : ℝ)) * decayPow ρ (setDist (d n) i U) :=
        hD.2.2 n i U w M hM hw t h B₀ B₁ hh hB₀ hB₁
    _ = c * ((B₀ + B₁) * (1 + |t| * M * (U.card : ℝ)) * decayPow ρ (setDist (d n) i U)) := by
        ring
    _ ≤ c' * ((B₀ + B₁) * (1 + |t| * M * (U.card : ℝ)) * decayPow ρ (setDist (d n) i U)) :=
        mul_le_mul_of_nonneg_right hle hFacNn
    _ = c' * (B₀ + B₁) * (1 + |t| * M * (U.card : ℝ)) * decayPow ρ (setDist (d n) i U) := by
        ring

private lemma isSubExpNeighborGrowth_mono {d : ∀ n, Fin n → Fin n → ℝ≥0∞} {c c' c₁ : ℝ}
    (hle : c ≤ c') (hN : IsSubExpNeighborGrowth d c c₁) :
    IsSubExpNeighborGrowth d c' c₁ := fun n hn m ↦
  ⟨(hN n hn m).1.trans (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le),
    (hN n hn m).2.trans (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)⟩

private lemma nar_exists_isExpCorrDecay_bundle
    {p : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {G : ∀ n, SimpleGraph (Fin n)} {W : ∀ n, Matrix (Fin n) (Fin n) ℝ}
    {U ε : ∀ n, Ω n → Fin n → ℝ} {X : ∀ n, Matrix (Fin n) (Fin p) ℝ}
    {τ M c c₁ : ℝ}
    (hτ : τ ∈ Set.Ico (0 : ℝ) 1) (hc : 0 < c) (hc₁ : 0 ≤ c₁)
    (hRate : τ = 0 ∨ 4 * c₁ < Real.log τ⁻¹)
    (hU_meas : ∀ n i, Measurable (fun ω ↦ U n ω i))
    (hU_indep : ∀ n, iIndepFun (fun i ω ↦ U n ω i) (P n))
    (hU_mean : ∀ n i, ∫ ω, U n ω i ∂(P n) = 0)
    (hU_int4 : ∀ n i, Integrable (fun ω ↦ (U n ω i) ^ 4) (P n))
    (hU_bound4 : ∀ n i, ∫ ω, (U n ω i) ^ 4 ∂(P n) ≤ M ^ 4)
    (hNAR : ∀ n ω i, ε n ω i = ∑ j : Fin n, W n i j * ε n ω j + U n ω i)
    (hRow : ∀ n i, ∑ j : Fin n, |W n i j| ≤ τ)
    (hAdj : ∀ n i j, i ≠ j → ¬ (G n).Adj i j → W n i j = 0)
    (hB : IsBoundedDesignAndMoment P X ε c)
    (hN : IsSubExpNeighborGrowth (fun n ↦ graphEdist (G n)) c c₁) :
    ∃ ρ cMax : ℝ, 0 < cMax ∧ ρ ∈ Set.Ioo 0 1 ∧ 2 * c₁ < Real.log ρ⁻¹ ∧
      IsBoundedDesignAndMoment P X ε cMax ∧
      IsExpCorrDecay P (fun n ↦ graphEdist (G n)) ε ρ cMax ∧
      IsSubExpNeighborGrowth (fun n ↦ graphEdist (G n)) cMax c₁ := by
  by_cases hτ0 : τ = 0
  · subst hτ0
    have hW0 : ∀ n i j, W n i j = 0 := fun n i j ↦ by
      have hSum0 : ∑ j' : Fin n, |W n i j'| = 0 :=
        le_antisymm (hRow n i) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp
        hSum0 j (Finset.mem_univ j))
    let τ' : ℝ := Real.exp (-(4 * c₁ + 2))
    have hτ'Pos : 0 < τ' := Real.exp_pos _
    have hτ'Lt : τ' < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hRow' : ∀ n i, ∑ j : Fin n, |W n i j| ≤ τ' := fun n i ↦ by
      simp [hW0, hτ'Pos.le]
    obtain ⟨c₂, _, hD⟩ := nar_satisfies_isExpCorrDecay ⟨hτ'Pos.le, hτ'Lt⟩
      hU_meas hU_indep hU_mean hU_int4 hU_bound4 hNAR hRow' hAdj
    have hRate' : 2 * c₁ < Real.log (Real.sqrt τ')⁻¹ := by
      have hLog : Real.log (Real.sqrt τ')⁻¹ = 2 * c₁ + 1 := by
        rw [Real.log_inv, Real.sqrt_eq_rpow, Real.log_rpow hτ'Pos, Real.log_exp]
        ring
      linarith
    exact ⟨Real.sqrt τ', max c c₂, lt_of_lt_of_le hc (le_max_left c c₂),
      ⟨Real.sqrt_pos.mpr hτ'Pos, (Real.sqrt_lt hτ'Pos.le zero_le_one).mpr (by simpa using hτ'Lt)⟩,
      hRate',
      isBoundedDesignAndMoment_mono hc (le_max_left c c₂) hB,
      isExpCorrDecay_mono (Real.sqrt_nonneg τ') (le_max_right c c₂) hD,
      isSubExpNeighborGrowth_mono (le_max_left c c₂) hN⟩
  · have hRateLog : 4 * c₁ < Real.log τ⁻¹ := hRate.resolve_left hτ0
    have hτPos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτ0)
    have hρ : Real.sqrt τ ∈ Set.Ioo 0 1 :=
      ⟨Real.sqrt_pos.mpr hτPos, (Real.sqrt_lt hτPos.le zero_le_one).mpr (by simpa using hτ.2)⟩
    have hRate' : 2 * c₁ < Real.log (Real.sqrt τ)⁻¹ := by
      have hLog : Real.log (Real.sqrt τ)⁻¹ = (1 / 2 : ℝ) * Real.log τ⁻¹ := by
        rw [Real.log_inv, Real.log_inv, Real.sqrt_eq_rpow, Real.log_rpow hτPos]
        ring
      linarith
    obtain ⟨c₂, _, hD⟩ := nar_satisfies_isExpCorrDecay hτ
      hU_meas hU_indep hU_mean hU_int4 hU_bound4 hNAR hRow hAdj
    exact ⟨Real.sqrt τ, max c c₂, lt_of_lt_of_le hc (le_max_left c c₂), hρ, hRate',
      isBoundedDesignAndMoment_mono hc (le_max_left c c₂) hB,
      isExpCorrDecay_mono (Real.sqrt_nonneg τ) (le_max_right c c₂) hD,
      isSubExpNeighborGrowth_mono (le_max_left c c₂) hN⟩

/-- End-to-end network autoregressive population OLS central limit theorem: a network autoregressive
error process with row $\ell_1$ norms bounded by $\tau \in [0, 1)$, supported on edges of `G`,
satisfying `IsBoundedDesignAndMoment` and `IsSubExpNeighborGrowth` with
$\tau = 0 \lor 4 c_1 < \log(\tau^{-1})$, produces asymptotic normality of `popOlsPivot`. -/
theorem nar_tendstoInDistribution_popOlsPivot
    {p : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {G : ∀ n, SimpleGraph (Fin n)} {W : ∀ n, Matrix (Fin n) (Fin n) ℝ}
    {U ε Y : ∀ n, Ω n → Fin n → ℝ} {X : ∀ n, Matrix (Fin n) (Fin p) ℝ}
    {β : Fin p → ℝ} {τ M c c₁ : ℝ}
    (hτ : τ ∈ Set.Ico (0 : ℝ) 1) (hc : 0 < c) (hc₁ : 0 ≤ c₁)
    (hRate : τ = 0 ∨ 4 * c₁ < Real.log τ⁻¹)
    (hU_meas : ∀ n i, Measurable (fun ω ↦ U n ω i))
    (hU_indep : ∀ n, iIndepFun (fun i ω ↦ U n ω i) (P n))
    (hU_mean : ∀ n i, ∫ ω, U n ω i ∂(P n) = 0)
    (hU_int4 : ∀ n i, Integrable (fun ω ↦ (U n ω i) ^ 4) (P n))
    (hU_bound4 : ∀ n i, ∫ ω, (U n ω i) ^ 4 ∂(P n) ≤ M ^ 4)
    (hNAR : ∀ n ω i, ε n ω i = ∑ j : Fin n, W n i j * ε n ω j + U n ω i)
    (hRow : ∀ n i, ∑ j : Fin n, |W n i j| ≤ τ)
    (hAdj : ∀ n i j, i ≠ j → ¬ (G n).Adj i j → W n i j = 0)
    (hB : IsBoundedDesignAndMoment P X ε c)
    (hN : IsSubExpNeighborGrowth (fun n ↦ graphEdist (G n)) c c₁)
    (hY : ∀ n ω, Y n ω = X n *ᵥ β + ε n ω) :
    MeasureTheory.TendstoInDistribution
      (fun n ω ↦ popOlsPivot (n := n) P X ε Y β ω)
      Filter.atTop (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      P (ProbabilityTheory.multivariateGaussian 0 1) := by
  obtain ⟨ρ, cMax, hcMax, hρ, hRate', hB', hD', hN'⟩ :=
    nar_exists_isExpCorrDecay_bundle hτ hc hc₁ hRate hU_meas hU_indep hU_mean hU_int4
      hU_bound4 hNAR hRow hAdj hB hN
  exact tendstoInDistribution_popOlsPivot_graph hcMax hc₁ hρ hRate' hB' hD' hN' hY

/-- End-to-end network autoregressive empirical studentized OLS central limit theorem along a
logarithmic truncation radius $m_n = C \log n$. -/
theorem nar_tendstoInDistribution_empOlsPivot
    {p : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {G : ∀ n, SimpleGraph (Fin n)} {W : ∀ n, Matrix (Fin n) (Fin n) ℝ}
    {U ε Y : ∀ n, Ω n → Fin n → ℝ} {X : ∀ n, Matrix (Fin n) (Fin p) ℝ}
    {β : Fin p → ℝ} {τ M c c₁ : ℝ}
    (hτ : τ ∈ Set.Ico (0 : ℝ) 1) (hc : 0 < c) (hc₁ : 0 ≤ c₁)
    (hRate : τ = 0 ∨ 4 * c₁ < Real.log τ⁻¹)
    (hU_meas : ∀ n i, Measurable (fun ω ↦ U n ω i))
    (hU_indep : ∀ n, iIndepFun (fun i ω ↦ U n ω i) (P n))
    (hU_mean : ∀ n i, ∫ ω, U n ω i ∂(P n) = 0)
    (hU_int4 : ∀ n i, Integrable (fun ω ↦ (U n ω i) ^ 4) (P n))
    (hU_bound4 : ∀ n i, ∫ ω, (U n ω i) ^ 4 ∂(P n) ≤ M ^ 4)
    (hNAR : ∀ n ω i, ε n ω i = ∑ j : Fin n, W n i j * ε n ω j + U n ω i)
    (hRow : ∀ n i, ∑ j : Fin n, |W n i j| ≤ τ)
    (hAdj : ∀ n i j, i ≠ j → ¬ (G n).Adj i j → W n i j = 0)
    (hB : IsBoundedDesignAndMoment P X ε c)
    (hN : IsSubExpNeighborGrowth (fun n ↦ graphEdist (G n)) c c₁)
    (hY : ∀ n ω, Y n ω = X n *ᵥ β + ε n ω) :
    ∃ C > 0, MeasureTheory.TendstoInDistribution
      (fun n ω ↦ empOlsPivot (n := n) (fun n ↦ graphEdist (G n)) X Y
        (Real.toNNReal (C * Real.log n) : ℝ≥0∞) β ω)
      Filter.atTop (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      P (ProbabilityTheory.multivariateGaussian 0 1) := by
  obtain ⟨ρ, cMax, hcMax, hρ, hRate', hB', hD', hN'⟩ :=
    nar_exists_isExpCorrDecay_bundle hτ hc hc₁ hRate hU_meas hU_indep hU_mean hU_int4
      hU_bound4 hNAR hRow hAdj hB hN
  exact tendstoInDistribution_empOlsPivot_graph hcMax hc₁ hρ hRate' hB' hD' hN' hY

/-- End-to-end network autoregressive empirical linear-contrast central limit theorem for any
nonzero contrast vector $a \ne 0$. -/
theorem nar_tendstoInDistribution_empContrastPivot
    {p : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {G : ∀ n, SimpleGraph (Fin n)} {W : ∀ n, Matrix (Fin n) (Fin n) ℝ}
    {U ε Y : ∀ n, Ω n → Fin n → ℝ} {X : ∀ n, Matrix (Fin n) (Fin p) ℝ}
    {β : Fin p → ℝ} {τ M c c₁ : ℝ}
    (hτ : τ ∈ Set.Ico (0 : ℝ) 1) (hc : 0 < c) (hc₁ : 0 ≤ c₁)
    (hRate : τ = 0 ∨ 4 * c₁ < Real.log τ⁻¹)
    (hU_meas : ∀ n i, Measurable (fun ω ↦ U n ω i))
    (hU_indep : ∀ n, iIndepFun (fun i ω ↦ U n ω i) (P n))
    (hU_mean : ∀ n i, ∫ ω, U n ω i ∂(P n) = 0)
    (hU_int4 : ∀ n i, Integrable (fun ω ↦ (U n ω i) ^ 4) (P n))
    (hU_bound4 : ∀ n i, ∫ ω, (U n ω i) ^ 4 ∂(P n) ≤ M ^ 4)
    (hNAR : ∀ n ω i, ε n ω i = ∑ j : Fin n, W n i j * ε n ω j + U n ω i)
    (hRow : ∀ n i, ∑ j : Fin n, |W n i j| ≤ τ)
    (hAdj : ∀ n i j, i ≠ j → ¬ (G n).Adj i j → W n i j = 0)
    (hB : IsBoundedDesignAndMoment P X ε c)
    (hN : IsSubExpNeighborGrowth (fun n ↦ graphEdist (G n)) c c₁)
    (hY : ∀ n ω, Y n ω = X n *ᵥ β + ε n ω)
    {a : Fin p → ℝ} (ha : a ≠ 0) :
    ∃ C > 0, MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) (ω : Ω n) ↦
        empContrastPivot (n := n) (fun n ↦ graphEdist (G n)) X Y
          (Real.toNNReal (C * Real.log n) : ℝ≥0∞) β a ω)
      Filter.atTop (id : ℝ → ℝ) P (ProbabilityTheory.gaussianReal 0 1) := by
  obtain ⟨ρ, cMax, hcMax, hρ, hRate', hB', hD', hN'⟩ :=
    nar_exists_isExpCorrDecay_bundle hτ hc hc₁ hRate hU_meas hU_indep hU_mean hU_int4
      hU_bound4 hNAR hRow hAdj hB hN
  exact ⟨truncRadiusConst ρ c₁, truncRadiusConst_pos hc₁ hRate',
    tendstoInDistribution_empContrastPivot hcMax hc₁ hρ hRate'
      (fun n ↦ isNetworkDistance_graphEdist (G n)) hB' hD' hN' hY ha⟩

end EndToEndNAR

end Papers.arxiv_2404_01977
