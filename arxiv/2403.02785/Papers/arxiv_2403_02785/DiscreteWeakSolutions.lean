module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Ashrafyan, Diogo Gomes, "A
   Fully-discrete Semi-Lagrangian scheme for a price formation MFG model", arXiv:2403.02785 (v2),
   https://arxiv.org/abs/2403.02785. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02785.DiscreteMonotonicity
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Discrete Minty Weak Solutions, Strong Equivalence, and Common Minimizers

This module formalizes the second half of Section 7.1 (*Multivalued map*, lines 1319–1517) of
`arXiv:2403.02785v2`, proved in Lean under standard Lean axioms:
1. **Strong and Minty weak discrete solutions**: defines `IsDiscreteStrongMFGSolutionOnPos`,
   `IsDiscreteStrongMFGSolution`, and `IsDiscreteWeakMFGSolution`, proves strong/classical-to-weak
   bridges, and proves $\tilde{m} > 0$ fails for compactly supported $\bar{m}$.
2. **Discrete weak-to-strong equivalence**: proves Lemma 7.4 via convex-hull compactness and
   Hahn-Banach separation, endpoint reconstruction, and a boundary-slice Minty counterexample.
3. **Common minimizers**: proves Proposition 7.5 across $0 \le k < N$ and an $N = 2$ witness.

## Source correspondence
* Definition 7.3 `\eqref{eq:discrete_weak_solution}`: `IsDiscreteWeakMFGSolution`,
  `IsDiscreteStrongMFGSolution`, `IsDiscreteStrongMFGSolutionOnPos`,
  `isDiscreteWeakMFGSolution_of_strong`, `IsDiscreteMFGSolution.isDiscreteStrongMFGSolution`,
  `IsDiscreteMFGSolution.isDiscreteWeakMFGSolution`.
* Lemma 7.4 `\label{lem:weak_strong_sol}`: `exists_interior_strong_of_isDiscreteWeakMFGSolution`,
  `exists_repaired_strong_of_isDiscreteWeakMFGSolution`,
  `exists_strong_of_isDiscreteWeakMFGSolution`.
* Proposition 7.5 `\label{prop:uniqueness}`: `common_minimizers_of_strong_on_pos`,
  `common_minimizers_of_strong`, `common_minimizers_of_isDiscreteWeakMFGSolution`,
  `exists_multiStep_discreteWeakMFG_witness`.

## Formalization Notes
* Definition 7.3 (`arXiv:2403.02785v2`, line 1338) writes $\tilde{m} > 0$ with
  $\tilde{m}_{i, 0} = \bar{m}_i$, whereas Assumption 6 requires compactly supported $\bar{m}$ (and
  lines 1409 and 1603 test against $\tilde{m} \ge 0$); see
  `not_exists_strictly_positive_test_density_of_compact_mBar`.
* Lemma 7.4 (`arXiv:2403.02785v2`, lines 1347, 1459–1461) asserts transport on $0 \le k < N$ and
  HJB on $\{m > 0\}$. Because admissible tests satisfy $\tilde{m}_{i, 0} = m_{i, 0}$ and
  $\tilde{u}_{i, N} = u_{i, N}$, `\eqref{eq:discrete_weak_solution}` assigns zero weight to
  $u_{i, 0}$ and $m_{i, N}$ (`discreteWeakSolution_boundary_slice_unconstrained_counterexample`);
  `exists_interior_strong_of_isDiscreteWeakMFGSolution` and endpoint repair resolve this.
-/

public section

namespace Papers.arxiv_2403_02785

open MeasureTheory

/-- Strong relaxed solution of $A_{\rho, h}[m, u, \varpi; \mu] = 0$ on $\{m > 0\}$. -/
def IsDiscreteStrongMFGSolutionOnPos (l₀ V Q : ℝ → ℝ) (ρ h : ℝ) (N : ℕ) (m u : ℕ → ℤ → ℝ)
    (ϖ : ℕ → ℝ) (μ : ℕ → ℤ → ProbabilityMeasure ℝ) : Prop :=
  IsRelaxedControlSelection l₀ V ρ h N u ϖ μ ∧
  (∀ k < N, ∀ i : ℤ, 0 < m k i → discreteHJRes l₀ V ρ h u ϖ μ k i = 0) ∧
  (∀ k < N, ∀ i : ℤ, discreteFPRes ρ h m μ k i = 0) ∧ (∀ k < N, discreteBalRes Q ρ h m μ k = 0)
theorem isDiscreteStrongMFGSolutionOnPos_def (l₀ V Q : ℝ → ℝ) (ρ h : ℝ) (N : ℕ)
    (m u : ℕ → ℤ → ℝ) (ϖ : ℕ → ℝ) (μ : ℕ → ℤ → ProbabilityMeasure ℝ) :
    IsDiscreteStrongMFGSolutionOnPos l₀ V Q ρ h N m u ϖ μ =
      (IsRelaxedControlSelection l₀ V ρ h N u ϖ μ ∧
        (∀ k < N, ∀ i : ℤ, 0 < m k i → discreteHJRes l₀ V ρ h u ϖ μ k i = 0) ∧
        (∀ k < N, ∀ i : ℤ, discreteFPRes ρ h m μ k i = 0) ∧
        (∀ k < N, discreteBalRes Q ρ h m μ k = 0)) := by rfl
@[simp, grind =] theorem isDiscreteStrongMFGSolutionOnPos_iff (l₀ V Q : ℝ → ℝ) (ρ h : ℝ) (N : ℕ)
    (m u : ℕ → ℤ → ℝ) (ϖ : ℕ → ℝ) (μ : ℕ → ℤ → ProbabilityMeasure ℝ) :
    IsDiscreteStrongMFGSolutionOnPos l₀ V Q ρ h N m u ϖ μ ↔
      IsRelaxedControlSelection l₀ V ρ h N u ϖ μ ∧
        (∀ k < N, ∀ i : ℤ, 0 < m k i → discreteHJRes l₀ V ρ h u ϖ μ k i = 0) ∧
        (∀ k < N, ∀ i : ℤ, discreteFPRes ρ h m μ k i = 0) ∧
        (∀ k < N, discreteBalRes Q ρ h m μ k = 0) := Iff.rfl
/-- Everywhere strong relaxed solution of $A_{\rho, h}[m, u, \varpi; \mu] = 0$ on all nodes. -/
def IsDiscreteStrongMFGSolution (l₀ V Q : ℝ → ℝ) (ρ h : ℝ) (N : ℕ) (m u : ℕ → ℤ → ℝ)
    (ϖ : ℕ → ℝ) (μ : ℕ → ℤ → ProbabilityMeasure ℝ) : Prop :=
  IsRelaxedControlSelection l₀ V ρ h N u ϖ μ ∧
  (∀ k < N, ∀ i : ℤ, discreteHJRes l₀ V ρ h u ϖ μ k i = 0) ∧
  (∀ k < N, ∀ i : ℤ, discreteFPRes ρ h m μ k i = 0) ∧ (∀ k < N, discreteBalRes Q ρ h m μ k = 0)
theorem isDiscreteStrongMFGSolution_def (l₀ V Q : ℝ → ℝ) (ρ h : ℝ) (N : ℕ)
    (m u : ℕ → ℤ → ℝ) (ϖ : ℕ → ℝ) (μ : ℕ → ℤ → ProbabilityMeasure ℝ) :
    IsDiscreteStrongMFGSolution l₀ V Q ρ h N m u ϖ μ =
      (IsRelaxedControlSelection l₀ V ρ h N u ϖ μ ∧
        (∀ k < N, ∀ i : ℤ, discreteHJRes l₀ V ρ h u ϖ μ k i = 0) ∧
        (∀ k < N, ∀ i : ℤ, discreteFPRes ρ h m μ k i = 0) ∧
        (∀ k < N, discreteBalRes Q ρ h m μ k = 0)) := by rfl
@[simp, grind =] theorem isDiscreteStrongMFGSolution_iff (l₀ V Q : ℝ → ℝ) (ρ h : ℝ) (N : ℕ)
    (m u : ℕ → ℤ → ℝ) (ϖ : ℕ → ℝ) (μ : ℕ → ℤ → ProbabilityMeasure ℝ) :
    IsDiscreteStrongMFGSolution l₀ V Q ρ h N m u ϖ μ ↔
      IsRelaxedControlSelection l₀ V ρ h N u ϖ μ ∧
        (∀ k < N, ∀ i : ℤ, discreteHJRes l₀ V ρ h u ϖ μ k i = 0) ∧
        (∀ k < N, ∀ i : ℤ, discreteFPRes ρ h m μ k i = 0) ∧
        (∀ k < N, discreteBalRes Q ρ h m μ k = 0) := Iff.rfl
/-- Every everywhere strong discrete solution restricts to a strong solution on $\{m > 0\}$. -/
theorem IsDiscreteStrongMFGSolution.onPos {l₀ V Q : ℝ → ℝ} {ρ h : ℝ} {N : ℕ}
    {m u : ℕ → ℤ → ℝ} {ϖ : ℕ → ℝ} {μ : ℕ → ℤ → ProbabilityMeasure ℝ}
    (hs : IsDiscreteStrongMFGSolution l₀ V Q ρ h N m u ϖ μ) :
    IsDiscreteStrongMFGSolutionOnPos l₀ V Q ρ h N m u ϖ μ := by
  rw [isDiscreteStrongMFGSolution_iff] at hs; rw [isDiscreteStrongMFGSolutionOnPos_iff]
  exact ⟨hs.1, fun k hk i _ ↦ hs.2.1 k hk i, hs.2.2.1, hs.2.2.2⟩
/-- For any everywhere strong discrete solution, `discreteMFGPairing` vanishes identically. -/
theorem IsDiscreteStrongMFGSolution.discreteMFGPairing_eq_zero {l₀ V Q : ℝ → ℝ} {ρ h : ℝ} {N : ℕ}
    {m u : ℕ → ℤ → ℝ} {ϖ : ℕ → ℝ} {μ : ℕ → ℤ → ProbabilityMeasure ℝ}
    (hs : IsDiscreteStrongMFGSolution l₀ V Q ρ h N m u ϖ μ) (dm du : ℕ → ℤ → ℝ) (dϖ : ℕ → ℝ) :
    discreteMFGPairing l₀ V Q ρ h N m u ϖ μ dm du dϖ = 0 := by
  rw [isDiscreteStrongMFGSolution_iff] at hs; rw [discreteMFGPairing_def, mul_eq_zero]; right
  refine Finset.sum_eq_zero fun k hk ↦ ?_; have hkN := Finset.mem_range.mp hk
  simp_rw [hs.2.1 k hkN, hs.2.2.1 k hkN, zero_mul, tsum_zero, hs.2.2.2 k hkN]; ring
/-- Discrete Minty weak solution `(m, u, ϖ)` tested against compactly supported nonnegative grid
densities `mT` sharing boundary data `mBar` and `uBar`. -/
def IsDiscreteWeakMFGSolution (l₀ V Q mBar uBar : ℝ → ℝ) (ρ h : ℝ) (M_x N : ℕ) (m u : ℕ → ℤ → ℝ)
    (ϖ : ℕ → ℝ) : Prop :=
  0 < ρ ∧ 0 < h ∧ IsCompactGridDensity M_x N m ∧ (∀ i : ℤ, m 0 i = mBar (gridX ρ i)) ∧
  (∀ i : ℤ, u N i = uBar (gridX ρ i)) ∧
  (∃ L_u : ℝ, ∀ k ≤ N, ∀ i j : ℤ, |u k i - u k j| ≤ L_u * |gridX ρ i - gridX ρ j|) ∧
  ∀ (M_T : ℕ) (L_T : ℝ) (mT uT : ℕ → ℤ → ℝ) (ϖT : ℕ → ℝ) (μT : ℕ → ℤ → ProbabilityMeasure ℝ),
    IsCompactGridDensity M_T N mT → (∀ i : ℤ, mT 0 i = mBar (gridX ρ i)) →
    (∀ i : ℤ, uT N i = uBar (gridX ρ i)) →
    (∀ k ≤ N, ∀ i j : ℤ, |uT k i - uT k j| ≤ L_T * |gridX ρ i - gridX ρ j|) →
    IsRelaxedControlSelection l₀ V ρ h N uT ϖT μT → 0 ≤ discreteMFGPairing l₀ V Q ρ h N mT uT ϖT μT
      (fun k i ↦ mT k i - m k i) (fun k i ↦ uT k i - u k i) (fun k ↦ ϖT k - ϖ k)
theorem isDiscreteWeakMFGSolution_def (l₀ V Q mBar uBar : ℝ → ℝ) (ρ h : ℝ) (M_x N : ℕ)
    (m u : ℕ → ℤ → ℝ) (ϖ : ℕ → ℝ) : IsDiscreteWeakMFGSolution l₀ V Q mBar uBar ρ h M_x N m u ϖ =
      (0 < ρ ∧ 0 < h ∧ IsCompactGridDensity M_x N m ∧ (∀ i : ℤ, m 0 i = mBar (gridX ρ i)) ∧
        (∀ i : ℤ, u N i = uBar (gridX ρ i)) ∧
        (∃ L_u : ℝ, ∀ k ≤ N, ∀ i j : ℤ, |u k i - u k j| ≤ L_u * |gridX ρ i - gridX ρ j|) ∧
        ∀ (M_T : ℕ) (L_T : ℝ) (mT uT : ℕ → ℤ → ℝ) (ϖT : ℕ → ℝ)
          (μT : ℕ → ℤ → ProbabilityMeasure ℝ), IsCompactGridDensity M_T N mT →
          (∀ i : ℤ, mT 0 i = mBar (gridX ρ i)) → (∀ i : ℤ, uT N i = uBar (gridX ρ i)) →
          (∀ k ≤ N, ∀ i j : ℤ, |uT k i - uT k j| ≤ L_T * |gridX ρ i - gridX ρ j|) →
          IsRelaxedControlSelection l₀ V ρ h N uT ϖT μT →
          0 ≤ discreteMFGPairing l₀ V Q ρ h N mT uT ϖT μT
            (fun k i ↦ mT k i - m k i) (fun k i ↦ uT k i - u k i) (fun k ↦ ϖT k - ϖ k)) := by rfl
@[simp, grind =] theorem isDiscreteWeakMFGSolution_iff (l₀ V Q mBar uBar : ℝ → ℝ) (ρ h : ℝ)
    (M_x N : ℕ) (m u : ℕ → ℤ → ℝ) (ϖ : ℕ → ℝ) :
    IsDiscreteWeakMFGSolution l₀ V Q mBar uBar ρ h M_x N m u ϖ ↔
      0 < ρ ∧ 0 < h ∧ IsCompactGridDensity M_x N m ∧ (∀ i : ℤ, m 0 i = mBar (gridX ρ i)) ∧
        (∀ i : ℤ, u N i = uBar (gridX ρ i)) ∧
        (∃ L_u : ℝ, ∀ k ≤ N, ∀ i j : ℤ, |u k i - u k j| ≤ L_u * |gridX ρ i - gridX ρ j|) ∧
        ∀ (M_T : ℕ) (L_T : ℝ) (mT uT : ℕ → ℤ → ℝ) (ϖT : ℕ → ℝ)
          (μT : ℕ → ℤ → ProbabilityMeasure ℝ), IsCompactGridDensity M_T N mT →
          (∀ i : ℤ, mT 0 i = mBar (gridX ρ i)) → (∀ i : ℤ, uT N i = uBar (gridX ρ i)) →
          (∀ k ≤ N, ∀ i j : ℤ, |uT k i - uT k j| ≤ L_T * |gridX ρ i - gridX ρ j|) →
          IsRelaxedControlSelection l₀ V ρ h N uT ϖT μT →
          0 ≤ discreteMFGPairing l₀ V Q ρ h N mT uT ϖT μT
            (fun k i ↦ mT k i - m k i) (fun k i ↦ uT k i - u k i) (fun k ↦ ϖT k - ϖ k) := Iff.rfl
private theorem isCompactGridDensity_mono {M₁ M₂ N : ℕ} {m : ℕ → ℤ → ℝ}
    (hm : IsCompactGridDensity M₁ N m) (hle : M₁ ≤ M₂) : IsCompactGridDensity M₂ N m :=
  ⟨hm.1, fun k hk i hi ↦ hm.2 k hk i (lt_of_le_of_lt (Int.ofNat_le.mpr hle) hi)⟩
private theorem abs_gt_of_notMem_Icc {M : ℕ} {i : ℤ}
    (hi : i ∉ Finset.Icc (-(M : ℤ)) (M : ℤ)) : (M : ℤ) < |i| := by
  simp only [Finset.mem_Icc, not_and_or, not_le] at hi; rcases hi with hlt | hgt
  · rw [abs_of_neg (by omega)]; omega
  · exact hgt.trans_le (le_abs_self i)
private theorem control_bound_of_slMinimizerSet {l₀ V : ℝ → ℝ} {κ ρ h L : ℝ} {N : ℕ}
    {u : ℕ → ℤ → ℝ} {ϖ : ℕ → ℝ} (hl₀ : IsUniformlyConvexCost l₀ κ) (hρ : 0 < ρ) (hh : 0 < h)
    (hL_nn : 0 ≤ L) (hu_lip : ∀ k ≤ N, ∀ i j : ℤ, |u k i - u k j| ≤ L * |gridX ρ i - gridX ρ j|) :
    let R_α := (2 * (L + |deriv l₀ 0| + ∑ k ∈ Finset.range N, |ϖ k|)) / κ
    0 ≤ R_α ∧ ∀ k < N, ∀ i : ℤ, ∀ α ∈ slMinimizerSet l₀ V ρ h (ϖ k) (u (k + 1)) i, |α| ≤ R_α := by
  have hC_nn : 0 ≤ ∑ k ∈ Finset.range N, |ϖ k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨div_nonneg (by positivity) hl₀.2.1.le, fun k hk i α hα ↦ ?_⟩
  have hϖ := Finset.single_le_sum (f := fun r ↦ |ϖ r|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_range.mpr hk)
  exact (abs_optimalControl_le_of_slMinimizerSet hl₀ hρ hh (hu_lip (k + 1) (Nat.succ_le_of_lt hk))
    hα).trans (div_le_div_of_nonneg_right (by linarith) hl₀.2.1.le)
/-- Every everywhere strong discrete MFG solution with compactly supported nonnegative density and
spatially Lipschitz value grid is a discrete Minty weak solution. -/
theorem isDiscreteWeakMFGSolution_of_strong {l₀ V Q mBar uBar : ℝ → ℝ} {κ ρ h L_u : ℝ}
    {M_x N : ℕ} {m u : ℕ → ℤ → ℝ} {ϖ : ℕ → ℝ} {μ : ℕ → ℤ → ProbabilityMeasure ℝ}
    (hl₀ : IsUniformlyConvexCost l₀ κ) (hρ : 0 < ρ) (hh : 0 < h)
    (hm : IsCompactGridDensity M_x N m) (hm0 : ∀ i : ℤ, m 0 i = mBar (gridX ρ i))
    (huN : ∀ i : ℤ, u N i = uBar (gridX ρ i))
    (hu_lip : ∀ k ≤ N, ∀ i j : ℤ, |u k i - u k j| ≤ L_u * |gridX ρ i - gridX ρ j|)
    (hs : IsDiscreteStrongMFGSolution l₀ V Q ρ h N m u ϖ μ) :
    IsDiscreteWeakMFGSolution l₀ V Q mBar uBar ρ h M_x N m u ϖ := by
  rw [isDiscreteWeakMFGSolution_iff]; refine ⟨hρ, hh, hm, hm0, huN, ⟨L_u, hu_lip⟩, ?_⟩
  intro M_T L_T mT uT ϖT μT hmT hmT0 huTN huT_lip hμT
  have hmono := discreteMFGPairing_sub_nonneg (Q := Q) hl₀ hρ hh
    (isCompactGridDensity_mono hm (le_max_left M_x M_T))
    (isCompactGridDensity_mono hmT (le_max_right M_x M_T))
    (fun i ↦ (hm0 i).trans (hmT0 i).symm) (fun i ↦ (huN i).trans (huTN i).symm)
    hu_lip huT_lip hs.onPos.1 hμT; rwa [hs.discreteMFGPairing_eq_zero, sub_zero] at hmono
private theorem u_gridLipschitz_of_isDiscreteMFGSolution {H : ℝ → ℝ → ℝ} {l₀ V uBar mBar Q : ℝ → ℝ}
    {κ T ρ h : ℝ} {Lv Lu : NNReal} {N : ℕ} {m u α : ℕ → ℤ → ℝ} {ϖ : ℕ → ℝ}
    (hsol : IsDiscreteMFGSolution H l₀ V uBar mBar Q T ρ h N m u α ϖ)
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ) (hData : HasLipschitzConvexData V uBar Lv Lu) :
    0 ≤ (Lu : ℝ) + T * (Lv : ℝ) ∧ ∀ k ≤ N, ∀ i j : ℤ,
      |u k i - u k j| ≤ ((Lu : ℝ) + T * (Lv : ℝ)) * |gridX ρ i - gridX ρ j| := by
  have hT_nn : 0 ≤ T := by rw [← hsol.2.2.2.1]; exact mul_nonneg (Nat.cast_nonneg N) hsol.2.1.le
  refine ⟨by positivity, fun k hk i j ↦ ?_⟩; rw [hsol.u_eq_slValueGrid hk i,
    hsol.u_eq_slValueGrid hk j]; exact slValueGrid_gridLipschitz_horizon hsol.2.2.2.1 hLeg.1
      hData hsol.1 hsol.2.1 ϖ hk i j
/-- Every classical deterministic `IsDiscreteMFGSolution` induces an everywhere strong relaxed
discrete solution via `diracControlSelection α`. -/
theorem IsDiscreteMFGSolution.isDiscreteStrongMFGSolution {H : ℝ → ℝ → ℝ}
    {l₀ V uBar mBar Q : ℝ → ℝ} {κ T ρ h : ℝ} {Lv Lu : NNReal} {N : ℕ} {m u α : ℕ → ℤ → ℝ}
    {ϖ : ℕ → ℝ} (hsol : IsDiscreteMFGSolution H l₀ V uBar mBar Q T ρ h N m u α ϖ)
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ) (hData : HasLipschitzConvexData V uBar Lv Lu) :
    IsDiscreteStrongMFGSolution l₀ V Q ρ h N m u ϖ (diracControlSelection α) := by
  have hα_min := hsol.2.2.2.2.2.2.1
  obtain ⟨hL_nn, hu_lip⟩ := u_gridLipschitz_of_isDiscreteMFGSolution hsol hLeg hData
  obtain ⟨hR_nn, hbd⟩ := control_bound_of_slMinimizerSet (V := V) (ϖ := ϖ) hLeg.1 hsol.1 hsol.2.1
    hL_nn hu_lip; rw [isDiscreteStrongMFGSolution_iff]
  refine ⟨isRelaxedControlSelection_dirac hR_nn hα_min (fun k hk i ↦ hbd k hk i _ (hα_min k hk i))
    (fun k hk i ↦ isClosed_slMinimizerSet_of_gridLipschitz hLeg.1 hsol.1
      (hu_lip (k + 1) (Nat.succ_le_of_lt hk)) i), fun k hk i ↦ ?_, fun k hk i ↦ ?_, fun k hk ↦ ?_⟩
  · rw [discreteHJRes_apply, integral_diracControlSelection,
      (mem_slMinimizerSet_iff_eq_slStepOp.mp (hα_min k hk i)).2, hsol.2.2.2.2.2.1 k hk i]; ring
  · rw [discreteFPRes_apply]; simp_rw [integral_diracControlSelection]
    rw [(hsol.2.2.2.2.2.2.2.2.1 k hk i).2, slTransportStep_apply, sub_self]
  · rw [discreteBalRes_apply]; simp_rw [integral_diracControlSelection]
    rw [((isPriceUpdateStep_self_iff hLeg (α k) (m k) (ϖ k) k).mp
      (hsol.2.2.2.2.2.2.2.2.2 k hk)).2, sub_self, mul_zero]
/-- Every classical deterministic `IsDiscreteMFGSolution` with nonnegative compactly supported
`mBar` satisfies both `IsDiscreteStrongMFGSolution` and `IsDiscreteWeakMFGSolution`. -/
theorem IsDiscreteMFGSolution.isDiscreteWeakMFGSolution {H : ℝ → ℝ → ℝ}
    {l₀ V uBar mBar Q : ℝ → ℝ} {κ T ρ h RBar : ℝ} {Lv Lu : NNReal} {N : ℕ} {m u α : ℕ → ℤ → ℝ}
    {ϖ : ℕ → ℝ} (hsol : IsDiscreteMFGSolution H l₀ V uBar mBar Q T ρ h N m u α ϖ)
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ) (hData : HasLipschitzConvexData V uBar Lv Lu)
    (hmBar_nn : ∀ x : ℝ, 0 ≤ mBar x) (hmBar_supp : ∀ x : ℝ, RBar < |x| → mBar x = 0) :
    ∃ M_x : ℕ, IsDiscreteStrongMFGSolution l₀ V Q ρ h N m u ϖ (diracControlSelection α) ∧
      IsDiscreteWeakMFGSolution l₀ V Q mBar uBar ρ h M_x N m u ϖ := by
  have hs := hsol.isDiscreteStrongMFGSolution hLeg hData
  have hρ := hsol.1; have hh := hsol.2.1; have hα_min := hsol.2.2.2.2.2.2.1
  obtain ⟨hL_nn, hu_lip⟩ := u_gridLipschitz_of_isDiscreteMFGSolution hsol hLeg hData
  let C_star := (2 * (((Lu : ℝ) + T * (Lv : ℝ)) + |deriv l₀ 0| + ∑ k ∈ Finset.range N, |ϖ k|)) / κ
  obtain ⟨hCstar_nn, hbd⟩ := control_bound_of_slMinimizerSet (V := V) (ϖ := ϖ) hLeg.1 hρ hh
    hL_nn hu_lip; let M_x : ℕ := Nat.ceil ((RBar + (N : ℝ) * (h * C_star + ρ)) / ρ) + 1
  have hm_nn : ∀ k : ℕ, ∀ i : ℤ, 0 ≤ slDensityGrid mBar ρ h α k i := fun k ↦ by
    induction k with
    | zero => exact fun i ↦ hmBar_nn (gridX ρ i)
    | succ k ih => exact fun i ↦ slTransportStep_nonneg ρ h (α k) ih i
  have hm_compact : IsCompactGridDensity M_x N m :=
    ⟨fun k hk i ↦ by rw [hsol.m_eq_slDensityGrid hk i]; exact hm_nn k i, fun k hk i hi ↦ by
      rw [hsol.m_eq_slDensityGrid hk i]; refine slDensityGrid_eq_zero_of_abs_gt hρ hh.le hmBar_supp
        (fun k hk j ↦ hbd k hk j _ (hα_min k hk j)) k hk i ?_
      have hi_cast : (M_x : ℝ) < |(i : ℝ)| := by
        simpa [Int.cast_abs] using (Int.cast_lt (R := ℝ)).mpr hi
      have h1 := (div_le_iff₀ hρ).mp (Nat.le_ceil ((RBar + (N : ℝ) * (h * C_star + ρ)) / ρ))
      have hR_le : RBar + (N : ℝ) * (h * C_star + ρ) ≤ (M_x : ℝ) * ρ := by
        dsimp only [M_x]; push_cast; linarith
      have hk_le := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hk)
        (by positivity : 0 ≤ h * C_star + ρ); rw [gridX_apply, abs_mul, abs_of_pos hρ]; nlinarith⟩
  exact ⟨M_x, hs, isDiscreteWeakMFGSolution_of_strong hLeg.1 hρ hh hm_compact
    hsol.2.2.2.2.2.2.2.1 hsol.2.2.2.2.1 hu_lip hs⟩
/-- Counterexample on `IsCompactlySupportedProbDensity` showing no test density `mT` can
simultaneously satisfy `∀ k ≤ N, ∀ i, 0 < mT k i` and `mT 0 = mBar ∘ gridX ρ`. -/
theorem not_exists_strictly_positive_test_density_of_compact_mBar {mBar : ℝ → ℝ} {RBar ρ : ℝ}
    (N : ℕ) (hmBar : IsCompactlySupportedProbDensity mBar RBar) (hρ : 0 < ρ) : ¬ ∃ mT : ℕ → ℤ → ℝ,
      (∀ k ≤ N, ∀ i : ℤ, 0 < mT k i) ∧ (∀ i : ℤ, mT 0 i = mBar (gridX ρ i)) := by
  rintro ⟨mT, hpos, hinit⟩; let i₀ : ℤ := (Nat.ceil (RBar / ρ) + 1 : ℕ)
  have hceil : RBar ≤ (Nat.ceil (RBar / ρ) : ℝ) * ρ := (div_le_iff₀ hρ).mp (Nat.le_ceil _)
  have hi₀_pos : (0 : ℝ) < (i₀ : ℝ) := by dsimp only [i₀]; positivity
  have hgt : RBar < |gridX ρ i₀| := by
    rw [gridX_apply, abs_mul, abs_of_pos hi₀_pos, abs_of_pos hρ]; dsimp only [i₀]; push_cast
    linarith
  linarith [hpos 0 (Nat.zero_le N) i₀, hinit i₀, hmBar.eq_zero_of_abs_gt hgt]
private theorem weighted_dirac_sum_props {ι : Type} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ r ∈ s, 0 ≤ w r) (x : ι → ℝ) :
    (∀ A : Set ℝ, (∑ r ∈ s, ENNReal.ofReal (w r) • Measure.dirac (x r)) A =
      ∑ r ∈ s, ENNReal.ofReal (w r) * Measure.dirac (x r) A) ∧
    (∀ f : ℝ → ℝ, Integrable f (∑ r ∈ s, ENNReal.ofReal (w r) • Measure.dirac (x r)) ∧
      (∫ a, f a ∂(∑ r ∈ s, ENNReal.ofReal (w r) • Measure.dirac (x r))) =
        ∑ r ∈ s, w r * f (x r)) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert r₀ t hr₀ ih =>
    rcases ih (fun r hr ↦ hw r (Finset.mem_insert_of_mem hr)) with ⟨hA, hf⟩
    refine ⟨fun A ↦ by rw [Finset.sum_insert hr₀, Finset.sum_insert hr₀, FunLike.coe_add,
      Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hA A], fun f ↦ ?_⟩
    have hs : Integrable f (ENNReal.ofReal (w r₀) • Measure.dirac (x r₀)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [Finset.sum_insert hr₀, Finset.sum_insert hr₀]; refine ⟨hs.add_measure (hf f).1, ?_⟩
    rw [integral_add_measure hs (hf f).1, (hf f).2, integral_smul_measure,
      ENNReal.toReal_ofReal (hw r₀ (Finset.mem_insert_self r₀ t)), smul_eq_mul, integral_dirac]
private theorem gridLipschitz_of_abs_le {ρ B : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B) {v : ℤ → ℝ}
    (hv : ∀ i : ℤ, |v i| ≤ B) (i j : ℤ) :
    |v i - v j| ≤ (2 * B / ρ) * |gridX ρ i - gridX ρ j| := by
  by_cases hij : i = j; · subst hij; simp
  have h1 : (1 : ℝ) ≤ |((i - j : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hij)
  have hdist : ρ ≤ |gridX ρ i - gridX ρ j| := by rw [abs_gridX_sub_of_nonneg hρ.le]; nlinarith
  have hle : |v i - v j| ≤ (2 * B / ρ) * ρ := by
    rw [div_mul_cancel₀ _ hρ.ne']; linarith [abs_sub (v i) (v j), hv i, hv j]
  exact hle.trans (mul_le_mul_of_nonneg_left hdist (div_nonneg (by positivity) hρ.le))
/-- Interior-slice invariance of `IsDiscreteWeakMFGSolution`: the variational inequality depends
on `(m, u)` only through `(m k)_{k < N}` and `(u k)_{0 < k ≤ N}`. -/
theorem isDiscreteWeakMFGSolution_congr_interior {l₀ V Q mBar uBar : ℝ → ℝ} {ρ h : ℝ}
    {M₁ M₂ N : ℕ} {m₁ u₁ m₂ u₂ : ℕ → ℤ → ℝ} {ϖ : ℕ → ℝ}
    (hw₁ : IsDiscreteWeakMFGSolution l₀ V Q mBar uBar ρ h M₁ N m₁ u₁ ϖ)
    (hm₂ : IsCompactGridDensity M₂ N m₂) (hm₂_0 : ∀ i : ℤ, m₂ 0 i = mBar (gridX ρ i))
    (hu₂_N : ∀ i : ℤ, u₂ N i = uBar (gridX ρ i))
    (hu₂_lip : ∃ L₂ : ℝ, ∀ k ≤ N, ∀ i j : ℤ, |u₂ k i - u₂ k j| ≤ L₂ * |gridX ρ i - gridX ρ j|)
    (hm_eq : ∀ k < N, ∀ i : ℤ, m₂ k i = m₁ k i)
    (hu_eq : ∀ k, 0 < k → k ≤ N → ∀ i : ℤ, u₂ k i = u₁ k i) :
    IsDiscreteWeakMFGSolution l₀ V Q mBar uBar ρ h M₂ N m₂ u₂ ϖ := by
  rw [isDiscreteWeakMFGSolution_iff] at hw₁ ⊢; refine ⟨hw₁.1, hw₁.2.1, hm₂, hm₂_0, hu₂_N, hu₂_lip,
    fun M_T L_T mT uT ϖT μT hmT hmT0 huTN huT_lip hμT ↦ ?_⟩
  have hpair_eq : discreteMFGPairing l₀ V Q ρ h N mT uT ϖT μT
        (fun k i ↦ mT k i - m₂ k i) (fun k i ↦ uT k i - u₂ k i) (fun k ↦ ϖT k - ϖ k) =
      discreteMFGPairing l₀ V Q ρ h N mT uT ϖT μT
        (fun k i ↦ mT k i - m₁ k i) (fun k i ↦ uT k i - u₁ k i) (fun k ↦ ϖT k - ϖ k) := by
    rw [discreteMFGPairing_def, discreteMFGPairing_def]; congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_; have hkN := Finset.mem_range.mp hk
    simp_rw [hm_eq k hkN, hu_eq (k + 1) (Nat.succ_pos k) (Nat.succ_le_of_lt hkN)]
  rw [hpair_eq]; exact hw₁.2.2.2.2.2.2 M_T L_T mT uT ϖT μT hmT hmT0 huTN huT_lip hμT
private abbrev ResIdx (N M_out : ℕ) : Type :=
  (Fin N × Finset.Icc (-(M_out : ℤ)) (M_out : ℤ)) ⊕ Fin N
private abbrev CtrlIdx (N M_x : ℕ) : Type := Fin N × Finset.Icc (-(M_x : ℤ)) (M_x : ℤ)
private theorem continuous_finset_sum' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private theorem hj_subsol_of_weak {l₀ V Q mBar uBar : ℝ → ℝ} {ρ h L₀ : ℝ} {M_x N : ℕ}
    {m u : ℕ → ℤ → ℝ} {ϖ : ℕ → ℝ} {μ₀ : ℕ → ℤ → ProbabilityMeasure ℝ}
    (hw : IsDiscreteWeakMFGSolution l₀ V Q mBar uBar ρ h M_x N m u ϖ)
    (hu_lip₀ : ∀ k ≤ N, ∀ i j : ℤ, |u k i - u k j| ≤ L₀ * |gridX ρ i - gridX ρ j|)
    (hμ₀ : IsRelaxedControlSelection l₀ V ρ h N u ϖ μ₀) {k₀ : ℕ} (hk₀_pos : 0 < k₀)
    (hk₀N : k₀ < N) (i₀ : ℤ) : 0 ≤ -u k₀ i₀ + slStepOp l₀ V ρ h (ϖ k₀) (u (k₀ + 1)) i₀ ∧
      (0 < m k₀ i₀ → -u k₀ i₀ + slStepOp l₀ V ρ h (ϖ k₀) (u (k₀ + 1)) i₀ = 0) := by
  rw [isDiscreteWeakMFGSolution_iff] at hw; rcases hw with ⟨hρ, hh, hm, hm0, huN, _, hvar⟩
  have htest_dm : ∀ δ : ℝ, 0 ≤ m k₀ i₀ + δ →
      0 ≤ (-u k₀ i₀ + slStepOp l₀ V ρ h (ϖ k₀) (u (k₀ + 1)) i₀) * δ := fun δ hδ ↦ by
    let mT : ℕ → ℤ → ℝ := fun k i ↦ m k i + if k = k₀ ∧ i = i₀ then δ else 0
    let M_T : ℕ := max M_x i₀.natAbs; have hmT : IsCompactGridDensity M_T N mT := ⟨fun k hk i ↦ by
      dsimp only [mT]; split_ifs with hki; · rcases hki with ⟨rfl, rfl⟩; exact hδ
      linarith [hm.1 k hk i], fun k hk i hi ↦ by
      dsimp only [mT]
      have hm_z := hm.2 k hk i (lt_of_le_of_lt (Int.ofNat_le.mpr (le_max_left _ _)) hi)
      have hne_i : i ≠ i₀ := fun heq ↦ by
        subst heq; have hle := Int.ofNat_le.mpr (le_max_right M_x i.natAbs)
        rw [Int.natCast_natAbs] at hle; omega
      simp [hm_z, hne_i]⟩
    have hmT0 : ∀ i : ℤ, mT 0 i = mBar (gridX ρ i) := fun i ↦ by dsimp only [mT]; rw [
      ite_eq_right_iff.mpr (fun h0 : 0 = k₀ ∧ i = i₀ ↦ (hk₀_pos.ne h0.1).elim), add_zero, hm0 i]
    have hv := hvar M_T L₀ mT u ϖ μ₀ hmT hmT0 huN hu_lip₀ hμ₀; rw [discreteMFGPairing_def] at hv
    have hsum_simp : (∑ k ∈ Finset.range N,
        (ρ * (∑' i : ℤ, discreteHJRes l₀ V ρ h u ϖ μ₀ k i * (mT k i - m k i)) +
          ρ * (∑' i : ℤ, discreteFPRes ρ h mT μ₀ k i * (u (k + 1) i - u (k + 1) i)) +
          discreteBalRes Q ρ h mT μ₀ k * (ϖ k - ϖ k))) =
        ρ * ((-u k₀ i₀ + slStepOp l₀ V ρ h (ϖ k₀) (u (k₀ + 1)) i₀) * δ) := by
      simp_rw [sub_self, mul_zero, tsum_zero, mul_zero, add_zero,
        show ∀ k i, mT k i - m k i = if k = k₀ ∧ i = i₀ then δ else 0 from
          fun _ _ ↦ add_sub_cancel_left _ _]; rw [Finset.sum_eq_single k₀ (fun k _ hk_ne ↦ by
        simp only [hk_ne, false_and, ite_false, mul_zero, tsum_zero])
        (fun hk_not ↦ (hk_not (Finset.mem_range.mpr hk₀N)).elim)]
      simp only [true_and]; rw [tsum_eq_single i₀ fun i hi ↦ by simp [hi]]
      simp [discreteHJRes_apply, integral_slObjective_eq_slStepOp hμ₀ hk₀N i₀]
    rw [hsum_simp] at hv; exact nonneg_of_mul_nonneg_right (by linarith) (mul_pos hh hρ)
  have hge0 : 0 ≤ -u k₀ i₀ + slStepOp l₀ V ρ h (ϖ k₀) (u (k₀ + 1)) i₀ := by
    simpa using htest_dm 1 (by linarith [hm.1 k₀ hk₀N.le i₀])
  exact ⟨hge0, fun hm_pos ↦ le_antisymm (by nlinarith [htest_dm (-(m k₀ i₀ / 2)) (by linarith)])
    hge0⟩
/-- **Weak-to-Strong Equivalence on Active Interior Slices**: every `IsDiscreteWeakMFGSolution`
admits `μ ∈ ℳ[u]` with `0 ≤ discreteHJRes` on `0 < k < N`, `discreteHJRes = 0` on `{m > 0}`,
`discreteFPRes = 0` on `k + 1 < N`, and `discreteBalRes = 0` on `k < N`. -/
theorem exists_interior_strong_of_isDiscreteWeakMFGSolution {l₀ V Q mBar uBar : ℝ → ℝ}
    {κ ρ h : ℝ} {M_x N : ℕ} {m u : ℕ → ℤ → ℝ} {ϖ : ℕ → ℝ} (hl₀ : IsUniformlyConvexCost l₀ κ)
    (hw : IsDiscreteWeakMFGSolution l₀ V Q mBar uBar ρ h M_x N m u ϖ) :
    ∃ μ : ℕ → ℤ → ProbabilityMeasure ℝ, IsRelaxedControlSelection l₀ V ρ h N u ϖ μ ∧
      (∀ k, 0 < k → k < N → ∀ i : ℤ, 0 ≤ discreteHJRes l₀ V ρ h u ϖ μ k i) ∧
      (∀ k, 0 < k → k < N → ∀ i : ℤ, 0 < m k i → discreteHJRes l₀ V ρ h u ϖ μ k i = 0) ∧
      (∀ k, k + 1 < N → ∀ i : ℤ, discreteFPRes ρ h m μ k i = 0) ∧
      (∀ k < N, discreteBalRes Q ρ h m μ k = 0) := by
  classical have hw_orig := hw; rw [isDiscreteWeakMFGSolution_iff] at hw
  rcases hw with ⟨hρ, hh, hm, hm0, huN, ⟨L_u, hu_lip⟩, hvar⟩
  let L₀ : ℝ := max L_u 0; have hL₀_nn : 0 ≤ L₀ := le_max_right L_u 0
  have hu_lip₀ : ∀ k ≤ N, ∀ i j : ℤ, |u k i - u k j| ≤ L₀ * |gridX ρ i - gridX ρ j| :=
    fun k hk i j ↦ (hu_lip k hk i j).trans (mul_le_mul_of_nonneg_right (le_max_left L_u 0)
      (abs_nonneg _))
  let R_α : ℝ := (2 * (L₀ + |deriv l₀ 0| + ∑ k ∈ Finset.range N, |ϖ k|)) / κ
  obtain ⟨hR_nn, hmin_bound⟩ := control_bound_of_slMinimizerSet (V := V) (ϖ := ϖ) hl₀ hρ hh
    hL₀_nn hu_lip₀; let α₀ : ℕ → ℤ → ℝ := fun k i ↦ slMinSelector l₀ V ρ h (ϖ k) (u (k + 1)) i
  have hα₀_min : ∀ k < N, ∀ i : ℤ, α₀ k i ∈ slMinimizerSet l₀ V ρ h (ϖ k) (u (k + 1)) i :=
    fun k hk i ↦ (isLeast_slMinSelector_of_gridLipschitz (V := V) (ϖk := ϖ k) hl₀ hρ hh
      (hu_lip₀ (k + 1) (Nat.succ_le_of_lt hk)) i).1
  have hmin_closed : ∀ k < N, ∀ i : ℤ, IsClosed (slMinimizerSet l₀ V ρ h (ϖ k) (u (k + 1)) i) :=
    fun k hk i ↦ isClosed_slMinimizerSet_of_gridLipschitz hl₀ hρ
      (hu_lip₀ (k + 1) (Nat.succ_le_of_lt hk)) i
  have hμ₀ := isRelaxedControlSelection_dirac hR_nn hα₀_min
    (fun k hk i ↦ hmin_bound k hk i _ (hα₀_min k hk i)) hmin_closed
  have hhj_val := fun (k₀ : ℕ) (hk₀_pos : 0 < k₀) (hk₀N : k₀ < N) (i₀ : ℤ) ↦
    hj_subsol_of_weak hw_orig hu_lip₀ hμ₀ hk₀_pos hk₀N i₀
  let M_out : ℕ := M_x + Nat.ceil (|h| * R_α / ρ) + 2
  let S_x : Finset ℤ := Finset.Icc (-(M_x : ℤ)) (M_x : ℤ)
  let S_out : Finset ℤ := Finset.Icc (-(M_out : ℤ)) (M_out : ℤ)
  have hm_out : ∀ k ≤ N, ∀ n ∉ S_x, m k n = 0 := fun k hk n hn ↦ hm.2 k hk n
    (abs_gt_of_notMem_Icc hn)
  let S_α : Set (CtrlIdx N M_x → ℝ) :=
    Set.univ.pi fun p ↦ slMinimizerSet l₀ V ρ h (ϖ p.1.1) (u (p.1.1 + 1)) p.2.1
  have hS_compact : IsCompact S_α := isCompact_univ_pi fun p ↦ isCompact_Icc.of_isClosed_subset
    (hmin_closed p.1.1 p.1.2 p.2.1) fun a ha ↦ abs_le.mp (hmin_bound p.1.1 p.1.2 p.2.1 a ha)
  let Φ : (CtrlIdx N M_x → ℝ) → (ResIdx N M_out → ℝ) := fun α idx ↦ match idx with
    | Sum.inl (k, i) => if k.1 + 1 < N then m (k.1 + 1) i.1 -
        ∑ n : S_x, p1Basis ρ i.1 (charFoot ρ h n.1 (α (k, n))) * m k.1 n.1 else 0
    | Sum.inr k => -h * ((∑ n : S_x, α (k, n) * m k.1 n.1 * ρ) - Q (gridT h k.1))
  have hΦ_cont : Continuous Φ := continuous_pi fun idx ↦ by
    cases idx with
    | inl ki =>
      rcases ki with ⟨k, i⟩; dsimp only [Φ]; split_ifs
      · refine continuous_const.sub (continuous_finset_sum' Finset.univ fun n _ ↦ ?_)
        have hc_foot : Continuous (charFoot ρ h n.1) := by rw [charFoot_def]; fun_prop
        exact (((continuous_p1Basis ρ i.1).comp hc_foot).comp (continuous_apply _)).mul
          continuous_const
      · exact continuous_const
    | inr k =>
      dsimp only [Φ]; refine continuous_const.mul ((continuous_finset_sum' Finset.univ fun n _ ↦
        ((continuous_apply (k, n)).mul continuous_const).mul continuous_const).sub
          continuous_const)
  have h0_mem_K : (0 : ResIdx N M_out → ℝ) ∈ convexHull ℝ (Φ '' S_α) := by
    by_contra h0_not; obtain ⟨f, c, hfc0, hfK⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ _) (hS_compact.image hΦ_cont).convexHull.isClosed h0_not
    have hc_pos : 0 < c := by simpa only [map_zero] using hfc0
    let w_f : ResIdx N M_out → ℝ := fun idx ↦ f (Pi.single idx 1)
    have hf_eval : ∀ y : ResIdx N M_out → ℝ, f y = ∑ idx : ResIdx N M_out, y idx * w_f idx := by
      intro y; conv_lhs => rw [pi_eq_sum_univ y]
      rw [map_sum]; refine Finset.sum_congr rfl fun idx _ ↦ ?_; rw [map_smul, smul_eq_mul]
      congr 1; dsimp only [w_f]; congr 1; ext j; simp [Pi.single_apply, eq_comm]
    let du : ℕ → ℤ → ℝ := fun k' i ↦ if hk' : 0 < k' ∧ k' < N then
      if hi : i ∈ S_out then -w_f (Sum.inl (⟨k' - 1, by omega⟩, ⟨i, hi⟩)) / (h * ρ) else 0 else 0
    let dϖ : ℕ → ℝ := fun k ↦ if hk : k < N then -w_f (Sum.inr ⟨k, hk⟩) / h else 0
    have hdu_supp : ∀ k' : ℕ, ∀ i : ℤ, (M_out : ℤ) < |i| → du k' i = 0 := fun k' i hi ↦ by
      dsimp only [du]; split_ifs with hk' hmem <;> try rfl
      simp only [S_out, Finset.mem_Icc] at hmem; have := abs_le.mpr hmem; omega
    let B_du : ℝ := (∑ idx : ResIdx N M_out, |w_f idx|) / (h * ρ)
    have hB_du_nn : 0 ≤ B_du := div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (mul_pos hh hρ).le
    have hdu_abs : ∀ k' : ℕ, ∀ i : ℤ, |du k' i| ≤ B_du := fun k' i ↦ by
      dsimp only [du]; split_ifs with hk' hi <;> try (rw [abs_zero]; exact hB_du_nn)
      rw [abs_div, abs_neg, abs_of_pos (mul_pos hh hρ)]
      exact div_le_div_of_nonneg_right (Finset.single_le_sum (f := fun j ↦ |w_f j|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)) (mul_pos hh hρ).le
    let L_du : ℝ := 2 * B_du / ρ; have hL_du_nn : 0 ≤ L_du := div_nonneg (by positivity) hρ.le
    let C_dϖ : ℝ := ∑ k ∈ Finset.range N, |dϖ k|; have hCdϖ_nn : 0 ≤ C_dϖ := by positivity
    let ε : ℕ → ℝ := fun q ↦ 1 / ((q : ℝ) + 1)
    have hε_pos : ∀ q : ℕ, 0 < ε q := fun q ↦ by dsimp only [ε]; positivity
    have hε_le_one : ∀ q : ℕ, ε q ≤ 1 := fun q ↦ div_le_one_of_le₀
      (by linarith [show (0 : ℝ) ≤ (q : ℝ) from Nat.cast_nonneg q]) (by positivity)
    let u_q : ℕ → ℕ → ℤ → ℝ := fun q k i ↦ u k i + ε q * du k i
    let ϖ_q : ℕ → ℕ → ℝ := fun q k ↦ ϖ k + ε q * dϖ k
    let α_q : ℕ → ℕ → ℤ → ℝ := fun q k i ↦ slMinSelector l₀ V ρ h (ϖ_q q k) (u_q q (k + 1)) i
    have hu_q_lip : ∀ q : ℕ, ∀ k ≤ N, ∀ i j : ℤ,
        |u_q q k i - u_q q k j| ≤ (L₀ + L_du) * |gridX ρ i - gridX ρ j| := fun q k hk i j ↦ by
      rw [show u_q q k i - u_q q k j = (u k i - u k j) + ε q * (du k i - du k j) by
        dsimp only [u_q]; ring]
      have hm1 := mul_le_mul (hε_le_one q) (gridLipschitz_of_abs_le hρ hB_du_nn (hdu_abs k) i j)
        (abs_nonneg _) zero_le_one
      linarith [abs_add_le (u k i - u k j) (ε q * (du k i - du k j)),
        show |ε q * (du k i - du k j)| = ε q * |du k i - du k j| by
          rw [abs_mul, abs_of_pos (hε_pos q)], hu_lip₀ k hk i j]
    let C_ϖ : ℝ := ∑ k ∈ Finset.range N, |ϖ k|
    let R_star : ℝ := (2 * ((L₀ + L_du) + |deriv l₀ 0| + (C_ϖ + C_dϖ))) / κ
    have hR_star_nn : 0 ≤ R_star := div_nonneg (by positivity) hl₀.2.1.le
    have hα_q_min : ∀ q : ℕ, ∀ k < N, ∀ i : ℤ, α_q q k i ∈ slMinimizerSet l₀ V ρ h (ϖ_q q k)
        (u_q q (k + 1)) i := fun q k hk i ↦ (isLeast_slMinSelector_of_gridLipschitz (V := V)
      (ϖk := ϖ_q q k) hl₀ hρ hh (hu_q_lip q (k + 1) (Nat.succ_le_of_lt hk)) i).1
    have hα_q_bd : ∀ q : ℕ, ∀ k < N, ∀ i : ℤ, |α_q q k i| ≤ R_star := fun q k hk i ↦ by
      have h1 := (control_bound_of_slMinimizerSet (V := V) (ϖ := ϖ_q q) hl₀ hρ hh
        (add_nonneg hL₀_nn hL_du_nn) (hu_q_lip q)).2 k hk i _ (hα_q_min q k hk i)
      have hsum_le : ∑ r ∈ Finset.range N, |ϖ_q q r| ≤ C_ϖ + C_dϖ := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun r _ ↦ ?_
        have hm1 := mul_le_mul_of_nonneg_right (hε_le_one q) (abs_nonneg (dϖ r))
        linarith [abs_add_le (ϖ r) (ε q * dϖ r), show |ε q * dϖ r| = ε q * |dϖ r| by
          rw [abs_mul, abs_of_pos (hε_pos q)]]
      exact h1.trans (div_le_div_of_nonneg_right (by linarith) hl₀.2.1.le)
    let g_seq : ℕ → (CtrlIdx N M_x → ℝ) := fun q p ↦ α_q q p.1.1 p.2.1
    have hf_le_zero : ∀ q : ℕ, f (Φ (g_seq q)) ≤ 0 := fun q ↦ by
      let μ_q := diracControlSelection (α_q q)
      have hμ_q := isRelaxedControlSelection_dirac hR_star_nn (hα_q_min q) (hα_q_bd q) fun k hk i ↦
        isClosed_slMinimizerSet_of_gridLipschitz hl₀ hρ
          (hu_q_lip q (k + 1) (Nat.succ_le_of_lt hk)) i
      have hu_q_N : ∀ i : ℤ, u_q q N i = uBar (gridX ρ i) := fun i ↦ by
        dsimp only [u_q, du]; simp [huN i]
      have hv := hvar M_x (L₀ + L_du) m (u_q q) (ϖ_q q) μ_q hm hm0 hu_q_N (hu_q_lip q) hμ_q
      have hpair_eq : discreteMFGPairing l₀ V Q ρ h N m (u_q q) (ϖ_q q) μ_q
          (fun k i ↦ m k i - m k i) (fun k i ↦ u_q q k i - u k i) (fun k ↦ ϖ_q q k - ϖ k) =
          -ε q * f (Φ (g_seq q)) := by
        rw [discreteMFGPairing_def, hf_eval, Fintype.sum_sum_type, Fintype.sum_prod_type,
          ← Fin.sum_univ_eq_sum_range _ N, Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp_rw [sub_self, mul_zero, tsum_zero, mul_zero, zero_add, show ∀ i, u_q q (k.1 + 1) i -
          u (k.1 + 1) i = ε q * du (k.1 + 1) i from fun _ ↦ add_sub_cancel_left _ _,
          show ϖ_q q k.1 - ϖ k.1 = ε q * dϖ k.1 from add_sub_cancel_left _ _, mul_add]; congr 1
        · rw [Finset.mul_sum]; by_cases hk1 : k.1 + 1 < N
          · rw [tsum_eq_sum (s := S_out) fun i hi ↦ by
              rw [hdu_supp (k.1 + 1) i (abs_gt_of_notMem_Icc hi), mul_zero, mul_zero],
              ← Finset.sum_attach S_out, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hfp_eq : discreteFPRes ρ h m μ_q k.1 i.1 = Φ (g_seq q) (Sum.inl (k, i)) := by
              dsimp only [Φ]; simp only [hk1, ite_true]; rw [discreteFPRes_apply]
              simp_rw [μ_q, integral_diracControlSelection]; rw [tsum_eq_sum (s := S_x)
                fun n hn ↦ by rw [hm_out k.1 k.2.le n hn, mul_zero], ← Finset.sum_attach S_x]; rfl
            have hdu_eq : du (k.1 + 1) i.1 = -w_f (Sum.inl (k, i)) / (h * ρ) := by
              dsimp only [du]; simp [Nat.succ_pos k.1, hk1, i.2]
            change h * (ρ * (discreteFPRes ρ h m μ_q k.1 i.1 * (ε q * du (k.1 + 1) i.1))) = _
            rw [hfp_eq, hdu_eq]; field_simp [hh.ne', hρ.ne']
          · have hduN : ∀ i : ℤ, du (k.1 + 1) i = 0 := fun i ↦ by dsimp only [du]; simp [hk1]
            simp_rw [hduN, mul_zero, tsum_zero, mul_zero]; symm
            exact Finset.sum_eq_zero fun _ _ ↦ by dsimp only [Φ]; simp [hk1]
        · have hbal_eq : discreteBalRes Q ρ h m μ_q k.1 = Φ (g_seq q) (Sum.inr k) := by
            rw [discreteBalRes_apply]; simp_rw [μ_q, integral_diracControlSelection]
            rw [tsum_eq_sum (s := S_x) fun n hn ↦ by
              rw [hm_out k.1 k.2.le n hn, mul_zero, zero_mul], ← Finset.sum_attach S_x]; rfl
          have hdϖ_eq : dϖ k.1 = -w_f (Sum.inr k) / h := by dsimp only [dϖ]; simp [k.2]
          rw [hbal_eq, hdϖ_eq]; field_simp [hh.ne']
      rw [hpair_eq] at hv; nlinarith [hε_pos q]
    obtain ⟨g_lim, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_univ_pi fun _ : CtrlIdx N M_x ↦
      isCompact_Icc (a := -R_star) (b := R_star)).tendsto_subseq fun q p _ ↦
        abs_le.mp (hα_q_bd q p.1.1 p.1.2 p.2.1)
    have hg_lim_mem : g_lim ∈ S_α := fun p _ β ↦ by
      have hcoord : Filter.Tendsto (fun j ↦ g_seq (φ j) p) Filter.atTop (nhds (g_lim p)) :=
        (continuous_apply p).continuousAt.tendsto.comp hφ_lim
      have hε_tendsto : Filter.Tendsto (fun j ↦ ε (φ j)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      have hobj_cont := continuous_slObjective hl₀.continuous hρ V h (ϖ p.1.1) (u (p.1.1 + 1)) p.2.1
      have hdiff_obj : ∀ q : ℕ, ∀ α : ℝ,
          |slObjective l₀ V ρ h (ϖ_q q p.1.1) (u_q q (p.1.1 + 1)) p.2.1 α -
            slObjective l₀ V ρ h (ϖ p.1.1) (u (p.1.1 + 1)) p.2.1 α| ≤
          ε q * (B_du + h * C_dϖ * |α|) := fun q α ↦ by
        set z := charFoot ρ h p.2.1 α; rw [slObjective_apply, slObjective_apply, p1Interp_apply,
          p1Interp_apply, tsum_mul_p1Basis hρ, tsum_mul_p1Basis hρ]
        have hrew : (u_q q (p.1.1 + 1) ⌊z / ρ⌋ * p1Basis ρ ⌊z / ρ⌋ z +
              u_q q (p.1.1 + 1) (⌊z / ρ⌋ + 1) * p1Basis ρ (⌊z / ρ⌋ + 1) z +
              h * (l₀ α + V (gridX ρ p.2.1) + ϖ_q q p.1.1 * α)) -
            (u (p.1.1 + 1) ⌊z / ρ⌋ * p1Basis ρ ⌊z / ρ⌋ z +
              u (p.1.1 + 1) (⌊z / ρ⌋ + 1) * p1Basis ρ (⌊z / ρ⌋ + 1) z +
              h * (l₀ α + V (gridX ρ p.2.1) + ϖ p.1.1 * α)) = ε q * ((du (p.1.1 + 1) ⌊z / ρ⌋ *
                p1Basis ρ ⌊z / ρ⌋ z + du (p.1.1 + 1) (⌊z / ρ⌋ + 1) *
                p1Basis ρ (⌊z / ρ⌋ + 1) z) + h * dϖ p.1.1 * α) := by dsimp only [u_q, ϖ_q]; ring
        rw [hrew, abs_mul, abs_of_pos (hε_pos q)]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (hε_pos q).le
        · have h1 := abs_add_le (du (p.1.1 + 1) ⌊z / ρ⌋ * p1Basis ρ ⌊z / ρ⌋ z)
            (du (p.1.1 + 1) (⌊z / ρ⌋ + 1) * p1Basis ρ (⌊z / ρ⌋ + 1) z)
          rw [abs_mul, abs_mul, abs_of_nonneg (p1Basis_nonneg ρ _ z),
            abs_of_nonneg (p1Basis_nonneg ρ _ z)] at h1
          nlinarith [hdu_abs (p.1.1 + 1) ⌊z / ρ⌋, hdu_abs (p.1.1 + 1) (⌊z / ρ⌋ + 1),
            p1Basis_floor_add_p1Basis_floor_add_one hρ z, p1Basis_nonneg ρ ⌊z / ρ⌋ z,
            p1Basis_nonneg ρ (⌊z / ρ⌋ + 1) z]
        · rw [abs_mul, abs_mul, abs_of_pos hh]; exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun r ↦ |dϖ r|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr p.1.2)) hh.le) (abs_nonneg α)
      have hineq : ∀ j : ℕ, slObjective l₀ V ρ h (ϖ p.1.1) (u (p.1.1 + 1)) p.2.1 (g_seq (φ j) p) ≤
          slObjective l₀ V ρ h (ϖ p.1.1) (u (p.1.1 + 1)) p.2.1 β +
            ε (φ j) * (2 * B_du + h * C_dϖ * (R_star + |β|)) := fun j ↦ by
        have hmin_j := hα_q_min (φ j) p.1.1 p.1.2 p.2.1 β
        have hd1 := (abs_le.mp (hdiff_obj (φ j) (g_seq (φ j) p))).1
        have hd2 := (abs_le.mp (hdiff_obj (φ j) β)).2
        have hmul_bd := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hα_q_bd (φ j) p.1.1 p.1.2 p.2.1) (mul_nonneg hh.le hCdϖ_nn)) (hε_pos (φ j)).le
        change slObjective l₀ V ρ h (ϖ_q (φ j) p.1.1) (u_q (φ j) (p.1.1 + 1)) p.2.1
            (g_seq (φ j) p) ≤ _ at hmin_j; linarith
      exact le_of_tendsto_of_tendsto (hobj_cont.continuousAt.tendsto.comp hcoord)
        (by simpa using tendsto_const_nhds.add (hε_tendsto.mul_const _))
        (Filter.Eventually.of_forall hineq)
    have hf_lim_le : f (Φ g_lim) ≤ 0 := le_of_tendsto
      ((f.continuous.comp hΦ_cont).continuousAt.tendsto.comp hφ_lim)
      (Filter.Eventually.of_forall fun j ↦ hf_le_zero (φ j))
    linarith [hfK (Φ g_lim) (subset_convexHull ℝ _ ⟨g_lim, hg_lim_mem, rfl⟩)]
  rw [convexHull_eq] at h0_mem_K; rcases h0_mem_K with ⟨ι, t, w, z, hw_nn, hw_sum, hz_mem, hcenter⟩
  choose g_r hg_r_mem hg_r_eq using fun r (hr : r ∈ t) ↦ hz_mem r hr
  have hsum_w : (∑ r ∈ t.attach, w r.1) = 1 := by rw [Finset.sum_attach t w]; exact hw_sum
  have hwd := fun (k : ℕ) (hk : k < N) (i : ℤ) (hi : i ∈ S_x) ↦ weighted_dirac_sum_props t.attach
    (w := fun r ↦ w r.1) (fun r _ ↦ hw_nn r.1 r.2) (fun r ↦ g_r r.1 r.2 (⟨k, hk⟩, ⟨i, hi⟩))
  let μ_raw : ℕ → ℤ → Measure ℝ := fun k i ↦ if hk : k < N then if hi : i ∈ S_x then ∑ r ∈ t.attach,
    ENNReal.ofReal (w r.1) • Measure.dirac (g_r r.1 r.2 (⟨k, hk⟩, ⟨i, hi⟩))
    else Measure.dirac (α₀ k i) else Measure.dirac 0
  have hprob : ∀ k i, IsProbabilityMeasure (μ_raw k i) := fun k i ↦ by
    dsimp only [μ_raw]; split_ifs with hk hi <;> try exact Measure.dirac.isProbabilityMeasure
    refine ⟨?_⟩; rw [(hwd k hk i hi).1 Set.univ]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (s := t.attach) (f := fun r ↦ w r.1)
      (fun r _ ↦ hw_nn r.1 r.2), hsum_w, ENNReal.ofReal_one]
  let μ : ℕ → ℤ → ProbabilityMeasure ℝ := fun k i ↦ ⟨μ_raw k i, hprob k i⟩
  have hμ_int : ∀ k (hk : k < N) i (hi : i ∈ S_x) (F : ℝ → ℝ), (∫ a, F a ∂(μ k i : Measure ℝ)) =
      ∑ r ∈ t.attach, w r.1 * F (g_r r.1 r.2 (⟨k, hk⟩, ⟨i, hi⟩)) := fun k hk i hi F ↦ by
    change (∫ a, F a ∂(μ_raw k i)) = _; dsimp only [μ_raw]; simp only [hk, hi, dite_true]
    exact ((hwd k hk i hi).2 F).2
  have hμ_min : ∀ k < N, ∀ i : ℤ, ((μ k i : Measure ℝ)
      (slMinimizerSet l₀ V ρ h (ϖ k) (u (k + 1)) i)ᶜ) = 0 := fun k hk i ↦ by
    change μ_raw k i (slMinimizerSet l₀ V ρ h (ϖ k) (u (k + 1)) i)ᶜ = 0
    dsimp only [μ_raw]; simp only [hk, dite_true]; split_ifs with hi
    · rw [(hwd k hk i hi).1]; refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [Measure.dirac_apply' _ (hmin_closed k hk i).measurableSet.compl,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr
          (hg_r_mem r.1 r.2 (⟨k, hk⟩, ⟨i, hi⟩) trivial)), mul_zero]
    · rw [Measure.dirac_apply' _ (hmin_closed k hk i).measurableSet.compl]; simp [hα₀_min k hk i]
  have hμ_supp_R : ∀ k < N, ∀ i : ℤ, ((μ k i : Measure ℝ) (Set.Icc (-R_α) R_α)ᶜ) = 0 :=
    fun k hk i ↦ measure_mono_null
      (Set.compl_subset_compl.mpr fun a ha ↦ abs_le.mp (hmin_bound k hk i a ha)) (hμ_min k hk i)
  have hμ_sel : IsRelaxedControlSelection l₀ V ρ h N u ϖ μ := ⟨hμ_min, R_α, hR_nn, hμ_supp_R⟩
  have hcenter_eval : ∀ idx : ResIdx N M_out,
      ∑ r ∈ t.attach, w r.1 * Φ (g_r r.1 r.2) idx = 0 := fun idx ↦ by
    have hcm : (∑ r ∈ t, w r • z r) = 0 := by
      rwa [Finset.centerMass_eq_of_sum_1 t z hw_sum] at hcenter
    have h1 := congrFun hcm idx; rw [Finset.sum_apply] at h1
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    rw [← Finset.sum_attach t (fun r ↦ w r * z r idx)] at h1
    exact (Finset.sum_congr rfl fun r _ ↦ by rw [hg_r_eq r.1 r.2]).trans h1
  refine ⟨μ, hμ_sel, fun k hk_pos hkN i ↦ by rw [discreteHJRes_apply,
      integral_slObjective_eq_slStepOp hμ_sel hkN i]; exact (hhj_val k hk_pos hkN i).1,
      fun k hk_pos hkN i hm_pos ↦ by rw [discreteHJRes_apply,
        integral_slObjective_eq_slStepOp hμ_sel hkN i]; exact (hhj_val k hk_pos hkN i).2 hm_pos,
      fun k hk1 i ↦ ?_, fun k hkN ↦ ?_⟩
  · have hkN : k < N := by omega
    by_cases hi : i ∈ S_out
    · have hc := hcenter_eval (Sum.inl (⟨k, hkN⟩, ⟨i, hi⟩))
      rw [discreteFPRes_apply, tsum_eq_sum (s := S_x) fun n hn ↦ by
        rw [hm_out k hkN.le n hn, mul_zero], ← Finset.sum_attach S_x]
      change m (k + 1) i - ∑ n : S_x, (∫ α, p1Basis ρ i (charFoot ρ h n.1 α)
        ∂(μ k n.1 : Measure ℝ)) * m k n.1 = 0
      have hterm : (∑ n : S_x, (∫ α, p1Basis ρ i (charFoot ρ h n.1 α) ∂(μ k n.1 : Measure ℝ)) *
          m k n.1) = ∑ r ∈ t.attach, w r.1 * ∑ n : S_x,
            p1Basis ρ i (charFoot ρ h n.1 (g_r r.1 r.2 (⟨k, hkN⟩, n))) * m k n.1 := by
        refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans
          (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm))
        rw [hμ_int k hkN n.1 n.2, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hterm, show m (k + 1) i - ∑ r ∈ t.attach, w r.1 *
          ∑ n : S_x, p1Basis ρ i (charFoot ρ h n.1 (g_r r.1 r.2 (⟨k, hkN⟩, n))) * m k n.1 =
          ∑ r ∈ t.attach, w r.1 * Φ (g_r r.1 r.2) (Sum.inl (⟨k, hkN⟩, ⟨i, hi⟩)) by
        dsimp only [Φ]; simp only [hk1, ite_true]; simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_w, one_mul]]; exact hc
    · have hi_out := abs_gt_of_notMem_Icc hi
      rw [discreteFPRes_apply, hm.2 (k + 1) hk1.le i
        (lt_of_le_of_lt (Int.ofNat_le.mpr (by dsimp only [M_out]; omega)) hi_out),
        (relaxedTransport_duality (h := h) hρ (v := fun _ ↦ 0) (hm.2 k hkN.le)
          (hμ_supp_R k hkN) hR_nn).1 i hi_out, sub_self]
  · have hc := hcenter_eval (Sum.inr ⟨k, hkN⟩)
    rw [discreteBalRes_apply, tsum_eq_sum (s := S_x) fun n hn ↦ by
      rw [hm_out k hkN.le n hn, mul_zero, zero_mul], ← Finset.sum_attach S_x]
    change -h * ((∑ n : S_x, (∫ α, α ∂(μ k n.1 : Measure ℝ)) * m k n.1 * ρ) - Q (gridT h k)) = 0
    have hterm : (∑ n : S_x, (∫ α, α ∂(μ k n.1 : Measure ℝ)) * m k n.1 * ρ) =
        ∑ r ∈ t.attach, w r.1 * ∑ n : S_x, g_r r.1 r.2 (⟨k, hkN⟩, n) * m k n.1 * ρ := by
      refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans
        (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm))
      rw [hμ_int k hkN n.1 n.2, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hterm, show -h * ((∑ r ∈ t.attach, w r.1 *
        ∑ n : S_x, g_r r.1 r.2 (⟨k, hkN⟩, n) * m k n.1 * ρ) - Q (gridT h k)) =
        ∑ r ∈ t.attach, w r.1 * Φ (g_r r.1 r.2) (Sum.inr ⟨k, hkN⟩) by
      dsimp only [Φ]; simp_rw [show ∀ r : t, w r.1 * (-h * ((∑ n : S_x, g_r r.1 r.2 (⟨k, hkN⟩, n) *
        m k n.1 * ρ) - Q (gridT h k))) = -h * (w r.1 * (∑ n : S_x, g_r r.1 r.2 (⟨k, hkN⟩, n) *
          m k n.1 * ρ)) - -h * (w r.1 * Q (gridT h k)) from fun _ ↦ by ring]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, hsum_w,
        one_mul]; ring]; exact hc
/-- Canonical endpoint reconstruction for Lemma 7.4: replacing only the unconstrained boundary
slices `m N` and `u 0` yields `(m', u', ϖ)` satisfying full `IsDiscreteStrongMFGSolutionOnPos`. -/
theorem exists_repaired_strong_of_isDiscreteWeakMFGSolution {l₀ V Q mBar uBar : ℝ → ℝ}
    {κ ρ h : ℝ} {M_x N : ℕ} {m u : ℕ → ℤ → ℝ} {ϖ : ℕ → ℝ} (hl₀ : IsUniformlyConvexCost l₀ κ)
    (hw : IsDiscreteWeakMFGSolution l₀ V Q mBar uBar ρ h M_x N m u ϖ) :
    ∃ (M_x' : ℕ) (m' u' : ℕ → ℤ → ℝ) (μ : ℕ → ℤ → ProbabilityMeasure ℝ),
      IsCompactGridDensity M_x' N m' ∧ (∀ k < N, ∀ i : ℤ, m' k i = m k i) ∧
      (∀ k, 0 < k → k ≤ N → ∀ i : ℤ, u' k i = u k i) ∧
      (0 < N → ∀ i : ℤ, u' 0 i = slStepOp l₀ V ρ h (ϖ 0) (u 1) i) ∧
      (∀ i : ℤ, m' 0 i = mBar (gridX ρ i)) ∧ (∀ i : ℤ, u' N i = uBar (gridX ρ i)) ∧
      (∀ k < N, ∀ i : ℤ, 0 ≤ discreteHJRes l₀ V ρ h u' ϖ μ k i) ∧
      IsDiscreteStrongMFGSolutionOnPos l₀ V Q ρ h N m' u' ϖ μ := by
  obtain ⟨μ, hμ, hhj_nn, hhj_int, hfp_int, hbal⟩ :=
    exists_interior_strong_of_isDiscreteWeakMFGSolution hl₀ hw
  rw [isDiscreteWeakMFGSolution_iff] at hw; rcases hw with ⟨hρ, _, hm, hm0, huN, _, _⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨M_x, m, u, μ, hm, fun k hk ↦ (Nat.not_lt_zero k hk).elim, fun _ hk1 hk2 ↦ by omega,
      fun h0 ↦ (Nat.not_lt_zero 0 h0).elim, hm0, huN, fun k hk ↦ (Nat.not_lt_zero k hk).elim, hμ,
      fun k hk ↦ (Nat.not_lt_zero k hk).elim, fun k hk ↦ (Nat.not_lt_zero k hk).elim,
      fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩
  rcases hμ.2 with ⟨R_α, hR_nn, hμ_supp⟩
  let m' : ℕ → ℤ → ℝ := fun k i ↦ if k = N then
    ∑' n : ℤ, (∫ α, p1Basis ρ i (charFoot ρ h n α) ∂(μ (N - 1) n : Measure ℝ)) * m (N - 1) n
    else m k i
  let u' : ℕ → ℤ → ℝ := fun k i ↦ if k = 0 then slStepOp l₀ V ρ h (ϖ 0) (u 1) i else u k i
  let M_x' : ℕ := M_x + Nat.ceil (|h| * R_α / ρ) + 2
  have hm'_eq : ∀ k < N, ∀ i : ℤ, m' k i = m k i := fun k hk _ ↦
    ite_eq_right_iff.mpr fun h0 ↦ (hk.ne h0).elim
  have hu'_eq : ∀ k, 0 < k → k ≤ N → ∀ i : ℤ, u' k i = u k i := fun k hk _ _ ↦
    ite_eq_right_iff.mpr fun h0 ↦ (hk.ne' h0).elim
  have hm'_compact : IsCompactGridDensity M_x' N m' := ⟨fun k hk i ↦ by
    dsimp only [m']; split_ifs
    · exact tsum_nonneg fun n ↦ mul_nonneg (integral_nonneg fun _ ↦ p1Basis_nonneg ρ i _)
        (hm.1 (N - 1) (Nat.sub_le N 1) n)
    · exact hm.1 k hk i, fun k hk i hi ↦ by
    dsimp only [m']; split_ifs
    · exact (relaxedTransport_duality (h := h) hρ (v := fun _ ↦ 0)
        (hm.2 (N - 1) (Nat.sub_le N 1)) (hμ_supp (N - 1) (by omega)) hR_nn).1 i hi
    · exact hm.2 k hk i (lt_of_le_of_lt (Int.ofNat_le.mpr (by dsimp only [M_x']; omega)) hi)⟩
  have hu'_succ : ∀ k < N, u' (k + 1) = u (k + 1) := fun k hk ↦
    funext (hu'_eq (k + 1) (Nat.succ_pos k) (Nat.succ_le_of_lt hk))
  have hμ' : IsRelaxedControlSelection l₀ V ρ h N u' ϖ μ :=
    ⟨fun k hk i ↦ by rw [hu'_succ k hk]; exact hμ.1 k hk i, R_α, hR_nn, hμ_supp⟩
  have hhj_eq : ∀ k < N, ∀ i : ℤ, discreteHJRes l₀ V ρ h u' ϖ μ k i =
      if k = 0 then 0 else discreteHJRes l₀ V ρ h u ϖ μ k i := fun k hk i ↦ by
    rw [discreteHJRes_apply, integral_slObjective_eq_slStepOp hμ' hk i, hu'_succ k hk]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos; · dsimp only [u']; simp
    rw [hu'_eq k hk_pos hk.le i, discreteHJRes_apply, integral_slObjective_eq_slStepOp hμ hk i,
      ite_eq_right_iff.mpr fun h0 ↦ (hk_pos.ne' h0).elim]
  refine ⟨M_x', m', u', μ, hm'_compact, hm'_eq, hu'_eq, fun _ i ↦ by simp [u'],
    fun i ↦ by rw [hm'_eq 0 hN i, hm0 i], fun i ↦ by rw [hu'_eq N hN le_rfl i, huN i],
    fun k hk i ↦ ?_, hμ', fun k hk i hm'_pos ↦ ?_, fun k hk i ↦ ?_, fun k hk ↦ ?_⟩
  · rw [hhj_eq k hk i]; split_ifs with hk0
    · exact le_rfl
    · exact hhj_nn k (Nat.pos_of_ne_zero hk0) hk i
  · rw [hhj_eq k hk i]; split_ifs with hk0
    · rfl
    · exact hhj_int k (Nat.pos_of_ne_zero hk0) hk i (by rwa [hm'_eq k hk i] at hm'_pos)
  · rw [discreteFPRes_apply]; simp_rw [hm'_eq k hk]; by_cases hk1 : k + 1 < N
    · rw [hm'_eq (k + 1) hk1 i]; simpa only [discreteFPRes_apply] using hfp_int k hk1 i
    · rw [show k + 1 = N by omega, show k = N - 1 by omega]; dsimp only [m']; simp
  · rw [discreteBalRes_apply]; simp_rw [hm'_eq k hk]
    simpa only [discreteBalRes_apply] using hbal k hk
/-- **Lemma 7.4**: under convex terminal data `uBar`, initial HJB
on `{m 0 > 0}`, and terminal pushforward on `m N`, `(m, u, ϖ)` satisfies
`IsDiscreteStrongMFGSolutionOnPos` for some `μ ∈ ℳ[u]`. -/
theorem exists_strong_of_isDiscreteWeakMFGSolution {l₀ V Q mBar uBar : ℝ → ℝ} {κ ρ h : ℝ}
    {M_x N : ℕ} {m u : ℕ → ℤ → ℝ} {ϖ : ℕ → ℝ} (hl₀ : IsUniformlyConvexCost l₀ κ)
    (hw : IsDiscreteWeakMFGSolution l₀ V Q mBar uBar ρ h M_x N m u ϖ)
    (huBar_conv : ConvexOn ℝ Set.univ uBar)
    (hinit_u : 0 < N → ∀ i : ℤ, 0 < m 0 i → u 0 i = slStepOp l₀ V ρ h (ϖ 0) (u 1) i)
    (hterm_m : 0 < N → ∀ i : ℤ,
      m N i = slTransportStep ρ h (slMinSelector l₀ V ρ h (ϖ (N - 1)) (u N)) (m (N - 1)) i) :
    ∃ μ : ℕ → ℤ → ProbabilityMeasure ℝ,
      IsDiscreteStrongMFGSolutionOnPos l₀ V Q ρ h N m u ϖ μ := by
  obtain ⟨μ, hμ, _, hhj_int, hfp_int, hbal⟩ :=
    exists_interior_strong_of_isDiscreteWeakMFGSolution hl₀ hw
  rw [isDiscreteWeakMFGSolution_iff] at hw; rcases hw with ⟨hρ, hh, _, _, huN, ⟨_, hu_lip⟩, _⟩
  refine ⟨μ, hμ, fun k hk i hm_pos ↦ ?_, fun k hk i ↦ ?_, hbal⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [discreteHJRes_apply, integral_slObjective_eq_slStepOp hμ hk i, hinit_u hk i hm_pos]; ring
    · exact hhj_int k hk_pos hk i hm_pos
  · by_cases hk1 : k + 1 < N; · exact hfp_int k hk1 i
    have hN : 0 < N := by omega
    rw [show k = N - 1 by omega, discreteFPRes_apply, show N - 1 + 1 = N by omega,
      hterm_m hN i, slTransportStep_apply]
    have huN_conv : IsGridConvex (u N) := by
      rw [show u N = fun j ↦ uBar (gridX ρ j) from funext huN]
      exact IsGridConvex.of_convexOn huBar_conv ρ
    have hint_eq : ∀ n : ℤ, (∫ α, p1Basis ρ i (charFoot ρ h n α) ∂(μ (N - 1) n : Measure ℝ)) =
        p1Basis ρ i (charFoot ρ h n (slMinSelector l₀ V ρ h (ϖ (N - 1)) (u N) n)) := fun n ↦ by
      let α_s := slMinSelector l₀ V ρ h (ϖ (N - 1)) (u N) n
      have hsing := slMinimizerSet_eq_singleton_slMinSelector (V := V) (ϖk := ϖ (N - 1))
        hl₀ hρ hh (hu_lip N le_rfl) huN_conv n
      have h0 := hμ.1 (N - 1) (by omega) n; rw [show N - 1 + 1 = N by omega, hsing] at h0
      have hae : (fun α ↦ p1Basis ρ i (charFoot ρ h n α)) =ᵐ[(μ (N - 1) n : Measure ℝ)]
          fun _ ↦ p1Basis ρ i (charFoot ρ h n α_s) := by
        have hae_eq : ∀ᵐ α ∂(μ (N - 1) n : Measure ℝ), α = α_s := by
          rwa [Filter.Eventually, MeasureTheory.mem_ae_iff]
        filter_upwards [hae_eq] with α hα; rw [hα]
      rw [integral_congr_ae hae, integral_const]; simp [Measure.real, α_s]
    simp_rw [hint_eq]; rw [sub_self]
/-- Counterexample on genuine standing-assumption carriers (`l₀ = quadCost`, `V = hypPotential`,
`Q ≡ 0`, `N = 1`, `ρ = 1`, `h = 1`, `mBar = δ_0`) showing that `IsDiscreteWeakMFGSolution` leaves
both boundary slices `u 0` and `m N` unconstrained even where `m 0 0 = 1 > 0`. -/
theorem discreteWeakSolution_boundary_slice_unconstrained_counterexample :
    let l₀ : ℝ → ℝ := quadCost; let V : ℝ → ℝ := hypPotential; let Q : ℝ → ℝ := fun _ ↦ 0
    let mBar : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 0; let uBar : ℝ → ℝ := fun _ ↦ 0
    let m : ℕ → ℤ → ℝ := fun k i ↦
      if k = 0 ∧ i = 0 then 1 else if k = 1 ∧ i = 0 then 5 else 0
    let u : ℕ → ℤ → ℝ := fun k _ ↦ if k = 0 then 99 else 0; let ϖ : ℕ → ℝ := fun _ ↦ 0
    IsUniformlyConvexCost l₀ 1 ∧ 0 < m 0 0 ∧
      IsDiscreteWeakMFGSolution l₀ V Q mBar uBar 1 1 0 1 m u ϖ ∧
      ∀ μ : ℕ → ℤ → ProbabilityMeasure ℝ, IsRelaxedControlSelection l₀ V 1 1 1 u ϖ μ →
        discreteHJRes l₀ V 1 1 u ϖ μ 0 0 ≠ 0 ∧ discreteFPRes 1 1 m μ 0 0 ≠ 0 := by
  intro l₀ V Q mBar uBar m u ϖ
  have hl₀ : IsUniformlyConvexCost l₀ 1 := isUniformlyConvexCost_quadCost
  let m_s : ℕ → ℤ → ℝ := fun _ i ↦ if i = 0 then 1 else 0
  let u_s : ℕ → ℤ → ℝ := fun k i ↦ if k = 0 then V (gridX 1 i) else 0
  let μ_z := diracControlSelection (fun _ _ ↦ (0 : ℝ))
  have hu_s_lip : ∀ k ≤ 1, ∀ i j : ℤ, |u_s k i - u_s k j| ≤ 1 * |gridX 1 i - gridX 1 j| := by
    intro k _ i j; dsimp only [u_s]; split_ifs
    · simpa [Real.dist_eq, V] using
        relaxed_subdiff_sign_counterexample.2.2.1.1.dist_le_mul (gridX 1 i) (gridX 1 j)
    · simp
  have hmin_zero : ∀ i : ℤ, slMinimizerSet l₀ V 1 1 0 (fun _ ↦ 0) i = {0} := fun i ↦ by
    have hmem0 : (0 : ℝ) ∈ slMinimizerSet l₀ V 1 1 0 (fun _ ↦ 0) i := fun β ↦ by
      rw [slObjective_apply, slObjective_apply]
      have hp : ∀ z, p1Interp 1 (fun _ ↦ 0) z = 0 := fun z ↦ by rw [p1Interp_apply]; simp
      rw [hp, hp]; simp only [l₀, quadCost_apply]; linarith [sq_nonneg β]
    have hsing := slMinimizerSet_eq_singleton_slMinSelector (V := V) (ϖk := 0)
      (uNext := fun _ : ℤ ↦ (0 : ℝ)) (L := 0) hl₀ zero_lt_one zero_lt_one (fun _ _ ↦ by simp)
      (fun _ ↦ by simp) i
    rw [hsing] at hmem0 ⊢; rw [← Set.mem_singleton_iff.mp hmem0]
  have hμ_z : IsRelaxedControlSelection l₀ V 1 1 1 u_s ϖ μ_z :=
    isRelaxedControlSelection_dirac (R_α := 0) le_rfl (fun k hk i ↦ by
      rcases show k = 0 by omega with rfl
      change (0 : ℝ) ∈ slMinimizerSet l₀ V 1 1 0 (fun _ ↦ 0) i; rw [hmin_zero i]; rfl)
      (fun _ _ _ ↦ by simp) fun k hk i ↦ isClosed_slMinimizerSet_of_gridLipschitz hl₀ zero_lt_one
        (hu_s_lip (k + 1) (Nat.succ_le_of_lt hk)) i
  have hm_s_comp : IsCompactGridDensity 0 1 m_s :=
    ⟨fun _ _ i ↦ by dsimp [m_s]; split_ifs <;> norm_num,
      fun _ _ i hi ↦ by simp [m_s, show i ≠ 0 from fun h ↦ by simp [h] at hi]⟩
  have hs_s : IsDiscreteStrongMFGSolution l₀ V Q 1 1 1 m_s u_s ϖ μ_z := by
    rw [isDiscreteStrongMFGSolution_iff]
    refine ⟨hμ_z, fun k hk i ↦ ?_, fun k hk i ↦ ?_, fun k hk ↦ ?_⟩
    · rcases show k = 0 by omega with rfl; rw [discreteHJRes_apply, integral_diracControlSelection,
        slObjective_zero zero_lt_one]; simp [u_s, l₀, quadCost_apply]
    · rcases show k = 0 by omega with rfl
      rw [discreteFPRes_apply]; simp_rw [μ_z, integral_diracControlSelection, charFoot_zero]
      rw [tsum_eq_single (0 : ℤ) fun n hn ↦ by simp [m_s, hn]]
      dsimp only [m_s]; rw [p1Basis_gridX zero_lt_one i 0]; simp
    · rcases show k = 0 by omega with rfl; rw [discreteBalRes_apply]
      simp_rw [μ_z, integral_diracControlSelection, zero_mul, tsum_zero]; simp [Q]
  have hw_s := isDiscreteWeakMFGSolution_of_strong (mBar := mBar) (uBar := uBar) hl₀ zero_lt_one
    zero_lt_one hm_s_comp (fun i ↦ by dsimp only [m_s, mBar]; simp [gridX_apply]) (fun _ ↦ rfl)
    hu_s_lip hs_s
  have hm_comp : IsCompactGridDensity 0 1 m := ⟨fun _ _ i ↦ by dsimp [m]; split_ifs <;> norm_num,
    fun _ _ i hi ↦ by simp [m, show i ≠ 0 from fun h ↦ by simp [h] at hi]⟩
  have hw : IsDiscreteWeakMFGSolution l₀ V Q mBar uBar 1 1 0 1 m u ϖ :=
    isDiscreteWeakMFGSolution_congr_interior hw_s hm_comp
      (fun i ↦ by dsimp only [m, mBar]; simp [gridX_apply]) (fun _ ↦ rfl)
      ⟨0, fun k _ _ _ ↦ by dsimp [u]; split_ifs <;> simp⟩
      (fun k hk i ↦ by rcases show k = 0 by omega with rfl; simp [m, m_s])
      (fun k hk1 hk2 _ ↦ by rcases show k = 1 by omega with rfl; rfl)
  refine ⟨hl₀, by simp [m], hw, fun μ hμ ↦ ⟨?_, ?_⟩⟩
  · rw [discreteHJRes_apply, integral_slObjective_eq_slStepOp hμ zero_lt_one 0]
    have h0_mem : (0 : ℝ) ∈ slMinimizerSet l₀ V 1 1 0 (u 1) 0 := by
      change (0 : ℝ) ∈ slMinimizerSet l₀ V 1 1 0 (fun _ ↦ 0) 0; rw [hmin_zero 0]; rfl
    rw [← (mem_slMinimizerSet_iff_eq_slStepOp.mp h0_mem).2, slObjective_zero zero_lt_one]
    simp only [u, l₀, V, quadCost_apply, hypPotential_apply]; norm_num
  · rw [discreteFPRes_apply]; have h1 := hμ.1 0 zero_lt_one 0
    change (μ 0 0 : Measure ℝ) (slMinimizerSet l₀ V 1 1 0 (fun _ ↦ 0) 0)ᶜ = 0 at h1
    rw [hmin_zero 0] at h1
    have hae : (fun α ↦ p1Basis 1 0 (charFoot 1 1 0 α)) =ᵐ[(μ 0 0 : Measure ℝ)] fun _ ↦ 1 := by
      have hμ0_ae : ∀ᵐ α ∂(μ 0 0 : Measure ℝ), α = 0 := by
        rwa [Filter.Eventually, MeasureTheory.mem_ae_iff]
      filter_upwards [hμ0_ae] with α hα; rw [hα, charFoot_zero, p1Basis_gridX_self]
    have hint_eq : (∫ α, p1Basis 1 0 (charFoot 1 1 0 α) ∂(μ 0 0 : Measure ℝ)) = 1 := by
      rw [integral_congr_ae hae, integral_const]; simp [Measure.real]
    rw [tsum_eq_single (0 : ℤ) fun n hn ↦ by simp [m, hn], hint_eq]; dsimp only [m]; norm_num
private theorem integrable_slObjective_of_compact_prob {l₀ V : ℝ → ℝ} {κ ρ h ϖk R_α : ℝ}
    {uNext : ℤ → ℝ} {μ : ProbabilityMeasure ℝ} (hl₀ : IsUniformlyConvexCost l₀ κ) (hρ : 0 < ρ)
    (hsupp : ((μ : Measure ℝ) (Set.Icc (-R_α) R_α)ᶜ) = 0) (i : ℤ) :
    Integrable (slObjective l₀ V ρ h ϖk uNext i) (μ : Measure ℝ) := by
  have hc := continuous_slObjective hl₀.continuous hρ V h ϖk uNext i
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-R_α) R_α)
    hc.continuousOn; refine Integrable.mono' (integrable_const M) hc.aestronglyMeasurable ?_
  rw [Filter.Eventually, MeasureTheory.mem_ae_iff]
  refine measure_mono_null (fun a (ha : ¬ ‖slObjective l₀ V ρ h ϖk uNext i a‖ ≤ M) ↦ ?_) hsupp
  by_contra hmem; exact ha (hM a (not_not.mp hmem))
private theorem measure_compl_other_minimizerSet_eq_zero_of_strong_on_pos
    {l₀ V Q : ℝ → ℝ} {κ ρ h L₁ L₂ : ℝ} {M₁ M₂ N : ℕ}
    {m₁ u₁ m₂ u₂ : ℕ → ℤ → ℝ} {ϖ₁ ϖ₂ : ℕ → ℝ} {μ₁ μ₂ : ℕ → ℤ → ProbabilityMeasure ℝ}
    (hl₀ : IsUniformlyConvexCost l₀ κ) (hρ : 0 < ρ) (hh : 0 < h)
    (hm₁ : IsCompactGridDensity M₁ N m₁) (hm₂ : IsCompactGridDensity M₂ N m₂)
    (hm_init : ∀ i : ℤ, m₁ 0 i = m₂ 0 i) (hu_term : ∀ i : ℤ, u₁ N i = u₂ N i)
    (hu₁_lip : ∀ k ≤ N, ∀ i j : ℤ, |u₁ k i - u₁ k j| ≤ L₁ * |gridX ρ i - gridX ρ j|)
    (hu₂_lip : ∀ k ≤ N, ∀ i j : ℤ, |u₂ k i - u₂ k j| ≤ L₂ * |gridX ρ i - gridX ρ j|)
    (hhj₁_nn : ∀ k < N, ∀ i : ℤ, 0 ≤ discreteHJRes l₀ V ρ h u₁ ϖ₁ μ₁ k i)
    (hhj₂_nn : ∀ k < N, ∀ i : ℤ, 0 ≤ discreteHJRes l₀ V ρ h u₂ ϖ₂ μ₂ k i)
    (hs₁ : IsDiscreteStrongMFGSolutionOnPos l₀ V Q ρ h N m₁ u₁ ϖ₁ μ₁)
    (hs₂ : IsDiscreteStrongMFGSolutionOnPos l₀ V Q ρ h N m₂ u₂ ϖ₂ μ₂)
    {k : ℕ} (hk : k < N) {i : ℤ} (hm1 : 0 < m₁ k i) :
    ((μ₁ k i : Measure ℝ) (slMinimizerSet l₀ V ρ h (ϖ₂ k) (u₂ (k + 1)) i)ᶜ) = 0 := by
  let M_x : ℕ := max M₁ M₂; let S_x : Finset ℤ := Finset.Icc (-(M_x : ℤ)) (M_x : ℤ)
  have hm₁' := isCompactGridDensity_mono hm₁ (le_max_left M₁ M₂)
  have hm₂' := isCompactGridDensity_mono hm₂ (le_max_right M₁ M₂)
  rw [isDiscreteStrongMFGSolutionOnPos_iff] at hs₁ hs₂
  rcases hs₁ with ⟨hμ₁, hhj₁, hfp₁, hbal₁⟩; rcases hs₂ with ⟨hμ₂, hhj₂, hfp₂, hbal₂⟩
  rcases hμ₁.2 with ⟨R₁, _, hsupp₁⟩; rcases hμ₂.2 with ⟨R₂, _, hsupp₂⟩
  have hsub_le : discreteMFGPairing l₀ V Q ρ h N m₂ u₂ ϖ₂ μ₂
        (fun r j ↦ m₂ r j - m₁ r j) (fun r j ↦ u₂ r j - u₁ r j) (fun r ↦ ϖ₂ r - ϖ₁ r) -
      discreteMFGPairing l₀ V Q ρ h N m₁ u₁ ϖ₁ μ₁
        (fun r j ↦ m₂ r j - m₁ r j) (fun r j ↦ u₂ r j - u₁ r j) (fun r ↦ ϖ₂ r - ϖ₁ r) ≤ 0 := by
    rw [discreteMFGPairing_def, discreteMFGPairing_def, ← mul_sub, ← Finset.sum_sub_distrib]
    refine mul_nonpos_of_nonneg_of_nonpos hh.le (Finset.sum_nonpos fun r hr ↦ ?_)
    have hrN := Finset.mem_range.mp hr; simp_rw [hfp₁ r hrN, hfp₂ r hrN, hbal₁ r hrN,
      hbal₂ r hrN, zero_mul, tsum_zero, mul_zero, add_zero]
    have hvan : ∀ (f : ℤ → ℝ), (∑' j : ℤ, f j * (m₂ r j - m₁ r j)) =
        ∑ j ∈ S_x, f j * (m₂ r j - m₁ r j) := fun f ↦ tsum_eq_sum fun j hj ↦ by
      rw [hm₁'.2 r hrN.le j (abs_gt_of_notMem_Icc hj),
        hm₂'.2 r hrN.le j (abs_gt_of_notMem_Icc hj), sub_self, mul_zero]
    rw [← mul_sub, hvan, hvan, ← Finset.sum_sub_distrib]
    refine mul_nonpos_of_nonneg_of_nonpos hρ.le (Finset.sum_nonpos fun j _ ↦ ?_)
    have h2 : discreteHJRes l₀ V ρ h u₂ ϖ₂ μ₂ r j * (m₂ r j - m₁ r j) ≤ 0 := by
      rcases eq_or_lt_of_le (hm₂'.1 r hrN.le j) with h0 | hp
      · rw [← h0, zero_sub, mul_neg]; exact neg_nonpos.mpr
          (mul_nonneg (hhj₂_nn r hrN j) (hm₁'.1 r hrN.le j))
      · rw [hhj₂ r hrN j hp, zero_mul]
    have h1 : 0 ≤ discreteHJRes l₀ V ρ h u₁ ϖ₁ μ₁ r j * (m₂ r j - m₁ r j) := by
      rcases eq_or_lt_of_le (hm₁'.1 r hrN.le j) with h0 | hp
      · rw [← h0, sub_zero]; exact mul_nonneg (hhj₁_nn r hrN j) (hm₂'.1 r hrN.le j)
      · rw [hhj₁ r hrN j hp, zero_mul]
    linarith
  have hsub_eq := discreteMFGPairing_sub_eq (Q := Q) hl₀ hρ hm₁' hm₂' hu₁_lip hu₂_lip hμ₁ hμ₂
  dsimp only at hsub_eq; have hbc : (∑ j ∈ S_x, ((m₁ N j - m₂ N j) * (u₁ N j - u₂ N j) -
      (m₁ 0 j - m₂ 0 j) * (u₁ 0 j - u₂ 0 j))) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hm_init j, hu_term j]; ring
  change _ = h * ρ * (∑ j ∈ S_x, _) + h * ∑ r ∈ Finset.range N, ρ * ∑ j ∈ S_x, _ at hsub_eq
  rw [hbc, mul_zero, zero_add] at hsub_eq
  have hint_ge : ∀ (ϖk L R : ℝ) (uNext : ℤ → ℝ) (μ : ProbabilityMeasure ℝ) (j : ℤ),
      (∀ i₁ i₂ : ℤ, |uNext i₁ - uNext i₂| ≤ L * |gridX ρ i₁ - gridX ρ i₂|) →
      ((μ : Measure ℝ) (Set.Icc (-R) R)ᶜ) = 0 → slStepOp l₀ V ρ h ϖk uNext j ≤
        ∫ α, slObjective l₀ V ρ h ϖk uNext j α ∂(μ : Measure ℝ) := fun ϖk L R uNext μ j hul hsp ↦
    let hbdd := (slStepOp_bddBelow_and_nonempty_of_gridLipschitz (V := V) (ϖk := ϖk) hl₀ hρ hh
      hul j).1
    by rw [show slStepOp l₀ V ρ h ϖk uNext j =
        ∫ _α, slStepOp l₀ V ρ h ϖk uNext j ∂(μ : Measure ℝ) by
        rw [integral_const]; simp [Measure.real]]
       exact integral_mono (integrable_const _)
         (integrable_slObjective_of_compact_prob hl₀ hρ hsp j) (slStepOp_le_slObjective hbdd)
  let F : ℕ → ℤ → ℝ := fun r j ↦
    m₁ r j * ((∫ α, slObjective l₀ V ρ h (ϖ₂ r) (u₂ (r + 1)) j α ∂(μ₁ r j : Measure ℝ)) -
      (∫ α, slObjective l₀ V ρ h (ϖ₂ r) (u₂ (r + 1)) j α ∂(μ₂ r j : Measure ℝ))) +
    m₂ r j * ((∫ α, slObjective l₀ V ρ h (ϖ₁ r) (u₁ (r + 1)) j α ∂(μ₂ r j : Measure ℝ)) -
      (∫ α, slObjective l₀ V ρ h (ϖ₁ r) (u₁ (r + 1)) j α ∂(μ₁ r j : Measure ℝ)))
  have hF_parts : ∀ r < N, ∀ j : ℤ,
      0 ≤ m₁ r j * ((∫ α, slObjective l₀ V ρ h (ϖ₂ r) (u₂ (r + 1)) j α ∂(μ₁ r j : Measure ℝ)) -
        slStepOp l₀ V ρ h (ϖ₂ r) (u₂ (r + 1)) j) ∧
      0 ≤ m₂ r j * ((∫ α, slObjective l₀ V ρ h (ϖ₁ r) (u₁ (r + 1)) j α ∂(μ₂ r j : Measure ℝ)) -
        slStepOp l₀ V ρ h (ϖ₁ r) (u₁ (r + 1)) j) ∧ 0 ≤ F r j := fun r hr j ↦ by
    have hp1 := mul_nonneg (hm₁'.1 r hr.le j) (sub_nonneg.mpr (hint_ge (ϖ₂ r) L₂ R₁ (u₂ (r + 1))
      (μ₁ r j) j (hu₂_lip (r + 1) (Nat.succ_le_of_lt hr)) (hsupp₁ r hr j)))
    have hp2 := mul_nonneg (hm₂'.1 r hr.le j) (sub_nonneg.mpr (hint_ge (ϖ₁ r) L₁ R₂ (u₁ (r + 1))
      (μ₂ r j) j (hu₁_lip (r + 1) (Nat.succ_le_of_lt hr)) (hsupp₂ r hr j)))
    refine ⟨hp1, hp2, ?_⟩; dsimp only [F]; rw [integral_slObjective_eq_slStepOp hμ₂ hr j,
      integral_slObjective_eq_slStepOp hμ₁ hr j]; exact add_nonneg hp1 hp2
  have hsum_zero : (∑ r ∈ Finset.range N, ρ * ∑ j ∈ S_x, F r j) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (hsub_eq ▸ hsub_le) hh)
      (Finset.sum_nonneg fun r hr ↦ mul_nonneg hρ.le
        (Finset.sum_nonneg fun j _ ↦ (hF_parts r (Finset.mem_range.mp hr) j).2.2))
  have hi_mem : i ∈ S_x := by by_contra hi; linarith [hm₁'.2 k hk.le i (abs_gt_of_notMem_Icc hi)]
  have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun r hr ↦ mul_nonneg hρ.le
    (Finset.sum_nonneg fun j _ ↦ (hF_parts r (Finset.mem_range.mp hr) j).2.2)).mp
    hsum_zero k (Finset.mem_range.mpr hk)
  have hF_ki : F k i = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    (hF_parts k hk j).2.2).mp ((mul_eq_zero.mp hk0).resolve_left hρ.ne') i hi_mem
  dsimp only [F] at hF_ki; rw [integral_slObjective_eq_slStepOp hμ₂ hk i,
    integral_slObjective_eq_slStepOp hμ₁ hk i] at hF_ki
  have hprod0 : m₁ k i * ((∫ α, slObjective l₀ V ρ h (ϖ₂ k) (u₂ (k + 1)) i α
      ∂(μ₁ k i : Measure ℝ)) - slStepOp l₀ V ρ h (ϖ₂ k) (u₂ (k + 1)) i) = 0 :=
    by linarith [(hF_parts k hk i).1, (hF_parts k hk i).2.1]
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_left hm1.ne')
  have hbdd := (slStepOp_bddBelow_and_nonempty_of_gridLipschitz (V := V) (ϖk := ϖ₂ k) hl₀ hρ hh
    (hu₂_lip (k + 1) (Nat.succ_le_of_lt hk)) i).1
  have hint := integrable_slObjective_of_compact_prob (V := V) (h := h) (ϖk := ϖ₂ k)
    (uNext := u₂ (k + 1)) hl₀ hρ (hsupp₁ k hk i) i
  have hdiff_zero : (∫ α, (slObjective l₀ V ρ h (ϖ₂ k) (u₂ (k + 1)) i α -
      slStepOp l₀ V ρ h (ϖ₂ k) (u₂ (k + 1)) i) ∂(μ₁ k i : Measure ℝ)) = 0 := by
    rw [integral_sub hint (integrable_const _), heq, integral_const]; simp [Measure.real]
  have hae := (integral_eq_zero_iff_of_nonneg (fun α ↦ sub_nonneg.mpr (slStepOp_le_slObjective
    hbdd α)) (hint.sub (integrable_const _))).mp hdiff_zero
  rw [Filter.EventuallyEq, MeasureTheory.ae_iff] at hae; refine measure_mono_null (fun α hα ↦ ?_)
    hae; exact fun hzero ↦ hα (mem_slMinimizerSet_iff_eq_slStepOp.mpr ⟨hbdd, sub_eq_zero.mp hzero⟩)
/-- **Proposition 7.5 (`\label{prop:uniqueness}`, Subsolution-Strong Form)**: for two triples
sharing boundary data that satisfy `IsDiscreteStrongMFGSolutionOnPos` and `0 ≤ discreteHJRes`,
their relaxed selections mutually minimize each other's HJB objective and their minimizer sets
intersect wherever density is positive. -/
theorem common_minimizers_of_strong_on_pos {l₀ V Q : ℝ → ℝ} {κ ρ h L₁ L₂ : ℝ} {M₁ M₂ N : ℕ}
    {m₁ u₁ m₂ u₂ : ℕ → ℤ → ℝ} {ϖ₁ ϖ₂ : ℕ → ℝ} {μ₁ μ₂ : ℕ → ℤ → ProbabilityMeasure ℝ}
    (hl₀ : IsUniformlyConvexCost l₀ κ) (hρ : 0 < ρ) (hh : 0 < h)
    (hm₁ : IsCompactGridDensity M₁ N m₁) (hm₂ : IsCompactGridDensity M₂ N m₂)
    (hm_init : ∀ i : ℤ, m₁ 0 i = m₂ 0 i) (hu_term : ∀ i : ℤ, u₁ N i = u₂ N i)
    (hu₁_lip : ∀ k ≤ N, ∀ i j : ℤ, |u₁ k i - u₁ k j| ≤ L₁ * |gridX ρ i - gridX ρ j|)
    (hu₂_lip : ∀ k ≤ N, ∀ i j : ℤ, |u₂ k i - u₂ k j| ≤ L₂ * |gridX ρ i - gridX ρ j|)
    (hhj₁_nn : ∀ k < N, ∀ i : ℤ, 0 ≤ discreteHJRes l₀ V ρ h u₁ ϖ₁ μ₁ k i)
    (hhj₂_nn : ∀ k < N, ∀ i : ℤ, 0 ≤ discreteHJRes l₀ V ρ h u₂ ϖ₂ μ₂ k i)
    (hs₁ : IsDiscreteStrongMFGSolutionOnPos l₀ V Q ρ h N m₁ u₁ ϖ₁ μ₁)
    (hs₂ : IsDiscreteStrongMFGSolutionOnPos l₀ V Q ρ h N m₂ u₂ ϖ₂ μ₂) : ∀ k < N, ∀ i : ℤ,
      (0 < m₁ k i → ((μ₁ k i : Measure ℝ) (slMinimizerSet l₀ V ρ h (ϖ₂ k) (u₂ (k + 1)) i)ᶜ) = 0) ∧
      (0 < m₂ k i → ((μ₂ k i : Measure ℝ) (slMinimizerSet l₀ V ρ h (ϖ₁ k) (u₁ (k + 1)) i)ᶜ) = 0) ∧
      (0 < m₁ k i ∨ 0 < m₂ k i → (slMinimizerSet l₀ V ρ h (ϖ₂ k) (u₂ (k + 1)) i ∩
        slMinimizerSet l₀ V ρ h (ϖ₁ k) (u₁ (k + 1)) i).Nonempty) := by
  intro k hk i
  have hne : ∀ (μ : ProbabilityMeasure ℝ) (A B : Set ℝ), ((μ : Measure ℝ) Aᶜ) = 0 →
      ((μ : Measure ℝ) Bᶜ) = 0 → (A ∩ B).Nonempty := fun μ A B hA hB ↦ by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have huniv : (Set.univ : Set ℝ) ⊆ Aᶜ ∪ Bᶜ := fun x _ ↦ by
      by_contra hnot; simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
      exact Set.notMem_empty x (hemp ▸ hnot)
    have hle := (measure_mono huniv).trans (measure_union_le (μ := (μ : Measure ℝ)) Aᶜ Bᶜ)
    rw [measure_univ, hA, hB, add_zero] at hle; exact one_ne_zero (le_antisymm hle zero_le_one)
  have h1 := fun (hm1 : 0 < m₁ k i) ↦
    measure_compl_other_minimizerSet_eq_zero_of_strong_on_pos hl₀ hρ hh hm₁ hm₂ hm_init hu_term
      hu₁_lip hu₂_lip hhj₁_nn hhj₂_nn hs₁ hs₂ hk hm1
  have h2 := fun (hm2 : 0 < m₂ k i) ↦
    measure_compl_other_minimizerSet_eq_zero_of_strong_on_pos hl₀ hρ hh hm₂ hm₁
      (fun j ↦ (hm_init j).symm) (fun j ↦ (hu_term j).symm) hu₂_lip hu₁_lip hhj₂_nn hhj₁_nn
      hs₂ hs₁ hk hm2
  refine ⟨h1, h2, fun hor ↦ ?_⟩; rcases hor with hm1_pos | hm2_pos
  · exact hne (μ₁ k i) _ _ (h1 hm1_pos) (hs₁.1.1 k hk i)
  · rw [Set.inter_comm]; exact hne (μ₂ k i) _ _ (h2 hm2_pos) (hs₂.1.1 k hk i)
/-- **Proposition 7.5 (`\label{prop:uniqueness}`, Everywhere-Strong Form)**: corollary of
`common_minimizers_of_strong_on_pos` for everywhere strong discrete MFG solutions. -/
theorem common_minimizers_of_strong {l₀ V Q : ℝ → ℝ} {κ ρ h L₁ L₂ : ℝ} {M₁ M₂ N : ℕ}
    {m₁ u₁ m₂ u₂ : ℕ → ℤ → ℝ} {ϖ₁ ϖ₂ : ℕ → ℝ} {μ₁ μ₂ : ℕ → ℤ → ProbabilityMeasure ℝ}
    (hl₀ : IsUniformlyConvexCost l₀ κ) (hρ : 0 < ρ) (hh : 0 < h)
    (hm₁ : IsCompactGridDensity M₁ N m₁) (hm₂ : IsCompactGridDensity M₂ N m₂)
    (hm_init : ∀ i : ℤ, m₁ 0 i = m₂ 0 i) (hu_term : ∀ i : ℤ, u₁ N i = u₂ N i)
    (hu₁_lip : ∀ k ≤ N, ∀ i j : ℤ, |u₁ k i - u₁ k j| ≤ L₁ * |gridX ρ i - gridX ρ j|)
    (hu₂_lip : ∀ k ≤ N, ∀ i j : ℤ, |u₂ k i - u₂ k j| ≤ L₂ * |gridX ρ i - gridX ρ j|)
    (hs₁ : IsDiscreteStrongMFGSolution l₀ V Q ρ h N m₁ u₁ ϖ₁ μ₁)
    (hs₂ : IsDiscreteStrongMFGSolution l₀ V Q ρ h N m₂ u₂ ϖ₂ μ₂) : ∀ k < N, ∀ i : ℤ,
      (0 < m₁ k i → ((μ₁ k i : Measure ℝ) (slMinimizerSet l₀ V ρ h (ϖ₂ k) (u₂ (k + 1)) i)ᶜ) = 0) ∧
      (0 < m₂ k i → ((μ₂ k i : Measure ℝ) (slMinimizerSet l₀ V ρ h (ϖ₁ k) (u₁ (k + 1)) i)ᶜ) = 0) ∧
      (0 < m₁ k i ∨ 0 < m₂ k i → (slMinimizerSet l₀ V ρ h (ϖ₂ k) (u₂ (k + 1)) i ∩
        slMinimizerSet l₀ V ρ h (ϖ₁ k) (u₁ (k + 1)) i).Nonempty) :=
  common_minimizers_of_strong_on_pos hl₀ hρ hh hm₁ hm₂ hm_init hu_term hu₁_lip hu₂_lip
    (fun k hk i ↦ by rw [hs₁.2.1 k hk i]) (fun k hk i ↦ by rw [hs₂.2.1 k hk i])
    hs₁.onPos hs₂.onPos
/-- **Proposition 7.5 (`\label{prop:uniqueness}`, Weak-Solution Form)**: for two discrete weak
solutions sharing `mBar` and `uBar` (with `V` Lipschitz on `gridX ρ`), there exist `μ₁ ∈ ℳ[u₁]`
and `μ₂ ∈ ℳ[u₂]` with mutually supported minimizers wherever `0 < m₁ k i ∨ 0 < m₂ k i`. -/
theorem common_minimizers_of_isDiscreteWeakMFGSolution
    {l₀ V Q mBar uBar : ℝ → ℝ} {κ ρ h Lv : ℝ} {M₁ M₂ N : ℕ}
    {m₁ u₁ m₂ u₂ : ℕ → ℤ → ℝ} {ϖ₁ ϖ₂ : ℕ → ℝ} (hl₀ : IsUniformlyConvexCost l₀ κ)
    (hV_lip : ∀ i j : ℤ, |V (gridX ρ i) - V (gridX ρ j)| ≤ Lv * |gridX ρ i - gridX ρ j|)
    (hw₁ : IsDiscreteWeakMFGSolution l₀ V Q mBar uBar ρ h M₁ N m₁ u₁ ϖ₁)
    (hw₂ : IsDiscreteWeakMFGSolution l₀ V Q mBar uBar ρ h M₂ N m₂ u₂ ϖ₂) :
    ∃ (μ₁ μ₂ : ℕ → ℤ → ProbabilityMeasure ℝ), IsRelaxedControlSelection l₀ V ρ h N u₁ ϖ₁ μ₁ ∧
      IsRelaxedControlSelection l₀ V ρ h N u₂ ϖ₂ μ₂ ∧ ∀ k < N, ∀ i : ℤ,
        (0 < m₁ k i → ((μ₁ k i : Measure ℝ)
          (slMinimizerSet l₀ V ρ h (ϖ₂ k) (u₂ (k + 1)) i)ᶜ) = 0) ∧
        (0 < m₂ k i → ((μ₂ k i : Measure ℝ)
          (slMinimizerSet l₀ V ρ h (ϖ₁ k) (u₁ (k + 1)) i)ᶜ) = 0) ∧
        (0 < m₁ k i ∨ 0 < m₂ k i → (slMinimizerSet l₀ V ρ h (ϖ₂ k) (u₂ (k + 1)) i ∩
          slMinimizerSet l₀ V ρ h (ϖ₁ k) (u₁ (k + 1)) i).Nonempty) := by
  obtain ⟨M₁', m₁', u₁', μ₁, hm₁', hm₁_eq, hu₁_eq, hu₁_0, hm₁_0, hu₁_N, hhj₁_nn, hs₁⟩ :=
    exists_repaired_strong_of_isDiscreteWeakMFGSolution hl₀ hw₁
  obtain ⟨M₂', m₂', u₂', μ₂, hm₂', hm₂_eq, hu₂_eq, hu₂_0, hm₂_0, hu₂_N, hhj₂_nn, hs₂⟩ :=
    exists_repaired_strong_of_isDiscreteWeakMFGSolution hl₀ hw₂
  rw [isDiscreteWeakMFGSolution_iff] at hw₁ hw₂
  rcases hw₁ with ⟨hρ, hh, _, _, _, ⟨L₁, hu₁_lip⟩, _⟩
  rcases hw₂ with ⟨_, _, _, _, _, ⟨L₂, hu₂_lip⟩, _⟩; rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨μ₁, μ₂, ⟨fun k hk ↦ (Nat.not_lt_zero k hk).elim, 0, le_rfl, fun k hk ↦
      (Nat.not_lt_zero k hk).elim⟩, ⟨fun k hk ↦ (Nat.not_lt_zero k hk).elim, 0, le_rfl,
      fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩, fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩
  have hrepaired_lip : ∀ (u u' : ℕ → ℤ → ℝ) (ϖ : ℕ → ℝ) (L : ℝ),
      (∀ k ≤ N, ∀ i j : ℤ, |u k i - u k j| ≤ L * |gridX ρ i - gridX ρ j|) →
      (∀ k, 0 < k → k ≤ N → ∀ i : ℤ, u' k i = u k i) →
      (∀ i : ℤ, u' 0 i = slStepOp l₀ V ρ h (ϖ 0) (u 1) i) →
      ∃ L' : ℝ, ∀ k ≤ N, ∀ i j : ℤ, |u' k i - u' k j| ≤ L' * |gridX ρ i - gridX ρ j| :=
    fun u u' ϖ L hul hu_e hu0 ↦ ⟨max L (L + h * Lv), fun k hk i j ↦ by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rw [hu0 i, hu0 j]; exact (slStepOp_gridLipschitz hl₀ hρ hh (hul 1 hN) hV_lip i j).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
      · rw [hu_e k hk_pos hk i, hu_e k hk_pos hk j]; exact (hul k hk i j).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))⟩
  obtain ⟨L₁', hu₁'_lip⟩ := hrepaired_lip u₁ u₁' ϖ₁ L₁ hu₁_lip hu₁_eq (hu₁_0 hN)
  obtain ⟨L₂', hu₂'_lip⟩ := hrepaired_lip u₂ u₂' ϖ₂ L₂ hu₂_lip hu₂_eq (hu₂_0 hN)
  have hcomm := common_minimizers_of_strong_on_pos hl₀ hρ hh hm₁' hm₂' (fun i ↦
    (hm₁_0 i).trans (hm₂_0 i).symm) (fun i ↦ (hu₁_N i).trans (hu₂_N i).symm) hu₁'_lip hu₂'_lip
    hhj₁_nn hhj₂_nn hs₁ hs₂
  have hμ_orig : ∀ (u u' : ℕ → ℤ → ℝ) (ϖ : ℕ → ℝ) (μ : ℕ → ℤ → ProbabilityMeasure ℝ),
      (∀ k, 0 < k → k ≤ N → ∀ i : ℤ, u' k i = u k i) →
      IsRelaxedControlSelection l₀ V ρ h N u' ϖ μ →
      IsRelaxedControlSelection l₀ V ρ h N u ϖ μ := fun u u' ϖ μ hue hsel ↦
    ⟨fun k hk i ↦ by have h1 := hsel.1 k hk i; rwa [show u' (k + 1) = u (k + 1) from funext
      (hue (k + 1) (Nat.succ_pos k) (Nat.succ_le_of_lt hk))] at h1, hsel.2⟩
  refine ⟨μ₁, μ₂, hμ_orig u₁ u₁' ϖ₁ μ₁ hu₁_eq hs₁.1, hμ_orig u₂ u₂' ϖ₂ μ₂ hu₂_eq hs₂.1,
    fun k hk i ↦ ?_⟩; have h1 := hcomm k hk i
  rwa [hm₁_eq k hk i, hm₂_eq k hk i, show u₁' (k + 1) = u₁ (k + 1) from funext (hu₁_eq (k + 1)
    (Nat.succ_pos k) (Nat.succ_le_of_lt hk)), show u₂' (k + 1) = u₂ (k + 1) from funext
    (hu₂_eq (k + 1) (Nat.succ_pos k) (Nat.succ_le_of_lt hk))] at h1
/-- Non-degenerate multi-step (`N = 2`) intended-domain witness instantiating
`IsDiscreteWeakMFGSolution`, Lemma 7.4, and Proposition 7.5 with `0 < m 1 i₁`. -/
theorem exists_multiStep_discreteWeakMFG_witness :
    ∃ (l₀ V uBar mBar Q : ℝ → ℝ) (κ ρ h : ℝ) (M_x N : ℕ)
      (m u : ℕ → ℤ → ℝ) (ϖ : ℕ → ℝ) (μ : ℕ → ℤ → ProbabilityMeasure ℝ) (i₁ : ℤ),
      1 < N ∧ V 0 ≠ V 1 ∧ Q 0 ≠ Q (gridT h 1) ∧ IsUniformlyConvexCost l₀ κ ∧ 0 < m 1 i₁ ∧
      IsDiscreteWeakMFGSolution l₀ V Q mBar uBar ρ h M_x N m u ϖ ∧
      IsDiscreteStrongMFGSolution l₀ V Q ρ h N m u ϖ μ ∧
      (slMinimizerSet l₀ V ρ h (ϖ 1) (u 2) i₁).Nonempty := by
  let mBar : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 0; let Q : ℝ → ℝ := fun t ↦ 1 + t
  have hLeg := relaxed_subdiff_sign_counterexample.1
  have hH := relaxed_subdiff_sign_counterexample.2.1
  have hData := relaxed_subdiff_sign_counterexample.2.2.1
  have hmBar_nn : ∀ x : ℝ, 0 ≤ mBar x := fun x ↦ by dsimp [mBar]; split_ifs <;> norm_num
  have hmBar_supp : ∀ x : ℝ, (1 : ℝ) < |x| → mBar x = 0 := fun x hx ↦ by
    simp [mBar, show x ≠ 0 from fun h0 ↦ by simp [h0] at hx; linarith]
  have hmBar_sum : Summable (fun i : ℤ ↦ mBar (gridX 1 i)) := by
    rw [show (fun i : ℤ ↦ mBar (gridX 1 i)) = fun i ↦ if i = 0 then (1 : ℝ) else 0 by
      ext i; simp [mBar, gridX_apply]]; exact summable_of_ne_finset_zero (s := {0}) fun i hi ↦ by
        simp [Finset.mem_singleton.not.mp hi]
  have hmBar_mass : (∑' i : ℤ, mBar (gridX 1 i) * 1) = 1 := by
    rw [show (fun i : ℤ ↦ mBar (gridX 1 i) * 1) = fun i ↦ if i = 0 then (1 : ℝ) else 0 by
      ext i; simp [mBar, gridX_apply], tsum_ite_eq]
  obtain ⟨m, u, α, ϖ, hsol, _, _, hm_mass⟩ :=
    exists_isDiscreteMFGSolution (Q := Q) (T := 2) (N := 2) hLeg hH hData
      zero_lt_one zero_lt_one (by decide) (by norm_num) hmBar_nn hmBar_sum hmBar_mass
  obtain ⟨M_x, hs, hw⟩ := hsol.isDiscreteWeakMFGSolution hLeg hData hmBar_nn hmBar_supp
  have hex_pos : ∃ i₁ : ℤ, 0 < m 1 i₁ := by
    by_contra hnone; push Not at hnone
    have h0 : ∀ i : ℤ, m 1 i = 0 := fun i ↦ le_antisymm (hnone i) ((hm_mass 1 (by decide)).1 i)
    have hm1 := (hm_mass 1 (by decide)).2
    simp only [h0, zero_mul, tsum_zero] at hm1; exact zero_ne_one hm1
  obtain ⟨i₁, hi₁⟩ := hex_pos
  refine ⟨quadCost, hypPotential, hypPotential, mBar, Q, 1, 1, 1, M_x, 2, m, u, ϖ,
    diracControlSelection α, i₁, by decide, hypPotential_nonconstant, ?_, hLeg.1, hi₁, hw, hs,
    ⟨α 1 i₁, hsol.2.2.2.2.2.2.1 1 (by decide) i₁⟩⟩; dsimp only [Q]; rw [gridT_apply]; norm_num
end Papers.arxiv_2403_02785
