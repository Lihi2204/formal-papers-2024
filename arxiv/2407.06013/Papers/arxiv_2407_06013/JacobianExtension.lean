module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michail Fasoulakis, Konstantinos Varsos,
   Apostolos Traganitis, "Revisit the Arimoto-Blahut algorithm: New Analysis with
   Approximation", arXiv:2407.06013 (v6), https://arxiv.org/abs/2407.06013v6. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2407_06013.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Smooth Extension and Explicit Jacobian of the Arimoto–Blahut Operator

Support-cardinality, local KL/`abError` linear dominance, smooth coordinate extension `TExt W`,
and explicit Fréchet derivative `jacobianLM W p_star` around a capacity-achieving input
distribution `p_star` (building toward Theorem 5 of Nakagawa et al. 2020 and Theorem 3 of
Arimoto 1972 in `main.tex:170-181`):

1. **Support cardinality & local KL/`abError` bounds**:
   `card_channelTypeISet_ge_two_of_nontrivial`, `support_subset_of_half`,
   `discreteKLDiv_le_two_mul_pmfL1Dist_of_half`, and `abError_le_two_mul_pmfL1Dist_of_half`.
2. **Smooth extension & explicit Jacobian**: `abReach`, `qExt`, `dExt`, `wExt`, `zExt`, `TExt`,
   `abExtDomain`, `isOpen_abExtDomain`, `contDiffOn_TExt`, `abAlpha`, `jacobianLM`,
   `hasFDerivAt_TExt`, and `fderiv_TExt_eq`.

## Source correspondence

In `main.tex`:
- Section `\label{sec:approximate Arimoto Blahut}` (`main.tex:163-185`): analytical machinery
  underlying Theorem `\ref{thm:Unique solution in interior}` and Theorem
  `\ref{thm:Nakagawa2020 m_II empty}`.

## Formalization notes

None in this module (see `Papers/arxiv_2407_06013/README.md`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2407_06013

/-! ### Support cardinality and local KL / error bounds -/

section SupportAndKLBounds

/-- If `X` is nontrivial, `p_star ∈ optimalInputSet W`, and `channelTypeIISet W p_star = ∅`,
then the Type-I support `{x : X | p_star x ≠ 0}` has at least two elements. -/
theorem card_channelTypeISet_ge_two_of_nontrivial {X Y : Type*} [Fintype X] [Fintype Y]
    [Nontrivial X] {W : DiscreteChannel X Y} {p_star : PMF X}
    (hp_opt : p_star ∈ optimalInputSet W) (hII : channelTypeIISet W p_star = ∅) :
    2 ≤ (Finset.univ.filter (fun x ↦ p_star x ≠ 0)).card := by
  set S : Finset X := Finset.univ.filter (fun x ↦ p_star x ≠ 0)
  have hS_ne : S.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have h0 : ∀ x : X, (p_star x).toReal = 0 := fun x ↦ by
      have hx : x ∉ S := h_empty ▸ Finset.notMem_empty x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx; simp [hx]
    have h1 := p_star.sum_toReal_eq_one; simp [h0] at h1
  by_contra hlt
  have hS_one : S.card = 1 :=
    le_antisymm (Nat.lt_succ_iff.1 (not_le.1 hlt)) (Finset.Nonempty.card_pos hS_ne)
  obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.1 hS_one
  have hp_zero : ∀ x : X, x ≠ x₀ → p_star x = 0 := fun x hx ↦ by
    have hmem : x ∉ S := by rw [hx₀, Finset.mem_singleton]; exact hx
    simpa [S] using hmem
  have hp_pure : p_star = PMF.pure x₀ := by
    ext x; by_cases hx : x = x₀
    · subst hx
      have hsum : (p_star x).toReal = 1 := by
        have h1 := p_star.sum_toReal_eq_one
        rw [Finset.sum_eq_single x (fun x' _ hx' ↦ by simp [hp_zero x' hx'])
          (fun hmem ↦ False.elim (hmem (Finset.mem_univ x)))] at h1
        exact h1
      simp [(ENNReal.toReal_eq_one_iff (p_star x)).1 hsum]
    · simp [hp_zero x hx, PMF.pure_apply, hx]
  have hcap0 : Real.log 2 * infoCapacity W = 0 := by
    rw [← (mem_optimalInputSet_iff.1 hp_opt), hp_pure, channelMutualInfo_pure, mul_zero]
  obtain ⟨x₁, hx₁⟩ := exists_ne x₀
  have hkl_nn : 0 ≤ discreteKLDiv (fun y ↦ (W x₁ y).toReal)
      (fun y ↦ (channelOutputPMF p_star W y).toReal) :=
    discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      (W x₁).sum_toReal_eq_one (channelOutputPMF p_star W).sum_toReal_eq_one fun y hy ↦ by
      by_cases hW : W x₁ y = 0
      · simp [hW]
      · linarith [toReal_channelOutputPMF_pos_of_mem_optimalInputSet hp_opt hW]
  have hkl_le : discreteKLDiv (fun y ↦ (W x₁ y).toReal)
      (fun y ↦ (channelOutputPMF p_star W y).toReal) ≤ 0 := by
    simpa [hcap0] using discreteKLDiv_row_le_mul_infoCapacity hp_opt x₁
  have hx₁_II : x₁ ∈ channelTypeIISet W p_star := by
    rw [mem_channelTypeIISet_iff, hcap0]; exact ⟨hp_zero x₁ hx₁, le_antisymm hkl_le hkl_nn⟩
  rw [hII] at hx₁_II; exact hx₁_II

/-- If `(p x).toReal ≥ (p_star x).toReal / 2` on `p_star.support`, then
`p_star.support ⊆ p.support`. -/
theorem support_subset_of_half {X : Type*} {p_star p : PMF X}
    (hhalf : ∀ x ∈ p_star.support, (p_star x).toReal / 2 ≤ (p x).toReal) :
    p_star.support ⊆ p.support := fun x hx ↦ by
  have hpos : 0 < (p_star x).toReal :=
    ENNReal.toReal_pos ((p_star.mem_support_iff x).1 hx) (p_star.apply_ne_top x)
  have hp_pos : 0 < (p x).toReal := lt_of_lt_of_le (half_pos hpos) (hhalf x hx)
  exact (p.mem_support_iff x).2 fun hp0 ↦ by simp [hp0] at hp_pos

/-- Local linear KL bound: if `(p x).toReal ≥ (p_star x).toReal / 2` on `p_star.support`,
then `discreteKLDiv p_star p ≤ 2 * pmfL1Dist p p_star`. -/
theorem discreteKLDiv_le_two_mul_pmfL1Dist_of_half {X : Type*} [Fintype X] {p_star p : PMF X}
    (hhalf : ∀ x ∈ p_star.support, (p_star x).toReal / 2 ≤ (p x).toReal) :
    discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (p x).toReal) ≤
      2 * pmfL1Dist p p_star := by
  rw [discreteKLDiv_def, pmfL1Dist_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : p_star x = 0
  · simp [hx]
  · simp only [hx, ENNReal.toReal_eq_zero_iff, p_star.apply_ne_top x, or_false, ↓reduceIte]
    have ha_pos : 0 < (p_star x).toReal := ENNReal.toReal_pos hx (p_star.apply_ne_top x)
    have hb_pos : 0 < (p x).toReal :=
      lt_of_lt_of_le (half_pos ha_pos) (hhalf x ((p_star.mem_support_iff x).2 hx))
    have hmul : (p_star x).toReal * Real.log ((p_star x).toReal / (p x).toReal) ≤
        ((p_star x).toReal / (p x).toReal) * ((p_star x).toReal - (p x).toReal) := by
      have hid : (p_star x).toReal * ((p_star x).toReal / (p x).toReal - 1) =
          ((p_star x).toReal / (p x).toReal) * ((p_star x).toReal - (p x).toReal) := by
        field_simp [hb_pos.ne']
      exact (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos))
        ha_pos.le).trans_eq hid
    have hratio : (p_star x).toReal / (p x).toReal ≤ 2 :=
      (div_le_iff₀ hb_pos).2 (by linarith [hhalf x ((p_star.mem_support_iff x).2 hx)])
    rcases le_total ((p_star x).toReal - (p x).toReal) 0 with hneg | hpos
    · exact hmul.trans ((mul_nonpos_of_nonneg_of_nonpos (div_pos ha_pos hb_pos).le hneg).trans
        (by positivity))
    · calc (p_star x).toReal * Real.log ((p_star x).toReal / (p x).toReal)
          ≤ ((p_star x).toReal / (p x).toReal) * ((p_star x).toReal - (p x).toReal) := hmul
        _ ≤ 2 * ((p_star x).toReal - (p x).toReal) := mul_le_mul_of_nonneg_right hratio hpos
        _ ≤ 2 * |(p x).toReal - (p_star x).toReal| := by
            rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)

/-- Local linear `abError` bound: if `p_star ∈ optimalInputSet W` and
`(p x).toReal ≥ (p_star x).toReal / 2` on `p_star.support`, then
`abError W p ≤ 2 * pmfL1Dist p p_star`. -/
theorem abError_le_two_mul_pmfL1Dist_of_half {X Y : Type*} [Fintype X] [Fintype Y]
    {W : DiscreteChannel X Y} {p_star p : PMF X} (hp_opt : p_star ∈ optimalInputSet W)
    (hhalf : ∀ x ∈ p_star.support, (p_star x).toReal / 2 ≤ (p x).toReal) :
    abError W p ≤ 2 * pmfL1Dist p p_star := by
  rw [abError_def]
  exact (arimotoBlahutGap_le_discreteKLDiv hp_opt (support_subset_of_half hhalf)).trans
    (discreteKLDiv_le_two_mul_pmfL1Dist_of_half hhalf)

end SupportAndKLBounds

/-! ### Smooth extension of the Arimoto–Blahut operator and explicit Jacobian -/

section SmoothExtensionAndJacobian

/-- Reachable output symbols `{y : Y | ∃ x : X, W x y ≠ 0}` of `W`. -/
def abReach {X Y : Type*} (W : DiscreteChannel X Y) : Set Y := {y : Y | ∃ x : X, W x y ≠ 0}

/-- Definitional unfolding of `abReach`. -/
lemma abReach_def {X Y : Type*} (W : DiscreteChannel X Y) :
    abReach W = {y : Y | ∃ x : X, W x y ≠ 0} := by rfl

/-- Membership characterization for `abReach`. -/
@[simp, grind =]
theorem mem_abReach_iff {X Y : Type*} {W : DiscreteChannel X Y} {y : Y} :
    y ∈ abReach W ↔ ∃ x : X, W x y ≠ 0 := by exact Iff.rfl

/-- Linear output-weight extension `qExt W v y = ∑ x, v x * (W x y).toReal`. -/
def qExt {X Y : Type*} [Fintype X] (W : DiscreteChannel X Y) (v : X → ℝ) (y : Y) : ℝ :=
  ∑ x : X, v x * (W x y).toReal

/-- Definitional unfolding of `qExt`. -/
lemma qExt_def {X Y : Type*} [Fintype X] (W : DiscreteChannel X Y) (v : X → ℝ) (y : Y) :
    qExt W v y = ∑ x : X, v x * (W x y).toReal := by rfl

/-- Evaluation of `qExt` on `(fun x ↦ (p x).toReal)`. -/
theorem qExt_toReal_pmf {X Y : Type*} [Fintype X] (W : DiscreteChannel X Y) (p : PMF X) (y : Y) :
    qExt W (fun x ↦ (p x).toReal) y = (channelOutputPMF p W y).toReal := by
  rw [qExt_def, toReal_channelOutputPMF_apply]

/-- Smooth extension of row KL divergences `dExt W v x`. -/
def dExt {X Y : Type*} [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) (v : X → ℝ) (x : X) :
    ℝ :=
  ∑ y : Y, if W x y = 0 then 0 else (W x y).toReal * Real.log ((W x y).toReal / qExt W v y)

/-- Definitional unfolding of `dExt`. -/
lemma dExt_def {X Y : Type*} [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) (v : X → ℝ)
    (x : X) :
    dExt W v x =
      ∑ y : Y, if W x y = 0 then 0 else
        (W x y).toReal * Real.log ((W x y).toReal / qExt W v y) := by rfl

/-- Evaluation of `dExt` on `(fun x ↦ (p x).toReal)`. -/
theorem dExt_toReal_pmf {X Y : Type*} [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (p : PMF X) (x : X) :
    dExt W (fun x' ↦ (p x').toReal) x =
      discreteKLDiv (fun y ↦ (W x y).toReal) (fun y ↦ (channelOutputPMF p W y).toReal) := by
  rw [dExt_def, discreteKLDiv_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hiff : (W x y).toReal = 0 ↔ W x y = 0 := by
    rw [ENNReal.toReal_eq_zero_iff]; exact or_iff_left ((W x).apply_ne_top y)
  simp only [hiff, qExt_toReal_pmf]

/-- Smooth extension of unnormalized weights `wExt W v x = v x * exp (dExt W v x)`. -/
def wExt {X Y : Type*} [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) (v : X → ℝ) (x : X) :
    ℝ :=
  v x * Real.exp (dExt W v x)

/-- Definitional unfolding of `wExt`. -/
lemma wExt_def {X Y : Type*} [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) (v : X → ℝ)
    (x : X) : wExt W v x = v x * Real.exp (dExt W v x) := by rfl

/-- Evaluation of `wExt` on `(fun x ↦ (p x).toReal)`. -/
theorem wExt_toReal_pmf {X Y : Type*} [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (p : PMF X) (x : X) :
    wExt W (fun x' ↦ (p x').toReal) x = arimotoBlahutWeight W p x := by
  rw [wExt_def, dExt_toReal_pmf, arimotoBlahutWeight_def]

/-- Smooth extension of normalizing sum `zExt W v = ∑ x, wExt W v x`. -/
def zExt {X Y : Type*} [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) (v : X → ℝ) : ℝ :=
  ∑ x : X, wExt W v x

/-- Definitional unfolding of `zExt`. -/
lemma zExt_def {X Y : Type*} [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) (v : X → ℝ) :
    zExt W v = ∑ x : X, wExt W v x := by rfl

/-- Evaluation of `zExt` on `(fun x ↦ (p x).toReal)`. -/
theorem zExt_toReal_pmf {X Y : Type*} [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (p : PMF X) :
    zExt W (fun x' ↦ (p x').toReal) = ∑ x : X, arimotoBlahutWeight W p x := by
  simp_rw [zExt_def, wExt_toReal_pmf]

/-- Smooth extension `TExt W v x = wExt W v x / zExt W v` of `arimotoBlahutStep W`. -/
def TExt {X Y : Type*} [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) (v : X → ℝ) (x : X) :
    ℝ :=
  wExt W v x / zExt W v

/-- Definitional unfolding of `TExt`. -/
lemma TExt_def {X Y : Type*} [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) (v : X → ℝ)
    (x : X) : TExt W v x = wExt W v x / zExt W v := by rfl

/-- Open domain `abExtDomain W` on which `TExt W` is `C¹`. -/
def abExtDomain {X Y : Type*} [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) : Set (X → ℝ) :=
  {v : X → ℝ | (∀ y ∈ abReach W, 0 < qExt W v y) ∧ 0 < zExt W v}

/-- Definitional unfolding of `abExtDomain`. -/
lemma abExtDomain_def {X Y : Type*} [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) :
    abExtDomain W = {v : X → ℝ | (∀ y ∈ abReach W, 0 < qExt W v y) ∧ 0 < zExt W v} := by rfl

/-- Membership characterization for `abExtDomain`. -/
@[simp, grind =]
theorem mem_abExtDomain_iff {X Y : Type*} [Fintype X] [Fintype Y] {W : DiscreteChannel X Y}
    {v : X → ℝ} :
    v ∈ abExtDomain W ↔ (∀ y ∈ abReach W, 0 < qExt W v y) ∧ 0 < zExt W v := by exact Iff.rfl

/-- Any capacity-achieving input `p_star` lies in `abExtDomain W`. -/
theorem toReal_mem_abExtDomain_of_mem_optimalInputSet {X Y : Type*} [Fintype X] [Fintype Y]
    {W : DiscreteChannel X Y} {p_star : PMF X} (hp_opt : p_star ∈ optimalInputSet W) :
    (fun x ↦ (p_star x).toReal) ∈ abExtDomain W := by
  rw [mem_abExtDomain_iff]
  refine ⟨fun y hy ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := mem_abReach_iff.1 hy
    rw [qExt_toReal_pmf]
    exact toReal_channelOutputPMF_pos_of_mem_optimalInputSet hp_opt hx
  · rw [zExt_toReal_pmf]; exact sum_arimotoBlahutWeight_pos W p_star

/-- Agreement of `TExt W` with `arimotoBlahutStep W` on `PMF`s. -/
theorem TExt_toReal_eq {X Y : Type*} [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (p : PMF X) :
    TExt W (fun x ↦ (p x).toReal) = fun x ↦ (arimotoBlahutStep W p x).toReal := by
  ext x; rw [TExt_def, wExt_toReal_pmf, zExt_toReal_pmf, toReal_arimotoBlahutStep_apply]

/-- Fixed-point property of `TExt W` at `p_star ∈ optimalInputSet W`. -/
theorem TExt_toReal_fixed {X Y : Type*} [Fintype X] [Fintype Y] {W : DiscreteChannel X Y}
    {p_star : PMF X} (hp_opt : p_star ∈ optimalInputSet W) :
    TExt W (fun x ↦ (p_star x).toReal) = fun x ↦ (p_star x).toReal := by
  rw [TExt_toReal_eq, arimotoBlahutStep_eq_self_of_mem_optimalInputSet hp_opt]

/-- Simplex sum preservation `∑ x, TExt W v x = 1` on `abExtDomain W`. -/
theorem sum_TExt_eq_one {X Y : Type*} [Fintype X] [Fintype Y] {W : DiscreteChannel X Y}
    {v : X → ℝ} (hv : v ∈ abExtDomain W) :
    ∑ x : X, TExt W v x = 1 := by
  have hz : 0 < zExt W v := (mem_abExtDomain_iff.1 hv).2
  simp_rw [TExt_def, ← Finset.sum_div, ← zExt_def, div_self hz.ne']

private def qLin {X Y : Type*} [Fintype X] (W : DiscreteChannel X Y) (y : Y) :
    (X → ℝ) →L[ℝ] ℝ :=
  ∑ x : X, (W x y).toReal • ContinuousLinearMap.proj x

private lemma qLin_apply {X Y : Type*} [Fintype X] (W : DiscreteChannel X Y) (y : Y)
    (v : X → ℝ) : qLin W y v = qExt W v y := by simp [qLin, qExt_def, mul_comm]

private lemma hasFDerivAt_qExt {X Y : Type*} [Fintype X] (W : DiscreteChannel X Y) (y : Y)
    (v : X → ℝ) : HasFDerivAt (fun w ↦ qExt W w y) (qLin W y) v := by
  have heq : (fun w ↦ qExt W w y) = qLin W y := funext fun w ↦ (qLin_apply W y w).symm
  rw [heq]; exact (qLin W y).hasFDerivAt

private def qPosDomain {X Y : Type*} [Fintype X] (W : DiscreteChannel X Y) : Set (X → ℝ) :=
  {v : X → ℝ | ∀ y ∈ abReach W, 0 < qExt W v y}

private lemma isOpen_qPosDomain {X Y : Type*} [Fintype X] [Finite Y] (W : DiscreteChannel X Y) :
    IsOpen (qPosDomain W) := by
  have heq : qPosDomain W = ⋂ y ∈ abReach W, (qLin W y) ⁻¹' Set.Ioi 0 := by
    ext v; simp [qPosDomain, qLin_apply]
  rw [heq]
  exact Set.Finite.isOpen_biInter (Set.toFinite _) fun y _ ↦
    isOpen_Ioi.preimage (qLin W y).continuous

private lemma dExt_contDiffAt {X Y : Type*} [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    {v₀ : X → ℝ} (hv₀ : v₀ ∈ qPosDomain W) (x : X) :
    ContDiffAt ℝ 1 (fun v ↦ dExt W v x) v₀ := by
  have heq : (fun v ↦ dExt W v x) = fun v ↦ ∑ y : Y, if W x y = 0 then (0 : ℝ) else
      (W x y).toReal * Real.log ((W x y).toReal / qExt W v y) := funext fun v ↦ dExt_def W v x
  rw [heq]
  refine ContDiffAt.sum fun y _ ↦ ?_
  by_cases hW : W x y = 0
  · simp only [hW, ↓reduceIte]; exact contDiffAt_const
  · simp only [hW, ↓reduceIte]
    have hq_pos : 0 < qExt W v₀ y := hv₀ y (mem_abReach_iff.2 ⟨x, hW⟩)
    have hw_pos : 0 < (W x y).toReal := ENNReal.toReal_pos hW ((W x).apply_ne_top y)
    have hq_cd : ContDiffAt ℝ 1 (fun v ↦ qExt W v y) v₀ := by
      have hql : (fun v ↦ qExt W v y) = qLin W y := funext fun w ↦ (qLin_apply W y w).symm
      rw [hql]; exact (qLin W y).contDiff.contDiffAt
    have hdiv_cd : ContDiffAt ℝ 1 (fun v ↦ (W x y).toReal / qExt W v y) v₀ :=
      contDiffAt_const.div hq_cd hq_pos.ne'
    have hlog : ContDiffAt ℝ 1 Real.log ((W x y).toReal / qExt W v₀ y) :=
      Real.contDiffAt_log.mpr (div_pos hw_pos hq_pos).ne'
    have hcomp : ContDiffAt ℝ 1 (fun v ↦ Real.log ((W x y).toReal / qExt W v y)) v₀ := by
      simpa [Function.comp_def] using hlog.comp v₀ hdiv_cd
    exact contDiffAt_const.mul hcomp

private lemma wExt_contDiffAt {X Y : Type*} [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    {v₀ : X → ℝ} (hv₀ : v₀ ∈ qPosDomain W) (x : X) :
    ContDiffAt ℝ 1 (fun v ↦ wExt W v x) v₀ := by
  have heq : (fun v ↦ wExt W v x) = fun v ↦ v x * Real.exp (dExt W v x) :=
    funext fun v ↦ wExt_def W v x
  rw [heq]
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) x).contDiff.contDiffAt).mul
    (dExt_contDiffAt W hv₀ x).exp

private lemma zExt_contDiffAt {X Y : Type*} [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    {v₀ : X → ℝ} (hv₀ : v₀ ∈ qPosDomain W) : ContDiffAt ℝ 1 (zExt W) v₀ := by
  have heq : zExt W = fun v ↦ ∑ x : X, wExt W v x := funext fun v ↦ zExt_def W v
  rw [heq]; exact ContDiffAt.sum fun x _ ↦ wExt_contDiffAt W hv₀ x

/-- `abExtDomain W` is open in `X → ℝ`. -/
theorem isOpen_abExtDomain {X Y : Type*} [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) :
    IsOpen (abExtDomain W) := by
  rw [isOpen_iff_mem_nhds]; intro v₀ hv₀; rw [mem_abExtDomain_iff] at hv₀
  exact Filter.mem_of_superset (Filter.inter_mem ((isOpen_qPosDomain W).mem_nhds hv₀.1)
    (((zExt_contDiffAt W hv₀.1).continuousAt).eventually (isOpen_Ioi.mem_nhds hv₀.2)))
    fun v ⟨h1, h2⟩ ↦ ⟨h1, h2⟩

/-- `TExt W` is `C¹` on `abExtDomain W`. -/
theorem contDiffOn_TExt {X Y : Type*} [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) :
    ContDiffOn ℝ 1 (TExt W) (abExtDomain W) := by
  intro v₀ hv₀; have hv₀' := mem_abExtDomain_iff.1 hv₀
  have hpi : ContDiffAt ℝ 1 (TExt W) v₀ := by
    rw [contDiffAt_pi]; intro x
    have heq : (fun v ↦ TExt W v x) = (fun v ↦ wExt W v x) / zExt W :=
      funext fun v ↦ TExt_def W v x
    rw [heq]; exact (wExt_contDiffAt W hv₀'.1 x).div (zExt_contDiffAt W hv₀'.1) hv₀'.2.ne'
  exact hpi.contDiffWithinAt

/-- Diagonal multiplier `α x = exp(D_KL(W x ‖ p_star W)) / Z*` at `p_star`. -/
def abAlpha {X Y : Type*} [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) (p_star : PMF X)
    (x : X) : ℝ :=
  Real.exp (dExt W (fun x' ↦ (p_star x').toReal) x) / zExt W (fun x' ↦ (p_star x').toReal)

/-- Definitional unfolding of `abAlpha`. -/
lemma abAlpha_def {X Y : Type*} [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (p_star : PMF X) (x : X) :
    abAlpha W p_star x =
      Real.exp (dExt W (fun x' ↦ (p_star x').toReal) x) /
        zExt W (fun x' ↦ (p_star x').toReal) := by rfl

/-- Strict positivity `0 < abAlpha W p_star x`. -/
theorem abAlpha_pos {X Y : Type*} [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (p_star : PMF X) (x : X) : 0 < abAlpha W p_star x := by
  rw [abAlpha_def, zExt_toReal_pmf]
  exact div_pos (Real.exp_pos _) (sum_arimotoBlahutWeight_pos W p_star)

/-- On Type-I symbols (`p_star x ≠ 0`), `abAlpha W p_star x = 1`. -/
theorem abAlpha_eq_one_of_ne_zero {X Y : Type*} [Fintype X] [Fintype Y]
    {W : DiscreteChannel X Y} {p_star : PMF X} (hp_opt : p_star ∈ optimalInputSet W)
    {x : X} (hx : p_star x ≠ 0) : abAlpha W p_star x = 1 := by
  rw [abAlpha_def, dExt_toReal_pmf, zExt_toReal_pmf,
    discreteKLDiv_row_eq_mul_infoCapacity_of_ne_zero hp_opt hx,
    sum_arimotoBlahutWeight_eq_of_mem_optimalInputSet hp_opt, div_self (Real.exp_pos _).ne']

/-- On inactive symbols (`p_star x = 0`) when `channelTypeIISet W p_star = ∅`,
`abAlpha W p_star x < 1`. -/
theorem abAlpha_lt_one_of_typeII_empty {X Y : Type*} [Fintype X] [Fintype Y]
    {W : DiscreteChannel X Y} {p_star : PMF X} (hp_opt : p_star ∈ optimalInputSet W)
    (hII : channelTypeIISet W p_star = ∅) {x : X} (hx : p_star x = 0) :
    abAlpha W p_star x < 1 := by
  have hx_III : x ∈ channelTypeIIISet W p_star := by
    rcases mem_channelTypeI_or_typeII_or_typeIII hp_opt x with h | h | h
    · exact False.elim ((mem_channelTypeISet_iff.1 h) hx)
    · rw [hII] at h; exact False.elim h
    · exact h
  rw [abAlpha_def, dExt_toReal_pmf, zExt_toReal_pmf,
    sum_arimotoBlahutWeight_eq_of_mem_optimalInputSet hp_opt,
    div_lt_one (Real.exp_pos _), Real.exp_lt_exp]
  exact (mem_channelTypeIIISet_iff.1 hx_III).2

/-- Explicit Fréchet derivative `jacobianLM W p_star` of `TExt W` at `v_star`. -/
def jacobianLM {X Y : Type*} [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) (p_star : PMF X) :
    (X → ℝ) →L[ℝ] (X → ℝ) :=
  { toFun := fun h x ↦
      abAlpha W p_star x * h x -
        (p_star x).toReal *
          ((∑ y : Y, if ∀ x' : X, W x' y = 0 then 0 else
            ((W x y).toReal / (channelOutputPMF p_star W y).toReal) * qExt W h y) +
            (∑ x' : X, abAlpha W p_star x' * h x') - ∑ x' : X, h x')
    map_add' := fun h₁ h₂ ↦ by
      ext x
      have hq : ∀ y, qExt W (h₁ + h₂) y = qExt W h₁ y + qExt W h₂ y := fun y ↦ by
        simp [qExt_def, add_mul, Finset.sum_add_distrib]
      have hs1 : (∑ y : Y, if ∀ x' : X, W x' y = 0 then (0 : ℝ) else
          ((W x y).toReal / (channelOutputPMF p_star W y).toReal) * qExt W (h₁ + h₂) y) =
          (∑ y : Y, if ∀ x' : X, W x' y = 0 then 0 else
            ((W x y).toReal / (channelOutputPMF p_star W y).toReal) * qExt W h₁ y) +
          ∑ y : Y, if ∀ x' : X, W x' y = 0 then 0 else
            ((W x y).toReal / (channelOutputPMF p_star W y).toReal) * qExt W h₂ y := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ ↦ by rw [hq y]; split_ifs <;> ring
      have hs2 : (∑ x' : X, abAlpha W p_star x' * (h₁ + h₂) x') =
          (∑ x' : X, abAlpha W p_star x' * h₁ x') +
            ∑ x' : X, abAlpha W p_star x' * h₂ x' := by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [hs1, hs2]; simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
    map_smul' := fun c h ↦ by
      ext x
      have hq : ∀ y, qExt W (c • h) y = c * qExt W h y := fun y ↦ by
        simp [qExt_def, mul_assoc, Finset.mul_sum]
      have hs1 : (∑ y : Y, if ∀ x' : X, W x' y = 0 then (0 : ℝ) else
          ((W x y).toReal / (channelOutputPMF p_star W y).toReal) * qExt W (c • h) y) =
          c * ∑ y : Y, if ∀ x' : X, W x' y = 0 then 0 else
            ((W x y).toReal / (channelOutputPMF p_star W y).toReal) * qExt W h y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by rw [hq y]; split_ifs <;> ring
      have hs2 : (∑ x' : X, abAlpha W p_star x' * (c • h) x') =
          c * ∑ x' : X, abAlpha W p_star x' * h x' := by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x' _ ↦ by ring
      have hs3 : (∑ x' : X, (c • h) x') = c * ∑ x' : X, h x' := by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [hs1, hs2, hs3]; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
    cont := by
      rw [continuous_pi_iff]; intro x
      have hc_q : ∀ y, Continuous (fun h : X → ℝ ↦ qExt W h y) := fun y ↦ by
        have hql : (fun h : X → ℝ ↦ qExt W h y) = qLin W y :=
          funext fun w ↦ (qLin_apply W y w).symm
        rw [hql]; exact (qLin W y).continuous
      have hc_y : ∀ y, Continuous (fun a : X → ℝ ↦
          if ∀ x' : X, W x' y = 0 then (0 : ℝ) else
            ((W x y).toReal / (channelOutputPMF p_star W y).toReal) * qExt W a y) := fun y ↦ by
        split_ifs <;> [exact continuous_const; exact continuous_const.mul (hc_q y)]
      fun_prop }

/-- Coordinatewise evaluation of `jacobianLM`. -/
lemma jacobianLM_apply {X Y : Type*} [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (p_star : PMF X) (h : X → ℝ) (x : X) :
    jacobianLM W p_star h x =
      abAlpha W p_star x * h x -
        (p_star x).toReal *
          ((∑ y : Y, if ∀ x' : X, W x' y = 0 then 0 else
            ((W x y).toReal / (channelOutputPMF p_star W y).toReal) * qExt W h y) +
            (∑ x' : X, abAlpha W p_star x' * h x') - ∑ x' : X, h x') := by rfl

/-- Evaluation of `jacobianLM` on an inactive symbol (`p_star x = 0`). -/
theorem jacobianLM_apply_zero {X Y : Type*} [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (p_star : PMF X) (h : X → ℝ) {x : X} (hx : p_star x = 0) :
    jacobianLM W p_star h x = abAlpha W p_star x * h x := by
  simp [jacobianLM_apply, hx]

/-- Evaluation of `jacobianLM` on an active symbol (`p_star x ≠ 0`) for tangent vectors
`∑ x', h x' = 0`. -/
theorem jacobianLM_apply_ne_zero {X Y : Type*} [Fintype X] [Fintype Y] {W : DiscreteChannel X Y}
    {p_star : PMF X} (hp_opt : p_star ∈ optimalInputSet W) {h : X → ℝ}
    (hh : ∑ x' : X, h x' = 0) {x : X} (hx : p_star x ≠ 0) :
    jacobianLM W p_star h x =
      h x - (p_star x).toReal *
        ((∑ y : Y, if ∀ x' : X, W x' y = 0 then 0 else
          ((W x y).toReal / (channelOutputPMF p_star W y).toReal) * qExt W h y) +
          ∑ x' : X, abAlpha W p_star x' * h x') := by
  rw [jacobianLM_apply, abAlpha_eq_one_of_ne_zero hp_opt hx, one_mul, hh, sub_zero]

/-- Reversibility identity `∑ x, p_star x * (W x y / q*(y)) * qExt W h y = qExt W h y`. -/
theorem sum_p_mul_div_q {X Y : Type*} [Fintype X] [Fintype Y] {W : DiscreteChannel X Y}
    {p_star : PMF X} (hp_opt : p_star ∈ optimalInputSet W) (h : X → ℝ) (y : Y) :
    (∑ x : X, (p_star x).toReal *
      (if ∀ x' : X, W x' y = 0 then (0 : ℝ) else
        ((W x y).toReal / (channelOutputPMF p_star W y).toReal) * qExt W h y)) =
      qExt W h y := by
  by_cases hy : ∀ x' : X, W x' y = 0
  · simp [hy, qExt_def]
  · simp only [hy, ↓reduceIte]; push Not at hy; obtain ⟨x₀, hx₀⟩ := hy
    have hq_pos := toReal_channelOutputPMF_pos_of_mem_optimalInputSet hp_opt hx₀
    have hsum_p := qExt_toReal_pmf W p_star y; rw [qExt_def] at hsum_p
    calc ∑ x : X, (p_star x).toReal *
          (((W x y).toReal / (channelOutputPMF p_star W y).toReal) * qExt W h y)
        = ((∑ x : X, (p_star x).toReal * (W x y).toReal) /
            (channelOutputPMF p_star W y).toReal) * qExt W h y := by
          rw [Finset.sum_div, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ = qExt W h y := by rw [hsum_p, div_self hq_pos.ne', one_mul]

private lemma hasFDerivAt_dExt {X Y : Type*} [Fintype X] [Fintype Y]
    {W : DiscreteChannel X Y} {p_star : PMF X} (hp_opt : p_star ∈ optimalInputSet W) (x : X) :
    HasFDerivAt (fun v ↦ dExt W v x)
      (∑ y : Y, if ∀ x' : X, W x' y = 0 then (0 : (X → ℝ) →L[ℝ] ℝ) else
        -(((W x y).toReal / (channelOutputPMF p_star W y).toReal) • qLin W y))
      (fun x' ↦ (p_star x').toReal) := by
  set v_star : X → ℝ := fun x' ↦ (p_star x').toReal
  have hv_mem : v_star ∈ qPosDomain W :=
    (mem_abExtDomain_iff.1 (toReal_mem_abExtDomain_of_mem_optimalInputSet hp_opt)).1
  have heq_d : (fun v ↦ dExt W v x) = fun v ↦ ∑ y : Y,
      if W x y = 0 then (0 : ℝ) else (W x y).toReal * Real.log ((W x y).toReal / qExt W v y) :=
    funext fun v ↦ dExt_def W v x
  rw [heq_d]; refine HasFDerivAt.fun_sum fun y _ ↦ ?_
  by_cases hy_all : ∀ x' : X, W x' y = 0
  · simp only [hy_all, implies_true, ↓reduceIte]; exact hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) v_star
  · simp only [hy_all, ↓reduceIte]
    by_cases hW0 : W x y = 0
    · simp only [hW0, ↓reduceIte, ENNReal.toReal_zero, zero_div, zero_smul, neg_zero]
      exact hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) v_star
    · simp only [hW0, ↓reduceIte]
      have hy : y ∈ abReach W := mem_abReach_iff.2 ⟨x, hW0⟩
      have hq_pos : 0 < qExt W v_star y := hv_mem y hy
      have hq_nhds : ∀ᶠ v in 𝓝 v_star, 0 < qExt W v y :=
        Filter.eventually_of_mem ((isOpen_qPosDomain W).mem_nhds hv_mem) fun v hv ↦ hv y hy
      have hw_pos : 0 < (W x y).toReal := ENNReal.toReal_pos hW0 ((W x).apply_ne_top y)
      have hev : (fun v ↦ (W x y).toReal * Real.log ((W x y).toReal / qExt W v y)) =ᶠ[𝓝 v_star]
          (fun v ↦ (W x y).toReal * (Real.log (W x y).toReal - Real.log (qExt W v y))) :=
        hq_nhds.mono fun v hv ↦ by dsimp only; rw [Real.log_div hw_pos.ne' hv.ne']
      have hlog_q : HasFDerivAt (fun v ↦ Real.log (qExt W v y))
          ((qExt W v_star y)⁻¹ • qLin W y) v_star := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_log hq_pos.ne').comp_hasFDerivAt v_star (hasFDerivAt_qExt W y v_star)
      have hmul := ((hasFDerivAt_const (𝕜 := ℝ) (Real.log (W x y).toReal) v_star).sub
        hlog_q).const_mul (W x y).toReal
      have hder_eq : (W x y).toReal • (0 - (qExt W v_star y)⁻¹ • qLin W y) =
          -(((W x y).toReal / (channelOutputPMF p_star W y).toReal) • qLin W y) := by
        ext h; simp [v_star, qExt_toReal_pmf]; ring
      rw [hder_eq] at hmul; exact hmul.congr_of_eventuallyEq hev

private lemma hasFDerivAt_wExt {X Y : Type*} [Fintype X] [Fintype Y]
    {W : DiscreteChannel X Y} {p_star : PMF X} (hp_opt : p_star ∈ optimalInputSet W) (x : X) :
    HasFDerivAt (fun v ↦ wExt W v x)
      (Real.exp (dExt W (fun x' ↦ (p_star x').toReal) x) • ContinuousLinearMap.proj x -
        ((p_star x).toReal * Real.exp (dExt W (fun x' ↦ (p_star x').toReal) x)) •
          (∑ y : Y, if ∀ x' : X, W x' y = 0 then (0 : (X → ℝ) →L[ℝ] ℝ) else
            ((W x y).toReal / (channelOutputPMF p_star W y).toReal) • qLin W y))
      (fun x' ↦ (p_star x').toReal) := by
  set v_star : X → ℝ := fun x' ↦ (p_star x').toReal
  have hprod := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ)
    x).hasFDerivAt).fun_mul (hasFDerivAt_dExt hp_opt x).exp
  simp only [ContinuousLinearMap.proj_apply] at hprod
  have hsum_neg : (∑ y : Y, if ∀ x' : X, W x' y = 0 then (0 : (X → ℝ) →L[ℝ] ℝ) else
      -(((W x y).toReal / (channelOutputPMF p_star W y).toReal) • qLin W y)) =
      -(∑ y : Y, if ∀ x' : X, W x' y = 0 then (0 : (X → ℝ) →L[ℝ] ℝ) else
        ((W x y).toReal / (channelOutputPMF p_star W y).toReal) • qLin W y) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
  have hder_eq : v_star x • (Real.exp (dExt W v_star x) •
        (∑ y : Y, if ∀ x' : X, W x' y = 0 then (0 : (X → ℝ) →L[ℝ] ℝ) else
          -(((W x y).toReal / (channelOutputPMF p_star W y).toReal) • qLin W y))) +
        Real.exp (dExt W v_star x) • ContinuousLinearMap.proj x =
      Real.exp (dExt W v_star x) • ContinuousLinearMap.proj x -
        (v_star x * Real.exp (dExt W v_star x)) •
          (∑ y : Y, if ∀ x' : X, W x' y = 0 then (0 : (X → ℝ) →L[ℝ] ℝ) else
            ((W x y).toReal / (channelOutputPMF p_star W y).toReal) • qLin W y) := by
    rw [hsum_neg]; ext h; simp [smul_eq_mul]; ring
  rw [hder_eq] at hprod
  have heq : (fun v ↦ wExt W v x) = fun v ↦ v x * Real.exp (dExt W v x) :=
    funext fun v ↦ wExt_def W v x
  rw [heq]; exact hprod

/-- Explicit Fréchet derivative of `TExt W` at `p_star ∈ optimalInputSet W`. -/
theorem hasFDerivAt_TExt {X Y : Type*} [Fintype X] [Fintype Y] {W : DiscreteChannel X Y}
    {p_star : PMF X} (hp_opt : p_star ∈ optimalInputSet W) :
    HasFDerivAt (TExt W) (jacobianLM W p_star) (fun x ↦ (p_star x).toReal) := by
  set v_star : X → ℝ := fun x ↦ (p_star x).toReal
  set Z : ℝ := zExt W v_star
  have hZ_pos : 0 < Z := by
    rw [show Z = zExt W v_star from rfl, zExt_toReal_pmf]
    exact sum_arimotoBlahutWeight_pos W p_star
  let Lw : X → (X → ℝ) →L[ℝ] ℝ := fun x ↦
    Real.exp (dExt W v_star x) • ContinuousLinearMap.proj x -
      (v_star x * Real.exp (dExt W v_star x)) •
        (∑ y : Y, if ∀ x' : X, W x' y = 0 then (0 : (X → ℝ) →L[ℝ] ℝ) else
          ((W x y).toReal / (channelOutputPMF p_star W y).toReal) • qLin W y)
  have hw_deriv : ∀ x : X, HasFDerivAt (fun v ↦ wExt W v x) (Lw x) v_star :=
    fun x ↦ hasFDerivAt_wExt hp_opt x
  have hz_deriv : HasFDerivAt (zExt W) (∑ x : X, Lw x) v_star := by
    have heq : zExt W = fun v ↦ ∑ x : X, wExt W v x := funext fun v ↦ zExt_def W v
    rw [heq]; exact HasFDerivAt.fun_sum fun x _ ↦ hw_deriv x
  have hinv : HasFDerivAt (fun v ↦ (zExt W v)⁻¹) ((-(Z ^ 2)⁻¹) • ∑ x' : X, Lw x') v_star := by
    simpa [Function.comp_def, Z] using (hasDerivAt_inv hZ_pos.ne').comp_hasFDerivAt v_star hz_deriv
  have hpi : jacobianLM W p_star =
      ContinuousLinearMap.pi fun x ↦ ContinuousLinearMap.proj x ∘L jacobianLM W p_star := by
    ext h x; simp
  rw [show TExt W = fun v x ↦ TExt W v x from rfl, hpi, hasFDerivAt_pi]
  intro x
  have hdiv := (hw_deriv x).fun_mul hinv
  have h_eq : (wExt W v_star x • ((-(Z ^ 2)⁻¹) • ∑ x' : X, Lw x') + Z⁻¹ • Lw x) =
      ContinuousLinearMap.proj x ∘L jacobianLM W p_star := by
    ext h
    have hw_div_Z : ∀ x', wExt W v_star x' / Z = v_star x' := fun x' ↦ by
      simpa [TExt_def, Z, v_star] using congrFun (TExt_toReal_fixed hp_opt) x'
    have hLw_apply : ∀ x', Lw x' h / Z =
        abAlpha W p_star x' * h x' -
          v_star x' * ∑ y : Y, if ∀ x'' : X, W x'' y = 0 then 0 else
            ((W x' y).toReal / (channelOutputPMF p_star W y).toReal) * qExt W h y := fun x' ↦ by
      have hdiv_val : v_star x' * Real.exp (dExt W v_star x') / Z = v_star x' := by
        simpa [wExt_def] using hw_div_Z x'
      have hsum_ite : (∑ y : Y, (if ∀ x'' : X, W x'' y = 0 then (0 : (X → ℝ) →L[ℝ] ℝ) else
          ((W x' y).toReal / (channelOutputPMF p_star W y).toReal) • qLin W y) h) =
          ∑ y : Y, if ∀ x'' : X, W x'' y = 0 then (0 : ℝ) else
            ((W x' y).toReal / (channelOutputPMF p_star W y).toReal) * qExt W h y :=
        Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp [qLin_apply]
      simp only [Lw, FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_sum,
        Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, abAlpha_def]
      rw [hsum_ite, sub_div, mul_div_right_comm, mul_div_right_comm, hdiv_val]
    have hsum_Lw : (∑ x' : X, Lw x') h / Z =
        (∑ x' : X, abAlpha W p_star x' * h x') - ∑ x' : X, h x' := by
      rw [sum_apply, Finset.sum_div]; simp_rw [hLw_apply, Finset.sum_sub_distrib]
      congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      dsimp only [v_star]
      simp_rw [sum_p_mul_div_q hp_opt h, qExt_def]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x' _ ↦ by
        rw [← Finset.mul_sum, (W x').sum_toReal_eq_one, mul_one]
    have hLHS : wExt W v_star x * (-(Z ^ 2)⁻¹ * (∑ x' : X, Lw x') h) + Z⁻¹ * Lw x h =
        Lw x h / Z - (wExt W v_star x / Z) * ((∑ x' : X, Lw x') h / Z) := by
      field_simp [hZ_pos.ne']; ring
    simp only [FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hLHS, hLw_apply x, hw_div_Z x, hsum_Lw, jacobianLM_apply]; ring
  rw [h_eq] at hdiv
  have heq_t : (fun v ↦ TExt W v x) = fun v ↦ wExt W v x * (zExt W v)⁻¹ :=
    funext fun v ↦ by rw [TExt_def, div_eq_mul_inv]
  rw [heq_t]; exact hdiv

/-- `fderiv ℝ (TExt W)` at `p_star` equals `jacobianLM W p_star`. -/
theorem fderiv_TExt_eq {X Y : Type*} [Fintype X] [Fintype Y] {W : DiscreteChannel X Y}
    {p_star : PMF X} (hp_opt : p_star ∈ optimalInputSet W) :
    fderiv ℝ (TExt W) (fun x ↦ (p_star x).toReal) = jacobianLM W p_star :=
  (hasFDerivAt_TExt hp_opt).fderiv

end SmoothExtensionAndJacobian

end Papers.arxiv_2407_06013

end
