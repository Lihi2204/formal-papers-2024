module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Lampariello, Simone Sagratella,
   Valerio Giuseppe Sasso, Vladimir Shikhman, "Scalarization via utility functions in
   multi-objective optimization", arXiv:2401.13831, https://arxiv.org/abs/2401.13831. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.PowerMean
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2401_13831.Defs
public import Papers.arxiv_2401_13831.Framework

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# CES Utility Function: Analytic, Monotonicity, and Concavity Properties

Formalization of the Constant Elasticity of Substitution (CES) utility function (`\eqref{eq:CES}`)
and its linear special case (`\eqref{eq:uLIN}`), domain/continuity/differentiability/barrier
properties, monotonicity, and concavity /
strict concavity (`\label{prop: ces conc1}` and Appendix proof) from Section 3.3 and the
Appendix of Lampariello–Sagratella–Sasso–Shikhman (`arXiv:2401.13831`) under standard Lean
axioms.

## Main declarations

- Definition & linear case: `uCESVal`, `uCES`, `uCES_one_one` (`Papers.arxiv_2401_13831`).
- Basic properties: `hasNonnegOrthantDom_uCES`, `continuousOnDom_uCES`,
  `uCESFDeriv`, `hasFDerivAt_uCESVal`, `hasFDerivAt_uCES_toReal`, `contDiffOn_uCES_posOrthant`,
  `isBarrierUtility_uCES`.
- Monotonicity: `isUtilityMonoOn_uCES`,
  `isUtilityWeaklyStrictMonoOn_uCES`, `isUtilityStrictMonoOn_uCES_nonnegOrthant`,
  `isUtilityStrictMonoOn_uCES_posOrthant`, `not_isUtilityStrictMonoOn_uCES_nonnegOrthant_of_neg`.
- Concavity: `isConcaveUtility_uCES`,
  `isStrictConcaveUtilityOn_uCES_nonnegOrthant`, `isStrictConcaveUtilityOn_uCES_posOrthant`.

## Source correspondence

- `main3.tex` (`arXiv:2401.13831`, Section 3.3 lines 856–960,
  Appendix lines 1644–1699): `\eqref{eq:CES}`, `\eqref{eq:uLIN}`, `prop:list-ces`,
  `prop: ces mono1`, and `prop: ces conc1`.

## Formalization Notes

- In `prop: ces mono1` (iii) (line 909), strict monotonicity on `nonnegOrthant ι` holds only for
  `0 < ρ ≤ 1`; for `ρ < 0` (`Nontrivial ι`), `uCES` vanishes on boundary faces `{y ≥ 0 | y j = 0}`
  and is strictly monotone only on `posOrthant ι`.
- In `prop:list-ces` (iv), `Nonempty ι` is required (`m ≥ 1` in the source).
-/

public section

namespace Papers.arxiv_2401_13831

open Filter Set Topology

/-! ### Definition of the CES utility function (`\eqref{eq:CES}`, `\eqref{eq:uLIN}`) -/

section Definition

variable {ι : Type*} [Fintype ι]

/-- Real value of the CES utility function on `nonnegOrthant ι`, incorporating the continuous
extension `0` when `ρ < 0` and some positively weighted coordinate vanishes (`\eqref{eq:CES}`). -/
noncomputable def uCESVal (α : ι → ℝ) (κ ρ : ℝ) (y : ι → ℝ) : ℝ :=
  @ite ℝ (ρ < 0 ∧ ∃ j, 0 < α j ∧ y j = 0) (Classical.propDecidable _)
    0 ((∑ j, α j * (y j) ^ ρ) ^ (κ / ρ))

/-- Definitional equality for `uCESVal`. -/
theorem uCESVal_def (α : ι → ℝ) (κ ρ : ℝ) (y : ι → ℝ) :
    uCESVal α κ ρ y = @ite ℝ (ρ < 0 ∧ ∃ j, 0 < α j ∧ y j = 0) (Classical.propDecidable _)
      0 ((∑ j, α j * (y j) ^ ρ) ^ (κ / ρ)) := by rfl

/-- Evaluation lemma for `uCESVal`. -/
@[simp, grind =]
theorem uCESVal_apply (α : ι → ℝ) (κ ρ : ℝ) (y : ι → ℝ)
    [Decidable (ρ < 0 ∧ ∃ j, 0 < α j ∧ y j = 0)] :
    uCESVal α κ ρ y =
      if ρ < 0 ∧ ∃ j, 0 < α j ∧ y j = 0 then 0 else (∑ j, α j * (y j) ^ ρ) ^ (κ / ρ) := by
  rw [uCESVal_def]; congr!

/-- Extended-real CES utility function `u_CES : (ι → ℝ) → EReal` (`\eqref{eq:CES}`). -/
noncomputable def uCES (α : ι → ℝ) (κ ρ : ℝ) (y : ι → ℝ) : EReal :=
  @ite EReal (y ∈ nonnegOrthant ι) (Classical.propDecidable _) (uCESVal α κ ρ y : EReal) ⊥

/-- Definitional equality for `uCES`. -/
theorem uCES_def (α : ι → ℝ) (κ ρ : ℝ) (y : ι → ℝ) :
    uCES α κ ρ y = @ite EReal (y ∈ nonnegOrthant ι) (Classical.propDecidable _)
      (uCESVal α κ ρ y : EReal) ⊥ := by rfl

/-- Evaluation lemma for `uCES`. -/
@[simp, grind =]
theorem uCES_apply (α : ι → ℝ) (κ ρ : ℝ) (y : ι → ℝ) [Decidable (y ∈ nonnegOrthant ι)] :
    uCES α κ ρ y = if y ∈ nonnegOrthant ι then (uCESVal α κ ρ y : EReal) else ⊥ := by
  rw [uCES_def]; congr!

/-- Evaluation of `uCES` inside `nonnegOrthant ι`. -/
@[simp, grind =]
theorem uCES_apply_of_mem (α : ι → ℝ) (κ ρ : ℝ) {y : ι → ℝ} (hy : y ∈ nonnegOrthant ι) :
    uCES α κ ρ y = (uCESVal α κ ρ y : EReal) := by
  classical exact (uCES_apply α κ ρ y).trans (ite_eq_left_iff.mpr fun h ↦ absurd hy h)

/-- Evaluation of `uCES` outside `nonnegOrthant ι`. -/
@[simp, grind =]
theorem uCES_apply_of_notMem (α : ι → ℝ) (κ ρ : ℝ) {y : ι → ℝ} (hy : y ∉ nonnegOrthant ι) :
    uCES α κ ρ y = ⊥ := by
  classical exact (uCES_apply α κ ρ y).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hy)

/-- Real value `(uCES α κ ρ y).toReal` inside `nonnegOrthant ι`. -/
theorem uCES_toReal_of_mem (α : ι → ℝ) (κ ρ : ℝ) {y : ι → ℝ} (hy : y ∈ nonnegOrthant ι) :
    (uCES α κ ρ y).toReal = uCESVal α κ ρ y := by
  rw [uCES_apply_of_mem α κ ρ hy, EReal.toReal_coe]

/-- For `0 ≤ ρ`, `uCESVal` is `(∑ j, α j * (y j) ^ ρ) ^ (κ / ρ)`. -/
theorem uCESVal_of_nonneg_rho (α : ι → ℝ) (κ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (y : ι → ℝ) :
    uCESVal α κ ρ y = (∑ j, α j * (y j) ^ ρ) ^ (κ / ρ) := by
  classical
  exact (uCESVal_apply α κ ρ y).trans (ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_lt.mpr hρ))

/-- When `ρ < 0` and some positively weighted coordinate vanishes, `uCESVal` equals `0`. -/
theorem uCESVal_eq_zero_of_neg_rho_of_exists (α : ι → ℝ) (κ : ℝ) {ρ : ℝ} (hρ : ρ < 0)
    {y : ι → ℝ} (hy : ∃ j, 0 < α j ∧ y j = 0) : uCESVal α κ ρ y = 0 := by
  classical exact (uCESVal_apply α κ ρ y).trans (ite_eq_left_iff.mpr fun h ↦ absurd ⟨hρ, hy⟩ h)

/-- Whenever every positively weighted coordinate is nonzero, `uCESVal` equals the power-sum
expression `(∑ j, α j * (y j) ^ ρ) ^ (κ / ρ)`. -/
theorem uCESVal_of_active_nonzero (α : ι → ℝ) (κ ρ : ℝ) {y : ι → ℝ}
    (hy : ∀ j, 0 < α j → y j ≠ 0) : uCESVal α κ ρ y = (∑ j, α j * (y j) ^ ρ) ^ (κ / ρ) := by
  classical
  exact (uCESVal_apply α κ ρ y).trans (ite_eq_right_iff.mpr fun ⟨_, j, hjα, hj0⟩ ↦
    absurd hj0 (hy j hjα))

/-- On `posOrthant ι`, `uCESVal` equals `(∑ j, α j * (y j) ^ ρ) ^ (κ / ρ)`. -/
theorem uCESVal_posOrthant (α : ι → ℝ) (κ ρ : ℝ) {y : ι → ℝ} (hy : y ∈ posOrthant ι) :
    uCESVal α κ ρ y = (∑ j, α j * (y j) ^ ρ) ^ (κ / ρ) :=
  uCESVal_of_active_nonzero α κ ρ fun j _ ↦ (mem_posOrthant_iff.mp hy j).ne'

private lemma sum_pos_of_pos_term {α : ι → ℝ} (hα : ∀ j, 0 ≤ α j) {j₀ : ι} (hj₀ : 0 < α j₀)
    (ρ : ℝ) {y : ι → ℝ} (hy : ∀ j, 0 ≤ y j) (hy₀ : 0 < y j₀) : 0 < ∑ j, α j * (y j) ^ ρ := by
  have ht : 0 < α j₀ * (y j₀) ^ ρ := mul_pos hj₀ (Real.rpow_pos_of_pos hy₀ ρ)
  linarith [Finset.single_le_sum (f := fun j ↦ α j * (y j) ^ ρ)
    (fun j _ ↦ mul_nonneg (hα j) (Real.rpow_nonneg (hy j) ρ)) (Finset.mem_univ j₀)]

/-- Nonnegativity of `uCESVal` for `∀ j, 0 ≤ α j` and `y ∈ nonnegOrthant ι`. -/
theorem uCESVal_nonneg {α : ι → ℝ} (hα : ∀ j, 0 ≤ α j) (κ ρ : ℝ) {y : ι → ℝ}
    (hy : y ∈ nonnegOrthant ι) : 0 ≤ uCESVal α κ ρ y := by
  classical
  rw [uCESVal_apply]; split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hα j) (Real.rpow_nonneg (mem_nonnegOrthant_iff.mp hy j) ρ)) _

/-- Strict positivity of `uCESVal` on `posOrthant ι` when `∀ j, 0 ≤ α j` and at least one
weight is strictly positive. -/
theorem uCESVal_pos_of_posOrthant {α : ι → ℝ} (hα : ∀ j, 0 ≤ α j)
    (hα_pos : ∃ jBar, 0 < α jBar) (κ ρ : ℝ) {y : ι → ℝ} (hy : y ∈ posOrthant ι) :
    0 < uCESVal α κ ρ y := by
  obtain ⟨jBar, hjBar⟩ := hα_pos; rw [uCESVal_posOrthant α κ ρ hy]
  exact Real.rpow_pos_of_pos (sum_pos_of_pos_term hα hjBar ρ
    (fun j ↦ (mem_posOrthant_iff.mp hy j).le) (mem_posOrthant_iff.mp hy jBar)) _

/-- Linear utility special case `\eqref{eq:uLIN}`: when `κ = 1` and `ρ = 1`, `uCES` reduces to the
weighted linear sum `∑ j, α j * y j` on `nonnegOrthant ι`. -/
theorem uCES_one_one (α : ι → ℝ) (y : ι → ℝ) [Decidable (y ∈ nonnegOrthant ι)] :
    uCES α 1 1 y = if y ∈ nonnegOrthant ι then ((∑ j, α j * y j : ℝ) : EReal) else ⊥ := by
  rw [uCES_apply]; split_ifs
  · simp only [uCESVal_of_nonneg_rho α 1 zero_le_one y, Real.rpow_one, div_one]
  · rfl

/-- Linear utility evaluation inside `nonnegOrthant ι` when `κ = 1` and `ρ = 1`. -/
theorem uCES_one_one_of_mem (α : ι → ℝ) {y : ι → ℝ} (hy : y ∈ nonnegOrthant ι) :
    uCES α 1 1 y = ((∑ j, α j * y j : ℝ) : EReal) := by
  classical
  exact (uCES_one_one α y).trans (ite_eq_left_iff.mpr fun h ↦ absurd hy h)

end Definition

/-! ### Domain, continuity, differentiability, and barrier property -/

section BasicProperties

variable {ι : Type*} [Fintype ι]

/-- Effective domain of `uCES` is `nonnegOrthant ι` (`\label{prop:list-ces}` (i)). -/
theorem hasNonnegOrthantDom_uCES (α : ι → ℝ) (κ ρ : ℝ) :
    HasNonnegOrthantDom (uCES α κ ρ) := by
  classical
  refine hasNonnegOrthantDom_iff.mpr ⟨fun y ↦ ?_, by
    ext y; simp only [mem_effDom_iff, uCES_apply]
    split_ifs with hy <;> simp [hy, EReal.coe_ne_bot]⟩
  rw [uCES_apply]; split_ifs
  · exact EReal.coe_ne_top _
  · exact ne_of_lt bot_lt_top

private lemma continuousAt_sum_finset {X κ : Type*} [TopologicalSpace X] (s : Finset κ)
    {f : κ → X → ℝ} {x : X} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun z ↦ ∑ i ∈ s, f i z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    rw [show (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z from
      funext fun z ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_active_eq {α : ι → ℝ} (hα : ∀ j, 0 ≤ α j) (ρ : ℝ) (y : ι → ℝ) :
    ∑ j, α j * (y j) ^ ρ =
      ∑ j ∈ Finset.univ.filter (fun j : ι ↦ 0 < α j), α j * (y j) ^ ρ := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ι ↦ 0 < α j)]
  have hz : ∑ j ∈ Finset.univ.filter (fun j : ι ↦ ¬ 0 < α j), α j * (y j) ^ ρ = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      simp [le_antisymm (not_lt.mp (Finset.mem_filter.mp hj).2) (hα j)]
  rw [hz, add_zero]

/-- Continuity of `uCESVal` on `nonnegOrthant ι` (`0 < κ`, `ρ ≠ 0`, `0 ≤ α`). -/
theorem continuousOn_uCESVal {α : ι → ℝ} (hα : ∀ j, 0 ≤ α j) {κ ρ : ℝ}
    (hκ : 0 < κ) (hρ0 : ρ ≠ 0) :
    ContinuousOn (uCESVal α κ ρ) (nonnegOrthant ι) := by
  rcases lt_or_gt_of_ne hρ0 with hρ_neg | hρ_pos
  · intro y hy
    by_cases hbd : ∃ j₀, 0 < α j₀ ∧ y j₀ = 0
    · obtain ⟨j₀, hj₀α, hj₀y⟩ := hbd
      rw [ContinuousWithinAt, uCESVal_eq_zero_of_neg_rho_of_exists α κ hρ_neg ⟨j₀, hj₀α, hj₀y⟩,
        Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have htend2 : Tendsto (fun t : ℝ ↦ (α j₀ * t ^ ρ) ^ (κ / ρ)) (𝓝[>] 0) (𝓝 0) :=
        ((tendsto_rpow_neg_atTop (neg_pos.mpr (div_neg_of_pos_of_neg hκ hρ_neg))).comp
          ((tendsto_rpow_neg_nhdsGT_zero hρ_neg).const_mul_atTop hj₀α)).congr fun _ ↦ by simp
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend2 ε hε
      refine ⟨δ, hδ_pos, fun z hz_nn hz_dist ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (uCESVal_nonneg hα κ ρ hz_nn)]
      by_cases hz_bd : ∃ j, 0 < α j ∧ z j = 0
      · rw [uCESVal_eq_zero_of_neg_rho_of_exists α κ hρ_neg hz_bd]; exact hε
      · push Not at hz_bd
        have hj₀z : 0 < z j₀ :=
          lt_of_le_of_ne (mem_nonnegOrthant_iff.mp hz_nn j₀) (Ne.symm (hz_bd j₀ hj₀α))
        have hj₀_dist : dist (z j₀) 0 < δ := by
          have hle := (norm_le_pi_norm (z - y) j₀).trans_lt
            (by simpa [dist_eq_norm] using hz_dist)
          simpa [Real.dist_eq, hj₀y] using hle
        have hlt_eps : (α j₀ * (z j₀) ^ ρ) ^ (κ / ρ) < ε := by
          have hval := hδ hj₀z hj₀_dist
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg
            (mul_nonneg hj₀α.le (Real.rpow_nonneg hj₀z.le ρ)) _)] at hval
        rw [uCESVal_of_active_nonzero α κ ρ hz_bd]
        exact (Real.rpow_le_rpow_of_nonpos (mul_pos hj₀α (Real.rpow_pos_of_pos hj₀z ρ))
          (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hα j)
            (Real.rpow_nonneg (mem_nonnegOrthant_iff.mp hz_nn j) ρ)) (Finset.mem_univ j₀))
          (div_neg_of_pos_of_neg hκ hρ_neg).le).trans_lt hlt_eps
    · push Not at hbd; classical
      let J : Finset ι := Finset.univ.filter fun j ↦ 0 < α j
      rcases J.eq_empty_or_nonempty with hJ_empty | ⟨j₀, hj₀⟩
      · have hα_zero : ∀ j, α j = 0 := fun j ↦ le_antisymm (not_lt.mp fun h ↦
          Finset.notMem_empty j (hJ_empty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)) (hα j)
        have heq : ∀ z : ι → ℝ, uCESVal α κ ρ z = (0 : ℝ) ^ (κ / ρ) := fun z ↦ by
          rw [uCESVal_of_active_nonzero α κ ρ fun j hj ↦ absurd hj (not_lt.mpr (hα_zero j).le)]
          simp [hα_zero]
        exact (continuous_const.congr fun z ↦ (heq z).symm).continuousAt.continuousWithinAt
      · have hy_pos : ∀ j ∈ J, 0 < y j := fun j hj ↦ lt_of_le_of_ne
          (mem_nonnegOrthant_iff.mp hy j) (Ne.symm (hbd j (Finset.mem_filter.mp hj).2))
        have hU_open : IsOpen {z : ι → ℝ | ∀ j ∈ J, 0 < z j} := by
          rw [show {z : ι → ℝ | ∀ j ∈ J, 0 < z j} = ⋂ j ∈ J, {z : ι → ℝ | 0 < z j} by ext; simp]
          exact J.finite_toSet.isOpen_biInter fun j _ ↦
            isOpen_lt continuous_const (continuous_apply j)
        have hsum_pos : 0 < ∑ j ∈ J, α j * (y j) ^ ρ := by
          rw [← sum_active_eq hα ρ y]
          exact sum_pos_of_pos_term hα (Finset.mem_filter.mp hj₀).2 ρ
            (fun j ↦ mem_nonnegOrthant_iff.mp hy j) (hy_pos j₀ hj₀)
        have hsum_cont : ContinuousAt (fun z : ι → ℝ ↦ ∑ j ∈ J, α j * (z j) ^ ρ) y :=
          continuousAt_sum_finset J fun j hj ↦ continuousAt_const.mul
            ((continuous_apply j).continuousAt.rpow_const (Or.inl (hy_pos j hj).ne'))
        have hev : uCESVal α κ ρ =ᶠ[𝓝 y] fun z ↦ (∑ j ∈ J, α j * (z j) ^ ρ) ^ (κ / ρ) := by
          filter_upwards [hU_open.mem_nhds hy_pos] with z hz
          rw [uCESVal_of_active_nonzero α κ ρ fun j hj ↦
            (hz j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)).ne', sum_active_eq hα ρ z]
        exact ((hsum_cont.rpow_const (Or.inl hsum_pos.ne')).congr_of_eventuallyEq
          hev).continuousWithinAt
  · rw [show uCESVal α κ ρ = fun z ↦ (∑ j, α j * (z j) ^ ρ) ^ (κ / ρ) from
      funext (uCESVal_of_nonneg_rho α κ hρ_pos.le)]
    exact (continuous_iff_continuousAt.mpr fun z ↦ (continuousAt_sum_finset Finset.univ fun j _ ↦
      continuousAt_const.mul ((continuous_apply j).continuousAt.rpow_const
        (Or.inr hρ_pos.le))).rpow_const (Or.inr (div_pos hκ hρ_pos).le)).continuousOn

/-- Continuity of `(uCES α κ ρ ·).toReal` on its effective domain
(`\label{prop:list-ces}` (ii)). -/
theorem continuousOnDom_uCES {α : ι → ℝ} (hα : ∀ j, 0 ≤ α j) {κ ρ : ℝ}
    (hκ : 0 < κ) (hρ0 : ρ ≠ 0) : ContinuousOnDom (uCES α κ ρ) := by
  rw [continuousOnDom_def, (hasNonnegOrthantDom_iff.mp (hasNonnegOrthantDom_uCES α κ ρ)).2]
  exact (continuousOn_uCESVal hα hκ hρ0).congr fun y hy ↦ uCES_toReal_of_mem α κ ρ hy

/-- Explicit Fréchet derivative of `uCESVal α κ ρ` at `y ∈ posOrthant ι`. -/
noncomputable def uCESFDeriv (α : ι → ℝ) (κ ρ : ℝ) (y : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  (κ * (∑ j, α j * (y j) ^ ρ) ^ (κ / ρ - 1)) •
    ∑ j, (α j * (y j) ^ (ρ - 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j

/-- Definitional equality for `uCESFDeriv`. -/
theorem uCESFDeriv_def (α : ι → ℝ) (κ ρ : ℝ) (y : ι → ℝ) :
    uCESFDeriv α κ ρ y = (κ * (∑ j, α j * (y j) ^ ρ) ^ (κ / ρ - 1)) •
      ∑ j, (α j * (y j) ^ (ρ - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j := by rfl

/-- Evaluation of `uCESFDeriv` on a tangent vector `v : ι → ℝ`. -/
@[simp, grind =]
theorem uCESFDeriv_apply (α : ι → ℝ) (κ ρ : ℝ) (y v : ι → ℝ) :
    uCESFDeriv α κ ρ y v =
      κ * (∑ j, α j * (y j) ^ ρ) ^ (κ / ρ - 1) * ∑ j, α j * (y j) ^ (ρ - 1) * v j := by
  rw [uCESFDeriv_def]; simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, mul_assoc]

/-- Fréchet differentiability of `uCESVal` on `posOrthant ι` (`\label{prop:list-ces}` (iii)). -/
theorem hasFDerivAt_uCESVal {α : ι → ℝ} (hα : ∀ j, 0 ≤ α j) (κ : ℝ) {ρ : ℝ} (hρ0 : ρ ≠ 0)
    {y : ι → ℝ} (hy : y ∈ posOrthant ι) : HasFDerivAt (uCESVal α κ ρ) (uCESFDeriv α κ ρ y) y := by
  by_cases hall : ∀ j, α j = 0
  · rw [show uCESFDeriv α κ ρ y = 0 by ext v; simp [hall]]
    exact (hasFDerivAt_const (𝕜 := ℝ) (E := ι → ℝ) ((0 : ℝ) ^ (κ / ρ)) y).congr_of_eventuallyEq
      (by filter_upwards [isOpen_posOrthant.mem_nhds hy] with z hz
          rw [uCESVal_posOrthant α κ ρ hz]; simp [hall])
  · push Not at hall; obtain ⟨j₀, hj₀⟩ := hall
    let proj : ι → (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ)
    let S : (ι → ℝ) → ℝ := fun z ↦ ∑ j, α j * (z j) ^ ρ
    let S' : (ι → ℝ) →L[ℝ] ℝ := ∑ j, (α j * ρ * (y j) ^ (ρ - 1)) • proj j
    have hS : HasFDerivAt S S' y := HasFDerivAt.fun_sum fun j _ ↦ by
      have hrpow := Real.hasDerivAt_rpow_const (p := ρ) (Or.inl (mem_posOrthant_iff.mp hy j).ne')
      simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, proj, Pi.smul_def,
        smul_eq_mul, smul_smul, mul_assoc] using
        (hrpow.comp_hasFDerivAt y (proj j).hasFDerivAt).const_smul (α j)
    have hSy_pos : 0 < S y := sum_pos_of_pos_term hα (lt_of_le_of_ne (hα j₀) (Ne.symm hj₀)) ρ
      (fun j ↦ (mem_posOrthant_iff.mp hy j).le) (mem_posOrthant_iff.mp hy j₀)
    have hL_eq : ((κ / ρ) * (S y) ^ (κ / ρ - 1)) • S' = uCESFDeriv α κ ρ y := by
      ext v; simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, uCESFDeriv_apply, S, S', proj]
      rw [show (∑ j, (α j * ρ * (y j) ^ (ρ - 1)) * v j) =
          ρ * ∑ j, α j * (y j) ^ (ρ - 1) * v j by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
      rw [show κ / ρ * (∑ j, α j * (y j) ^ ρ) ^ (κ / ρ - 1) *
            (ρ * ∑ j, α j * (y j) ^ (ρ - 1) * v j) =
          (κ / ρ * ρ) * (∑ j, α j * (y j) ^ ρ) ^ (κ / ρ - 1) *
            ∑ j, α j * (y j) ^ (ρ - 1) * v j by ring,
        div_mul_cancel₀ κ hρ0]
    exact (hL_eq ▸ (Real.hasDerivAt_rpow_const (p := κ / ρ)
      (Or.inl hSy_pos.ne')).comp_hasFDerivAt y hS).congr_of_eventuallyEq (by
      filter_upwards [isOpen_posOrthant.mem_nhds hy] with z hz
      exact uCESVal_posOrthant α κ ρ hz)

/-- Fréchet differentiability of `(uCES α κ ρ ·).toReal` on `posOrthant ι`
(`\label{prop:list-ces}` (iii)). -/
theorem hasFDerivAt_uCES_toReal {α : ι → ℝ} (hα : ∀ j, 0 ≤ α j) (κ : ℝ) {ρ : ℝ} (hρ0 : ρ ≠ 0)
    {y : ι → ℝ} (hy : y ∈ posOrthant ι) :
    HasFDerivAt (fun z ↦ (uCES α κ ρ z).toReal) (uCESFDeriv α κ ρ y) y := by
  refine (hasFDerivAt_uCESVal hα κ hρ0 hy).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_posOrthant.mem_nhds hy] with z hz
  exact uCES_toReal_of_mem α κ ρ (posOrthant_subset_nonnegOrthant ι hz)

/-- Continuous differentiability (`ContDiffOn ℝ 1`) of `(uCES α κ ρ ·).toReal` on `posOrthant ι`
(`\label{prop:list-ces}` (iii)). -/
theorem contDiffOn_uCES_posOrthant {α : ι → ℝ} (hα : ∀ j, 0 ≤ α j) (κ ρ : ℝ) :
    ContDiffOn ℝ 1 (fun y ↦ (uCES α κ ρ y).toReal) (posOrthant ι) := by
  by_cases hall : ∀ j, α j = 0
  · refine (contDiffOn_const (c := (0 : ℝ) ^ (κ / ρ))).congr fun y hy ↦ ?_
    rw [uCES_toReal_of_mem α κ ρ (posOrthant_subset_nonnegOrthant ι hy),
      uCESVal_posOrthant α κ ρ hy]; simp [hall]
  · push Not at hall; obtain ⟨j₀, hj₀⟩ := hall
    let S : (ι → ℝ) → ℝ := fun z ↦ ∑ j, α j * (z j) ^ ρ
    refine ((isOpen_posOrthant.contDiffOn_iff).mpr fun y hy ↦ ?_).congr fun y hy ↦ by
      rw [uCES_toReal_of_mem α κ ρ (posOrthant_subset_nonnegOrthant ι hy),
        uCESVal_posOrthant α κ ρ hy]
    have hS_cd : ContDiffAt ℝ 1 S y := ContDiffAt.sum fun j _ ↦
      ((Real.contDiffAt_rpow_const_of_ne (mem_posOrthant_iff.mp hy j).ne').comp y
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).contDiff.contDiffAt).const_smul
        (α j)
    have hSy_pos : 0 < S y := sum_pos_of_pos_term hα (lt_of_le_of_ne (hα j₀) (Ne.symm hj₀)) ρ
      (fun j ↦ (mem_posOrthant_iff.mp hy j).le) (mem_posOrthant_iff.mp hy j₀)
    exact (Real.contDiffAt_rpow_const_of_ne hSy_pos.ne').comp y hS_cd

/-- Barrier property of `uCES` with threshold `uBar = 0` when `[Nonempty ι]`, `∀ j, 0 < α j`,
and `ρ < 0` (`\label{prop:list-ces}` (iv)). -/
theorem isBarrierUtility_uCES [Nonempty ι] {α : ι → ℝ} (hα : ∀ j, 0 < α j) (κ : ℝ) {ρ : ℝ}
    (hρ : ρ < 0) : IsBarrierUtility (uCES α κ ρ) 0 := by
  refine isBarrierUtility_iff.mpr ⟨hasNonnegOrthantDom_uCES α κ ρ, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have hnot : ¬ ∀ j, 0 < y j := fun h ↦ hy.2 (mem_posOrthant_iff.mpr h)
    push Not at hnot; obtain ⟨j, hj⟩ := hnot
    rw [uCES_apply_of_mem α κ ρ hy.1, uCESVal_eq_zero_of_neg_rho_of_exists α κ hρ
      ⟨j, hα j, le_antisymm hj (mem_nonnegOrthant_iff.mp hy.1 j)⟩, EReal.coe_zero]
  · rw [uCES_apply_of_mem α κ ρ (posOrthant_subset_nonnegOrthant ι hy), EReal.coe_lt_coe_iff]
    exact uCESVal_pos_of_posOrthant (fun j ↦ (hα j).le) ⟨Classical.arbitrary ι, hα _⟩ κ ρ hy

end BasicProperties

/-! ### Monotonicity properties -/

section Monotonicity

variable {ι : Type*} [Fintype ι]

private lemma uCESVal_lt_of_pos_rho {α : ι → ℝ} (hα : ∀ j, 0 ≤ α j) {κ ρ : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) {y δ : ι → ℝ} (hy : y ∈ nonnegOrthant ι)
    (hδ : δ ∈ nonnegOrthant ι) {jBar : ι} (hjBar_α : 0 < α jBar) (hjBar_δ : 0 < δ jBar) :
    uCESVal α κ ρ y < uCESVal α κ ρ (y + δ) := by
  rw [uCESVal_of_nonneg_rho α κ hρ.le y, uCESVal_of_nonneg_rho α κ hρ.le (y + δ)]
  exact Real.rpow_lt_rpow (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hα j)
    (Real.rpow_nonneg (mem_nonnegOrthant_iff.mp hy j) ρ)) (Finset.sum_lt_sum (fun j _ ↦
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mem_nonnegOrthant_iff.mp hy j)
        (le_add_of_nonneg_right (mem_nonnegOrthant_iff.mp hδ j)) hρ.le) (hα j))
      ⟨jBar, Finset.mem_univ jBar, mul_lt_mul_of_pos_left (Real.rpow_lt_rpow
        (mem_nonnegOrthant_iff.mp hy jBar) (lt_add_of_pos_right (y jBar) hjBar_δ) hρ) hjBar_α⟩)
    (div_pos hκ hρ)

private lemma uCESVal_lt_of_neg_rho {α : ι → ℝ} (hα : ∀ j, 0 ≤ α j) {κ ρ : ℝ}
    (hκ : 0 < κ) (hρ : ρ < 0) {y δ : ι → ℝ} (hy : y ∈ nonnegOrthant ι)
    (hδ : δ ∈ nonnegOrthant ι) (hy_nz : ∀ j, 0 < α j → y j ≠ 0) {jBar : ι}
    (hjBar_α : 0 < α jBar) (hjBar_δ : 0 < δ jBar) :
    uCESVal α κ ρ y < uCESVal α κ ρ (y + δ) := by
  have hy_pos : ∀ j, 0 < α j → 0 < y j := fun j hj ↦
    lt_of_le_of_ne (mem_nonnegOrthant_iff.mp hy j) (Ne.symm (hy_nz j hj))
  rw [uCESVal_of_active_nonzero α κ ρ hy_nz,
    uCESVal_of_active_nonzero α κ ρ (y := y + δ) fun j hj ↦
      (add_pos_of_pos_of_nonneg (hy_pos j hj) (mem_nonnegOrthant_iff.mp hδ j)).ne']
  exact Real.rpow_lt_rpow_of_neg (sum_pos_of_pos_term hα hjBar_α ρ (fun j ↦ add_nonneg
    (mem_nonnegOrthant_iff.mp hy j) (mem_nonnegOrthant_iff.mp hδ j)) (add_pos_of_nonneg_of_pos
    (mem_nonnegOrthant_iff.mp hy jBar) hjBar_δ)) (Finset.sum_lt_sum (fun j _ ↦ by
      rcases eq_or_lt_of_le (hα j) with hj0 | hj_pos
      · simp [← hj0]
      · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hy_pos j hj_pos)
          (le_add_of_nonneg_right (mem_nonnegOrthant_iff.mp hδ j)) hρ.le) hj_pos.le)
      ⟨jBar, Finset.mem_univ jBar, mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg
        (hy_pos jBar hjBar_α) (lt_add_of_pos_right (y jBar) hjBar_δ) hρ) hjBar_α⟩)
    (div_neg_of_pos_of_neg hκ hρ)

/-- Weakly strict monotonicity of `uCES` on `nonnegOrthant ι` when at least one weight is
strictly positive (`\label{prop: ces mono1}` (ii)). -/
theorem isUtilityWeaklyStrictMonoOn_uCES {α : ι → ℝ} (hα : ∀ j, 0 ≤ α j)
    (hα_pos : ∃ jBar, 0 < α jBar) {κ ρ : ℝ} (hκ : 0 < κ) (hρ0 : ρ ≠ 0) :
    IsUtilityWeaklyStrictMonoOn (uCES α κ ρ) (nonnegOrthant ι) := by
  obtain ⟨jBar, hjBar⟩ := hα_pos
  refine isUtilityWeaklyStrictMonoOn_iff.mpr fun y hy δ hδ hyd ↦ ?_
  rw [uCES_apply_of_mem α κ ρ hy, uCES_apply_of_mem α κ ρ hyd, EReal.coe_lt_coe_iff]
  rcases lt_or_gt_of_ne hρ0 with hρ_neg | hρ_pos
  · by_cases hbd_y : ∃ j, 0 < α j ∧ y j = 0
    · rw [uCESVal_eq_zero_of_neg_rho_of_exists α κ hρ_neg hbd_y]
      exact uCESVal_pos_of_posOrthant hα ⟨jBar, hjBar⟩ κ ρ (mem_posOrthant_iff.mpr fun j ↦
        add_pos_of_nonneg_of_pos (mem_nonnegOrthant_iff.mp hy j) (mem_posOrthant_iff.mp hδ j))
    · push Not at hbd_y
      exact uCESVal_lt_of_neg_rho hα hκ hρ_neg hy (posOrthant_subset_nonnegOrthant ι hδ)
        hbd_y hjBar (mem_posOrthant_iff.mp hδ jBar)
  · exact uCESVal_lt_of_pos_rho hα hκ hρ_pos hy (posOrthant_subset_nonnegOrthant ι hδ)
      hjBar (mem_posOrthant_iff.mp hδ jBar)

/-- Monotonicity of `uCES` on `nonnegOrthant ι` (`\label{prop: ces mono1}` (i)). -/
theorem isUtilityMonoOn_uCES {α : ι → ℝ} (hα : ∀ j, 0 ≤ α j) {κ ρ : ℝ}
    (hκ : 0 < κ) (hρ0 : ρ ≠ 0) :
    IsUtilityMonoOn (uCES α κ ρ) (nonnegOrthant ι) := by
  by_cases hpos : ∃ jBar, 0 < α jBar
  · exact (isUtilityWeaklyStrictMonoOn_uCES hα hpos hκ hρ0).mono_of_continuousOn
      (hasNonnegOrthantDom_uCES α κ ρ) (continuousOnDom_uCES hα hκ hρ0)
  · push Not at hpos
    have hall : ∀ j, α j = 0 := fun j ↦ le_antisymm (hpos j) (hα j)
    refine isUtilityMonoOn_iff.mpr fun y hy δ _ hyd ↦ ?_
    rw [uCES_apply_of_mem α κ ρ hy, uCES_apply_of_mem α κ ρ hyd,
      uCESVal_of_active_nonzero α κ ρ (fun j hj ↦ absurd hj (not_lt.mpr (hall j).le)),
      uCESVal_of_active_nonzero α κ ρ (fun j hj ↦ absurd hj (not_lt.mpr (hall j).le))]
    simp [hall]

private lemma exists_pos_of_nonneg_ne_zero {ι : Type*} {δ : ι → ℝ}
    (hδ_nn : δ ∈ nonnegOrthant ι) (hδ_ne : δ ≠ 0) : ∃ jBar, 0 < δ jBar := by
  by_contra hnot; push Not at hnot
  exact hδ_ne (funext fun j ↦ le_antisymm (hnot j) (mem_nonnegOrthant_iff.mp hδ_nn j))

/-- Strict monotonicity of `uCES` on `nonnegOrthant ι` when `∀ j, 0 < α j`, `0 < κ`, and
`0 < ρ` (`\label{prop: ces mono1}` (iii), positive `ρ` case). -/
theorem isUtilityStrictMonoOn_uCES_nonnegOrthant {α : ι → ℝ} (hα : ∀ j, 0 < α j) {κ ρ : ℝ}
    (hκ : 0 < κ) (hρ0 : 0 < ρ) :
    IsUtilityStrictMonoOn (uCES α κ ρ) (nonnegOrthant ι) := by
  refine isUtilityStrictMonoOn_iff.mpr fun y hy δ ⟨hδ_nn, hδ_ne⟩ hyd ↦ ?_
  obtain ⟨jBar, hjBar_δ⟩ := exists_pos_of_nonneg_ne_zero hδ_nn hδ_ne
  rw [uCES_apply_of_mem α κ ρ hy, uCES_apply_of_mem α κ ρ hyd, EReal.coe_lt_coe_iff]
  exact uCESVal_lt_of_pos_rho (fun j ↦ (hα j).le) hκ hρ0 hy hδ_nn (hα jBar) hjBar_δ

/-- Strict monotonicity of `uCES` on `posOrthant ι` when `∀ j, 0 < α j`, `0 < κ`, and
`ρ ≠ 0` (covering `ρ < 0` in `\label{prop: ces mono1}` (iii)). -/
theorem isUtilityStrictMonoOn_uCES_posOrthant {α : ι → ℝ} (hα : ∀ j, 0 < α j) {κ ρ : ℝ}
    (hκ : 0 < κ) (hρ0 : ρ ≠ 0) :
    IsUtilityStrictMonoOn (uCES α κ ρ) (posOrthant ι) := by
  rcases lt_or_gt_of_ne hρ0 with hρ_neg | hρ_pos
  · refine isUtilityStrictMonoOn_iff.mpr fun y hy δ ⟨hδ_nn, hδ_ne⟩ hyd ↦ ?_
    obtain ⟨jBar, hjBar_δ⟩ := exists_pos_of_nonneg_ne_zero hδ_nn hδ_ne
    rw [uCES_apply_of_mem α κ ρ (posOrthant_subset_nonnegOrthant ι hy),
      uCES_apply_of_mem α κ ρ (posOrthant_subset_nonnegOrthant ι hyd), EReal.coe_lt_coe_iff]
    exact uCESVal_lt_of_neg_rho (fun j ↦ (hα j).le) hκ hρ_neg
      (posOrthant_subset_nonnegOrthant ι hy) hδ_nn (fun j _ ↦ (mem_posOrthant_iff.mp hy j).ne')
      (hα jBar) hjBar_δ
  · exact isUtilityStrictMonoOn_iff.mpr fun y hy δ hδ hyd ↦
      (isUtilityStrictMonoOn_iff.mp (isUtilityStrictMonoOn_uCES_nonnegOrthant hα hκ hρ_pos))
        y (posOrthant_subset_nonnegOrthant ι hy) δ hδ (posOrthant_subset_nonnegOrthant ι hyd)

/-- Counterexample witness for the source erratum in `\label{prop: ces mono1}` (iii): when
`[Nontrivial ι]` and `ρ < 0`, `uCES α κ ρ` is NOT strictly monotone on `nonnegOrthant ι`. -/
theorem not_isUtilityStrictMonoOn_uCES_nonnegOrthant_of_neg [Nontrivial ι] {α : ι → ℝ}
    (hα : ∀ j, 0 < α j) (κ : ℝ) {ρ : ℝ} (hρ : ρ < 0) :
    ¬ IsUtilityStrictMonoOn (uCES α κ ρ) (nonnegOrthant ι) := by
  classical
  intro hmono; obtain ⟨j₁, j₂, hne⟩ := exists_pair_ne ι
  let y : ι → ℝ := fun j ↦ if j = j₁ then 0 else 1
  let δ : ι → ℝ := Pi.single j₂ 1
  have hy : y ∈ nonnegOrthant ι := mem_nonnegOrthant_iff.mpr fun j ↦ by
    dsimp [y]; split_ifs <;> norm_num
  have hδ_nn : δ ∈ nonnegOrthant ι := mem_nonnegOrthant_iff.mpr fun j ↦ by
    by_cases hj : j = j₂ <;> simp [δ, hj]
  have hyd : y + δ ∈ nonnegOrthant ι := mem_nonnegOrthant_iff.mpr fun j ↦
    add_nonneg (mem_nonnegOrthant_iff.mp hy j) (mem_nonnegOrthant_iff.mp hδ_nn j)
  have hlt := (isUtilityStrictMonoOn_iff.mp hmono) y hy δ
    ⟨hδ_nn, fun h0 ↦ by simpa [δ] using congr_fun h0 j₂⟩ hyd
  rw [uCES_apply_of_mem α κ ρ hy, uCES_apply_of_mem α κ ρ hyd,
    uCESVal_eq_zero_of_neg_rho_of_exists α κ hρ ⟨j₁, hα j₁, by simp [y]⟩,
    uCESVal_eq_zero_of_neg_rho_of_exists α κ hρ ⟨j₁, hα j₁, by simp [y, δ, hne]⟩] at hlt
  exact lt_irrefl _ hlt

end Monotonicity

/-! ### Concavity and strict concavity -/

section Concavity

private lemma rpow_convexOn_Ioi_of_neg {ρ : ℝ} (hρ : ρ < 0) :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ ρ) :=
  MonotoneOn.convexOn_of_deriv (convex_Ioi (0 : ℝ))
    (fun _ hx ↦ (Real.continuousAt_rpow_const _ _
      (Or.inl (mem_Ioi.mp hx).ne')).continuousWithinAt)
    (fun _ hx ↦ (Real.hasDerivAt_rpow_const
      (Or.inl (mem_Ioi.mp (interior_subset hx)).ne')).differentiableAt.differentiableWithinAt)
    fun _ hx _ _ hxy ↦ by
      rw [Real.deriv_rpow_const, Real.deriv_rpow_const]
      exact mul_le_mul_of_nonpos_left
        (Real.rpow_le_rpow_of_nonpos (mem_Ioi.mp (interior_subset hx)) hxy (by linarith)) hρ.le

private lemma rpow_strictConvexOn_Ioi_of_neg {ρ : ℝ} (hρ : ρ < 0) :
    StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ ρ) :=
  StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi (0 : ℝ))
    (fun _ hx ↦ (Real.continuousAt_rpow_const _ _
      (Or.inl (mem_Ioi.mp hx).ne')).continuousWithinAt)
    fun _ hx _ _ hxy ↦ by
      rw [Real.deriv_rpow_const, Real.deriv_rpow_const]
      exact mul_lt_mul_of_neg_left
        (Real.rpow_lt_rpow_of_neg (mem_Ioi.mp (interior_subset hx)) hxy (by linarith)) hρ

private lemma concaveOn_comp_rpow_of_nonneg {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} {g : E → ℝ} (hg_conc : ConcaveOn ℝ S g) (hg_nn : ∀ y ∈ S, 0 ≤ g y)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) : ConcaveOn ℝ S (fun y ↦ (g y) ^ κ) :=
  ⟨hg_conc.1, fun x hx y hy a b ha hb hab ↦ by
    have hle : a * g x + b * g y ≤ g (a • x + b • y) := by
      simpa [smul_eq_mul] using hg_conc.2 hx hy ha hb hab
    simpa only [smul_eq_mul] using ((Real.concaveOn_rpow hκ0 hκ1).2 (hg_nn x hx) (hg_nn y hy)
      ha hb hab).trans (Real.rpow_le_rpow
        (add_nonneg (mul_nonneg ha (hg_nn x hx)) (mul_nonneg hb (hg_nn y hy))) hle hκ0)⟩

variable {ι : Type*} [Fintype ι]

private lemma concaveOn_ces_root_posOrthant_of_neg {α : ι → ℝ} (hα : ∀ j, 0 ≤ α j)
    (hα_pos : ∃ jBar, 0 < α jBar) {ρ : ℝ} (hρ : ρ < 0) :
    ConcaveOn ℝ (posOrthant ι) (fun y : ι → ℝ ↦ (∑ j, α j * (y j) ^ ρ) ^ (1 / ρ)) := by
  obtain ⟨jBar, hjBar⟩ := hα_pos
  let S : (ι → ℝ) → ℝ := fun y ↦ ∑ j, α j * (y j) ^ ρ
  let h : (ι → ℝ) → ℝ := fun y ↦ (S y) ^ (1 / ρ)
  have hS_pos : ∀ y ∈ posOrthant ι, 0 < S y := fun y hy ↦ sum_pos_of_pos_term hα hjBar ρ
    (fun j ↦ (mem_posOrthant_iff.mp hy j).le) (mem_posOrthant_iff.mp hy jBar)
  have hS_conv : ConvexOn ℝ (posOrthant ι) S :=
    ⟨convex_posOrthant ι, fun x hx y hy a b ha hb hab ↦ by
      rw [smul_eq_mul, smul_eq_mul, show a * S x + b * S y = ∑ j, α j * (a * (x j) ^ ρ +
        b * (y j) ^ ρ) from by
        simp only [S, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring]
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hα j)
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using (rpow_convexOn_Ioi_of_neg hρ).2
        (mem_posOrthant_iff.mp hx j) (mem_posOrthant_iff.mp hy j) ha hb hab⟩
  have hh_qc : QuasiconcaveOn ℝ (posOrthant ι) h := by
    rw [quasiconcaveOn_iff_min_le]
    refine ⟨convex_posOrthant ι, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h1 := hS_conv.2 hx hy ha hb hab; simp only [smul_eq_mul] at h1
    have hS_le : S (a • x + b • y) ≤ max (S x) (S y) := by
      calc S (a • x + b • y) ≤ a * S x + b * S y := h1
        _ ≤ a * max (S x) (S y) + b * max (S x) (S y) := by gcongr <;> simp
        _ = max (S x) (S y) := by linear_combination max (S x) (S y) * hab
    have hmin_eq : min (h x) (h y) = (max (S x) (S y)) ^ (1 / ρ) := by
      rcases le_total (S x) (S y) with hxy | hyx
      · rw [max_eq_right hxy, min_eq_right
          (Real.rpow_le_rpow_of_nonpos (hS_pos x hx) hxy (one_div_neg.mpr hρ).le)]
      · rw [max_eq_left hyx, min_eq_left
          (Real.rpow_le_rpow_of_nonpos (hS_pos y hy) hyx (one_div_neg.mpr hρ).le)]
    simpa only [hmin_eq] using Real.rpow_le_rpow_of_nonpos
      (hS_pos _ (convex_posOrthant ι hx hy ha hb hab)) hS_le (one_div_neg.mpr hρ).le
  refine Convex.concaveOn_of_quasiconcaveOn_of_pos_homog_of_pos hh_qc
    (fun y hy t ht ↦ mem_posOrthant_iff.mpr fun j ↦ mul_pos ht (mem_posOrthant_iff.mp hy j))
    (fun y hy t ht ↦ ?_) fun y hy ↦ Real.rpow_pos_of_pos (hS_pos y hy) _
  have hsum : S (t • y) = t ^ ρ * S y := by
    simp only [S, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.mul_rpow ht.le (mem_posOrthant_iff.mp hy j).le]; ring
  change (S (t • y)) ^ (1 / ρ) = t * (S y) ^ (1 / ρ)
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg ht.le ρ) (hS_pos y hy).le,
    ← Real.rpow_mul ht.le, mul_one_div_cancel hρ.ne, Real.rpow_one]

/-- Concavity of `uCES` on `nonnegOrthant ι` for `∀ j, 0 ≤ α j`, `0 < κ ≤ 1`, and
`ρ ≤ 1, ρ ≠ 0` (`\label{prop: ces conc1}` (i)). -/
theorem isConcaveUtility_uCES {α : ι → ℝ} (hα : ∀ j, 0 ≤ α j) {κ ρ : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hρ1 : ρ ≤ 1) (hρ0 : ρ ≠ 0) :
    IsConcaveUtility (uCES α κ ρ) := by
  refine isConcaveUtility_iff.mpr
    ⟨(hasNonnegOrthantDom_iff.mp (hasNonnegOrthantDom_uCES α κ ρ)).1, ?_⟩
  rw [(hasNonnegOrthantDom_iff.mp (hasNonnegOrthantDom_uCES α κ ρ)).2]
  refine ConcaveOn.congr ?_ fun y hy ↦ (uCES_toReal_of_mem α κ ρ hy).symm
  rcases lt_or_gt_of_ne hρ0 with hρ_neg | hρ_pos
  · by_cases hall : ∀ j, α j = 0
    · exact (concaveOn_const (0 : ℝ) (convex_nonnegOrthant ι)).congr fun y _ ↦ by
        rw [uCESVal_of_active_nonzero α κ ρ fun j hj ↦ absurd hj (not_lt.mpr (hall j).le)]
        simp [hall, Real.zero_rpow (div_ne_zero hκ0.ne' hρ0)]
    · push Not at hall; obtain ⟨j₀, hj₀⟩ := hall
      have hconc_pos : ConcaveOn ℝ (posOrthant ι) (uCESVal α κ ρ) :=
        (concaveOn_comp_rpow_of_nonneg (concaveOn_ces_root_posOrthant_of_neg hα
          ⟨j₀, lt_of_le_of_ne (hα j₀) (Ne.symm hj₀)⟩ hρ_neg)
          (fun y hy ↦ Real.rpow_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hα j)
            (Real.rpow_nonneg (mem_posOrthant_iff.mp hy j).le ρ)) _) hκ0.le hκ1).congr
          fun y hy ↦ by
            dsimp only; rw [uCESVal_posOrthant α κ ρ hy, ← Real.rpow_mul (Finset.sum_nonneg
              fun j _ ↦ mul_nonneg (hα j) (Real.rpow_nonneg (mem_posOrthant_iff.mp hy j).le ρ)),
              one_div_mul_eq_div]
      refine ⟨convex_nonnegOrthant ι, fun x hx y hy a b ha hb hab ↦ ?_⟩
      let ones : ι → ℝ := fun _ ↦ 1
      have hshift : ∀ z ∈ nonnegOrthant ι, ∀ t : ℝ, 0 < t → z + t • ones ∈ posOrthant ι :=
        fun z hz t ht ↦ mem_posOrthant_iff.mpr fun j ↦ by
          simpa [ones] using add_pos_of_nonneg_of_pos (mem_nonnegOrthant_iff.mp hz j) ht
      have hlim : ∀ z ∈ nonnegOrthant ι, Tendsto (fun t : ℝ ↦ uCESVal α κ ρ (z + t • ones))
          (𝓝[>] 0) (𝓝 (uCESVal α κ ρ z)) := fun z hz ↦
        (continuousOn_uCESVal hα hκ0 hρ0 z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨by
          have hc : Continuous (fun t : ℝ ↦ z + t • ones) :=
            continuous_const.add (continuous_id.smul continuous_const)
          simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦
            posOrthant_subset_nonnegOrthant ι (hshift z hz t ht))⟩)
      simpa only [smul_eq_mul] using le_of_tendsto_of_tendsto
        (((hlim x hx).const_mul a).add ((hlim y hy).const_mul b))
        (hlim (a • x + b • y) (convex_nonnegOrthant ι hx hy ha hb hab))
        (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ by
          dsimp only
          rw [show (a • x + b • y) + t • ones = a • (x + t • ones) + b • (y + t • ones) by
            ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ones, mul_one]
            linear_combination -t * hab]
          simpa only [smul_eq_mul] using hconc_pos.2 (hshift x hx t ht) (hshift y hy t ht)
            ha hb hab))
  · have hdom_eq : {q : ι → ℝ | ∀ i, 0 ≤ q i} = nonnegOrthant ι := by ext q; simp
    refine (concaveOn_comp_rpow_of_nonneg
      (hdom_eq ▸ Convex.concaveOn_weightedPowerMean (ι := ι) ((one_le_div hρ_pos).mpr hρ1) hα)
      (fun y hy ↦ Convex.weightedPowerMean_nonneg (1 / ρ) hα (mem_nonnegOrthant_iff.mp hy))
      hκ0.le hκ1).congr fun y hy ↦ ?_
    dsimp only; rw [uCESVal_of_nonneg_rho α κ hρ_pos.le y, Convex.weightedPowerMean_apply,
      one_div_one_div, ← Real.rpow_mul (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hα j) (Real.rpow_nonneg (mem_nonnegOrthant_iff.mp hy j) ρ)),
      one_div_mul_eq_div]

private lemma strictConcave_step_aux {S : Set (ι → ℝ)} {α : ι → ℝ} (hα : ∀ j, 0 < α j)
    {κ ρ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hρ0 : ρ ≠ 0)
    (hg_conc : ConcaveOn ℝ S (fun y ↦ (∑ j, α j * (y j) ^ ρ) ^ (1 / ρ)))
    (hS_sub : S ⊆ nonnegOrthant ι)
    (hstrict_pow : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      ∑ j, α j * (a * x j + b * y j) ^ ρ ≠
        a * (∑ j, α j * (x j) ^ ρ) + b * (∑ j, α j * (y j) ^ ρ)) :
    StrictConcaveOn ℝ S (fun y ↦ (∑ j, α j * (y j) ^ ρ) ^ (κ / ρ)) := by
  let g : (ι → ℝ) → ℝ := fun y ↦ (∑ j, α j * (y j) ^ ρ) ^ (1 / ρ)
  have hsum_nn : ∀ z ∈ S, 0 ≤ ∑ j, α j * (z j) ^ ρ := fun z hz ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hα j).le (Real.rpow_nonneg (mem_nonnegOrthant_iff.mp (hS_sub hz) j) ρ)
  have hg_nn : ∀ y ∈ S, 0 ≤ g y := fun y hy ↦ Real.rpow_nonneg (hsum_nn y hy) _
  have heq_pow : ∀ y ∈ S, (g y) ^ κ = (∑ j, α j * (y j) ^ ρ) ^ (κ / ρ) := fun y hy ↦ by
    dsimp [g]; rw [← Real.rpow_mul (hsum_nn y hy), one_div_mul_eq_div]
  refine ⟨hg_conc.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hcomb_mem : a • x + b • y ∈ S := hg_conc.1 hx hy ha.le hb.le hab
  dsimp only; rw [← heq_pow x hx, ← heq_pow y hy, ← heq_pow (a • x + b • y) hcomb_mem]
  have h1 : a * (g x) ^ κ + b * (g y) ^ κ ≤ (a * g x + b * g y) ^ κ := by
    simpa only [smul_eq_mul] using
      (Real.concaveOn_rpow hκ0.le hκ1.le).2 (hg_nn x hx) (hg_nn y hy) ha.le hb.le hab
  have hcomb_nn : 0 ≤ a * g x + b * g y :=
    add_nonneg (mul_nonneg ha.le (hg_nn x hx)) (mul_nonneg hb.le (hg_nn y hy))
  have hle_g : a * g x + b * g y ≤ g (a • x + b • y) := by
    simpa only [smul_eq_mul] using hg_conc.2 hx hy ha.le hb.le hab
  have h2 := Real.rpow_le_rpow hcomb_nn hle_g hκ0.le
  by_cases hxy_eq : g x = g y
  · have hneq_mid : g (a • x + b • y) ≠ a * g x + b * g y := fun hmid_eq ↦ by
      have hpow_eq2 : ∑ j, α j * (x j) ^ ρ = ∑ j, α j * (y j) ^ ρ := by
        have h := congrArg (fun t : ℝ ↦ t ^ ρ) hxy_eq; simp only [g, one_div] at h
        rwa [Real.rpow_inv_rpow (hsum_nn x hx) hρ0, Real.rpow_inv_rpow (hsum_nn y hy) hρ0] at h
      have hpow_eq1 : ∑ j, α j * (a * x j + b * y j) ^ ρ = ∑ j, α j * (x j) ^ ρ := by
        rw [show a * g x + b * g y = g y by rw [hxy_eq]; linear_combination g y * hab] at hmid_eq
        have h := congrArg (fun t : ℝ ↦ t ^ ρ) hmid_eq
        simp only [g, one_div, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
        rw [Real.rpow_inv_rpow (by simpa [smul_eq_mul] using hsum_nn _ hcomb_mem) hρ0,
          Real.rpow_inv_rpow (hsum_nn y hy) hρ0] at h
        exact h.trans hpow_eq2.symm
      exact hstrict_pow x hx y hy hxy a b ha hb hab (by
        rw [hpow_eq1, ← hpow_eq2]; linear_combination -((∑ j, α j * (x j) ^ ρ) * hab))
    simpa only [smul_eq_mul] using
      h1.trans_lt (Real.rpow_lt_rpow hcomb_nn (lt_of_le_of_ne hle_g hneq_mid.symm) hκ0)
  · simpa only [smul_eq_mul] using ((by simpa only [smul_eq_mul] using
      (Real.strictConcaveOn_rpow hκ0 hκ1).2 (hg_nn x hx) (hg_nn y hy) hxy_eq ha hb hab :
      a * (g x) ^ κ + b * (g y) ^ κ < (a * g x + b * g y) ^ κ)).trans_le h2

private lemma sum_rpow_ne_of_lt {S : Set (ι → ℝ)} {α : ι → ℝ} (hα : ∀ j, 0 < α j) (f : ℝ → ℝ)
    (hf_le : ∀ x ∈ S, ∀ y ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ j,
      a * f (x j) + b * f (y j) ≤ f (a * x j + b * y j))
    (hf_lt : ∀ x ∈ S, ∀ y ∈ S, ∀ j, x j ≠ y j → ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      a * f (x j) + b * f (y j) < f (a * x j + b * y j))
    {x y : ι → ℝ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    ∑ j, α j * f (a * x j + b * y j) ≠ a * (∑ j, α j * f (x j)) + b * (∑ j, α j * f (y j)) := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hxy
  rw [show a * (∑ j, α j * f (x j)) + b * (∑ j, α j * f (y j)) =
      ∑ j, α j * (a * f (x j) + b * f (y j)) by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring]
  exact ne_of_gt (Finset.sum_lt_sum
    (fun j _ ↦ mul_le_mul_of_nonneg_left (hf_le x hx y hy a b ha.le hb.le hab j) (hα j).le)
    ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_left (hf_lt x hx y hy j₀ hj₀ a b ha hb hab)
      (hα j₀)⟩)

/-- Strict concavity of `uCES` on `nonnegOrthant ι` (`∀ j, 0 < α j`, `0 < κ < 1`,
`0 < ρ < 1`, `\label{prop: ces conc1}` (ii)). -/
theorem isStrictConcaveUtilityOn_uCES_nonnegOrthant {α : ι → ℝ} (hα : ∀ j, 0 < α j) {κ ρ : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    IsStrictConcaveUtilityOn (uCES α κ ρ) (nonnegOrthant ι) := by
  refine isStrictConcaveUtilityOn_iff.mpr
    ⟨(hasNonnegOrthantDom_iff.mp (hasNonnegOrthantDom_uCES α κ ρ)).1,
      (hasNonnegOrthantDom_iff.mp (hasNonnegOrthantDom_uCES α κ ρ)).2 ▸ Subset.rfl, ?_⟩
  refine StrictConcaveOn.congr ?_ fun y hy ↦ by
    rw [uCES_toReal_of_mem α κ ρ hy, uCESVal_of_nonneg_rho α κ hρ0.le y]
  have hdom_eq : {q : ι → ℝ | ∀ i, 0 ≤ q i} = nonnegOrthant ι := by ext q; simp
  refine strictConcave_step_aux hα hκ0 hκ1 hρ0.ne'
    ((hdom_eq ▸ Convex.concaveOn_weightedPowerMean (ι := ι) ((one_le_div hρ0).mpr hρ1.le)
      fun j ↦ (hα j).le).congr fun y _ ↦ by rw [Convex.weightedPowerMean_apply, one_div_one_div])
    Subset.rfl fun x hx y hy hxy a b ha hb hab ↦ sum_rpow_ne_of_lt (S := nonnegOrthant ι) hα
      (fun t : ℝ ↦ t ^ ρ)
      (fun u hu v hv c d hc hd hcd j ↦ by
        simpa only [smul_eq_mul] using (Real.concaveOn_rpow hρ0.le hρ1.le).2
          (mem_nonnegOrthant_iff.mp hu j) (mem_nonnegOrthant_iff.mp hv j) hc hd hcd)
      (fun u hu v hv j hj c d hc hd hcd ↦ by
        simpa only [smul_eq_mul] using (Real.strictConcaveOn_rpow hρ0 hρ1).2
          (mem_nonnegOrthant_iff.mp hu j) (mem_nonnegOrthant_iff.mp hv j) hj hc hd hcd)
      hx hy hxy ha hb hab

/-- Strict concavity of `uCES` on `posOrthant ι` (`∀ j, 0 < α j`, `0 < κ < 1`, `ρ < 0`,
`\label{prop: ces conc1}` (iii)). -/
theorem isStrictConcaveUtilityOn_uCES_posOrthant {α : ι → ℝ} (hα : ∀ j, 0 < α j) {κ ρ : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hρ : ρ < 0) :
    IsStrictConcaveUtilityOn (uCES α κ ρ) (posOrthant ι) := by
  refine isStrictConcaveUtilityOn_iff.mpr
    ⟨(hasNonnegOrthantDom_iff.mp (hasNonnegOrthantDom_uCES α κ ρ)).1,
      (hasNonnegOrthantDom_iff.mp (hasNonnegOrthantDom_uCES α κ ρ)).2 ▸
        posOrthant_subset_nonnegOrthant ι, ?_⟩
  refine StrictConcaveOn.congr ?_ fun y hy ↦ by
    rw [uCES_toReal_of_mem α κ ρ (posOrthant_subset_nonnegOrthant ι hy),
      uCESVal_posOrthant α κ ρ hy]
  rcases isEmpty_or_nonempty ι with hEmpty | _
  · exact ⟨convex_posOrthant ι, fun x _ y _ hxy ↦
      absurd (funext fun i ↦ (hEmpty.false i).elim) hxy⟩
  · refine strictConcave_step_aux hα hκ0 hκ1 hρ.ne (concaveOn_ces_root_posOrthant_of_neg
      (fun j ↦ (hα j).le) ⟨Classical.arbitrary ι, hα _⟩ hρ) (posOrthant_subset_nonnegOrthant ι)
      fun x hx y hy hxy a b ha hb hab ↦ ?_
    have hne := sum_rpow_ne_of_lt (S := posOrthant ι) hα (fun t : ℝ ↦ -(t ^ ρ))
      (fun u hu v hv c d hc hd hcd j ↦ by
        have := (rpow_convexOn_Ioi_of_neg hρ).2 (mem_posOrthant_iff.mp hu j)
          (mem_posOrthant_iff.mp hv j) hc hd hcd
        simp only [smul_eq_mul] at this; linarith)
      (fun u hu v hv j hj c d hc hd hcd ↦ by
        have := (rpow_strictConvexOn_Ioi_of_neg hρ).2 (mem_posOrthant_iff.mp hu j)
          (mem_posOrthant_iff.mp hv j) hj hc hd hcd
        simp only [smul_eq_mul] at this; linarith) hx hy hxy ha hb hab
    simp only [mul_neg, Finset.sum_neg_distrib] at hne
    intro heq; apply hne; rw [heq]; ring

end Concavity

end Papers.arxiv_2401_13831
