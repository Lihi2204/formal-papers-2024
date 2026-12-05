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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Papers.arxiv_2401_13831.Defs

import PaperLib.Analysis.Convex.PowerMean
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cobb–Douglas Utility Function: Properties, Monotonicity, and Concavity

Formalization of the Cobb–Douglas utility function `uCD α y = ∏ j, (y j) ^ (α j)` on
`nonnegOrthant ι` from Section 3.1 and the Appendix of Lampariello–Sagratella–Sasso–Shikhman
(`arXiv:2401.13831`), establishing its domain, continuity, differentiability, barrier property,
monotonicity, concavity, strict concavity, and pseudoconcavity under standard Lean axioms.
Scalarization, uniqueness, Pareto recovery, and inverse scalarization theorems live in
`Papers/arxiv_2401_13831/CobbDouglasSol.lean`.

## Main declarations

- Definition and API: `Papers.arxiv_2401_13831.uCD`, `Papers.arxiv_2401_13831.uCD_def`,
  `Papers.arxiv_2401_13831.uCD_apply`, `Papers.arxiv_2401_13831.uCD_apply_of_mem`,
  `Papers.arxiv_2401_13831.uCD_apply_of_notMem`,
  `Papers.arxiv_2401_13831.uCD_toReal_of_mem`.
- Domain, regularity, and barrier:
  `Papers.arxiv_2401_13831.hasNonnegOrthantDom_uCD`,
  `Papers.arxiv_2401_13831.continuousOnDom_uCD`,
  `Papers.arxiv_2401_13831.hasFDerivAt_uCD_toReal`,
  `Papers.arxiv_2401_13831.contDiffOn_uCD_posOrthant`,
  `Papers.arxiv_2401_13831.isBarrierUtility_uCD`.
- Monotonicity:
  `Papers.arxiv_2401_13831.isUtilityMonoOn_uCD`,
  `Papers.arxiv_2401_13831.isUtilityWeaklyStrictMonoOn_uCD`,
  `Papers.arxiv_2401_13831.isUtilityStrictMonoOn_uCD_posOrthant`.
- Concavity and pseudoconcavity:
  `Papers.arxiv_2401_13831.isConcaveUtility_uCD`,
  `Papers.arxiv_2401_13831.isStrictConcaveUtilityOn_uCD_posOrthant`,
  `Papers.arxiv_2401_13831.isPseudoconcaveRealOn_uCD_posOrthant`.

## Source correspondence

- `main3.tex` (`arXiv:2401.13831`, Section 3.1 lines 436–511
  and Appendix lines 1597–1642): `\eqref{eq:CobbDoug}`, and `\label{prop: cobb conc1}`.

## Formalization Notes

None in this module; see `Papers/arxiv_2401_13831/CobbDouglasSol.lean` and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_13831

open Filter Set Topology

/-! ### Definition and evaluation API -/

section CobbDouglasDef

variable {ι : Type*} [Fintype ι]

/-- The Cobb–Douglas utility function `u_CD(y) = ∏ j, (y j) ^ (α j)` on `nonnegOrthant ι` and
`⊥` outside (`\eqref{eq:CobbDoug}`). -/
noncomputable def uCD (α : ι → ℝ) (y : ι → ℝ) : EReal :=
  @ite EReal (y ∈ nonnegOrthant ι) (Classical.propDecidable _)
    ((∏ j, (y j) ^ (α j) : ℝ) : EReal) ⊥

/-- Definitional equality for `uCD`. -/
theorem uCD_def (α : ι → ℝ) :
    uCD α = fun y ↦
      @ite EReal (y ∈ nonnegOrthant ι) (Classical.propDecidable _)
        ((∏ j, (y j) ^ (α j) : ℝ) : EReal) ⊥ := (rfl)

/-- Unconditional evaluation lemma for `uCD`. -/
theorem uCD_apply (α y : ι → ℝ) :
    uCD α y =
      @ite EReal (y ∈ nonnegOrthant ι) (Classical.propDecidable _)
        ((∏ j, (y j) ^ (α j) : ℝ) : EReal) ⊥ := (rfl)

/-- Evaluation of `uCD` inside `nonnegOrthant ι`. -/
@[simp, grind =]
theorem uCD_apply_of_mem {α y : ι → ℝ} (hy : y ∈ nonnegOrthant ι) :
    uCD α y = ((∏ j, (y j) ^ (α j) : ℝ) : EReal) := by
  classical
  rw [uCD_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hy h

/-- Evaluation of `uCD` outside `nonnegOrthant ι`. -/
@[simp, grind =]
theorem uCD_apply_of_notMem {α y : ι → ℝ} (hy : y ∉ nonnegOrthant ι) : uCD α y = ⊥ := by
  classical
  rw [uCD_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hy

/-- Real value of `uCD` inside `nonnegOrthant ι`. -/
theorem uCD_toReal_of_mem {α y : ι → ℝ} (hy : y ∈ nonnegOrthant ι) :
    (uCD α y).toReal = ∏ j, (y j) ^ (α j) := by
  rw [uCD_apply_of_mem hy, EReal.toReal_coe]

end CobbDouglasDef

/-! ### Domain, regularity, and barrier properties -/

section CobbDouglasProps

variable {ι : Type*} [Fintype ι]

/-- The Cobb–Douglas utility function has effective domain `nonnegOrthant ι` and never takes `⊤`
(`\label{prop:list-cd}` (i)). -/
theorem hasNonnegOrthantDom_uCD (α : ι → ℝ) : HasNonnegOrthantDom (uCD α) := by
  refine hasNonnegOrthantDom_iff.mpr ⟨fun y ↦ ?_, ?_⟩
  · by_cases hy : y ∈ nonnegOrthant ι
    · rw [uCD_apply_of_mem hy]; exact EReal.coe_ne_top _
    · rw [uCD_apply_of_notMem hy]; exact ne_of_lt bot_lt_top
  · ext y
    rw [mem_effDom_iff]
    by_cases hy : y ∈ nonnegOrthant ι
    · rw [uCD_apply_of_mem hy]
      exact iff_of_true (EReal.coe_ne_bot _) hy
    · rw [uCD_apply_of_notMem hy]
      exact iff_of_false (fun h ↦ h rfl) hy

private lemma continuous_finset_prod' {α X : Type*} [TopologicalSpace X]
    (s : Finset α) (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ ∏ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have hmul : Continuous (fun x ↦ f a x * ∏ b ∈ s, f b x) :=
      (hf a (Finset.mem_insert_self a s)).mul
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    have heq : (fun x ↦ ∏ b ∈ insert a s, f b x) = fun x ↦ f a x * ∏ b ∈ s, f b x :=
      funext fun x ↦ Finset.prod_insert ha
    rw [heq]
    exact hmul

/-- For nonnegative exponents `∀ j, 0 ≤ α j`, `uCD α` is continuous on its domain
(`\label{prop:list-cd}` (ii)). -/
theorem continuousOnDom_uCD {α : ι → ℝ} (hα : ∀ j, 0 ≤ α j) : ContinuousOnDom (uCD α) := by
  rw [continuousOnDom_def, (hasNonnegOrthantDom_iff.mp (hasNonnegOrthantDom_uCD α)).2]
  have hcont : Continuous (fun y : ι → ℝ ↦ ∏ j, (y j) ^ (α j)) :=
    continuous_finset_prod' Finset.univ (fun j (y : ι → ℝ) ↦ (y j) ^ (α j)) fun j _ ↦
      (Real.continuous_rpow_const (hα j)).comp (continuous_apply j)
  refine hcont.continuousOn.congr fun y hy ↦ ?_
  exact uCD_toReal_of_mem hy

private lemma uCD_toReal_eq_exp_sum_log (α : ι → ℝ) {y : ι → ℝ} (hy : y ∈ posOrthant ι) :
    (uCD α y).toReal = Real.exp (∑ j, α j * Real.log (y j)) := by
  rw [uCD_toReal_of_mem (posOrthant_subset_nonnegOrthant ι hy), Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_def_of_pos (mem_posOrthant_iff.mp hy j), mul_comm]

private lemma uCD_toReal_pos_of_posOrthant (α : ι → ℝ) {y : ι → ℝ} (hy : y ∈ posOrthant ι) :
    0 < (uCD α y).toReal := by
  rw [uCD_toReal_eq_exp_sum_log α hy]
  exact Real.exp_pos _

private lemma hasFDerivAt_sum_log (α : ι → ℝ) {y : ι → ℝ} (hy : y ∈ posOrthant ι) :
    HasFDerivAt (fun z : ι → ℝ ↦ ∑ j, α j * Real.log (z j))
      (∑ j, (α j / y j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) y := by
  classical
  have hterm : ∀ j : ι, HasFDerivAt (fun z : ι → ℝ ↦ α j * Real.log (z j))
      ((α j / y j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) y := fun j ↦ by
    have hj_pos : 0 < y j := mem_posOrthant_iff.mp hy j
    have hcomp := (Real.hasDerivAt_log hj_pos.ne').comp_hasFDerivAt y
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).hasFDerivAt
    convert hcomp.const_mul (α j) using 1
    · rfl
    · rw [smul_smul, div_eq_mul_inv]
  have hind : ∀ s : Finset ι,
      HasFDerivAt (fun z : ι → ℝ ↦ ∑ j ∈ s, α j * Real.log (z j))
        (∑ j ∈ s, (α j / y j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) y := by
    intro s
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact hasFDerivAt_const (0 : ℝ) y
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hterm a).add ih
  exact hind Finset.univ

/-- Explicit Fréchet derivative of `fun z ↦ (uCD α z).toReal` at `y ∈ posOrthant ι`. -/
theorem hasFDerivAt_uCD_toReal (α : ι → ℝ) {y : ι → ℝ} (hy : y ∈ posOrthant ι) :
    HasFDerivAt (fun z ↦ (uCD α z).toReal)
      ((uCD α y).toReal •
        ∑ j, (α j / y j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) y := by
  have hsum := hasFDerivAt_sum_log α hy
  have hexp := (Real.hasDerivAt_exp (∑ j, α j * Real.log (y j))).comp_hasFDerivAt y hsum
  rw [← uCD_toReal_eq_exp_sum_log α hy] at hexp
  refine hexp.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_posOrthant.mem_nhds hy] with z hz
  exact uCD_toReal_eq_exp_sum_log α hz

/-- The Cobb–Douglas utility function is continuously differentiable on `posOrthant ι`
(`\label{prop:list-cd}` (iii)). -/
theorem contDiffOn_uCD_posOrthant (α : ι → ℝ) :
    ContDiffOn ℝ 1 (fun y ↦ (uCD α y).toReal) (posOrthant ι) := by
  have hsum : ContDiffOn ℝ 1 (fun y : ι → ℝ ↦ ∑ j, α j * Real.log (y j)) (posOrthant ι) := by
    refine ContDiffOn.sum fun j _ ↦ ?_
    have hproj : ContDiff ℝ 1 (fun y : ι → ℝ ↦ y j) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).contDiff
    have hlog : ContDiffOn ℝ 1 (fun y : ι → ℝ ↦ Real.log (y j)) (posOrthant ι) :=
      Real.contDiffOn_log.comp hproj.contDiffOn fun y hy ↦ (mem_posOrthant_iff.mp hy j).ne'
    exact contDiffOn_const.mul hlog
  exact (Real.contDiff_exp.comp_contDiffOn hsum).congr fun y hy ↦ uCD_toReal_eq_exp_sum_log α hy

/-- For strictly positive exponents `∀ j, 0 < α j`, `uCD α` is a barrier utility with threshold
`0` (`\label{prop:list-cd}` (iv)). -/
theorem isBarrierUtility_uCD {α : ι → ℝ} (hα : ∀ j, 0 < α j) : IsBarrierUtility (uCD α) 0 := by
  refine isBarrierUtility_iff.mpr ⟨hasNonnegOrthantDom_uCD α, ?_, ?_⟩
  · intro y ⟨hy_nn, hy_npos⟩
    rw [uCD_apply_of_mem hy_nn]
    have hex0 : ∃ j₀, y j₀ = 0 := by
      by_contra hall
      push Not at hall
      exact hy_npos (mem_posOrthant_iff.mpr fun j ↦
        lt_of_le_of_ne (mem_nonnegOrthant_iff.mp hy_nn j) (Ne.symm (hall j)))
    obtain ⟨j₀, hj₀⟩ := hex0
    have hprod0 : ∏ j, (y j) ^ (α j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hj₀, Real.zero_rpow (hα j₀).ne'])
    rw [hprod0, EReal.coe_zero]
  · intro y hy_pos
    rw [uCD_apply_of_mem (posOrthant_subset_nonnegOrthant ι hy_pos), EReal.coe_lt_coe_iff]
    exact Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (mem_posOrthant_iff.mp hy_pos j) _

end CobbDouglasProps

/-! ### Monotonicity properties -/

section CobbDouglasMono

variable {ι : Type*} [Fintype ι]

/-- For nonnegative exponents `∀ j, 0 ≤ α j`, `uCD α` is monotone on `nonnegOrthant ι`
(`\label{prop: cobb mono1}` (i)). -/
theorem isUtilityMonoOn_uCD {α : ι → ℝ} (hα : ∀ j, 0 ≤ α j) :
    IsUtilityMonoOn (uCD α) (nonnegOrthant ι) := by
  rw [isUtilityMonoOn_iff]
  intro y hy δ hδ hyd
  rw [uCD_apply_of_mem hy, uCD_apply_of_mem hyd, EReal.coe_le_coe_iff]
  refine Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (mem_nonnegOrthant_iff.mp hy j) _)
    fun j _ ↦ ?_
  exact Real.rpow_le_rpow (mem_nonnegOrthant_iff.mp hy j)
    (le_add_of_nonneg_right (mem_nonnegOrthant_iff.mp hδ j)) (hα j)

/-- For nonnegative exponents with at least one `α jBar > 0`, `uCD α` is weakly strictly monotone
on `nonnegOrthant ι` (`\label{prop: cobb mono1}` (ii)). -/
theorem isUtilityWeaklyStrictMonoOn_uCD {α : ι → ℝ} (hα : ∀ j, 0 ≤ α j)
    (hpos : ∃ jBar, 0 < α jBar) :
    IsUtilityWeaklyStrictMonoOn (uCD α) (nonnegOrthant ι) := by
  classical
  rw [isUtilityWeaklyStrictMonoOn_iff]
  intro y hy δ hδ hyd
  rw [uCD_apply_of_mem hy, uCD_apply_of_mem hyd, EReal.coe_lt_coe_iff]
  obtain ⟨jBar, hjBar⟩ := hpos
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (y j) ^ (α j)) (Finset.mem_univ jBar),
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ ((y + δ) j) ^ (α j)) (Finset.mem_univ jBar)]
  have ha_nn : 0 ≤ (y jBar) ^ (α jBar) := Real.rpow_nonneg (mem_nonnegOrthant_iff.mp hy jBar) _
  have hab : (y jBar) ^ (α jBar) < ((y + δ) jBar) ^ (α jBar) :=
    Real.rpow_lt_rpow (mem_nonnegOrthant_iff.mp hy jBar)
      (lt_add_of_pos_right _ (mem_posOrthant_iff.mp hδ jBar)) hjBar
  have hcd : ∏ j ∈ Finset.univ.erase jBar, (y j) ^ (α j) ≤
      ∏ j ∈ Finset.univ.erase jBar, ((y + δ) j) ^ (α j) :=
    Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (mem_nonnegOrthant_iff.mp hy j) _)
      fun j _ ↦ Real.rpow_le_rpow (mem_nonnegOrthant_iff.mp hy j)
        (le_add_of_nonneg_right (mem_posOrthant_iff.mp hδ j).le) (hα j)
  have hd_pos : 0 < ∏ j ∈ Finset.univ.erase jBar, ((y + δ) j) ^ (α j) :=
    Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos
      (add_pos_of_nonneg_of_pos (mem_nonnegOrthant_iff.mp hy j) (mem_posOrthant_iff.mp hδ j)) _
  exact (mul_le_mul_of_nonneg_left hcd ha_nn).trans_lt (mul_lt_mul_of_pos_right hab hd_pos)

/-- For strictly positive exponents `∀ j, 0 < α j`, `uCD α` is strictly monotone on `posOrthant ι`
(`\label{prop: cobb mono1}` (iii)). -/
theorem isUtilityStrictMonoOn_uCD_posOrthant {α : ι → ℝ} (hα : ∀ j, 0 < α j) :
    IsUtilityStrictMonoOn (uCD α) (posOrthant ι) := by
  classical
  rw [isUtilityStrictMonoOn_iff]
  intro y hy δ ⟨hδ_nn, hδ_ne⟩ hyd
  rw [uCD_apply_of_mem (posOrthant_subset_nonnegOrthant ι hy),
    uCD_apply_of_mem (posOrthant_subset_nonnegOrthant ι hyd), EReal.coe_lt_coe_iff]
  have hex : ∃ jBar : ι, 0 < δ jBar := by
    by_contra hall
    push Not at hall
    exact hδ_ne (funext fun j ↦ le_antisymm (hall j) (mem_nonnegOrthant_iff.mp hδ_nn j))
  obtain ⟨jBar, hjBar⟩ := hex
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (y j) ^ (α j)) (Finset.mem_univ jBar),
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ ((y + δ) j) ^ (α j)) (Finset.mem_univ jBar)]
  have ha_nn : 0 ≤ (y jBar) ^ (α jBar) := Real.rpow_nonneg (mem_posOrthant_iff.mp hy jBar).le _
  have hab : (y jBar) ^ (α jBar) < ((y + δ) jBar) ^ (α jBar) :=
    Real.rpow_lt_rpow (mem_posOrthant_iff.mp hy jBar).le
      (lt_add_of_pos_right _ hjBar) (hα jBar)
  have hcd : ∏ j ∈ Finset.univ.erase jBar, (y j) ^ (α j) ≤
      ∏ j ∈ Finset.univ.erase jBar, ((y + δ) j) ^ (α j) :=
    Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (mem_posOrthant_iff.mp hy j).le _)
      fun j _ ↦ Real.rpow_le_rpow (mem_posOrthant_iff.mp hy j).le
        (le_add_of_nonneg_right (mem_nonnegOrthant_iff.mp hδ_nn j)) (hα j).le
  have hd_pos : 0 < ∏ j ∈ Finset.univ.erase jBar, ((y + δ) j) ^ (α j) :=
    Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (mem_posOrthant_iff.mp hyd j) _
  exact (mul_le_mul_of_nonneg_left hcd ha_nn).trans_lt (mul_lt_mul_of_pos_right hab hd_pos)

end CobbDouglasMono

/-! ### Concavity, strict concavity, and pseudoconcavity -/

section CobbDouglasConcavity

private lemma finset_prod_rpow_nonneg {κ : Type*} {s : Finset κ} {f : κ → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Real.mul_rpow ha0 hs0, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

variable {ι : Type*} [Fintype ι]

private lemma concaveOn_uCD_posOrthant_normalized {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hsum : ∑ j, w j = 1) :
    ConcaveOn ℝ (posOrthant ι) (fun y ↦ ∏ j, (y j) ^ (w j)) := by
  let g : (ι → ℝ) → ℝ := fun y ↦ ∏ j, (y j) ^ (w j)
  have hg_pos : ∀ y ∈ posOrthant ι, 0 < g y := fun y hy ↦
    Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (mem_posOrthant_iff.mp hy j) _
  have hqc : QuasiconcaveOn ℝ (posOrthant ι) g := by
    rw [quasiconcaveOn_iff_min_le]
    refine ⟨convex_posOrthant ι, fun x hx y hy c₁ c₂ hc₁ hc₂ hcomb ↦ ?_⟩
    have hz : c₁ • x + c₂ • y ∈ posOrthant ι :=
      convex_posOrthant ι hx hy hc₁ hc₂ hcomb
    have hlog_eq : ∀ z ∈ posOrthant ι, Real.log (g z) = ∑ j, w j * Real.log (z j) :=
      fun z hz' ↦ by
        dsimp [g]
        rw [Real.log_prod fun j _ ↦
          (Real.rpow_pos_of_pos (mem_posOrthant_iff.mp hz' j) _).ne']
        exact Finset.sum_congr rfl fun j _ ↦ Real.log_rpow (mem_posOrthant_iff.mp hz' j) _
    have hlog_le : c₁ * Real.log (g x) + c₂ * Real.log (g y) ≤
        Real.log (g (c₁ • x + c₂ • y)) := by
      rw [hlog_eq x hx, hlog_eq y hy, hlog_eq _ hz, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hconc_j := strictConcaveOn_log_Ioi.concaveOn.2
        (mem_posOrthant_iff.mp hx j) (mem_posOrthant_iff.mp hy j) hc₁ hc₂ hcomb
      simp only [smul_eq_mul] at hconc_j
      have hmul := mul_le_mul_of_nonneg_left hconc_j (hw j)
      simpa only [mul_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        hmul.trans_eq' (by ring)
    rcases le_total (g x) (g y) with hxy | hyx
    · rw [min_eq_left hxy]
      have h1 : c₂ * Real.log (g x) ≤ c₂ * Real.log (g y) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (hg_pos x hx) hxy) hc₂
      have hmin_log : Real.log (g x) ≤ c₁ * Real.log (g x) + c₂ * Real.log (g y) := by
        linarith [show c₁ * Real.log (g x) + c₂ * Real.log (g x) = Real.log (g x) by
          linear_combination Real.log (g x) * hcomb]
      exact (Real.log_le_log_iff (hg_pos x hx) (hg_pos _ hz)).mp (hmin_log.trans hlog_le)
    · rw [min_eq_right hyx]
      have h1 : c₁ * Real.log (g y) ≤ c₁ * Real.log (g x) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (hg_pos y hy) hyx) hc₁
      have hmin_log : Real.log (g y) ≤ c₁ * Real.log (g x) + c₂ * Real.log (g y) := by
        linarith [show c₁ * Real.log (g y) + c₂ * Real.log (g y) = Real.log (g y) by
          linear_combination Real.log (g y) * hcomb]
      exact (Real.log_le_log_iff (hg_pos y hy) (hg_pos _ hz)).mp (hmin_log.trans hlog_le)
  have hcone : ∀ ⦃y : ι → ℝ⦄, y ∈ posOrthant ι → ∀ ⦃t : ℝ⦄, 0 < t → t • y ∈ posOrthant ι :=
    fun _ hy _ ht ↦ mem_posOrthant_iff.mpr fun j ↦ mul_pos ht (mem_posOrthant_iff.mp hy j)
  have hhom : ∀ ⦃y : ι → ℝ⦄, y ∈ posOrthant ι → ∀ ⦃t : ℝ⦄, 0 < t → g (t • y) = t * g y := by
    intro y hy t ht
    have hsplit : g (t • y) = (∏ j, t ^ (w j)) * g y := by
      dsimp [g]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      exact Real.mul_rpow ht.le (mem_posOrthant_iff.mp hy j).le
    have hprod_t : ∏ j, t ^ (w j) = t := by
      calc ∏ j, t ^ (w j)
          = ∏ j, Real.exp (w j * Real.log t) := Finset.prod_congr rfl fun j _ ↦ by
              rw [Real.rpow_def_of_pos ht, mul_comm]
        _ = Real.exp (∑ j, w j * Real.log t) := (Real.exp_sum Finset.univ _).symm
        _ = Real.exp ((∑ j, w j) * Real.log t) := by rw [Finset.sum_mul]
        _ = Real.exp (Real.log t) := by rw [hsum, one_mul]
        _ = t := Real.exp_log ht
    rw [hsplit, hprod_t]
  exact Convex.concaveOn_of_quasiconcaveOn_of_pos_homog_of_pos hqc hcone hhom hg_pos

private lemma concaveOn_uCD_posOrthant_of_sum_le_one {α : ι → ℝ} (hα : ∀ j, 0 ≤ α j)
    (hsum : ∑ j, α j ≤ 1) : ConcaveOn ℝ (posOrthant ι) (fun y ↦ (uCD α y).toReal) := by
  let S : ℝ := ∑ j, α j
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ hα j
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have hα0 : ∀ j, α j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hα k).mp hS0.symm j (Finset.mem_univ j)
    refine ⟨convex_posOrthant ι, fun x hx y hy c₁ c₂ hc₁ hc₂ hcomb ↦ ?_⟩
    have hz : c₁ • x + c₂ • y ∈ posOrthant ι := convex_posOrthant ι hx hy hc₁ hc₂ hcomb
    dsimp only
    rw [uCD_toReal_of_mem (posOrthant_subset_nonnegOrthant ι hx),
      uCD_toReal_of_mem (posOrthant_subset_nonnegOrthant ι hy),
      uCD_toReal_of_mem (posOrthant_subset_nonnegOrthant ι hz)]
    simp [hα0, smul_eq_mul, hcomb]
  · let w : ι → ℝ := fun j ↦ α j / S
    have hw : ∀ j, 0 ≤ w j := fun j ↦ div_nonneg (hα j) hS_pos.le
    have hw_sum : ∑ j, w j = 1 := by
      dsimp [w]
      rw [← Finset.sum_div, div_self hS_pos.ne']
    have hg_conc := concaveOn_uCD_posOrthant_normalized hw hw_sum
    have hw_conc : ConcaveOn ℝ (Ici 0) (fun t : ℝ ↦ t ^ S) :=
      Real.concaveOn_rpow hS_pos.le hsum
    have hcomp : ConcaveOn ℝ (posOrthant ι) (fun y ↦ (∏ j, (y j) ^ (w j)) ^ S) := by
      refine ⟨convex_posOrthant ι, fun x hx y hy c₁ c₂ hc₁ hc₂ hcomb ↦ ?_⟩
      have hx0 : 0 ≤ ∏ j, (x j) ^ (w j) :=
        Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (mem_posOrthant_iff.mp hx j).le _
      have hy0 : 0 ≤ ∏ j, (y j) ^ (w j) :=
        Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (mem_posOrthant_iff.mp hy j).le _
      have h1 := hw_conc.2 hx0 hy0 hc₁ hc₂ hcomb
      have h2 := hg_conc.2 hx hy hc₁ hc₂ hcomb
      have hcomb_nn : 0 ≤ c₁ • (∏ j, (x j) ^ (w j)) + c₂ • (∏ j, (y j) ^ (w j)) := by
        simp only [smul_eq_mul]; positivity
      exact h1.trans (Real.rpow_le_rpow hcomb_nn h2 hS_pos.le)
    refine hcomp.congr fun y hy ↦ ?_
    dsimp only
    rw [uCD_toReal_of_mem (posOrthant_subset_nonnegOrthant ι hy),
      finset_prod_rpow_nonneg fun j _ ↦ Real.rpow_nonneg (mem_posOrthant_iff.mp hy j).le _]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.rpow_mul (mem_posOrthant_iff.mp hy j).le]
    dsimp [w]
    rw [div_mul_cancel₀ _ hS_pos.ne']

/-- For nonnegative exponents summing to at most `1`, `uCD α` is a concave extended-real utility
(`\label{prop: cobb conc1}` (i)). -/
theorem isConcaveUtility_uCD {α : ι → ℝ} (hα : ∀ j, 0 ≤ α j) (hsum : ∑ j, α j ≤ 1) :
    IsConcaveUtility (uCD α) := by
  have hdom := hasNonnegOrthantDom_uCD α
  refine isConcaveUtility_iff.mpr ⟨(hasNonnegOrthantDom_iff.mp hdom).1, ?_⟩
  rw [(hasNonnegOrthantDom_iff.mp hdom).2]
  have hconc_pos := concaveOn_uCD_posOrthant_of_sum_le_one hα hsum
  have hcont_nn : ContinuousOn (fun z : ι → ℝ ↦ (uCD α z).toReal) (nonnegOrthant ι) := by
    simpa only [continuousOnDom_def, (hasNonnegOrthantDom_iff.mp hdom).2] using
      continuousOnDom_uCD hα
  refine ⟨convex_nonnegOrthant ι, fun x hx y hy c₁ c₂ hc₁ hc₂ hcomb ↦ ?_⟩
  let ones : ι → ℝ := fun _ ↦ 1
  let z := c₁ • x + c₂ • y
  have hz_nn : z ∈ nonnegOrthant ι := convex_nonnegOrthant ι hx hy hc₁ hc₂ hcomb
  have htend_pt : ∀ w ∈ nonnegOrthant ι, Tendsto (fun t : ℝ ↦ (uCD α (w + t • ones)).toReal)
      (𝓝[>] 0) (𝓝 (uCD α w).toReal) := fun w hw ↦ by
    have hmap : Tendsto (fun t : ℝ ↦ w + t • ones) (𝓝[>] 0) (𝓝[nonnegOrthant ι] w) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_iff.mpr
        (Eventually.of_forall fun t ht ↦ mem_nonnegOrthant_iff.mpr fun j ↦ ?_)⟩
      · have hc : Continuous (fun t : ℝ ↦ w + t • ones) :=
          continuous_const.add (continuous_id.smul continuous_const)
        simpa only [zero_smul, add_zero] using
          (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ones, mul_one]
        exact add_nonneg (mem_nonnegOrthant_iff.mp hw j) (mem_Ioi.mp ht).le
    exact (hcont_nn w hw).tendsto.comp hmap
  have htend_lhs : Tendsto (fun t : ℝ ↦
      c₁ * (uCD α (x + t • ones)).toReal + c₂ * (uCD α (y + t • ones)).toReal)
      (𝓝[>] 0) (𝓝 (c₁ * (uCD α x).toReal + c₂ * (uCD α y).toReal)) :=
    ((htend_pt x hx).const_mul c₁).add ((htend_pt y hy).const_mul c₂)
  have htend_rhs : Tendsto (fun t : ℝ ↦ (uCD α (z + t • ones)).toReal)
      (𝓝[>] 0) (𝓝 (uCD α z).toReal) := htend_pt z hz_nn
  have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      c₁ * (uCD α (x + t • ones)).toReal + c₂ * (uCD α (y + t • ones)).toReal ≤
        (uCD α (z + t • ones)).toReal := by
    refine eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ ?_)
    have hxt : x + t • ones ∈ posOrthant ι := mem_posOrthant_iff.mpr fun j ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ones, mul_one]
      exact add_pos_of_nonneg_of_pos (mem_nonnegOrthant_iff.mp hx j) ht
    have hyt : y + t • ones ∈ posOrthant ι := mem_posOrthant_iff.mpr fun j ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ones, mul_one]
      exact add_pos_of_nonneg_of_pos (mem_nonnegOrthant_iff.mp hy j) ht
    have hpt : c₁ • (x + t • ones) + c₂ • (y + t • ones) = z + t • ones := by
      dsimp [z]
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hcomb, one_smul]
    have hle := hconc_pos.2 hxt hyt hc₁ hc₂ hcomb
    rw [hpt] at hle
    simpa only [smul_eq_mul] using hle
  simpa only [smul_eq_mul] using le_of_tendsto_of_tendsto htend_lhs htend_rhs hle_ev

/-- For strictly positive exponents summing strictly below `1`, `uCD α` is strictly concave on
`posOrthant ι` (`\label{prop: cobb conc1}` (ii)). -/
theorem isStrictConcaveUtilityOn_uCD_posOrthant {α : ι → ℝ} (hα : ∀ j, 0 < α j)
    (hsum : ∑ j, α j < 1) : IsStrictConcaveUtilityOn (uCD α) (posOrthant ι) := by
  have hdom := hasNonnegOrthantDom_uCD α
  refine isStrictConcaveUtilityOn_iff.mpr ⟨(hasNonnegOrthantDom_iff.mp hdom).1,
    (hasNonnegOrthantDom_iff.mp hdom).2 ▸ posOrthant_subset_nonnegOrthant ι,
    ⟨convex_posOrthant ι, fun x hx y hy hne c₁ c₂ hc₁ hc₂ hcomb ↦ ?_⟩⟩
  have hex : ∃ j₀ : ι, x j₀ ≠ y j₀ := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  let S : ℝ := ∑ j, α j
  have hS_pos : 0 < S := Finset.sum_pos (fun j _ ↦ hα j) ⟨j₀, Finset.mem_univ j₀⟩
  let w : ι → ℝ := fun j ↦ α j / S
  have hw_pos : ∀ j, 0 < w j := fun j ↦ div_pos (hα j) hS_pos
  have hw_sum : ∑ j, w j = 1 := by
    dsimp [w]
    rw [← Finset.sum_div, div_self hS_pos.ne']
  let g : (ι → ℝ) → ℝ := fun z ↦ ∏ j, (z j) ^ (w j)
  have hg_conc := concaveOn_uCD_posOrthant_normalized (fun j ↦ (hw_pos j).le) hw_sum
  have hu_eq : ∀ z ∈ posOrthant ι, (uCD α z).toReal = (g z) ^ S := fun z hz ↦ by
    rw [uCD_toReal_of_mem (posOrthant_subset_nonnegOrthant ι hz)]
    dsimp [g]
    rw [finset_prod_rpow_nonneg fun j _ ↦ Real.rpow_nonneg (mem_posOrthant_iff.mp hz j).le _]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.rpow_mul (mem_posOrthant_iff.mp hz j).le]
    dsimp [w]
    rw [div_mul_cancel₀ _ hS_pos.ne']
  have hz : c₁ • x + c₂ • y ∈ posOrthant ι :=
    convex_posOrthant ι hx hy hc₁.le hc₂.le hcomb
  have hgx_pos : 0 < g x :=
    Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (mem_posOrthant_iff.mp hx j) _
  have hgy_pos : 0 < g y :=
    Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (mem_posOrthant_iff.mp hy j) _
  have hgz_pos : 0 < g (c₁ • x + c₂ • y) :=
    Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (mem_posOrthant_iff.mp hz j) _
  dsimp only
  rw [hu_eq x hx, hu_eq y hy, hu_eq _ hz]
  by_cases hg_eq : g x = g y
  · have hlog_eq : ∀ z ∈ posOrthant ι, Real.log (g z) = ∑ j, w j * Real.log (z j) :=
      fun z hz' ↦ by
        dsimp [g]
        rw [Real.log_prod fun j _ ↦
          (Real.rpow_pos_of_pos (mem_posOrthant_iff.mp hz' j) _).ne']
        exact Finset.sum_congr rfl fun j _ ↦ Real.log_rpow (mem_posOrthant_iff.mp hz' j) _
    have hlog_lt : c₁ * Real.log (g x) + c₂ * Real.log (g y) <
        Real.log (g (c₁ • x + c₂ • y)) := by
      rw [hlog_eq x hx, hlog_eq y hy, hlog_eq _ hz, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
      · have hle := strictConcaveOn_log_Ioi.concaveOn.2
          (mem_posOrthant_iff.mp hx j) (mem_posOrthant_iff.mp hy j) hc₁.le hc₂.le hcomb
        simp only [smul_eq_mul] at hle
        have hmul := mul_le_mul_of_nonneg_left hle (hw_pos j).le
        simpa only [mul_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
          hmul.trans_eq' (by ring)
      · have hlt := strictConcaveOn_log_Ioi.2
          (mem_posOrthant_iff.mp hx j₀) (mem_posOrthant_iff.mp hy j₀) hj₀ hc₁ hc₂ hcomb
        simp only [smul_eq_mul] at hlt
        have hmul := mul_lt_mul_of_pos_left hlt (hw_pos j₀)
        simpa only [mul_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
          hmul.trans_eq' (by ring)
    have hgx_lt_gz : g x < g (c₁ • x + c₂ • y) := by
      rw [hg_eq, show c₁ * Real.log (g y) + c₂ * Real.log (g y) = Real.log (g y) by
        linear_combination Real.log (g y) * hcomb, hg_eq.symm] at hlog_lt
      exact (Real.log_lt_log_iff hgx_pos hgz_pos).mp hlog_lt
    have hrpow_lt := Real.rpow_lt_rpow hgx_pos.le hgx_lt_gz hS_pos
    simpa only [smul_eq_mul, hg_eq, show c₁ * (g y) ^ S + c₂ * (g y) ^ S = (g y) ^ S by
      linear_combination (g y) ^ S * hcomb] using hrpow_lt
  · have hsc := (Real.strictConcaveOn_rpow hS_pos hsum).2
      hgx_pos.le hgy_pos.le hg_eq hc₁ hc₂ hcomb
    have hle := hg_conc.2 hx hy hc₁.le hc₂.le hcomb
    have hcomb_nn : 0 ≤ c₁ • g x + c₂ • g y := by simp only [smul_eq_mul]; positivity
    exact hsc.trans_le (Real.rpow_le_rpow hcomb_nn hle hS_pos.le)

/-- For nonnegative exponents `∀ j, 0 ≤ α j`, `uCD α` is pseudoconcave on `posOrthant ι`
(generalizing `\label{prop: cobb conc1}` (iii), which assumes `1 < ∑ j, α j`). -/
theorem isPseudoconcaveRealOn_uCD_posOrthant {α : ι → ℝ} (hα : ∀ j, 0 ≤ α j) :
    IsPseudoconcaveRealOn (posOrthant ι) (fun y ↦ (uCD α y).toReal) := by
  let φ : (ι → ℝ) → ℝ := fun y ↦ (uCD α y).toReal
  let ψ : (ι → ℝ) → ℝ := fun y ↦ ∑ j, α j * Real.log (y j)
  have hdiff : ∀ z ∈ posOrthant ι, DifferentiableAt ℝ φ z := fun z hz ↦
    (hasFDerivAt_uCD_toReal α hz).differentiableAt
  rw [isPseudoconcaveRealOn_iff_fderiv_pos hdiff]
  refine ⟨convex_posOrthant ι, fun x hx y hy hlt ↦ ?_⟩
  have hψ_conc : ConcaveOn ℝ (posOrthant ι) ψ := by
    refine ⟨convex_posOrthant ι, fun u hu v hv c₁ c₂ hc₁ hc₂ hcomb ↦ ?_⟩
    simp only [ψ, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hconc_j := strictConcaveOn_log_Ioi.concaveOn.2
      (mem_posOrthant_iff.mp hu j) (mem_posOrthant_iff.mp hv j) hc₁ hc₂ hcomb
    simp only [smul_eq_mul] at hconc_j
    have hmul := mul_le_mul_of_nonneg_left hconc_j (hα j)
    simpa only [mul_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      hmul.trans_eq' (by ring)
  have hψ_lt : ψ y < ψ x := by
    dsimp only [ψ]
    rw [← Real.log_exp (∑ j, α j * Real.log (y j)), ← Real.log_exp (∑ j, α j * Real.log (x j)),
      ← uCD_toReal_eq_exp_sum_log α hy, ← uCD_toReal_eq_exp_sum_log α hx]
    exact Real.log_lt_log (uCD_toReal_pos_of_posOrthant α hy) hlt
  have hlog_fderiv := hasFDerivAt_sum_log α hy
  have hψ_pos := (ConcaveOn.isPseudoconcaveRealOn hψ_conc).fderiv_pos_of_lt hx hy
    hlog_fderiv.differentiableAt hψ_lt
  rw [hlog_fderiv.fderiv] at hψ_pos
  rw [(hasFDerivAt_uCD_toReal α hy).fderiv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_pos (uCD_toReal_pos_of_posOrthant α hy) hψ_pos

end CobbDouglasConcavity

end Papers.arxiv_2401_13831
