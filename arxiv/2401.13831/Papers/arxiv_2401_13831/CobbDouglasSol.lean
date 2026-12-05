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

public import PaperLib.Optimization.Multiobjective.ProperEfficiency
public import Papers.arxiv_2401_13831.CobbDouglas
public import Papers.arxiv_2401_13831.Defs
public import Papers.arxiv_2401_13831.Framework

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cobb–Douglas Scalarization: Solvability, Uniqueness, Pareto Recovery, and Completeness

Formalization of the scalarized problem results in Section 3.1 of
Lampariello–Sagratella–Sasso–Shikhman (`arXiv:2401.13831`) for the Cobb–Douglas utility
`uCD α` defined in `Papers/arxiv_2401_13831/CobbDouglas.lean`, covering solvability, feasibility,
Slater interiority, objective uniqueness, Pareto recovery, and inverse
scalarization under standard Lean axioms.

## Main declarations

- Solvability, uniqueness, and Pareto recovery:
  `Papers.arxiv_2401_13831.exists_isScalarOpt_uCD`,
  `Papers.arxiv_2401_13831.mem_disagFeasibleSet_of_isScalarOpt_uCD`,
  `Papers.arxiv_2401_13831.isSlaterPoint_of_isScalarOpt_uCD`,
  `Papers.arxiv_2401_13831.apply_eq_of_isScalarOpt_uCD`,
  `Papers.arxiv_2401_13831.isWeaklyEfficient_of_isScalarOpt_uCD`,
  `Papers.arxiv_2401_13831.isEfficient_of_isScalarOpt_uCD`.
- Inverse scalarization:
  `Papers.arxiv_2401_13831.exists_nonneg_weights_isScalarOpt_uCD_of_isWeaklyEfficient`,
  `Papers.arxiv_2401_13831.exists_pos_weights_isScalarOpt_uCD_of_isGeoffrionProperlyEfficient`.

## Source correspondence

- `main3.tex` (`arXiv:2401.13831`, Section 3.1 lines 512–693):
  `\eqref{eq:sobjutil-cd}`, objective uniqueness, Pareto recovery, and
  `\label{thm:w-cd}`.

## Formalization Notes

- `\label{prop:sol-cd}` (iii), the Section 3.1 objective-uniqueness proposition, and the Pareto
  recovery proposition (ii) omit `SatisfiesDisagSlater K f a`, which is required so solutions lie
  in `posOrthant ι`.
- `\label{thm:w-cd}` (ii) assumes only Pareto efficiency (`IsEfficient K f xHat`) rather than
  Geoffrion proper efficiency (`Multiobjective.IsGeoffrionProperlyEfficient K f xHat`), which is
  necessary for strictly positive weights (`α_j > 0`) on convex problems such as the unit disk.
-/

public section

namespace Papers.arxiv_2401_13831

open Filter Set Topology

section CobbDouglasScalarization

private lemma finset_prod_rpow_nonneg' {κ : Type*} {s : Finset κ} {f : κ → ℝ}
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

variable {E ι : Type*} [Fintype ι]

/-- Under closedness of `K`, continuity of `f · j` on `K`, nonemptiness and boundedness of
`disagFeasibleSet K f a`, and `∀ j, 0 ≤ α j`, the Cobb–Douglas scalarized problem admits a
solution (`\label{prop:sol-cd}` (i)). -/
theorem exists_isScalarOpt_uCD [NormedAddCommGroup E] [ProperSpace E] {K : Set E}
    {f : E → ι → ℝ} {a α : ι → ℝ} (hK : IsClosed K)
    (hf : ∀ j, ContinuousOn (fun x ↦ f x j) K)
    (hbdd : Bornology.IsBounded (disagFeasibleSet K f a))
    (hne : (disagFeasibleSet K f a).Nonempty) (hα : ∀ j, 0 ≤ α j) :
    ∃ xStar : E, IsScalarOpt K (scalarObj (uCD α) a f) xStar :=
  exists_isScalarOpt hK hf hbdd hne (hasNonnegOrthantDom_uCD α) (continuousOnDom_uCD hα)

/-- Solutions of the Cobb–Douglas scalarized problem belong to `disagFeasibleSet K f a` when
`disagFeasibleSet K f a` is nonempty (`\label{prop:sol-cd}` (ii)). -/
theorem mem_disagFeasibleSet_of_isScalarOpt_uCD {K : Set E} {f : E → ι → ℝ} {a α : ι → ℝ}
    (hne : (disagFeasibleSet K f a).Nonempty) {xStar : E}
    (hopt : IsScalarOpt K (scalarObj (uCD α) a f) xStar) :
    xStar ∈ disagFeasibleSet K f a :=
  mem_disagFeasibleSet_of_isScalarOpt (hasNonnegOrthantDom_uCD α) hne hopt

/-- Under `∀ j, 0 < α j` and `SatisfiesDisagSlater K f a`, every solution of the Cobb–Douglas
scalarized problem is a Slater point (`\label{prop:sol-cd}` (iii)). -/
theorem isSlaterPoint_of_isScalarOpt_uCD {K : Set E} {f : E → ι → ℝ} {a α : ι → ℝ}
    (hα : ∀ j, 0 < α j) (hsl : SatisfiesDisagSlater K f a) {xStar : E}
    (hopt : IsScalarOpt K (scalarObj (uCD α) a f) xStar) :
    IsSlaterPoint K f a xStar :=
  isSlaterPoint_of_isScalarOpt_of_isBarrier (isBarrierUtility_uCD hα) hsl hopt

/-- Under convexity of `K` and `f · j`, `∀ j, 0 < α j`, and `SatisfiesDisagSlater K f a`, all
solutions of the Cobb–Douglas scalarized problem share the same objective vector (Section 3.1,
objective uniqueness proposition). -/
theorem apply_eq_of_isScalarOpt_uCD [AddCommMonoid E] [Module ℝ E] {K : Set E}
    {f : E → ι → ℝ} {a α : ι → ℝ} (hK : Convex ℝ K)
    (hf : ∀ j, ConvexOn ℝ K (fun x ↦ f x j)) (hα : ∀ j, 0 < α j)
    (hsl : SatisfiesDisagSlater K f a) {xHat xTilde : E}
    (hxHat : IsScalarOpt K (scalarObj (uCD α) a f) xHat)
    (hxTilde : IsScalarOpt K (scalarObj (uCD α) a f) xTilde) : f xHat = f xTilde := by
  have hsHat := isSlaterPoint_of_isScalarOpt_uCD hα hsl hxHat
  have hsTilde := isSlaterPoint_of_isScalarOpt_uCD hα hsl hxTilde
  have hmono_pos : ∀ {β : ι → ℝ}, (∀ j, 0 ≤ β j) →
      IsUtilityMonoOn (uCD β) (posOrthant ι) := fun {β} hβ ↦
    isUtilityMonoOn_iff.mpr fun y hy δ hδ hyd ↦
      (isUtilityMonoOn_iff.mp (isUtilityMonoOn_uCD hβ)) y
        (posOrthant_subset_nonnegOrthant ι hy) δ hδ (posOrthant_subset_nonnegOrthant ι hyd)
  by_cases hsum : ∑ j, α j < 1
  · exact apply_eq_of_isScalarOpt_of_isSlaterPoint hK hf (hasNonnegOrthantDom_uCD α)
      (hmono_pos fun j ↦ (hα j).le)
      (isStrictConcaveUtilityOn_uCD_posOrthant hα hsum) hxHat hxTilde hsHat hsTilde
  · let β : ℝ := ∑ j, α j + 1
    have hS_nn : 0 ≤ ∑ j, α j := Finset.sum_nonneg fun j _ ↦ (hα j).le
    have hβ_pos : 0 < β := by dsimp [β]; linarith
    let γ : ι → ℝ := fun j ↦ α j / β
    have hγ : ∀ j, 0 < γ j := fun j ↦ div_pos (hα j) hβ_pos
    have hγ_sum : ∑ j, γ j < 1 := by
      dsimp [γ, β]
      rw [← Finset.sum_div, div_lt_one hβ_pos]
      linarith
    have hopt_γ : ∀ {xStar : E}, IsScalarOpt K (scalarObj (uCD α) a f) xStar →
        IsScalarOpt K (scalarObj (uCD γ) a f) xStar := fun {xStar} hopt ↦ by
      refine isScalarOpt_iff.mpr ⟨hopt.mem, fun x hxK ↦ ?_⟩
      by_cases hx_nn : a - f x ∈ nonnegOrthant ι
      · have hxStar_nn : a - f xStar ∈ nonnegOrthant ι :=
          posOrthant_subset_nonnegOrthant ι
            (isSlaterPoint_iff_posOrthant.mp (isSlaterPoint_of_isScalarOpt_uCD hα hsl hopt)).2
        have hle_α := hopt.le hxK
        simp only [scalarObj_apply] at hle_α ⊢
        rw [uCD_apply_of_mem hx_nn, uCD_apply_of_mem hxStar_nn, EReal.coe_le_coe_iff] at hle_α ⊢
        have hpow_eq : ∀ y ∈ nonnegOrthant ι,
            ∏ j, (y j) ^ (γ j) = (∏ j, (y j) ^ (α j)) ^ (1 / β) := fun y hy ↦ by
          rw [finset_prod_rpow_nonneg' fun j _ ↦
            Real.rpow_nonneg (mem_nonnegOrthant_iff.mp hy j) _]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← Real.rpow_mul (mem_nonnegOrthant_iff.mp hy j)]
          dsimp [γ]
          rw [mul_one_div]
        rw [hpow_eq _ hx_nn, hpow_eq _ hxStar_nn]
        exact Real.rpow_le_rpow
          (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (mem_nonnegOrthant_iff.mp hx_nn j) _)
          hle_α (one_div_nonneg.mpr hβ_pos.le)
      · simp only [scalarObj_apply, uCD_apply_of_notMem hx_nn, bot_le]
    exact apply_eq_of_isScalarOpt_of_isSlaterPoint hK hf (hasNonnegOrthantDom_uCD γ)
      (hmono_pos fun j ↦ (hγ j).le)
      (isStrictConcaveUtilityOn_uCD_posOrthant hγ hγ_sum)
      (hopt_γ hxHat) (hopt_γ hxTilde) hsHat hsTilde

/-- Under `∀ j, 0 ≤ α j` and `∃ jBar, 0 < α jBar`, every solution of the Cobb–Douglas
scalarized problem is weakly Pareto optimal (Section 3.1, Pareto recovery (i)). -/
theorem isWeaklyEfficient_of_isScalarOpt_uCD {K : Set E} {f : E → ι → ℝ} {a α : ι → ℝ}
    (hα : ∀ j, 0 ≤ α j) (hpos : ∃ jBar, 0 < α jBar)
    (hne : (disagFeasibleSet K f a).Nonempty) {xStar : E}
    (hopt : IsScalarOpt K (scalarObj (uCD α) a f) xStar) :
    Multiobjective.IsWeaklyEfficient K f xStar :=
  isWeaklyEfficient_of_isScalarOpt (hasNonnegOrthantDom_uCD α)
    (isUtilityWeaklyStrictMonoOn_uCD hα hpos) hne hopt

/-- Under `∀ j, 0 < α j` and `SatisfiesDisagSlater K f a`, every solution of the Cobb–Douglas
scalarized problem is Pareto optimal (Section 3.1, Pareto recovery (ii)). -/
theorem isEfficient_of_isScalarOpt_uCD {K : Set E} {f : E → ι → ℝ} {a α : ι → ℝ}
    (hα : ∀ j, 0 < α j) (hsl : SatisfiesDisagSlater K f a) {xStar : E}
    (hopt : IsScalarOpt K (scalarObj (uCD α) a f) xStar) :
    Multiobjective.IsEfficient K f xStar :=
  isEfficient_of_isScalarOpt_of_isSlaterPoint (isUtilityStrictMonoOn_uCD_posOrthant hα) hopt
    (isSlaterPoint_of_isScalarOpt_uCD hα hsl hopt)

/-- Under convexity and `SatisfiesDisagSlater K f a`, every feasible weakly Pareto optimal point
`xHat` solves the Cobb–Douglas scalarized problem for suitable nonnegative, not all zero,
exponents `α` (`\label{thm:w-cd}` (i)). -/
theorem exists_nonneg_weights_isScalarOpt_uCD_of_isWeaklyEfficient [AddCommMonoid E] [Module ℝ E]
    {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} {xHat : E} (hK : Convex ℝ K)
    (hf : ∀ j, ConvexOn ℝ K (fun x ↦ f x j)) (hsl : SatisfiesDisagSlater K f a)
    (hxHat_feas : xHat ∈ disagFeasibleSet K f a)
    (hw : Multiobjective.IsWeaklyEfficient K f xHat) :
    ∃ α : ι → ℝ,
      (∀ j, 0 ≤ α j) ∧ (∃ jBar, 0 < α jBar) ∧ IsScalarOpt K (scalarObj (uCD α) a f) xHat := by
  classical
  let Jgt := {j : ι // f xHat j < a j}
  obtain ⟨j₀, hj₀⟩ := exists_lt_of_isWeaklyEfficient_of_slater hsl hxHat_feas hw
  have : Nonempty Jgt := ⟨⟨j₀, hj₀⟩⟩
  let Fsub : Set E := {x ∈ disagFeasibleSet K f a | ∀ j : Jgt, f x j.1 < a j.1}
  have hxHat_Fsub : xHat ∈ Fsub := ⟨hxHat_feas, fun j ↦ j.2⟩
  have hFsub_conv : Convex ℝ Fsub := by
    intro x hx y hy c₁ c₂ hc₁ hc₂ hcomb
    refine ⟨convex_disagFeasibleSet hK hf hx.1 hy.1 hc₁ hc₂ hcomb, fun j ↦ ?_⟩
    have hxK : x ∈ K := disagFeasibleSet_subset hx.1
    have hyK : y ∈ K := disagFeasibleSet_subset hy.1
    have hfj := (hf j.1).2 hxK hyK hc₁ hc₂ hcomb
    simp only [smul_eq_mul] at hfj
    rcases eq_or_lt_of_le hc₁ with rfl | hc₁'
    · rw [zero_add] at hcomb; subst hcomb; simpa using hy.2 j
    · have h1 : c₁ * f x j.1 < c₁ * a j.1 := mul_lt_mul_of_pos_left (hx.2 j) hc₁'
      have h2 : c₂ * f y j.1 ≤ c₂ * a j.1 := mul_le_mul_of_nonneg_left (hy.2 j).le hc₂
      have h3 : c₁ * a j.1 + c₂ * a j.1 = a j.1 := by linear_combination a j.1 * hcomb
      linarith
  let φ : E → Jgt → ℝ := fun x j ↦ -Real.log (a j.1 - f x j.1)
  have hφ_conv : ∀ j : Jgt, ConvexOn ℝ Fsub (fun x ↦ φ x j) := fun j ↦ by
    refine ⟨hFsub_conv, fun x hx y hy c₁ c₂ hc₁ hc₂ hcomb ↦ ?_⟩
    have hx_pos : 0 < a j.1 - f x j.1 := sub_pos.mpr (hx.2 j)
    have hy_pos : 0 < a j.1 - f y j.1 := sub_pos.mpr (hy.2 j)
    have hcomb_pos : 0 < c₁ * (a j.1 - f x j.1) + c₂ * (a j.1 - f y j.1) := by
      rcases eq_or_lt_of_le hc₁ with rfl | hc₁'
      · rw [zero_add] at hcomb; subst hcomb; simpa using hy_pos
      · exact add_pos_of_pos_of_nonneg (mul_pos hc₁' hx_pos) (mul_nonneg hc₂ hy_pos.le)
    have hfj := (hf j.1).2 (disagFeasibleSet_subset hx.1) (disagFeasibleSet_subset hy.1)
      hc₁ hc₂ hcomb
    simp only [smul_eq_mul] at hfj
    have hgap_le : c₁ * (a j.1 - f x j.1) + c₂ * (a j.1 - f y j.1) ≤
        a j.1 - f (c₁ • x + c₂ • y) j.1 := by
      have ha : c₁ * a j.1 + c₂ * a j.1 = a j.1 := by linear_combination a j.1 * hcomb
      linarith
    have hlog_conc := strictConcaveOn_log_Ioi.concaveOn.2 hx_pos hy_pos hc₁ hc₂ hcomb
    have hlog_mono := Real.log_le_log hcomb_pos hgap_le
    simp only [φ, smul_eq_mul] at hlog_conc ⊢
    linarith
  obtain ⟨xBar, hxBarK, hxBar_lt⟩ := satisfiesDisagSlater_iff.mp hsl
  have hφ_weak : Multiobjective.IsWeaklyEfficient Fsub φ xHat := by
    refine Multiobjective.isWeaklyEfficient_iff.mpr ⟨hxHat_Fsub, fun x hxF hdom ↦ ?_⟩
    have hdom' := Multiobjective.stronglyDominates_iff.mp hdom
    have hf_lt : ∀ j : Jgt, f x j.1 < f xHat j.1 := fun j ↦ by
      have hlog_lt : Real.log (a j.1 - f xHat j.1) < Real.log (a j.1 - f x j.1) := by
        have h := hdom' j
        dsimp [φ] at h
        linarith
      have hdiff := (Real.log_lt_log_iff (sub_pos.mpr j.2) (sub_pos.mpr (hxF.2 j))).mp hlog_lt
      linarith
    have h_ev : ∀ j : Jgt, ∀ᶠ t : ℝ in 𝓝[>] 0,
        (1 - t) * f x j.1 + t * f xBar j.1 < f xHat j.1 := fun j ↦ by
      have hc : Continuous (fun t : ℝ ↦ (1 - t) * f x j.1 + t * f xBar j.1) :=
        ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)
      have htend : Tendsto (fun t : ℝ ↦ (1 - t) * f x j.1 + t * f xBar j.1) (𝓝[>] 0)
          (𝓝 (f x j.1)) := by
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      exact htend (Iio_mem_nhds (hf_lt j))
    obtain ⟨t, ht_j, ht_Ioo⟩ :=
      ((eventually_all.mpr h_ev).and (Ioo_mem_nhdsGT zero_lt_one)).exists
    have hxK : x ∈ K := disagFeasibleSet_subset hxF.1
    let z : E := (1 - t) • x + t • xBar
    have hzK : z ∈ K := hK hxK hxBarK (sub_nonneg.mpr ht_Ioo.2.le) ht_Ioo.1.le
      (sub_add_cancel 1 t)
    have hz_dom : Multiobjective.StronglyDominates (f z) (f xHat) :=
      Multiobjective.stronglyDominates_iff.mpr fun j ↦ by
        have hfj := (hf j).2 hxK hxBarK (sub_nonneg.mpr ht_Ioo.2.le) ht_Ioo.1.le
          (sub_add_cancel 1 t)
        simp only [smul_eq_mul] at hfj
        by_cases hj : f xHat j < a j
        · exact hfj.trans_lt (ht_j ⟨j, hj⟩)
        · have hxHat_eq : f xHat j = a j :=
            le_antisymm ((mem_disagFeasibleSet_iff.mp hxHat_feas).2 j) (not_lt.mp hj)
          have h1 : (1 - t) * f x j ≤ (1 - t) * a j :=
            mul_le_mul_of_nonneg_left ((mem_disagFeasibleSet_iff.mp hxF.1).2 j)
              (sub_nonneg.mpr ht_Ioo.2.le)
          have h2 : t * f xBar j < t * a j := mul_lt_mul_of_pos_left (hxBar_lt j) ht_Ioo.1
          linarith
    exact hw.not_stronglyDominates hzK hz_dom
  obtain ⟨_, w, hw_nn, hw_sum, hmin⟩ :=
    (Multiobjective.isWeaklyEfficient_iff_exists_nonneg_sum_one_isMinOn hFsub_conv hφ_conv).mp
      hφ_weak
  let α : ι → ℝ := fun j ↦ if hj : f xHat j < a j then w ⟨j, hj⟩ else 0
  have hα_nn : ∀ j, 0 ≤ α j := fun j ↦ by
    dsimp [α]
    split_ifs with hj
    · exact hw_nn ⟨j, hj⟩
    · exact le_rfl
  have hk₀_ex : ∃ k₀ : Jgt, 0 < w k₀ := by
    by_contra hall
    push Not at hall
    have hsum0 : ∑ k : Jgt, w k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ le_antisymm (hall k) (hw_nn k)
    linarith
  obtain ⟨k₀, hk₀⟩ := hk₀_ex
  have hα_pos_k₀ : 0 < α k₀.1 := by
    dsimp [α]
    split_ifs with h
    · exact hk₀
    · exact absurd k₀.2 h
  have hprod_eq : ∀ y : ι → ℝ, ∏ j : ι, (y j) ^ (α j) = ∏ k : Jgt, (y k.1) ^ (w k) := fun y ↦ by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun j ↦ f xHat j < a j)
      (fun j ↦ (y j) ^ (α j))]
    have h1 : ∏ k : Jgt, (y k.1) ^ (α k.1) = ∏ k : Jgt, (y k.1) ^ (w k) :=
      Finset.prod_congr rfl fun k _ ↦ by
        dsimp [α]
        split_ifs with h
        · rfl
        · exact absurd k.2 h
    have h2 : ∏ k : {j : ι // ¬ f xHat j < a j}, (y k.1) ^ (α k.1) = 1 :=
      Finset.prod_eq_one fun k _ ↦ by
        dsimp [α]
        split_ifs with h
        · exact absurd h k.2
        · exact Real.rpow_zero _
    rw [h1, h2, mul_one]
  refine ⟨α, hα_nn, ⟨k₀.1, hα_pos_k₀⟩, isScalarOpt_iff.mpr
    ⟨disagFeasibleSet_subset hxHat_feas, fun x hxK ↦ ?_⟩⟩
  by_cases hx_nn : a - f x ∈ nonnegOrthant ι
  · have hxHat_nn : a - f xHat ∈ nonnegOrthant ι :=
      (mem_disagFeasibleSet_iff_nonnegOrthant.mp hxHat_feas).2
    simp only [scalarObj_apply]
    rw [uCD_apply_of_mem hx_nn, uCD_apply_of_mem hxHat_nn, EReal.coe_le_coe_iff]
    let y : ℝ → ι → ℝ := fun t j ↦ (1 - t) * (a j - f x j) + t * (a j - f xBar j)
    have h_Ioc : ∀ t ∈ Ioc (0 : ℝ) 1,
        ∏ j : ι, (y t j) ^ (α j) ≤ ∏ j : ι, ((a - f xHat) j) ^ (α j) := fun t ht ↦ by
      let xt : E := (1 - t) • x + t • xBar
      have hxtK : xt ∈ K := hK hxK hxBarK (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
      have hyt_pos : ∀ j, 0 < y t j := fun j ↦ by
        have hx_j : 0 ≤ a j - f x j := by
          simpa only [Pi.sub_apply] using mem_nonnegOrthant_iff.mp hx_nn j
        exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hx_j)
          (mul_pos ht.1 (sub_pos.mpr (hxBar_lt j)))
      have hyt_le : ∀ j, y t j ≤ a j - f xt j := fun j ↦ by
        have hfj := (hf j).2 hxK hxBarK (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
        simp only [smul_eq_mul] at hfj
        have ha : (1 - t) * a j + t * a j = a j := by linear_combination a j * sub_add_cancel 1 t
        dsimp [y, xt]
        linarith
      have hxt_lt : ∀ j : ι, f xt j < a j := fun j ↦ by linarith [hyt_pos j, hyt_le j]
      have hxt_Fsub : xt ∈ Fsub :=
        ⟨mem_disagFeasibleSet_iff.mpr ⟨hxtK, fun j ↦ (hxt_lt j).le⟩, fun j ↦ hxt_lt j.1⟩
      have hmin_xt := hmin hxt_Fsub
      simp only [Multiobjective.weightedObj_apply, φ] at hmin_xt
      have hsum_log : ∑ k : Jgt, w k * Real.log (a k.1 - f xt k.1) ≤
          ∑ k : Jgt, w k * Real.log (a k.1 - f xHat k.1) := by
        simp only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at hmin_xt
        exact hmin_xt
      have hexp_le := Real.exp_le_exp.mpr hsum_log
      rw [Real.exp_sum, Real.exp_sum] at hexp_le
      have hpow_xt : ∏ k : Jgt, Real.exp (w k * Real.log (a k.1 - f xt k.1)) =
          ∏ k : Jgt, (a k.1 - f xt k.1) ^ (w k) :=
        Finset.prod_congr rfl fun k _ ↦ by
          rw [mul_comm, ← Real.rpow_def_of_pos (sub_pos.mpr (hxt_lt k.1))]
      have hpow_hat : ∏ k : Jgt, Real.exp (w k * Real.log (a k.1 - f xHat k.1)) =
          ∏ k : Jgt, (a k.1 - f xHat k.1) ^ (w k) :=
        Finset.prod_congr rfl fun k _ ↦ by
          rw [mul_comm, ← Real.rpow_def_of_pos (sub_pos.mpr k.2)]
      rw [hpow_xt, hpow_hat] at hexp_le
      have hy_le_xt : ∏ j : ι, (y t j) ^ (α j) ≤ ∏ k : Jgt, (a k.1 - f xt k.1) ^ (w k) := by
        rw [hprod_eq (y t)]
        refine Finset.prod_le_prod₀ (fun k _ ↦ Real.rpow_nonneg (hyt_pos k.1).le _) fun k _ ↦ ?_
        exact Real.rpow_le_rpow (hyt_pos k.1).le (hyt_le k.1) (hw_nn k)
      have hhat_eq : ∏ k : Jgt, (a k.1 - f xHat k.1) ^ (w k) =
          ∏ j : ι, ((a - f xHat) j) ^ (α j) := by
        simpa only [Pi.sub_apply] using (hprod_eq (a - f xHat)).symm
      exact (hy_le_xt.trans hexp_le).trans_eq hhat_eq
    have hcont_t : Continuous (fun t : ℝ ↦ ∏ j : ι, (y t j) ^ (α j)) :=
      continuous_finset_prod' Finset.univ (fun j (t : ℝ) ↦ (y t j) ^ (α j)) fun j _ ↦
        (Real.continuous_rpow_const (hα_nn j)).comp
          (((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const))
    have htend : Tendsto (fun t : ℝ ↦ ∏ j : ι, (y t j) ^ (α j)) (𝓝[>] 0)
        (𝓝 (∏ j : ι, ((a - f x) j) ^ (α j))) := by
      have h0 : (fun t : ℝ ↦ ∏ j : ι, (y t j) ^ (α j)) 0 = ∏ j : ι, ((a - f x) j) ^ (α j) := by
        simp [y]
      rw [← h0]
      exact (hcont_t.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto htend ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    exact h_Ioc t ht
  · simp only [scalarObj_apply, uCD_apply_of_notMem hx_nn, bot_le]

/-- Under convexity, every Geoffrion properly efficient Slater point `xHat` solves the
Cobb–Douglas scalarized problem for strictly positive exponents `α` (`\label{thm:w-cd}` (ii)). -/
theorem exists_pos_weights_isScalarOpt_uCD_of_isGeoffrionProperlyEfficient [AddCommMonoid E]
    [Module ℝ E] {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} {xHat : E} (hK : Convex ℝ K)
    (hf : ∀ j, ConvexOn ℝ K (fun x ↦ f x j)) (hsl : IsSlaterPoint K f a xHat)
    (hG : Multiobjective.IsGeoffrionProperlyEfficient K f xHat) :
    ∃ α : ι → ℝ, (∀ j, 0 < α j) ∧ IsScalarOpt K (scalarObj (uCD α) a f) xHat := by
  obtain ⟨w, hw, hmin⟩ :=
    Multiobjective.exists_pos_weights_isMinOn_weightedObj_of_isGeoffrionProperlyEfficient hK hf hG
  obtain ⟨hxHatK, hxHat_lt⟩ := isSlaterPoint_iff.mp hsl
  let α : ι → ℝ := fun j ↦ w j * (a j - f xHat j)
  have hα : ∀ j, 0 < α j := fun j ↦ mul_pos (hw j) (sub_pos.mpr (hxHat_lt j))
  refine ⟨α, hα, isScalarOpt_iff.mpr ⟨hxHatK, fun x hxK ↦ ?_⟩⟩
  by_cases hx_nn : a - f x ∈ nonnegOrthant ι
  · have hxHat_nn : a - f xHat ∈ nonnegOrthant ι :=
      posOrthant_subset_nonnegOrthant ι (isSlaterPoint_iff_posOrthant.mp hsl).2
    simp only [scalarObj_apply]
    rw [uCD_apply_of_mem hx_nn, uCD_apply_of_mem hxHat_nn, EReal.coe_le_coe_iff]
    by_cases hex0 : ∃ j : ι, (a - f x) j = 0
    · obtain ⟨j, hj⟩ := hex0
      have hprod0 : ∏ k, ((a - f x) k) ^ (α k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj, Real.zero_rpow (hα j).ne'])
      rw [hprod0]
      exact Finset.prod_nonneg fun k _ ↦
        Real.rpow_nonneg (mem_nonnegOrthant_iff.mp hxHat_nn k) _
    · push Not at hex0
      have hx_pos : ∀ j, 0 < a j - f x j := fun j ↦
        lt_of_le_of_ne (mem_nonnegOrthant_iff.mp hx_nn j) (Ne.symm (hex0 j))
      have hsum_le : ∑ j, α j * Real.log ((a j - f x j) / (a j - f xHat j)) ≤ 0 := by
        have hterm : ∀ j, α j * Real.log ((a j - f x j) / (a j - f xHat j)) ≤
            w j * f xHat j - w j * f x j := fun j ↦ by
          have hd_hat : 0 < a j - f xHat j := sub_pos.mpr (hxHat_lt j)
          have hlog := Real.log_le_sub_one_of_pos (div_pos (hx_pos j) hd_hat)
          have hmul := mul_le_mul_of_nonneg_left hlog (hα j).le
          have hrhs : α j * ((a j - f x j) / (a j - f xHat j) - 1) =
              w j * f xHat j - w j * f x j := by
            dsimp [α]
            field_simp [hd_hat.ne']
            ring
          exact hmul.trans_eq hrhs
        have hmin_le :
            Multiobjective.weightedObj w f xHat ≤ Multiobjective.weightedObj w f x := hmin hxK
        simp only [Multiobjective.weightedObj_apply] at hmin_le
        calc ∑ j, α j * Real.log ((a j - f x j) / (a j - f xHat j))
            ≤ ∑ j, (w j * f xHat j - w j * f x j) := Finset.sum_le_sum fun j _ ↦ hterm j
          _ = ∑ j, w j * f xHat j - ∑ j, w j * f x j := by rw [Finset.sum_sub_distrib]
          _ ≤ 0 := sub_nonpos.mpr hmin_le
      have hexp := Real.exp_le_one_iff.mpr hsum_le
      rw [Real.exp_sum] at hexp
      have hprod_eq : ∏ j, Real.exp (α j * Real.log ((a j - f x j) / (a j - f xHat j))) =
          (∏ j, (a j - f x j) ^ (α j)) / (∏ j, (a j - f xHat j) ^ (α j)) := by
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hd_hat : 0 < a j - f xHat j := sub_pos.mpr (hxHat_lt j)
        rw [mul_comm, ← Real.rpow_def_of_pos (div_pos (hx_pos j) hd_hat),
          Real.div_rpow (hx_pos j).le hd_hat.le]
      rw [hprod_eq] at hexp
      have hden_pos : 0 < ∏ j, (a j - f xHat j) ^ (α j) :=
        Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (sub_pos.mpr (hxHat_lt j)) _
      simpa only [Pi.sub_apply] using (div_le_one hden_pos).mp hexp
  · simp only [scalarObj_apply, uCD_apply_of_notMem hx_nn, bot_le]

end CobbDouglasScalarization

end Papers.arxiv_2401_13831
