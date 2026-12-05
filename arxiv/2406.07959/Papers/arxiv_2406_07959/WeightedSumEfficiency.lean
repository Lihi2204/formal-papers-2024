module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabeth Halser, Elisabeth Finhold, Neele
   Leithäuser, Jan Schwientek, Katrin Teichert, Karl-Heinz Küfer, "Multicriteria Adjustable
   Robustness", arXiv:2406.07959, https://arxiv.org/abs/2406.07959. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07959.MaroEfficiency
public import Mathlib.Topology.Connected.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Sum MARO-Efficiency (Section 4.1)

Formalization of Section 4.1 ("Weighted sum efficiency") of *Multicriteria Adjustable Robustness*
(`arXiv:2406.07959v1`, Halser et al.), building on `Papers.arxiv_2406_07959.MaroEfficiency` and
`PaperLib.Optimization.Multiobjective`:

- **Probability simplex `Λ`**: `probSimplex`, `probSimplex_fin_eq_stdSimplexSet`,
  `probSimplex_nonempty_iff`, `probSimplex_subset_semiPosCone`, and `convex_probSimplex`.
- **Three-stage weighted-sum MARO objective `f_λ(x)`**: `maroWeightedInnerVal` and
  `maroWeightedObj`, singleton reductions, guarded bounds, Weierstrass inner attainment, Ehrgott
  external-stability invariance (`maroWeightedInnerVal_eq_sInf_paretoSet` and
  `maroWeightedInnerVal_coe_eq_iInf_paretoSet` via `iInf_weightedObj_paretoSet_eq`), and finite /
  constant-recourse outer attainment.
- **Optimal scenario and reaction sets `U_λ^*(x)` and `Y_λ^*(x, u)`**: `maroWeightedOptScenarios`
  and `maroWeightedOptReactions`, `IsMaxOn` / `IsMinOn` characterizations, and nonemptiness.
- **Weighted-sum MARO-efficiency (Definition 11 & weak efficiency)**:
  `IsStrictlyWeightedSumMaroEfficient`, `IsWeightedSumMaroEfficient`, and
  `IsWeaklyWeightedSumMaroEfficient`, with fiber-uniqueness and `IsMinOn` characterizations.
- **Scenario-wise guarantee bound (Remark 12 `\label{weightedbound}`)**:
  `exists_mem_weightedObj_le_maroWeightedObj` and corollaries for weighted-sum MARO-efficient
  decisions.
- **Objective-space images `im^f(λ)` and `im^f(Λ)` (Definition 13, Remark 14 `\label{lambdafront}`,
  and Figure 3 `\label{pintersect}`)**: `maroWeightedImageAt` and `maroWeightedImage`, with a
  continuous compact planar witness establishing disconnectedness of `im^f(λ)` and failure of
  weak nondominance in `im^f(Λ)`.
- **Multi-scenario scalar-minimum efficiency (Theorem 15 `\label{firstweightedlem}`)**:
  `IsStrictlyWeightedSumMaroEfficient.isStrictlyMultiScenarioMaroEfficient_scalarMin`, proved via
  Ehrgott external stability, together with sharpness counterexamples.

## Main declarations

- `probSimplex`, `probSimplex_fin_eq_stdSimplexSet`, `probSimplex_nonempty_iff`,
  `probSimplex_subset_semiPosCone`, `convex_probSimplex`.
- `maroWeightedInnerVal`, `maroWeightedObj`, `exists_mem_eq_maroWeightedInnerVal_of_isCompact`,
  `maroWeightedInnerVal_eq_sInf_paretoSet`, `maroWeightedInnerVal_coe_eq_iInf_paretoSet`,
  `exists_mem_eq_maroWeightedObj_of_finite`, `exists_mem_eq_maroWeightedObj_of_const_recourse`.
- `maroWeightedOptScenarios`, `maroWeightedOptReactions`.
- `IsStrictlyWeightedSumMaroEfficient`, `IsWeightedSumMaroEfficient`,
  `IsWeaklyWeightedSumMaroEfficient`.
- `exists_mem_weightedObj_le_maroWeightedObj`,
  `IsWeightedSumMaroEfficient.exists_mem_weightedObj_le`,
  `IsStrictlyWeightedSumMaroEfficient.exists_mem_weightedObj_le`.
- `maroWeightedImageAt`, `maroWeightedImage`, `not_isConnected_maroWeightedImageAt_fig3`,
  `not_isWeaklyEfficient_maroWeightedImage_fig3`, `remark14_fig3_counterexample`.
- `IsStrictlyWeightedSumMaroEfficient.isStrictlyMultiScenarioMaroEfficient_scalarMin`,
  `exists_isWeightedSumMaroEfficient_not_strictlyMultiScenario_scalarMin`,
  `exists_strictlyMultiScenario_scalarMin_not_isWeightedSumMaroEfficient`.

## Source correspondence

Anchored to `paper.tex` (`arXiv:2406.07959v1`, Section 4.1,
`lines 522–613`, and `line 860`):
- Simplex `Λ` and three-stage objective `f_λ` (`lines 526–534`): `probSimplex`,
  `maroWeightedInnerVal`, `maroWeightedObj`, `maroWeightedOptScenarios`, `maroWeightedOptReactions`.
- Definition 11 (`lines 536–541`) & weak efficiency (`line 860`):
  `IsStrictlyWeightedSumMaroEfficient`, `IsWeightedSumMaroEfficient`,
  `IsWeaklyWeightedSumMaroEfficient`.
- Remark 12 (`\label{weightedbound}`, `lines 545–550`):
  `exists_mem_weightedObj_le_maroWeightedObj`,
  `IsWeightedSumMaroEfficient.exists_mem_weightedObj_le`,
  `IsStrictlyWeightedSumMaroEfficient.exists_mem_weightedObj_le`.
- Definition 13 (`lines 555–564`), Remark 14 (`\label{lambdafront}`, `lines 566–568`), and
  Figure 3 (`\label{pintersect}`, `lines 570–586`): `maroWeightedImageAt`, `maroWeightedImage`,
  `fig3S`, `fig3U`, `fig3Y`, `fig3F`, `not_isConnected_maroWeightedImageAt_fig3`,
  `not_isWeaklyEfficient_maroWeightedImage_fig3`, `remark14_fig3_counterexample`.
- Theorem 15 (`\label{firstweightedlem}`, `lines 591–613`):
  `IsStrictlyWeightedSumMaroEfficient.isStrictlyMultiScenarioMaroEfficient_scalarMin`.
-/

@[expose] public section

namespace Papers.arxiv_2406_07959

open Multiobjective

/-! ### Probability simplex `Λ` -/

section ProbSimplex

/-- The standard probability simplex `Λ = {w ∈ ℝ^ι | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}`. -/
def probSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

theorem probSimplex_def (ι : Type*) [Fintype ι] :
    probSimplex ι = {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := rfl

@[simp, grind =]
theorem mem_probSimplex_iff {ι : Type*} [Fintype ι] {w : ι → ℝ} :
    w ∈ probSimplex ι ↔ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 := Iff.rfl

theorem probSimplex_nonneg {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : w ∈ probSimplex ι) (i : ι) :
    0 ≤ w i := hw.1 i

theorem probSimplex_sum_eq_one {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : w ∈ probSimplex ι) :
    ∑ i, w i = 1 := hw.2

theorem probSimplex_le_one {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : w ∈ probSimplex ι) (i : ι) :
    w i ≤ 1 := by
  calc w i ≤ ∑ j, w j := Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)
    _ = 1 := hw.2

/-- On `Fin n`, `probSimplex (Fin n)` coincides with `Multiobjective.stdSimplexSet n`. -/
theorem probSimplex_fin_eq_stdSimplexSet (n : ℕ) :
    probSimplex (Fin n) = Multiobjective.stdSimplexSet n := rfl

/-- `probSimplex ι` is nonempty if and only if `Nonempty ι`. -/
theorem probSimplex_nonempty_iff {ι : Type*} [Fintype ι] :
    (probSimplex ι).Nonempty ↔ Nonempty ι := by
  classical
  constructor
  · rintro ⟨w, -, hsum⟩
    by_contra hemp
    have : IsEmpty ι := not_nonempty_iff.mp hemp
    simp at hsum
  · rintro ⟨i₀⟩
    refine ⟨Pi.single i₀ 1, fun i ↦ ?_, by simp⟩
    by_cases hi : i = i₀ <;> simp [hi]

/-- Every probability weight vector in `probSimplex ι` lies in `semiPosCone ι`. -/
theorem probSimplex_subset_semiPosCone {ι : Type*} [Fintype ι] :
    probSimplex ι ⊆ semiPosCone ι := by
  intro w hw
  rw [mem_semiPosCone_iff, Pi.lt_def]
  refine ⟨hw.1, ?_⟩
  by_contra hnot
  push Not at hnot
  have hzero : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hnot i) (hw.1 i)
  linarith [hw.2]

/-- `probSimplex ι` is convex over `ℝ`. -/
theorem convex_probSimplex (ι : Type*) [Fintype ι] : Convex ℝ (probSimplex ι) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hw₁.2, hw₂.2, mul_one]
  exact hab

/-- `probSimplex ι` is compact in `ι → ℝ`. -/
theorem isCompact_probSimplex (ι : Type*) [Fintype ι] : IsCompact (probSimplex ι) := by
  let e := Fintype.equivFin ι
  have himg : probSimplex ι =
      (fun v : Fin (Fintype.card ι) → ℝ ↦ fun i : ι ↦ v (e i)) ''
        stdSimplexSet (Fintype.card ι) := by
    ext w
    simp only [mem_probSimplex_iff, Set.mem_image, mem_stdSimplexSet_iff]
    constructor
    · rintro ⟨hnonneg, hsum⟩
      refine ⟨fun j ↦ w (e.symm j), ⟨fun j ↦ hnonneg (e.symm j), ?_⟩, ?_⟩
      · rw [e.symm.sum_comp w]; exact hsum
      · ext i; simp
    · rintro ⟨v, ⟨hnonneg, hsum⟩, rfl⟩
      refine ⟨fun i ↦ hnonneg (e i), ?_⟩
      rw [e.sum_comp v]; exact hsum
  rw [himg]
  exact (isCompact_stdSimplexSet (Fintype.card ι)).image
    (continuous_pi fun i ↦ continuous_apply (e i))

end ProbSimplex

/-! ### Three-stage weighted-sum MARO objective `f_λ(x)` -/

section WeightedMaroObjective

/-- Inner wait-and-see weighted-sum value `inf_{y ∈ Y x u} ∑ i, w i * f x u y i`. -/
noncomputable def maroWeightedInnerVal {X Ω W ι : Type*} [Fintype ι]
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (w : ι → ℝ) (x : X) (u : Ω) : ℝ :=
  sInf ((weightedObj w (f x u)) '' Y x u)

theorem maroWeightedInnerVal_def {X Ω W ι : Type*} [Fintype ι]
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (w : ι → ℝ) (x : X) (u : Ω) :
    maroWeightedInnerVal Y f w x u = sInf ((weightedObj w (f x u)) '' Y x u) := rfl

@[simp, grind =]
theorem maroWeightedInnerVal_apply {X Ω W ι : Type*} [Fintype ι]
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (w : ι → ℝ) (x : X) (u : Ω) :
    maroWeightedInnerVal Y f w x u = sInf ((weightedObj w (f x u)) '' Y x u) := rfl

/-- Three-stage weighted-sum MARO objective
`f_λ(x) = sup_{u ∈ U} inf_{y ∈ Y x u} ∑ i, w i * f x u y i`. -/
noncomputable def maroWeightedObj {X Ω W ι : Type*} [Fintype ι]
    (U : Set Ω) (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (w : ι → ℝ) (x : X) : ℝ :=
  sSup ((fun u ↦ maroWeightedInnerVal Y f w x u) '' U)

theorem maroWeightedObj_def {X Ω W ι : Type*} [Fintype ι]
    (U : Set Ω) (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (w : ι → ℝ) (x : X) :
    maroWeightedObj U Y f w x = sSup ((fun u ↦ maroWeightedInnerVal Y f w x u) '' U) := rfl

@[simp, grind =]
theorem maroWeightedObj_apply {X Ω W ι : Type*} [Fintype ι]
    (U : Set Ω) (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (w : ι → ℝ) (x : X) :
    maroWeightedObj U Y f w x = sSup ((fun u ↦ maroWeightedInnerVal Y f w x u) '' U) := rfl

theorem maroWeightedInnerVal_eq_of_eq_singleton {X Ω W ι : Type*} [Fintype ι]
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {w : ι → ℝ} {x : X} {u : Ω} {y₀ : W}
    (hY : Y x u = {y₀}) :
    maroWeightedInnerVal Y f w x u = weightedObj w (f x u) y₀ := by
  simp [maroWeightedInnerVal_apply, hY]

theorem maroWeightedInnerVal_singleton {X Ω W ι : Type*} [Fintype ι]
    (y_fn : X → Ω → W) (f : X → Ω → W → ι → ℝ) (w : ι → ℝ) (x : X) (u : Ω) :
    maroWeightedInnerVal (fun x' u' ↦ {y_fn x' u'}) f w x u = weightedObj w (f x u) (y_fn x u) :=
  maroWeightedInnerVal_eq_of_eq_singleton rfl

theorem maroWeightedObj_eq_of_eq_singleton_left {X Ω W ι : Type*} [Fintype ι]
    {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {w : ι → ℝ} {x : X} {u₀ : Ω}
    (hU : U = {u₀}) :
    maroWeightedObj U Y f w x = maroWeightedInnerVal Y f w x u₀ := by
  simp [maroWeightedObj_apply, hU]

theorem maroWeightedObj_eq_of_eq_singleton {X Ω W ι : Type*} [Fintype ι]
    {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {w : ι → ℝ} {x : X}
    {u₀ : Ω} {y₀ : W} (hU : U = {u₀}) (hY : Y x u₀ = {y₀}) :
    maroWeightedObj U Y f w x = weightedObj w (f x u₀) y₀ := by
  rw [maroWeightedObj_eq_of_eq_singleton_left hU, maroWeightedInnerVal_eq_of_eq_singleton hY]

theorem maroWeightedInnerVal_le_of_mem {X Ω W ι : Type*} [Fintype ι]
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {w : ι → ℝ} {x : X} {u : Ω}
    (hbdd : BddBelow ((weightedObj w (f x u)) '' Y x u)) {y : W} (hy : y ∈ Y x u) :
    maroWeightedInnerVal Y f w x u ≤ weightedObj w (f x u) y :=
  csInf_le hbdd ⟨y, hy, rfl⟩

theorem le_maroWeightedInnerVal_iff {X Ω W ι : Type*} [Fintype ι]
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {w : ι → ℝ} {x : X} {u : Ω}
    (hY : (Y x u).Nonempty) (hbdd : BddBelow ((weightedObj w (f x u)) '' Y x u)) {r : ℝ} :
    r ≤ maroWeightedInnerVal Y f w x u ↔ ∀ y ∈ Y x u, r ≤ weightedObj w (f x u) y := by
  refine ⟨fun h y hy ↦ h.trans (maroWeightedInnerVal_le_of_mem hbdd hy),
    fun h ↦ le_csInf (hY.image _) ?_⟩
  rintro _ ⟨y, hy, rfl⟩; exact h y hy

theorem le_maroWeightedObj_of_mem {X Ω W ι : Type*} [Fintype ι]
    {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {w : ι → ℝ} {x : X}
    (hbdd : BddAbove ((fun u ↦ maroWeightedInnerVal Y f w x u) '' U)) {u : Ω} (hu : u ∈ U) :
    maroWeightedInnerVal Y f w x u ≤ maroWeightedObj U Y f w x :=
  le_csSup hbdd ⟨u, hu, rfl⟩

theorem maroWeightedObj_le_iff {X Ω W ι : Type*} [Fintype ι]
    {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {w : ι → ℝ} {x : X}
    (hU : U.Nonempty) (hbdd : BddAbove ((fun u ↦ maroWeightedInnerVal Y f w x u) '' U)) {r : ℝ} :
    maroWeightedObj U Y f w x ≤ r ↔ ∀ u ∈ U, maroWeightedInnerVal Y f w x u ≤ r := by
  refine ⟨fun h u hu ↦ (le_maroWeightedObj_of_mem hbdd hu).trans h,
    fun h ↦ csSup_le (hU.image _) ?_⟩
  rintro _ ⟨u, hu, rfl⟩; exact h u hu

theorem continuousOn_weightedObj {W ι : Type*} [TopologicalSpace W] [Fintype ι]
    {S : Set W} {J : W → ι → ℝ} (hJ : ∀ i, ContinuousOn (fun y ↦ J y i) S) (w : ι → ℝ) :
    ContinuousOn (weightedObj w J) S := by
  classical
  change ContinuousOn (fun y ↦ ∑ i ∈ Finset.univ, w i * J y i) S
  refine Finset.induction_on Finset.univ (by simp [continuousOn_const]) fun i s hi ih ↦ ?_
  have hstep : (fun y ↦ ∑ j ∈ insert i s, w j * J y j) =
      fun y ↦ w i * J y i + ∑ j ∈ s, w j * J y j := by
    ext y; exact Finset.sum_insert hi
  rw [hstep]
  exact (continuousOn_const.mul (hJ i)).add ih

theorem bddBelow_weightedObj_image_of_isCompact {X Ω W ι : Type*} [TopologicalSpace W] [Fintype ι]
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} {u : Ω}
    (hY : IsCompact (Y x u)) (hf : ∀ i, ContinuousOn (fun y ↦ f x u y i) (Y x u)) (w : ι → ℝ) :
    BddBelow ((weightedObj w (f x u)) '' Y x u) :=
  (hY.image_of_continuousOn (continuousOn_weightedObj hf w)).bddBelow

/-- Weierstrass attainment of `maroWeightedInnerVal Y f w x u` on nonempty compact `Y x u`. -/
theorem exists_mem_eq_maroWeightedInnerVal_of_isCompact {X Ω W ι : Type*} [TopologicalSpace W]
    [Fintype ι] {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} {u : Ω}
    (hY : IsCompact (Y x u)) (hne : (Y x u).Nonempty)
    (hf : ∀ i, ContinuousOn (fun y ↦ f x u y i) (Y x u)) (w : ι → ℝ) :
    ∃ y ∈ Y x u, weightedObj w (f x u) y = maroWeightedInnerVal Y f w x u :=
  (hY.image_of_continuousOn (continuousOn_weightedObj hf w)).sInf_mem (hne.image _)

/-- Ehrgott external-stability invariance (real infimum): on nonempty compact `Y x u` with
nonnegative weights `w`, replacing `Y x u` by `paretoSet (Y x u) (f x u)` preserves
`maroWeightedInnerVal`. -/
theorem maroWeightedInnerVal_eq_sInf_paretoSet {X Ω W ι : Type*} [TopologicalSpace W] [Fintype ι]
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} {u : Ω}
    (hY : IsCompact (Y x u)) (hne : (Y x u).Nonempty)
    (hf : ∀ i, ContinuousOn (fun y ↦ f x u y i) (Y x u)) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    maroWeightedInnerVal Y f w x u =
      sInf ((weightedObj w (f x u)) '' paretoSet (Y x u) (f x u)) := by
  have hP_ne : (paretoSet (Y x u) (f x u)).Nonempty :=
    nonempty_paretoSet_of_isCompact hY hne hf
  have hbdd : BddBelow ((weightedObj w (f x u)) '' Y x u) :=
    bddBelow_weightedObj_image_of_isCompact hY hf w
  have hbdd_P : BddBelow ((weightedObj w (f x u)) '' paretoSet (Y x u) (f x u)) :=
    hbdd.mono (Set.image_mono (paretoSet_subset (Y x u) (f x u)))
  apply le_antisymm
  · exact csInf_le_csInf hbdd (hP_ne.image _) (Set.image_mono (paretoSet_subset (Y x u) (f x u)))
  · obtain ⟨y₀, hy₀, heq⟩ := exists_mem_eq_maroWeightedInnerVal_of_isCompact hY hne hf w
    obtain ⟨yStar, hyStar, hle⟩ := exists_isEfficient_le_of_isCompact hY hf hy₀
    calc sInf ((weightedObj w (f x u)) '' paretoSet (Y x u) (f x u))
        ≤ weightedObj w (f x u) yStar := csInf_le hbdd_P ⟨yStar, hyStar, rfl⟩
      _ ≤ weightedObj w (f x u) y₀ := weightedObj_mono hw hle
      _ = maroWeightedInnerVal Y f w x u := heq

/-- Extended-real bridge equating `(maroWeightedInnerVal Y f w x u : EReal)` with the `EReal`
infimum over `Y x u` on nonempty compact `Y x u`. -/
theorem maroWeightedInnerVal_coe_eq_iInf {X Ω W ι : Type*} [TopologicalSpace W] [Fintype ι]
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} {u : Ω}
    (hY : IsCompact (Y x u)) (hne : (Y x u).Nonempty)
    (hf : ∀ i, ContinuousOn (fun y ↦ f x u y i) (Y x u)) (w : ι → ℝ) :
    (maroWeightedInnerVal Y f w x u : EReal) =
      ⨅ y ∈ Y x u, (weightedObj w (f x u) y : EReal) := by
  have hbdd : BddBelow ((weightedObj w (f x u)) '' Y x u) :=
    bddBelow_weightedObj_image_of_isCompact hY hf w
  apply le_antisymm
  · refine le_iInf₂ fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_
    exact maroWeightedInnerVal_le_of_mem hbdd hy
  · obtain ⟨y₀, hy₀, heq⟩ := exists_mem_eq_maroWeightedInnerVal_of_isCompact hY hne hf w
    rw [← heq]
    exact iInf₂_le y₀ hy₀

/-- Extended-real Ehrgott external-stability invariance via `iInf_weightedObj_paretoSet_eq`. -/
theorem maroWeightedInnerVal_coe_eq_iInf_paretoSet {X Ω W ι : Type*} [TopologicalSpace W]
    [Fintype ι] {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} {u : Ω}
    (hY : IsCompact (Y x u)) (hne : (Y x u).Nonempty)
    (hf : ∀ i, ContinuousOn (fun y ↦ f x u y i) (Y x u)) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (maroWeightedInnerVal Y f w x u : EReal) =
      ⨅ y ∈ paretoSet (Y x u) (f x u), (weightedObj w (f x u) y : EReal) := by
  rw [maroWeightedInnerVal_coe_eq_iInf hY hne hf w, ← iInf_weightedObj_paretoSet_eq hY hf hw]

/-- Extended-real identity `(maroWeightedInnerVal Y f w x u : EReal) = setScalarMinVal w
(maroInnerFront Y f x u)` on nonempty compact `Y x u` for nonnegative weights `w`. -/
theorem maroWeightedInnerVal_coe_eq_setScalarMinVal_front {X Ω W ι : Type*} [TopologicalSpace W]
    [Fintype ι] {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} {u : Ω}
    (hY : IsCompact (Y x u)) (hne : (Y x u).Nonempty)
    (hf : ∀ i, ContinuousOn (fun y ↦ f x u y i) (Y x u)) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (maroWeightedInnerVal Y f w x u : EReal) =
      setScalarMinVal w (maroInnerFront Y f x u) := by
  rw [maroWeightedInnerVal_coe_eq_iInf_paretoSet hY hne hf hw, maroInnerFront_apply,
    paretoFront_def, setScalarMinVal_image]

theorem bddAbove_maroWeightedInnerVal_of_finite {X Ω W ι : Type*} [Fintype ι]
    {U : Set Ω} (hU : U.Finite) (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (w : ι → ℝ) (x : X) :
    BddAbove ((fun u ↦ maroWeightedInnerVal Y f w x u) '' U) :=
  (hU.image _).bddAbove

/-- Outer attainment of `maroWeightedObj U Y f w x` on a nonempty finite uncertainty set `U`. -/
theorem exists_mem_eq_maroWeightedObj_of_finite {X Ω W ι : Type*} [Fintype ι]
    {U : Set Ω} (hU : U.Finite) (hne : U.Nonempty) (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ)
    (w : ι → ℝ) (x : X) :
    ∃ u ∈ U, maroWeightedInnerVal Y f w x u = maroWeightedObj U Y f w x :=
  (hU.image (fun u ↦ maroWeightedInnerVal Y f w x u)).isCompact.sSup_mem (hne.image _)

/-- Continuity of `u ↦ maroWeightedInnerVal Y f w x u` on `U` under constant compact recourse
`Y x u = Y₀` and jointly continuous objectives. -/
theorem continuousOn_maroWeightedInnerVal_of_const_recourse {X Ω W ι : Type*} [TopologicalSpace Ω]
    [TopologicalSpace W] [Fintype ι] {U : Set Ω} {Y : X → Ω → Set W} {Y₀ : Set W} {x : X}
    (hY_const : ∀ u ∈ U, Y x u = Y₀) (hY₀ : IsCompact Y₀)
    {f : X → Ω → W → ι → ℝ}
    (hf : ∀ i, ContinuousOn (fun p : Ω × W ↦ f x p.1 p.2 i) (U ×ˢ Y₀)) (w : ι → ℝ) :
    ContinuousOn (fun u ↦ maroWeightedInnerVal Y f w x u) U := by
  classical
  let g : U → Y₀ → ℝ := fun u y ↦ weightedObj w (f x u.1) y.1
  have hg_cont : Continuous ↿g := by
    change Continuous fun p : U × Y₀ ↦ ∑ i ∈ Finset.univ, w i * f x p.1.1 p.2.1 i
    have hmap : Continuous (fun p : U × Y₀ ↦ (⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩ : ↑(U ×ˢ Y₀))) :=
      Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) _
    refine Finset.induction_on Finset.univ (by simp [continuous_const]) fun i s hi ih ↦ ?_
    have hstep : (fun p : U × Y₀ ↦ ∑ j ∈ insert i s, w j * f x p.1.1 p.2.1 j) =
        fun p : U × Y₀ ↦ w i * f x p.1.1 p.2.1 i + ∑ j ∈ s, w j * f x p.1.1 p.2.1 j := by
      ext p; exact Finset.sum_insert hi
    rw [hstep]
    exact (continuous_const.mul ((hf i).domRestrict.comp hmap)).add ih
  have hY₀_univ : IsCompact (Set.univ : Set Y₀) := isCompact_iff_isCompact_univ.mp hY₀
  have hcont_sub : Continuous (fun u : U ↦ sInf (g u '' Set.univ)) :=
    hY₀_univ.continuous_sInf hg_cont
  rw [continuousOn_iff_continuous_domRestrict]
  convert hcont_sub using 1
  ext u
  simp only [Set.domRestrict_apply, maroWeightedInnerVal_apply, hY_const u.1 u.2]
  congr 1
  ext r
  simp [g]

/-- Outer attainment of `maroWeightedObj U Y f w x` on nonempty compact `U` under constant compact
wait-and-see recourse `Y x u = Y₀` and jointly continuous objectives. -/
theorem exists_mem_eq_maroWeightedObj_of_const_recourse {X Ω W ι : Type*} [TopologicalSpace Ω]
    [TopologicalSpace W] [Fintype ι] {U : Set Ω} (hU : IsCompact U) (hne : U.Nonempty)
    {Y : X → Ω → Set W} {Y₀ : Set W} {x : X} (hY_const : ∀ u ∈ U, Y x u = Y₀)
    (hY₀ : IsCompact Y₀) {f : X → Ω → W → ι → ℝ}
    (hf : ∀ i, ContinuousOn (fun p : Ω × W ↦ f x p.1 p.2 i) (U ×ˢ Y₀)) (w : ι → ℝ) :
    ∃ u ∈ U, maroWeightedInnerVal Y f w x u = maroWeightedObj U Y f w x :=
  (hU.image_of_continuousOn
    (continuousOn_maroWeightedInnerVal_of_const_recourse hY_const hY₀ hf w)).sSup_mem (hne.image _)

end WeightedMaroObjective

/-! ### Optimal scenario and reaction sets `U_λ^*(x)` and `Y_λ^*(x, u)` -/

section OptimalScenariosAndReactions

/-- Worst-case optimal scenario set `U_λ^*(x) = argmax_{u ∈ U} maroWeightedInnerVal Y f w x u`. -/
noncomputable def maroWeightedOptScenarios {X Ω W ι : Type*} [Fintype ι]
    (U : Set Ω) (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (w : ι → ℝ) (x : X) : Set Ω :=
  {u ∈ U | maroWeightedInnerVal Y f w x u = maroWeightedObj U Y f w x}

theorem maroWeightedOptScenarios_def {X Ω W ι : Type*} [Fintype ι]
    (U : Set Ω) (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (w : ι → ℝ) (x : X) :
    maroWeightedOptScenarios U Y f w x =
      {u ∈ U | maroWeightedInnerVal Y f w x u = maroWeightedObj U Y f w x} := rfl

@[simp, grind =]
theorem mem_maroWeightedOptScenarios_iff {X Ω W ι : Type*} [Fintype ι]
    {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {w : ι → ℝ} {x : X} {u : Ω} :
    u ∈ maroWeightedOptScenarios U Y f w x ↔
      u ∈ U ∧ maroWeightedInnerVal Y f w x u = maroWeightedObj U Y f w x := Iff.rfl

theorem maroWeightedOptScenarios_subset {X Ω W ι : Type*} [Fintype ι]
    (U : Set Ω) (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (w : ι → ℝ) (x : X) :
    maroWeightedOptScenarios U Y f w x ⊆ U := fun _ hu ↦ hu.1

/-- `IsMaxOn` characterization of `maroWeightedOptScenarios U Y f w x` under `BddAbove`. -/
theorem mem_maroWeightedOptScenarios_iff_isMaxOn {X Ω W ι : Type*} [Fintype ι]
    {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {w : ι → ℝ} {x : X}
    (hbdd : BddAbove ((fun u ↦ maroWeightedInnerVal Y f w x u) '' U)) {u : Ω} :
    u ∈ maroWeightedOptScenarios U Y f w x ↔
      u ∈ U ∧ IsMaxOn (fun u' ↦ maroWeightedInnerVal Y f w x u') U u := by
  simp only [mem_maroWeightedOptScenarios_iff, isMaxOn_iff]
  refine and_congr_right fun hu ↦ ⟨fun heq u' hu' ↦ ?_, fun hmax ↦ ?_⟩
  · rw [heq]; exact le_maroWeightedObj_of_mem hbdd hu'
  · exact le_antisymm (le_maroWeightedObj_of_mem hbdd hu)
      ((maroWeightedObj_le_iff ⟨u, hu⟩ hbdd).mpr fun u' hu' ↦ hmax u' hu')

theorem maroWeightedOptScenarios_nonempty_of_finite {X Ω W ι : Type*} [Fintype ι]
    {U : Set Ω} (hU : U.Finite) (hne : U.Nonempty) (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ)
    (w : ι → ℝ) (x : X) :
    (maroWeightedOptScenarios U Y f w x).Nonempty :=
  exists_mem_eq_maroWeightedObj_of_finite hU hne Y f w x

theorem maroWeightedOptScenarios_nonempty_of_const_recourse {X Ω W ι : Type*} [TopologicalSpace Ω]
    [TopologicalSpace W] [Fintype ι] {U : Set Ω} (hU : IsCompact U) (hne : U.Nonempty)
    {Y : X → Ω → Set W} {Y₀ : Set W} {x : X} (hY_const : ∀ u ∈ U, Y x u = Y₀)
    (hY₀ : IsCompact Y₀) {f : X → Ω → W → ι → ℝ}
    (hf : ∀ i, ContinuousOn (fun p : Ω × W ↦ f x p.1 p.2 i) (U ×ˢ Y₀)) (w : ι → ℝ) :
    (maroWeightedOptScenarios U Y f w x).Nonempty :=
  exists_mem_eq_maroWeightedObj_of_const_recourse hU hne hY_const hY₀ hf w

/-- Optimal wait-and-see reaction set `Y_λ^*(x, u) = argmin_{y ∈ Y x u} weightedObj w (f x u) y`. -/
noncomputable def maroWeightedOptReactions {X Ω W ι : Type*} [Fintype ι]
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (w : ι → ℝ) (x : X) (u : Ω) : Set W :=
  {y ∈ Y x u | weightedObj w (f x u) y = maroWeightedInnerVal Y f w x u}

theorem maroWeightedOptReactions_def {X Ω W ι : Type*} [Fintype ι]
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (w : ι → ℝ) (x : X) (u : Ω) :
    maroWeightedOptReactions Y f w x u =
      {y ∈ Y x u | weightedObj w (f x u) y = maroWeightedInnerVal Y f w x u} := rfl

@[simp, grind =]
theorem mem_maroWeightedOptReactions_iff {X Ω W ι : Type*} [Fintype ι]
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {w : ι → ℝ} {x : X} {u : Ω} {y : W} :
    y ∈ maroWeightedOptReactions Y f w x u ↔
      y ∈ Y x u ∧ weightedObj w (f x u) y = maroWeightedInnerVal Y f w x u := Iff.rfl

theorem maroWeightedOptReactions_subset {X Ω W ι : Type*} [Fintype ι]
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (w : ι → ℝ) (x : X) (u : Ω) :
    maroWeightedOptReactions Y f w x u ⊆ Y x u := fun _ hy ↦ hy.1

/-- `IsMinOn` characterization of `maroWeightedOptReactions Y f w x u` under `BddBelow`. -/
theorem mem_maroWeightedOptReactions_iff_isMinOn {X Ω W ι : Type*} [Fintype ι]
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {w : ι → ℝ} {x : X} {u : Ω}
    (hbdd : BddBelow ((weightedObj w (f x u)) '' Y x u)) {y : W} :
    y ∈ maroWeightedOptReactions Y f w x u ↔
      y ∈ Y x u ∧ IsMinOn (weightedObj w (f x u)) (Y x u) y := by
  simp only [mem_maroWeightedOptReactions_iff, isMinOn_iff]
  refine and_congr_right fun hy ↦ ⟨fun heq y' hy' ↦ ?_, fun hmin ↦ ?_⟩
  · rw [heq]; exact maroWeightedInnerVal_le_of_mem hbdd hy'
  · exact le_antisymm ((le_maroWeightedInnerVal_iff ⟨y, hy⟩ hbdd).mpr fun y' hy' ↦ hmin y' hy')
      (maroWeightedInnerVal_le_of_mem hbdd hy)

theorem maroWeightedOptReactions_nonempty_of_isCompact {X Ω W ι : Type*} [TopologicalSpace W]
    [Fintype ι] {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} {u : Ω}
    (hY : IsCompact (Y x u)) (hne : (Y x u).Nonempty)
    (hf : ∀ i, ContinuousOn (fun y ↦ f x u y i) (Y x u)) (w : ι → ℝ) :
    (maroWeightedOptReactions Y f w x u).Nonempty :=
  exists_mem_eq_maroWeightedInnerVal_of_isCompact hY hne hf w

theorem isWeaklyEfficient_of_mem_maroWeightedOptReactions {X Ω W ι : Type*} [Fintype ι]
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {w : ι → ℝ}
    (hw : w ∈ probSimplex ι) {x : X} {u : Ω}
    (hbdd : BddBelow ((weightedObj w (f x u)) '' Y x u))
    {y : W} (hy : y ∈ maroWeightedOptReactions Y f w x u) :
    IsWeaklyEfficient (Y x u) (f x u) y := by
  obtain ⟨hyY, hmin⟩ := (mem_maroWeightedOptReactions_iff_isMinOn hbdd).mp hy
  obtain ⟨_, i₀, hi₀⟩ := Pi.lt_def.mp (mem_semiPosCone_iff.mp (probSimplex_subset_semiPosCone hw))
  exact isWeaklyEfficient_of_isMinOn_weightedObj hyY hw.1 ⟨i₀, hi₀⟩ hmin

end OptimalScenariosAndReactions

/-! ### Weighted-sum MARO-efficiency (Definition 11) -/

section WeightedMaroEfficiency

variable {X Ω W ι : Type*} [Fintype ι]

/-- Definition 11 (strict): `x ∈ S` is strictly weighted sum MARO-efficient for `w` if no
`x' ∈ S \ {x}` satisfies `maroWeightedObj U Y f w x' ≤ maroWeightedObj U Y f w x`. -/
def IsStrictlyWeightedSumMaroEfficient (w : ι → ℝ) (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) : Prop :=
  x ∈ S ∧ ∀ x' ∈ S, x' ≠ x → ¬ maroWeightedObj U Y f w x' ≤ maroWeightedObj U Y f w x

theorem isStrictlyWeightedSumMaroEfficient_def (w : ι → ℝ) (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) :
    IsStrictlyWeightedSumMaroEfficient w S U Y f x =
      (x ∈ S ∧ ∀ x' ∈ S, x' ≠ x →
        ¬ maroWeightedObj U Y f w x' ≤ maroWeightedObj U Y f w x) := rfl

@[simp, grind =]
theorem isStrictlyWeightedSumMaroEfficient_iff {w : ι → ℝ} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsStrictlyWeightedSumMaroEfficient w S U Y f x ↔
      x ∈ S ∧ ∀ x' ∈ S, x' ≠ x →
        ¬ maroWeightedObj U Y f w x' ≤ maroWeightedObj U Y f w x := Iff.rfl

/-- Definition 11 (non-strict): `x ∈ S` is weighted sum MARO-efficient for `w` if no `x' ∈ S`
satisfies `maroWeightedObj U Y f w x' < maroWeightedObj U Y f w x`. -/
def IsWeightedSumMaroEfficient (w : ι → ℝ) (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) : Prop :=
  x ∈ S ∧ ∀ x' ∈ S, ¬ maroWeightedObj U Y f w x' < maroWeightedObj U Y f w x

theorem isWeightedSumMaroEfficient_def (w : ι → ℝ) (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) :
    IsWeightedSumMaroEfficient w S U Y f x =
      (x ∈ S ∧ ∀ x' ∈ S, ¬ maroWeightedObj U Y f w x' < maroWeightedObj U Y f w x) := rfl

@[simp, grind =]
theorem isWeightedSumMaroEfficient_iff {w : ι → ℝ} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsWeightedSumMaroEfficient w S U Y f x ↔
      x ∈ S ∧ ∀ x' ∈ S, ¬ maroWeightedObj U Y f w x' < maroWeightedObj U Y f w x := Iff.rfl

/-- Weak weighted sum MARO-efficiency (`line 860`): on scalar `ℝ`, coincides with
`IsWeightedSumMaroEfficient`. -/
def IsWeaklyWeightedSumMaroEfficient (w : ι → ℝ) (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) : Prop :=
  IsWeightedSumMaroEfficient w S U Y f x

theorem isWeaklyWeightedSumMaroEfficient_def (w : ι → ℝ) (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) :
    IsWeaklyWeightedSumMaroEfficient w S U Y f x =
      IsWeightedSumMaroEfficient w S U Y f x := rfl

@[simp, grind =]
theorem isWeaklyWeightedSumMaroEfficient_iff {w : ι → ℝ} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsWeaklyWeightedSumMaroEfficient w S U Y f x ↔
      IsWeightedSumMaroEfficient w S U Y f x := Iff.rfl

theorem isWeightedSumMaroEfficient_iff_ne {w : ι → ℝ} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsWeightedSumMaroEfficient w S U Y f x ↔
      x ∈ S ∧ ∀ x' ∈ S, x' ≠ x →
        ¬ maroWeightedObj U Y f w x' < maroWeightedObj U Y f w x :=
  and_congr_right fun _ ↦
    ⟨fun h x' hx' _ ↦ h x' hx', fun h x' hx' hlt ↦
      (em (x' = x)).elim (fun heq ↦ lt_irrefl _ (heq ▸ hlt)) (fun hne ↦ h x' hx' hne hlt)⟩

theorem isWeightedSumMaroEfficient_iff_isMinOn {w : ι → ℝ} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsWeightedSumMaroEfficient w S U Y f x ↔
      x ∈ S ∧ IsMinOn (maroWeightedObj U Y f w) S x := by
  simp only [isWeightedSumMaroEfficient_iff, isMinOn_iff, not_lt]

theorem isStrictlyWeightedSumMaroEfficient_iff_lt {w : ι → ℝ} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsStrictlyWeightedSumMaroEfficient w S U Y f x ↔
      x ∈ S ∧ ∀ x' ∈ S, x' ≠ x →
        maroWeightedObj U Y f w x < maroWeightedObj U Y f w x' := by
  simp only [isStrictlyWeightedSumMaroEfficient_iff, not_le]

theorem IsStrictlyWeightedSumMaroEfficient.isWeightedSumMaroEfficient {w : ι → ℝ} {S : Set X}
    {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsStrictlyWeightedSumMaroEfficient w S U Y f x) :
    IsWeightedSumMaroEfficient w S U Y f x :=
  isWeightedSumMaroEfficient_iff_ne.mpr
    ⟨h.1, fun x' hx' hne hlt ↦ h.2 x' hx' hne hlt.le⟩

theorem IsStrictlyWeightedSumMaroEfficient.isWeaklyWeightedSumMaroEfficient {w : ι → ℝ}
    {S : Set X} {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsStrictlyWeightedSumMaroEfficient w S U Y f x) :
    IsWeaklyWeightedSumMaroEfficient w S U Y f x :=
  h.isWeightedSumMaroEfficient

theorem isStrictlyWeightedSumMaroEfficient_iff_isWeightedSumMaroEfficient_and_unique
    {w : ι → ℝ} {S : Set X} {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsStrictlyWeightedSumMaroEfficient w S U Y f x ↔
      IsWeightedSumMaroEfficient w S U Y f x ∧
        ∀ x' ∈ S, maroWeightedObj U Y f w x' = maroWeightedObj U Y f w x → x' = x := by
  refine ⟨fun h ↦ ⟨h.isWeightedSumMaroEfficient, fun x' hx' heq ↦ ?_⟩, ?_⟩
  · by_contra hne
    exact h.2 x' hx' hne (le_of_eq heq)
  · rintro ⟨hw, huniq⟩
    refine ⟨hw.1, fun x' hx' hne hle ↦ hne (huniq x' hx' ?_)⟩
    exact le_antisymm hle (not_lt.mp (hw.2 x' hx'))

theorem isStrictlyWeightedSumMaroEfficient_singleton (w : ι → ℝ) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) :
    IsStrictlyWeightedSumMaroEfficient w {x} U Y f x :=
  ⟨Set.mem_singleton x, fun _ hx' hne ↦ (hne (Set.mem_singleton_iff.mp hx')).elim⟩

theorem isWeightedSumMaroEfficient_singleton (w : ι → ℝ) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) :
    IsWeightedSumMaroEfficient w {x} U Y f x :=
  (isStrictlyWeightedSumMaroEfficient_singleton w U Y f x).isWeightedSumMaroEfficient

theorem isWeaklyWeightedSumMaroEfficient_singleton (w : ι → ℝ) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) :
    IsWeaklyWeightedSumMaroEfficient w {x} U Y f x :=
  isWeightedSumMaroEfficient_singleton w U Y f x

end WeightedMaroEfficiency

/-! ### Scenario-wise guarantee bound (Remark 12 `\label{weightedbound}`) -/

section Remark12

/-- Remark 12: for every scenario `u ∈ U`, there exists a feasible
wait-and-see reaction `y ∈ Y x u` whose weighted objective is bounded above by the guarantee
`maroWeightedObj U Y f w x`. -/
theorem exists_mem_weightedObj_le_maroWeightedObj {X Ω W ι : Type*} [TopologicalSpace W]
    [Fintype ι] {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {w : ι → ℝ} {x : X}
    (hY : ∀ u ∈ U, IsCompact (Y x u)) (hneY : ∀ u ∈ U, (Y x u).Nonempty)
    (hf : ∀ u ∈ U, ∀ i, ContinuousOn (fun y ↦ f x u y i) (Y x u))
    (hbdd : BddAbove ((fun u ↦ maroWeightedInnerVal Y f w x u) '' U))
    {u : Ω} (hu : u ∈ U) :
    ∃ y ∈ Y x u, weightedObj w (f x u) y ≤ maroWeightedObj U Y f w x := by
  obtain ⟨y, hy, heq⟩ :=
    exists_mem_eq_maroWeightedInnerVal_of_isCompact (hY u hu) (hneY u hu) (hf u hu) w
  exact ⟨y, hy, heq ▸ le_maroWeightedObj_of_mem hbdd hu⟩

/-- Remark 12 specialized to a weighted-sum MARO-efficient decision `x`:
`x ∈ S` and every `u ∈ U` admits `y ∈ Y x u` meeting `maroWeightedObj U Y f w x`. -/
theorem IsWeightedSumMaroEfficient.exists_mem_weightedObj_le {X Ω W ι : Type*}
    [TopologicalSpace W] [Fintype ι] {w : ι → ℝ} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsWeightedSumMaroEfficient w S U Y f x)
    (hY : ∀ u ∈ U, IsCompact (Y x u)) (hneY : ∀ u ∈ U, (Y x u).Nonempty)
    (hf : ∀ u ∈ U, ∀ i, ContinuousOn (fun y ↦ f x u y i) (Y x u))
    (hbdd : BddAbove ((fun u ↦ maroWeightedInnerVal Y f w x u) '' U)) :
    x ∈ S ∧ ∀ u ∈ U, ∃ y ∈ Y x u, weightedObj w (f x u) y ≤ maroWeightedObj U Y f w x :=
  ⟨h.1, fun _ hu ↦ exists_mem_weightedObj_le_maroWeightedObj hY hneY hf hbdd hu⟩

/-- Remark 12 specialized to a weakly weighted-sum MARO-efficient
decision `x`: `x ∈ S` and every `u ∈ U` admits `y ∈ Y x u` meeting
`maroWeightedObj U Y f w x`. -/
theorem IsWeaklyWeightedSumMaroEfficient.exists_mem_weightedObj_le {X Ω W ι : Type*}
    [TopologicalSpace W] [Fintype ι] {w : ι → ℝ} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsWeaklyWeightedSumMaroEfficient w S U Y f x)
    (hY : ∀ u ∈ U, IsCompact (Y x u)) (hneY : ∀ u ∈ U, (Y x u).Nonempty)
    (hf : ∀ u ∈ U, ∀ i, ContinuousOn (fun y ↦ f x u y i) (Y x u))
    (hbdd : BddAbove ((fun u ↦ maroWeightedInnerVal Y f w x u) '' U)) :
    x ∈ S ∧ ∀ u ∈ U, ∃ y ∈ Y x u, weightedObj w (f x u) y ≤ maroWeightedObj U Y f w x :=
  IsWeightedSumMaroEfficient.exists_mem_weightedObj_le h hY hneY hf hbdd

/-- Remark 12 specialized to a strictly weighted-sum MARO-efficient
decision `x`: `x ∈ S` and every `u ∈ U` admits `y ∈ Y x u` meeting
`maroWeightedObj U Y f w x`. -/
theorem IsStrictlyWeightedSumMaroEfficient.exists_mem_weightedObj_le {X Ω W ι : Type*}
    [TopologicalSpace W] [Fintype ι] {w : ι → ℝ} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsStrictlyWeightedSumMaroEfficient w S U Y f x)
    (hY : ∀ u ∈ U, IsCompact (Y x u)) (hneY : ∀ u ∈ U, (Y x u).Nonempty)
    (hf : ∀ u ∈ U, ∀ i, ContinuousOn (fun y ↦ f x u y i) (Y x u))
    (hbdd : BddAbove ((fun u ↦ maroWeightedInnerVal Y f w x u) '' U)) :
    x ∈ S ∧ ∀ u ∈ U, ∃ y ∈ Y x u, weightedObj w (f x u) y ≤ maroWeightedObj U Y f w x :=
  h.isWeightedSumMaroEfficient.exists_mem_weightedObj_le hY hneY hf hbdd

end Remark12

/-! ### Objective-space images `im^f(λ)` and `im^f(Λ)` (Definition 13) -/

section ObjectiveImage

variable {X Ω W ι : Type*} [Fintype ι]

/-- Definition 13 (`im^f(λ)`): objective vectors `f x u y` realized by weighted-sum MARO-efficient
decisions `x` for `w`, worst-case optimal scenarios `u ∈ maroWeightedOptScenarios U Y f w x`, and
optimal reactions `y ∈ maroWeightedOptReactions Y f w x u`. -/
def maroWeightedImageAt (S : Set X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (w : ι → ℝ) : Set (ι → ℝ) :=
  {z | ∃ x, IsWeightedSumMaroEfficient w S U Y f x ∧
    ∃ u ∈ maroWeightedOptScenarios U Y f w x,
    ∃ y ∈ maroWeightedOptReactions Y f w x u, f x u y = z}

theorem maroWeightedImageAt_def (S : Set X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (w : ι → ℝ) :
    maroWeightedImageAt S U Y f w =
      {z | ∃ x, IsWeightedSumMaroEfficient w S U Y f x ∧
        ∃ u ∈ maroWeightedOptScenarios U Y f w x,
        ∃ y ∈ maroWeightedOptReactions Y f w x u, f x u y = z} := rfl

@[simp, grind =]
theorem mem_maroWeightedImageAt_iff {S : Set X} {U : Set Ω} {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {w : ι → ℝ} {z : ι → ℝ} :
    z ∈ maroWeightedImageAt S U Y f w ↔
      ∃ x, IsWeightedSumMaroEfficient w S U Y f x ∧
        ∃ u ∈ maroWeightedOptScenarios U Y f w x,
        ∃ y ∈ maroWeightedOptReactions Y f w x u, f x u y = z := Iff.rfl

/-- Definition 13 (`im^f(Λ)`): union of `maroWeightedImageAt S U Y f w` over `w ∈ probSimplex ι`. -/
def maroWeightedImage (S : Set X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) : Set (ι → ℝ) :=
  ⋃ w ∈ probSimplex ι, maroWeightedImageAt S U Y f w

theorem maroWeightedImage_def (S : Set X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) :
    maroWeightedImage S U Y f =
      ⋃ w ∈ probSimplex ι, maroWeightedImageAt S U Y f w := rfl

@[simp, grind =]
theorem mem_maroWeightedImage_iff {S : Set X} {U : Set Ω} {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {z : ι → ℝ} :
    z ∈ maroWeightedImage S U Y f ↔
      ∃ w ∈ probSimplex ι, z ∈ maroWeightedImageAt S U Y f w := by
  simp only [maroWeightedImage_def, Set.mem_iUnion, exists_prop]

theorem maroWeightedImageAt_subset_maroWeightedImage {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {w : ι → ℝ} (hw : w ∈ probSimplex ι) :
    maroWeightedImageAt S U Y f w ⊆ maroWeightedImage S U Y f :=
  fun _ hz ↦ mem_maroWeightedImage_iff.mpr ⟨w, hw, hz⟩

theorem maroWeightedImage_subset_range {S : Set X} {U : Set Ω} {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {z : ι → ℝ} (hz : z ∈ maroWeightedImage S U Y f) :
    ∃ x ∈ S, ∃ u ∈ U, ∃ y ∈ Y x u, f x u y = z := by
  obtain ⟨w, -, x, hx, u, hu, y, hy, rfl⟩ := mem_maroWeightedImage_iff.mp hz
  exact ⟨x, hx.1, u, hu.1, y, hy.1, rfl⟩

end ObjectiveImage

/-! ### Remark 14 and Figure 3 -/

section Remark14Figure3

/-- Feasible first-stage set `fig3S` for the Figure 3 planar witness (`Unit`). -/
def fig3S : Set Unit := Set.univ

/-- Uncertainty set `fig3U` for the Figure 3 planar witness (`Fin 2`, two scenarios). -/
def fig3U : Set (Fin 2) := Set.univ

/-- Compact wait-and-see reaction set `fig3Y _ _ = [0, 4]` for the Figure 3 planar witness. -/
def fig3Y : Unit → Fin 2 → Set ℝ := fun _ _ ↦ Set.Icc (0 : ℝ) 4

/-- Continuous bi-objective map `fig3F : Unit → Fin 2 → ℝ → Fin 2 → ℝ` for Figure 3:
- in scenario `0`, `y ↦ (y, (y - 4)^2 / 4 + 1)`,
- in scenario `1`, `y ↦ (y, (y - 4)^2 / 6 + 3 / 2)`.
Both wait-and-see fronts are strictly convex and strictly decreasing on `[0, 4]` and share the
supporting line `f₁ + f₂ = 4` (normal `w* = ![1/2, 1/2]`) at `(2, 2)` and `(1, 3)`. -/
noncomputable def fig3F : Unit → Fin 2 → ℝ → Fin 2 → ℝ
  | (), 0, y => ![y, (y - 4) ^ 2 / 4 + 1]
  | (), 1, y => ![y, (y - 4) ^ 2 / 6 + 3 / 2]

theorem isCompact_fig3S : IsCompact fig3S := isCompact_univ

theorem fig3S_nonempty : fig3S.Nonempty := Set.univ_nonempty

theorem isCompact_fig3U : IsCompact fig3U := isCompact_univ

theorem fig3U_nonempty : fig3U.Nonempty := Set.univ_nonempty

theorem isCompact_fig3Y (x : Unit) (u : Fin 2) : IsCompact (fig3Y x u) := isCompact_Icc

theorem fig3Y_nonempty (x : Unit) (u : Fin 2) : (fig3Y x u).Nonempty :=
  Set.nonempty_Icc.mpr (by norm_num)

theorem continuous_fig3F (x : Unit) (u : Fin 2) : Continuous (fig3F x u) := by
  rcases x with ⟨⟩
  fin_cases u <;> refine continuous_pi fun i ↦ ?_ <;> fin_cases i <;>
    simp only [fig3F] <;> fun_prop

private noncomputable def fig3WStar : Fin 2 → ℝ := ![1 / 2, 1 / 2]

private lemma fig3WStar_mem_probSimplex : fig3WStar ∈ probSimplex (Fin 2) := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [fig3WStar], ?_⟩
  simp [fig3WStar, Fin.sum_univ_two]; norm_num

private lemma fig3_weightedObj_wStar_zero (y : ℝ) :
    weightedObj fig3WStar (fig3F () 0) y = (y - 2) ^ 2 / 8 + 2 := by
  simp only [weightedObj_fin_two, fig3WStar, fig3F, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma fig3_weightedObj_wStar_one (y : ℝ) :
    weightedObj fig3WStar (fig3F () 1) y = (y - 1) ^ 2 / 12 + 2 := by
  simp only [weightedObj_fin_two, fig3WStar, fig3F, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma fig3_innerVal_wStar (u : Fin 2) :
    maroWeightedInnerVal fig3Y fig3F fig3WStar () u = 2 := by
  have hbdd := bddBelow_weightedObj_image_of_isCompact (isCompact_fig3Y () u)
    (fun i ↦ ((continuous_pi_iff.mp (continuous_fig3F () u)) i).continuousOn) fig3WStar
  fin_cases u <;> simp only [Fin.zero_eta, Fin.mk_one]
  · apply le_antisymm
    · calc maroWeightedInnerVal fig3Y fig3F fig3WStar () 0
          ≤ weightedObj fig3WStar (fig3F () 0) 2 :=
            maroWeightedInnerVal_le_of_mem hbdd (by simp only [fig3Y, Set.mem_Icc]; norm_num)
        _ = 2 := by rw [fig3_weightedObj_wStar_zero]; norm_num
    · refine (le_maroWeightedInnerVal_iff (fig3Y_nonempty () 0) hbdd).mpr fun y _ ↦ ?_
      rw [fig3_weightedObj_wStar_zero]; nlinarith [sq_nonneg (y - 2)]
  · apply le_antisymm
    · calc maroWeightedInnerVal fig3Y fig3F fig3WStar () 1
          ≤ weightedObj fig3WStar (fig3F () 1) 1 :=
            maroWeightedInnerVal_le_of_mem hbdd (by simp only [fig3Y, Set.mem_Icc]; norm_num)
        _ = 2 := by rw [fig3_weightedObj_wStar_one]; norm_num
    · refine (le_maroWeightedInnerVal_iff (fig3Y_nonempty () 1) hbdd).mpr fun y _ ↦ ?_
      rw [fig3_weightedObj_wStar_one]; nlinarith [sq_nonneg (y - 1)]

private lemma fig3_weightedObj_wStar :
    maroWeightedObj fig3U fig3Y fig3F fig3WStar () = 2 := by
  have hbdd := bddAbove_maroWeightedInnerVal_of_finite (Set.toFinite fig3U) fig3Y fig3F fig3WStar ()
  apply le_antisymm
  · refine (maroWeightedObj_le_iff fig3U_nonempty hbdd).mpr fun u _ ↦ ?_
    rw [fig3_innerVal_wStar]
  · exact (fig3_innerVal_wStar 0).symm ▸ le_maroWeightedObj_of_mem hbdd (Set.mem_univ 0)

private lemma fig3S_isWeightedSum (w : Fin 2 → ℝ) :
    IsWeightedSumMaroEfficient w fig3S fig3U fig3Y fig3F () := by
  have hsing : fig3S = {()} := Set.univ_unique
  rw [hsing]
  exact isWeightedSumMaroEfficient_singleton w fig3U fig3Y fig3F ()

/-- Exact evaluation
`maroWeightedImageAt fig3S fig3U fig3Y fig3F ![1/2, 1/2] = {![2, 2], ![1, 3]}`. -/
theorem maroWeightedImageAt_fig3_wStar :
    maroWeightedImageAt fig3S fig3U fig3Y fig3F ![1 / 2, 1 / 2] = {![2, 2], ![1, 3]} := by
  change maroWeightedImageAt fig3S fig3U fig3Y fig3F fig3WStar = {![2, 2], ![1, 3]}
  ext z
  simp only [mem_maroWeightedImageAt_iff, mem_maroWeightedOptScenarios_iff,
    mem_maroWeightedOptReactions_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨⟩, _, u, ⟨_, _⟩, y, ⟨_, hy_opt⟩, rfl⟩
    rw [fig3_innerVal_wStar] at hy_opt
    fin_cases u <;> simp only [Fin.zero_eta, Fin.mk_one] at hy_opt ⊢
    · rw [fig3_weightedObj_wStar_zero] at hy_opt
      have hy2 : y = 2 := by nlinarith [sq_nonneg (y - 2)]
      subst hy2; left
      ext i; fin_cases i <;> [simp [fig3F]; (simp [fig3F]; norm_num)]
    · rw [fig3_weightedObj_wStar_one] at hy_opt
      have hy1 : y = 1 := by nlinarith [sq_nonneg (y - 1)]
      subst hy1; right
      ext i; fin_cases i <;> [simp [fig3F]; (simp [fig3F]; norm_num)]
  · rintro (rfl | rfl)
    · refine ⟨(), fig3S_isWeightedSum fig3WStar,
        0, ⟨Set.mem_univ 0, by rw [fig3_innerVal_wStar, fig3_weightedObj_wStar]⟩,
        2, ⟨by simp only [fig3Y, Set.mem_Icc]; norm_num, ?_⟩, ?_⟩
      · rw [fig3_weightedObj_wStar_zero, fig3_innerVal_wStar]; norm_num
      · ext i; fin_cases i <;> [simp [fig3F]; (simp [fig3F]; norm_num)]
    · refine ⟨(), fig3S_isWeightedSum fig3WStar,
        1, ⟨Set.mem_univ 1, by rw [fig3_innerVal_wStar, fig3_weightedObj_wStar]⟩,
        1, ⟨by simp only [fig3Y, Set.mem_Icc]; norm_num, ?_⟩, ?_⟩
      · rw [fig3_weightedObj_wStar_one, fig3_innerVal_wStar]; norm_num
      · ext i; fin_cases i <;> [simp [fig3F]; (simp [fig3F]; norm_num)]

/-- Remark 14 & Figure 3: at `w = ![1/2, 1/2] ∈ probSimplex (Fin 2)`, the
weighted-sum MARO objective image `maroWeightedImageAt fig3S fig3U fig3Y fig3F w` is
disconnected. -/
theorem not_isConnected_maroWeightedImageAt_fig3 :
    ∃ w ∈ probSimplex (Fin 2), ¬ IsConnected (maroWeightedImageAt fig3S fig3U fig3Y fig3F w) := by
  refine ⟨![1 / 2, 1 / 2], fig3WStar_mem_probSimplex, fun hconn ↦ ?_⟩
  rw [maroWeightedImageAt_fig3_wStar] at hconn
  have hproj :
      IsConnected ((fun p : Fin 2 → ℝ ↦ p 0) '' ({![2, 2], ![1, 3]} : Set (Fin 2 → ℝ))) :=
    hconn.image _ (continuous_apply 0).continuousOn
  have himg :
      ((fun p : Fin 2 → ℝ ↦ p 0) '' ({![2, 2], ![1, 3]} : Set (Fin 2 → ℝ))) = {1, 2} := by
    ext r
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨![1, 3], Or.inr rfl, rfl⟩
      · exact ⟨![2, 2], Or.inl rfl, rfl⟩
  rw [himg] at hproj
  have hsep := hproj.isPreconnected (Set.Iio (3 / 2 : ℝ)) (Set.Ioi (3 / 2 : ℝ))
    isOpen_Iio isOpen_Ioi (fun r hr ↦ by rcases hr with rfl | rfl <;> [left; right] <;> norm_num)
    ⟨1, Or.inl rfl, by norm_num⟩ ⟨2, Or.inr rfl, by norm_num⟩
  obtain ⟨r, -, hr1, hr2⟩ := hsep
  linarith [show r < 3 / 2 from hr1, show 3 / 2 < r from hr2]

private noncomputable def fig3Wb : Fin 2 → ℝ := ![2 / 5, 3 / 5]

private lemma fig3Wb_mem_probSimplex : fig3Wb ∈ probSimplex (Fin 2) := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [fig3Wb], ?_⟩
  simp [fig3Wb, Fin.sum_univ_two]; norm_num

private lemma fig3_weightedObj_wb_zero (y : ℝ) :
    weightedObj fig3Wb (fig3F () 0) y = 3 / 20 * (y - 8 / 3) ^ 2 + 29 / 15 := by
  simp only [weightedObj_fin_two, fig3Wb, fig3F, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma fig3_weightedObj_wb_one (y : ℝ) :
    weightedObj fig3Wb (fig3F () 1) y = 1 / 10 * (y - 2) ^ 2 + 21 / 10 := by
  simp only [weightedObj_fin_two, fig3Wb, fig3F, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma fig3_innerVal_wb_zero :
    maroWeightedInnerVal fig3Y fig3F fig3Wb () 0 = 29 / 15 := by
  have hbdd := bddBelow_weightedObj_image_of_isCompact (isCompact_fig3Y () 0)
    (fun i ↦ ((continuous_pi_iff.mp (continuous_fig3F () 0)) i).continuousOn) fig3Wb
  apply le_antisymm
  · calc maroWeightedInnerVal fig3Y fig3F fig3Wb () 0
        ≤ weightedObj fig3Wb (fig3F () 0) (8 / 3) :=
          maroWeightedInnerVal_le_of_mem hbdd (by simp only [fig3Y, Set.mem_Icc]; norm_num)
      _ = 29 / 15 := by rw [fig3_weightedObj_wb_zero]; norm_num
  · refine (le_maroWeightedInnerVal_iff (fig3Y_nonempty () 0) hbdd).mpr fun y _ ↦ ?_
    rw [fig3_weightedObj_wb_zero]; nlinarith [sq_nonneg (y - 8 / 3)]

private lemma fig3_innerVal_wb_one :
    maroWeightedInnerVal fig3Y fig3F fig3Wb () 1 = 21 / 10 := by
  have hbdd := bddBelow_weightedObj_image_of_isCompact (isCompact_fig3Y () 1)
    (fun i ↦ ((continuous_pi_iff.mp (continuous_fig3F () 1)) i).continuousOn) fig3Wb
  apply le_antisymm
  · calc maroWeightedInnerVal fig3Y fig3F fig3Wb () 1
        ≤ weightedObj fig3Wb (fig3F () 1) 2 :=
          maroWeightedInnerVal_le_of_mem hbdd (by simp only [fig3Y, Set.mem_Icc]; norm_num)
      _ = 21 / 10 := by rw [fig3_weightedObj_wb_one]; norm_num
  · refine (le_maroWeightedInnerVal_iff (fig3Y_nonempty () 1) hbdd).mpr fun y _ ↦ ?_
    rw [fig3_weightedObj_wb_one]; nlinarith [sq_nonneg (y - 2)]

private lemma fig3_point_b_mem :
    (![2, 13 / 6] : Fin 2 → ℝ) ∈ maroWeightedImage fig3S fig3U fig3Y fig3F := by
  have hbdd := bddAbove_maroWeightedInnerVal_of_finite (Set.toFinite fig3U) fig3Y fig3F fig3Wb ()
  have hobj : maroWeightedObj fig3U fig3Y fig3F fig3Wb () = 21 / 10 := by
    apply le_antisymm
    · refine (maroWeightedObj_le_iff fig3U_nonempty hbdd).mpr fun u _ ↦ ?_
      fin_cases u <;> simp only [Fin.zero_eta, Fin.mk_one]
      · rw [fig3_innerVal_wb_zero]; norm_num
      · rw [fig3_innerVal_wb_one]
    · exact fig3_innerVal_wb_one.symm ▸ le_maroWeightedObj_of_mem hbdd (Set.mem_univ 1)
  refine mem_maroWeightedImage_iff.mpr ⟨fig3Wb, fig3Wb_mem_probSimplex,
    (), fig3S_isWeightedSum fig3Wb,
    1, ⟨Set.mem_univ 1, by rw [fig3_innerVal_wb_one, hobj]⟩,
    2, ⟨by simp only [fig3Y, Set.mem_Icc]; norm_num, ?_⟩, ?_⟩
  · rw [fig3_weightedObj_wb_one, fig3_innerVal_wb_one]; norm_num
  · ext i; fin_cases i <;> [simp [fig3F]; (simp [fig3F]; norm_num)]

private noncomputable def fig3Wc : Fin 2 → ℝ := ![21 / 41, 20 / 41]

private lemma fig3Wc_mem_probSimplex : fig3Wc ∈ probSimplex (Fin 2) := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [fig3Wc], ?_⟩
  simp [fig3Wc, Fin.sum_univ_two]; norm_num

private lemma fig3_weightedObj_wc_zero (y : ℝ) :
    weightedObj fig3Wc (fig3F () 0) y = 5 / 41 * (y - 19 / 10) ^ 2 + 1639 / 820 := by
  simp only [weightedObj_fin_two, fig3Wc, fig3F, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma fig3_weightedObj_wc_one (y : ℝ) :
    weightedObj fig3Wc (fig3F () 1) y = 10 / 123 * (y - 17 / 20) ^ 2 + 3237 / 1640 := by
  simp only [weightedObj_fin_two, fig3Wc, fig3F, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma fig3_innerVal_wc_zero :
    maroWeightedInnerVal fig3Y fig3F fig3Wc () 0 = 1639 / 820 := by
  have hbdd := bddBelow_weightedObj_image_of_isCompact (isCompact_fig3Y () 0)
    (fun i ↦ ((continuous_pi_iff.mp (continuous_fig3F () 0)) i).continuousOn) fig3Wc
  apply le_antisymm
  · calc maroWeightedInnerVal fig3Y fig3F fig3Wc () 0
        ≤ weightedObj fig3Wc (fig3F () 0) (19 / 10) :=
          maroWeightedInnerVal_le_of_mem hbdd (by simp only [fig3Y, Set.mem_Icc]; norm_num)
      _ = 1639 / 820 := by rw [fig3_weightedObj_wc_zero]; norm_num
  · refine (le_maroWeightedInnerVal_iff (fig3Y_nonempty () 0) hbdd).mpr fun y _ ↦ ?_
    rw [fig3_weightedObj_wc_zero]; nlinarith [sq_nonneg (y - 19 / 10)]

private lemma fig3_innerVal_wc_one :
    maroWeightedInnerVal fig3Y fig3F fig3Wc () 1 = 3237 / 1640 := by
  have hbdd := bddBelow_weightedObj_image_of_isCompact (isCompact_fig3Y () 1)
    (fun i ↦ ((continuous_pi_iff.mp (continuous_fig3F () 1)) i).continuousOn) fig3Wc
  apply le_antisymm
  · calc maroWeightedInnerVal fig3Y fig3F fig3Wc () 1
        ≤ weightedObj fig3Wc (fig3F () 1) (17 / 20) :=
          maroWeightedInnerVal_le_of_mem hbdd (by simp only [fig3Y, Set.mem_Icc]; norm_num)
      _ = 3237 / 1640 := by rw [fig3_weightedObj_wc_one]; norm_num
  · refine (le_maroWeightedInnerVal_iff (fig3Y_nonempty () 1) hbdd).mpr fun y _ ↦ ?_
    rw [fig3_weightedObj_wc_one]; nlinarith [sq_nonneg (y - 17 / 20)]

private lemma fig3_point_c_mem :
    (![19 / 10, 841 / 400] : Fin 2 → ℝ) ∈ maroWeightedImage fig3S fig3U fig3Y fig3F := by
  have hbdd := bddAbove_maroWeightedInnerVal_of_finite (Set.toFinite fig3U) fig3Y fig3F fig3Wc ()
  have hobj : maroWeightedObj fig3U fig3Y fig3F fig3Wc () = 1639 / 820 := by
    apply le_antisymm
    · refine (maroWeightedObj_le_iff fig3U_nonempty hbdd).mpr fun u _ ↦ ?_
      fin_cases u <;> simp only [Fin.zero_eta, Fin.mk_one]
      · rw [fig3_innerVal_wc_zero]
      · rw [fig3_innerVal_wc_one]; norm_num
    · exact fig3_innerVal_wc_zero.symm ▸ le_maroWeightedObj_of_mem hbdd (Set.mem_univ 0)
  refine mem_maroWeightedImage_iff.mpr ⟨fig3Wc, fig3Wc_mem_probSimplex,
    (), fig3S_isWeightedSum fig3Wc,
    0, ⟨Set.mem_univ 0, by rw [fig3_innerVal_wc_zero, hobj]⟩,
    19 / 10, ⟨by simp only [fig3Y, Set.mem_Icc]; norm_num, ?_⟩, ?_⟩
  · rw [fig3_weightedObj_wc_zero, fig3_innerVal_wc_zero]; norm_num
  · ext i; fin_cases i <;> [simp [fig3F]; (simp [fig3F]; norm_num)]

/-- Remark 14 & Figure 3: `![2, 13 / 6]` lies in `maroWeightedImage fig3S
fig3U fig3Y fig3F`, is strongly dominated by `![19 / 10, 841 / 400] ∈ maroWeightedImage`, and is
therefore not weakly nondominated. -/
theorem not_isWeaklyEfficient_maroWeightedImage_fig3 :
    ∃ z ∈ maroWeightedImage fig3S fig3U fig3Y fig3F,
      ¬ IsWeaklyEfficient (maroWeightedImage fig3S fig3U fig3Y fig3F) id z := by
  refine ⟨![2, 13 / 6], fig3_point_b_mem, fun hweak ↦ ?_⟩
  refine hweak.2 ![19 / 10, 841 / 400] fig3_point_c_mem fun i ↦ ?_
  fin_cases i <;> norm_num

/-- Combined Remark 14 & Figure 3 witness on the continuous compact planar
problem `(fig3S, fig3U, fig3Y, fig3F)`. -/
theorem remark14_fig3_counterexample :
    IsCompact fig3S ∧ fig3S.Nonempty ∧ IsCompact fig3U ∧ fig3U.Nonempty ∧
      (∀ x u, IsCompact (fig3Y x u)) ∧ (∀ x u, (fig3Y x u).Nonempty) ∧
      (∀ x u, Continuous (fig3F x u)) ∧
      (∃ w ∈ probSimplex (Fin 2), ¬ IsConnected (maroWeightedImageAt fig3S fig3U fig3Y fig3F w)) ∧
      (∃ z ∈ maroWeightedImage fig3S fig3U fig3Y fig3F,
        ¬ IsWeaklyEfficient (maroWeightedImage fig3S fig3U fig3Y fig3F) id z) :=
  ⟨isCompact_fig3S, fig3S_nonempty, isCompact_fig3U, fig3U_nonempty, isCompact_fig3Y,
    fig3Y_nonempty, continuous_fig3F, not_isConnected_maroWeightedImageAt_fig3,
    not_isWeaklyEfficient_maroWeightedImage_fig3⟩

end Remark14Figure3

/-! ### Theorem 15 and sharpness witnesses -/

section Theorem15

/-- Theorem 15: every strictly weighted sum MARO-efficient solution
for nonnegative weights `w` (`∀ i, 0 ≤ w i`) is strictly multi-scenario MARO-efficient with
respect to `SetOrderSpec.scalarMin w`, proved via Ehrgott external stability. -/
theorem IsStrictlyWeightedSumMaroEfficient.isStrictlyMultiScenarioMaroEfficient_scalarMin
    {X Ω W ι : Type*} [TopologicalSpace W] [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {S : Set X} {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsStrictlyWeightedSumMaroEfficient w S U Y f x)
    (hY : ∀ x' ∈ S, ∀ u ∈ U, IsCompact (Y x' u))
    (hneY : ∀ x' ∈ S, ∀ u ∈ U, (Y x' u).Nonempty)
    (hf : ∀ x' ∈ S, ∀ u ∈ U, ∀ i, ContinuousOn (fun y ↦ f x' u y i) (Y x' u))
    (hbdd : BddAbove ((fun u ↦ maroWeightedInnerVal Y f w x u) '' U)) :
    IsStrictlyMultiScenarioMaroEfficient (.scalarMin w) S U Y f x := by
  refine ⟨h.1, fun x' hx' hne hdom ↦ h.2 x' hx' hne ?_⟩
  rcases U.eq_empty_or_nonempty with rfl | hU
  · simp [maroWeightedObj_apply]
  · refine csSup_le (hU.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hle_u : SetScalarMinLe w (maroInnerFront Y f x' u) (maroInnerFront Y f x u) :=
      (SetOrderSpec.le_scalarMin w _ _).mp (setMapLe_iff.mp hdom u hu)
    rw [setScalarMinLe_iff,
      ← maroWeightedInnerVal_coe_eq_setScalarMinVal_front (hY x' hx' u hu) (hneY x' hx' u hu)
        (hf x' hx' u hu) hw,
      ← maroWeightedInnerVal_coe_eq_setScalarMinVal_front (hY x h.1 u hu) (hneY x h.1 u hu)
        (hf x h.1 u hu) hw,
      EReal.coe_le_coe_iff] at hle_u
    exact hle_u.trans (le_maroWeightedObj_of_mem hbdd hu)

/-- Theorem 15 specialized to `w ∈ probSimplex ι`. -/
theorem IsStrictlyWeightedSumMaroEfficient.isStrictlyMultiScenarioMaroEfficient_scalarMin_simplex
    {X Ω W ι : Type*} [TopologicalSpace W] [Fintype ι] {w : ι → ℝ} (hw : w ∈ probSimplex ι)
    {S : Set X} {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsStrictlyWeightedSumMaroEfficient w S U Y f x)
    (hY : ∀ x' ∈ S, ∀ u ∈ U, IsCompact (Y x' u))
    (hneY : ∀ x' ∈ S, ∀ u ∈ U, (Y x' u).Nonempty)
    (hf : ∀ x' ∈ S, ∀ u ∈ U, ∀ i, ContinuousOn (fun y ↦ f x' u y i) (Y x' u))
    (hbdd : BddAbove ((fun u ↦ maroWeightedInnerVal Y f w x u) '' U)) :
    IsStrictlyMultiScenarioMaroEfficient (.scalarMin w) S U Y f x :=
  h.isStrictlyMultiScenarioMaroEfficient_scalarMin hw.1 hY hneY hf hbdd

/-- Sharpness of strictness in Theorem 15: non-strict weighted-sum MARO-efficiency does not imply
strict multi-scenario MARO-efficiency with respect to `SetOrderSpec.scalarMin w`. -/
theorem exists_isWeightedSumMaroEfficient_not_strictlyMultiScenario_scalarMin :
    ∃ (w : Fin 2 → ℝ) (S : Set (Fin 2)) (U : Set Unit) (Y : Fin 2 → Unit → Set Unit)
      (f : Fin 2 → Unit → Unit → Fin 2 → ℝ) (x : Fin 2),
      IsCompact S ∧ S.Nonempty ∧ IsCompact U ∧ U.Nonempty ∧
      (∀ x' u, IsCompact (Y x' u) ∧ (Y x' u).Nonempty) ∧
      Continuous (fun p : Fin 2 × Unit × Unit ↦ f p.1 p.2.1 p.2.2) ∧
      w ∈ probSimplex (Fin 2) ∧
      IsWeightedSumMaroEfficient w S U Y f x ∧
      ¬ IsStrictlyMultiScenarioMaroEfficient (.scalarMin w) S U Y f x := by
  let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let f : Fin 2 → Unit → Unit → Fin 2 → ℝ
    | 0, (), () => ![1, 1]
    | 1, (), () => ![0, 2]
  have hw : w ∈ probSimplex (Fin 2) := fig3WStar_mem_probSimplex
  have hf0 : maroWeightedObj (Set.univ : Set Unit) (fun _ _ ↦ Set.univ) f w 0 = 1 := by
    rw [maroWeightedObj_eq_of_eq_singleton (u₀ := ()) (y₀ := ()) Set.univ_unique Set.univ_unique]
    simp [w, f]; norm_num
  have hf1 : maroWeightedObj (Set.univ : Set Unit) (fun _ _ ↦ Set.univ) f w 1 = 1 := by
    rw [maroWeightedObj_eq_of_eq_singleton (u₀ := ()) (y₀ := ()) Set.univ_unique Set.univ_unique]
    simp [w, f]
  refine ⟨w, Set.univ, Set.univ, fun _ _ ↦ Set.univ, f, 0,
    isCompact_univ, Set.univ_nonempty, isCompact_univ, Set.univ_nonempty,
    fun _ _ ↦ ⟨isCompact_univ, Set.univ_nonempty⟩, continuous_of_discreteTopology, hw, ?_, ?_⟩
  · refine ⟨Set.mem_univ 0, fun x' _ ↦ ?_⟩
    fin_cases x' <;>
      simp only [Fin.zero_eta, Fin.mk_one, hf0, hf1, lt_self_iff_false, not_false_eq_true]
  · intro hms
    refine hms.2 1 (Set.mem_univ 1) (by decide) (setMapLe_iff.mpr fun u _ ↦ ?_)
    rcases u with ⟨⟩
    rw [SetOrderSpec.le_scalarMin,
      maroInnerFront_eq_singleton (y₀ := ()) Set.univ_unique,
      maroInnerFront_eq_singleton (y₀ := ()) Set.univ_unique,
      setScalarMinLe_singleton_iff]
    simp [w, f]; norm_num

/-- Converse failure for Theorem 15: strict multi-scenario MARO-efficiency with respect to
`SetOrderSpec.scalarMin w` does not imply weighted-sum MARO-efficiency when `|U| ≥ 2`. -/
theorem exists_strictlyMultiScenario_scalarMin_not_isWeightedSumMaroEfficient :
    ∃ (w : Fin 2 → ℝ) (S : Set (Fin 2)) (U : Set (Fin 2)) (Y : Fin 2 → Fin 2 → Set Unit)
      (f : Fin 2 → Fin 2 → Unit → Fin 2 → ℝ) (x : Fin 2),
      IsCompact S ∧ S.Nonempty ∧ IsCompact U ∧ U.Nonempty ∧
      (∀ x' u, IsCompact (Y x' u) ∧ (Y x' u).Nonempty) ∧
      Continuous (fun p : Fin 2 × Fin 2 × Unit ↦ f p.1 p.2.1 p.2.2) ∧
      w ∈ probSimplex (Fin 2) ∧
      IsStrictlyMultiScenarioMaroEfficient (.scalarMin w) S U Y f x ∧
      ¬ IsWeightedSumMaroEfficient w S U Y f x := by
  let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let f : Fin 2 → Fin 2 → Unit → Fin 2 → ℝ
    | 0, 0, () => ![0, 0]
    | 0, 1, () => ![4, 4]
    | 1, _, () => ![2, 2]
  have hw : w ∈ probSimplex (Fin 2) := fig3WStar_mem_probSimplex
  let Y : Fin 2 → Fin 2 → Set Unit := fun _ _ ↦ Set.univ
  have hinner00 : maroWeightedInnerVal Y f w 0 0 = 0 := by
    rw [maroWeightedInnerVal_eq_of_eq_singleton (y₀ := ()) Set.univ_unique]; simp [w, f]
  have hinner01 : maroWeightedInnerVal Y f w 0 1 = 4 := by
    rw [maroWeightedInnerVal_eq_of_eq_singleton (y₀ := ()) Set.univ_unique]; simp [w, f]; norm_num
  have hinner1 : ∀ u : Fin 2, maroWeightedInnerVal Y f w 1 u = 2 := by
    intro u; fin_cases u <;>
    · rw [maroWeightedInnerVal_eq_of_eq_singleton (y₀ := ()) Set.univ_unique]; simp [w, f]; norm_num
  have hobj0 : maroWeightedObj (Set.univ : Set (Fin 2)) Y f w 0 = 4 := by
    have hbdd := bddAbove_maroWeightedInnerVal_of_finite
      (Set.toFinite (Set.univ : Set (Fin 2))) Y f w 0
    apply le_antisymm
    · refine (maroWeightedObj_le_iff Set.univ_nonempty hbdd).mpr fun u _ ↦ ?_
      fin_cases u <;> simp only [Fin.zero_eta, Fin.mk_one]
      · rw [hinner00]; norm_num
      · rw [hinner01]
    · exact hinner01 ▸ le_maroWeightedObj_of_mem hbdd (Set.mem_univ 1)
  have hobj1 : maroWeightedObj (Set.univ : Set (Fin 2)) Y f w 1 = 2 := by
    have hbdd := bddAbove_maroWeightedInnerVal_of_finite
      (Set.toFinite (Set.univ : Set (Fin 2))) Y f w 1
    apply le_antisymm
    · refine (maroWeightedObj_le_iff Set.univ_nonempty hbdd).mpr fun u _ ↦ ?_
      rw [hinner1]
    · exact hinner1 0 ▸ le_maroWeightedObj_of_mem hbdd (Set.mem_univ 0)
  refine ⟨w, Set.univ, Set.univ, Y, f, 0,
    isCompact_univ, Set.univ_nonempty, isCompact_univ, Set.univ_nonempty,
    fun _ _ ↦ ⟨isCompact_univ, Set.univ_nonempty⟩, continuous_of_discreteTopology, hw, ?_, ?_⟩
  · refine ⟨Set.mem_univ 0, fun x' _ hne hdom ↦ ?_⟩
    fin_cases x'
    · exact hne rfl
    · have hu0 := (SetOrderSpec.le_scalarMin w _ _).mp (setMapLe_iff.mp hdom 0 (Set.mem_univ 0))
      rw [maroInnerFront_eq_singleton (y₀ := ()) Set.univ_unique,
        maroInnerFront_eq_singleton (y₀ := ()) Set.univ_unique,
        setScalarMinLe_singleton_iff] at hu0
      simp [w, f] at hu0
      norm_num at hu0
  · intro hws
    exact hws.2 1 (Set.mem_univ 1) (by rw [hobj0, hobj1]; norm_num)

end Theorem15

end Papers.arxiv_2406_07959
