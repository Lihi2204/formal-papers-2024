module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akhil S Anand, Arash Bahari Kordabad, Mario
   Zanon, Sebastien Gros, "Optimality Conditions for Model Predictive Control: Rethinking
   Predictive Model Design", arXiv:2412.18268, https://arxiv.org/abs/2412.18268. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Class-$\mathcal{K}$ Advantage Comparison and Action-Minimizer Inclusion

Order-theoretic and real-analytic comparison results linking class-$\mathcal{K}$ sandwich
inequalities between state-action advantage functions $A^\star(s, a)$ and
$\hat{A}_\lambda^\star(s, a)$ to inclusions and equalities of their action-minimizer sets,
proved under standard Lean axioms:

1. **Action-minimizer sets and class-$\mathcal{K}_\infty$ global inverses**:
   `actionArgMinSet`, zero-attainment characterization, and the global inverse `classKInfInv` of a
   class-$\mathcal{K}_\infty$ function on $[0, \infty)$ with `isClassKInf_classKInfInv`.
2. **Smooth class-$\mathcal{K}$ and class-$\mathcal{K}_\infty$ integral lower bounds**:
   `lowerClassKOfMono` and `lowerClassKInfOfMono` constructing continuous, strictly increasing
   lower bounds for any nonnegative monotone function on $[0, \infty)$ vanishing at $0$ and
   strictly positive on $(0, \infty)$.
3. **One-sided class-$\mathcal{K}$ lower-bound characterization**:
   `actionArgMinSet_subset_of_classK_le`, `exists_classKInf_le_of_actionArgMinSet_subset`, and
   `lemma1_necessary_condition_1`.
4. **One-sided class-$\mathcal{K}$ upper-bound characterization via inverse comparison**:
   `actionArgMinSet_subset_of_le_classK` and `lemma2_necessary_condition_2`.
5. **Two-sided class-$\mathcal{K}$ sandwich equivalence**:
   `corollary1_advantage_sandwich`.

## Main declarations

- `Papers.«arxiv-2412.18268».actionArgMinSet`
- `Papers.«arxiv-2412.18268».classKInfInv`
- `Papers.«arxiv-2412.18268».isClassKInf_classKInfInv`
- `Papers.«arxiv-2412.18268».lowerClassKOfMono`
- `Papers.«arxiv-2412.18268».isClassK_lowerClassKOfMono`
- `Papers.«arxiv-2412.18268».lowerClassKInfOfMono`
- `Papers.«arxiv-2412.18268».isClassKInf_lowerClassKInfOfMono`
- `Papers.«arxiv-2412.18268».lemma1_necessary_condition_1`
- `Papers.«arxiv-2412.18268».lemma2_necessary_condition_2`
- `Papers.«arxiv-2412.18268».corollary1_advantage_sandwich`

## Source correspondence

- Source file: `main.tex` (Section 3, lines 359–485).
- `\label{lem:necessary_condition_1}`, Eqs. `\eqref{eq:aplha_for_A}`–`\eqref{eq:alpha:K0}`:
  `lowerClassKOfMono`, `lowerClassKInfOfMono`, `actionArgMinSet_subset_of_classK_le`,
  `exists_classKInf_le_of_actionArgMinSet_subset`, `lemma1_necessary_condition_1`.
- `\label{lem:necessary_condition_2}`, Eqs. `\eqref{eq:Algebraicy:rev:K}`–
  `\eqref{eq:AMinSetMatchy:K2}`:
  `classKInfInv`, `isClassKInf_classKInfInv`, `actionArgMinSet_subset_of_le_classK`,
  `lemma2_necessary_condition_2`.
- Corollary 1, Eqs. `\eqref{eq:necesary_condition_A}`–`\eqref{eq:necesary_condition_Amin}`:
  `corollary1_advantage_sandwich`.
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.arxiv_2412_18268

/-! ## 1. Action-Minimizer Sets and Class-$\mathcal{K}_\infty$ Global Inverses -/

section ActionArgMinAndInverse

/-- The set of global minimizers of a real-valued objective `f : A → ℝ` over `A`. -/
def actionArgMinSet {A : Type*} (f : A → ℝ) : Set A := {a | IsMinOn f Set.univ a}

theorem actionArgMinSet_def {A : Type*} (f : A → ℝ) :
    actionArgMinSet f = {a | IsMinOn f Set.univ a} := rfl

@[simp, grind =] theorem mem_actionArgMinSet_iff {A : Type*} {f : A → ℝ} {a : A} :
    a ∈ actionArgMinSet f ↔ IsMinOn f Set.univ a := Iff.rfl

/-- When `f : A → ℝ` is nonnegative and attains `0`, its global minimizers are precisely the
zeros of `f`. -/
theorem mem_actionArgMinSet_iff_eq_zero {A : Type*} {f : A → ℝ}
    (hnonneg : ∀ a, 0 ≤ f a) (hzero : ∃ a₀, f a₀ = 0) {a : A} :
    a ∈ actionArgMinSet f ↔ f a = 0 := by
  constructor
  · intro ha
    obtain ⟨a₀, ha₀⟩ := hzero
    exact le_antisymm (ha (Set.mem_univ a₀) |>.trans_eq ha₀) (hnonneg a)
  · intro ha a' _
    rw [ha]
    exact hnonneg a'

/-- Global right-sided inverse of a class-$\mathcal{K}_\infty$ function `g : ℝ → ℝ`, extended by
`0` on `(-∞, 0)`. -/
noncomputable def classKInfInv (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then sSup {y : ℝ | 0 ≤ y ∧ g y ≤ x} else 0

private lemma classKInfInv_sublevel_nonempty {g : ℝ → ℝ} (hg : ODE.IsClassKInf g)
    {x : ℝ} (hx : 0 ≤ x) : {y : ℝ | 0 ≤ y ∧ g y ≤ x}.Nonempty :=
  ⟨0, le_rfl, by simpa only [hg.isClassK.map_zero] using hx⟩

private lemma classKInfInv_sublevel_bddAbove {g : ℝ → ℝ} (hg : ODE.IsClassKInf g) (x : ℝ) :
    BddAbove {y : ℝ | 0 ≤ y ∧ g y ≤ x} := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hg.tendsto_atTop (x + 1))
  refine ⟨max 0 M, fun y hy ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have hle : M ≤ y := (le_max_right 0 M).trans hgt.le
  linarith [hM y hle, hy.2]

/-- The global inverse `classKInfInv g` is everywhere nonnegative. -/
theorem classKInfInv_nonneg {g : ℝ → ℝ} (hg : ODE.IsClassKInf g) (x : ℝ) :
    0 ≤ classKInfInv g x := by
  unfold classKInfInv
  split_ifs with hx
  · exact le_csSup (classKInfInv_sublevel_bddAbove hg x)
      ⟨le_rfl, by simpa only [hg.isClassK.map_zero] using hx⟩
  · exact le_rfl

/-- Right-inverse identity `g (classKInfInv g x) = x` for all `0 ≤ x`. -/
theorem apply_classKInfInv {g : ℝ → ℝ} (hg : ODE.IsClassKInf g) {x : ℝ} (hx : 0 ≤ x) :
    g (classKInfInv g x) = x := by
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hg.tendsto_atTop x)
  let M : ℝ := max 0 M₀
  have h0M : 0 ≤ M := le_max_left 0 M₀
  have hxM : x ≤ g M := hM₀ M (le_max_right 0 M₀)
  have hivt : x ∈ Icc (g 0) (g M) := ⟨by simpa only [hg.isClassK.map_zero] using hx, hxM⟩
  obtain ⟨z, hzIcc, hgz⟩ :=
    intermediate_value_Icc h0M (hg.isClassK.continuousOn.mono Set.Icc_subset_Ici_self) hivt
  have hsup_eq : sSup {y : ℝ | 0 ≤ y ∧ g y ≤ x} = z := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (classKInfInv_sublevel_nonempty hg hx) fun y hy ↦ ?_
      exact hg.isClassK.le_of_apply_le hy.1 hzIcc.1 (hy.2.trans_eq hgz.symm)
    · exact le_csSup (classKInfInv_sublevel_bddAbove hg x) ⟨hzIcc.1, hgz.le⟩
  have hdef : classKInfInv g x = sSup {y : ℝ | 0 ≤ y ∧ g y ≤ x} := by
    unfold classKInfInv
    split_ifs
    rfl
  rw [hdef, hsup_eq, hgz]

/-- Left-inverse identity `classKInfInv g (g y) = y` for all `0 ≤ y`. -/
theorem classKInfInv_apply {g : ℝ → ℝ} (hg : ODE.IsClassKInf g) {y : ℝ} (hy : 0 ≤ y) :
    classKInfInv g (g y) = y :=
  hg.isClassK.strictMonoOn.injOn (classKInfInv_nonneg hg (g y)) hy
    (apply_classKInfInv hg (hg.isClassK.nonneg hy))

theorem classKInfInv_zero {g : ℝ → ℝ} (hg : ODE.IsClassKInf g) :
    classKInfInv g 0 = 0 := by
  simpa only [hg.isClassK.map_zero] using classKInfInv_apply hg le_rfl

/-- The global inverse `classKInfInv g` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_classKInfInv {g : ℝ → ℝ} (hg : ODE.IsClassKInf g) :
    StrictMonoOn (classKInfInv g) (Ici 0) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  refine hg.isClassK.lt_of_apply_lt (classKInfInv_nonneg hg x₁) (classKInfInv_nonneg hg x₂) ?_
  rw [apply_classKInfInv hg hx₁, apply_classKInfInv hg hx₂]
  exact hlt

/-- The global inverse `classKInfInv g` belongs to class $\mathcal{K}_\infty$. -/
theorem isClassKInf_classKInfInv {g : ℝ → ℝ} (hg : ODE.IsClassKInf g) :
    ODE.IsClassKInf (classKInfInv g) := by
  have hsm : StrictMonoOn (classKInfInv g) (Ici 0) := strictMonoOn_classKInfInv hg
  refine ⟨⟨?_, classKInfInv_zero hg, hsm⟩, ?_⟩
  · rw [Metric.continuousOn_iff]
    intro x hx ε hε
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · refine ⟨g (ε / 2), hg.isClassK.pos (half_pos hε), fun x' hx' hdist ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx'] at hdist
      rw [classKInfInv_zero hg, Real.dist_eq, sub_zero,
        abs_of_nonneg (classKInfInv_nonneg hg x')]
      have hlt : classKInfInv g x' < classKInfInv g (g (ε / 2)) :=
        hsm hx' (hg.isClassK.nonneg (half_pos hε).le) hdist
      rw [classKInfInv_apply hg (half_pos hε).le] at hlt
      linarith
    · let y : ℝ := classKInfInv g x
      have hypos : 0 < y := by
        simpa only [y, classKInfInv_zero hg] using hsm le_rfl hx hxpos
      let y₁ : ℝ := max 0 (y - ε / 2)
      let y₂ : ℝ := y + ε / 2
      have hy₁_nonneg : 0 ≤ y₁ := le_max_left 0 _
      have hy₁_lt : y₁ < y := max_lt hypos (by linarith)
      have hy₂_lt : y < y₂ := by dsimp [y₂]; linarith
      have hg₁ : g y₁ < x := by
        rw [← apply_classKInfInv hg hx]
        exact hg.isClassK.strictMonoOn hy₁_nonneg (classKInfInv_nonneg hg x) hy₁_lt
      have hg₂ : x < g y₂ := by
        rw [← apply_classKInfInv hg hx]
        exact hg.isClassK.strictMonoOn (classKInfInv_nonneg hg x) (hypos.trans hy₂_lt).le hy₂_lt
      refine ⟨min (x - g y₁) (g y₂ - x), lt_min (sub_pos.mpr hg₁) (sub_pos.mpr hg₂),
        fun x' hx' hdist ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hdist
      have hmin := lt_min_iff.mp hdist.2
      have hneg := lt_min_iff.mp (neg_lt.mp hdist.1)
      have hlow : g y₁ < x' := by linarith
      have hhigh : x' < g y₂ := by linarith
      have hinv_low : y₁ < classKInfInv g x' := by
        simpa only [classKInfInv_apply hg hy₁_nonneg] using
          hsm (hg.isClassK.nonneg hy₁_nonneg) hx' hlow
      have hinv_high : classKInfInv g x' < y₂ := by
        simpa only [classKInfInv_apply hg (hypos.trans hy₂_lt).le] using
          hsm hx' (hg.isClassK.nonneg (hypos.trans hy₂_lt).le) hhigh
      rw [Real.dist_eq, abs_lt]
      have hy₁_ge : y - ε / 2 ≤ y₁ := le_max_right 0 _
      constructor <;> dsimp [y, y₂] at * <;> linarith
  · rw [Filter.tendsto_atTop]
    intro B
    refine Filter.eventually_atTop.mpr ⟨g (max 0 B), fun x hx ↦ ?_⟩
    have h0B : 0 ≤ max 0 B := le_max_left 0 B
    have hg0 : 0 ≤ g (max 0 B) := hg.isClassK.nonneg h0B
    have hmono := hsm.monotoneOn hg0 (hg0.trans hx) hx
    rw [classKInfInv_apply hg h0B] at hmono
    exact (le_max_right 0 B).trans hmono

end ActionArgMinAndInverse

/-! ## 2. Smooth Integral Lower Bounds of Monotone Functions -/

section SmoothIntegralLowerBound

/-- Smooth class-$\mathcal{K}$ lower bound of a nonnegative monotone function `α₀ : ℝ → ℝ` on
`[0, ∞)` vanishing at `0` and strictly positive on `(0, ∞)`. -/
noncomputable def lowerClassKOfMono (α₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then ∫ t in (0 : ℝ)..x, min 1 (α₀ t) / (1 + t) ^ 2 else 0

/-- Class-$\mathcal{K}_\infty$ extension of `lowerClassKOfMono α₀` above a threshold `M ≥ 0`. -/
noncomputable def lowerClassKInfOfMono (α₀ : ℝ → ℝ) (M x : ℝ) : ℝ :=
  lowerClassKOfMono α₀ x + max 0 (x - M)

private lemma lowerIntegrand_intervalIntegrable {α₀ : ℝ → ℝ}
    (hmono : MonotoneOn α₀ (Ici 0)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ min 1 (α₀ t) / (1 + t) ^ 2) MeasureTheory.volume a b := by
  have hmin_mono : MonotoneOn (fun t : ℝ ↦ min 1 (α₀ t)) (uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro s hs t ht hst
    exact min_le_min_left 1 (hmono (ha.trans hs.1) (ha.trans ht.1) hst)
  have hinv_cont : ContinuousOn (fun t : ℝ ↦ ((1 + t) ^ 2)⁻¹) (uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.inv₀ ((continuous_const.add continuous_id).pow 2).continuousOn fun t ht ↦ ?_
    have hpos : 0 < 1 + t := by linarith [ha, ht.1]
    exact pow_ne_zero 2 hpos.ne'
  simpa only [div_eq_mul_inv] using hmin_mono.intervalIntegrable.mul_continuousOn hinv_cont

private lemma lowerIntegrand_nonneg {α₀ : ℝ → ℝ} (h0 : α₀ 0 = 0)
    (hmono : MonotoneOn α₀ (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ min 1 (α₀ t) / (1 + t) ^ 2 := by
  have hα : 0 ≤ α₀ t := h0 ▸ hmono le_rfl ht ht
  exact div_nonneg (le_min zero_le_one hα) (sq_nonneg (1 + t))

private lemma lowerIntegrand_le_one {α₀ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    min 1 (α₀ t) / (1 + t) ^ 2 ≤ 1 := by
  have hsq : 1 ≤ (1 + t) ^ 2 := by nlinarith
  exact (div_le_one (by linarith)).mpr ((min_le_left 1 (α₀ t)).trans hsq)

@[simp] theorem lowerClassKOfMono_zero (α₀ : ℝ → ℝ) : lowerClassKOfMono α₀ 0 = 0 := by
  simp only [lowerClassKOfMono, le_rfl, ↓reduceIte, intervalIntegral.integral_same]

/-- `lowerClassKOfMono α₀` belongs to class $\mathcal{K}$ whenever `α₀` vanishes at `0`, is
strictly positive on `(0, ∞)`, and is monotone on `[0, ∞)`. -/
theorem isClassK_lowerClassKOfMono {α₀ : ℝ → ℝ} (h0 : α₀ 0 = 0)
    (hpos : ∀ x > 0, 0 < α₀ x) (hmono : MonotoneOn α₀ (Ici 0)) :
    ODE.IsClassK (lowerClassKOfMono α₀) := by
  have hdiff : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      lowerClassKOfMono α₀ y - lowerClassKOfMono α₀ x =
        ∫ t in x..y, min 1 (α₀ t) / (1 + t) ^ 2 := by
    intro x y hx hxy
    have hy : 0 ≤ y := hx.trans hxy
    have hx_eq : lowerClassKOfMono α₀ x = ∫ t in (0 : ℝ)..x, min 1 (α₀ t) / (1 + t) ^ 2 := by
      unfold lowerClassKOfMono; split_ifs; rfl
    have hy_eq : lowerClassKOfMono α₀ y = ∫ t in (0 : ℝ)..y, min 1 (α₀ t) / (1 + t) ^ 2 := by
      unfold lowerClassKOfMono; split_ifs; rfl
    rw [hx_eq, hy_eq, sub_eq_iff_eq_add']
    exact (intervalIntegral.integral_add_adjacent_intervals
      (lowerIntegrand_intervalIntegrable hmono le_rfl hx)
      (lowerIntegrand_intervalIntegrable hmono hx hxy)).symm
  refine ⟨?_, lowerClassKOfMono_zero α₀, ?_⟩
  · rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε, hε, fun y hy hdist ↦ ?_⟩
    have hbound : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        |lowerClassKOfMono α₀ b - lowerClassKOfMono α₀ a| ≤ b - a := by
      intro a b ha hab
      rw [hdiff a b ha hab, abs_of_nonneg (intervalIntegral.integral_nonneg hab
        fun t ht ↦ lowerIntegrand_nonneg h0 hmono (ha.trans ht.1))]
      have h1 : ∫ t in a..b, min 1 (α₀ t) / (1 + t) ^ 2 ≤ ∫ _ in a..b, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hab (lowerIntegrand_intervalIntegrable hmono ha hab)
          intervalIntegrable_const fun t ht ↦ lowerIntegrand_le_one (ha.trans ht.1)
      simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one] using h1
    rcases le_total x y with hxy | hyx
    · rw [Real.dist_eq] at hdist ⊢
      rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hdist
      exact (hbound x y hx hxy).trans_lt hdist
    · rw [Real.dist_eq, abs_sub_comm] at hdist
      rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at hdist
      rw [Real.dist_eq, abs_sub_comm]
      exact (hbound y x hy hyx).trans_lt hdist
  · intro x hx y hy hxy
    have hx0 : (0 : ℝ) ≤ x := hx
    rw [← sub_pos, hdiff x y hx0 hxy.le]
    let m : ℝ := (x + y) / 2
    have hxm : x ≤ m := by dsimp [m]; linarith
    have hmy : m ≤ y := by dsimp [m]; linarith
    have hmpos : 0 < m := by dsimp [m]; linarith
    let c : ℝ := min 1 (α₀ m) / (1 + y) ^ 2
    have hcpos : 0 < c := by
      refine div_pos (lt_min zero_lt_one (hpos m hmpos)) ?_
      have : 0 < 1 + y := by linarith
      exact sq_pos_of_pos this
    have hsplit : ∫ t in x..y, min 1 (α₀ t) / (1 + t) ^ 2 =
        (∫ t in x..m, min 1 (α₀ t) / (1 + t) ^ 2) +
          ∫ t in m..y, min 1 (α₀ t) / (1 + t) ^ 2 :=
      (intervalIntegral.integral_add_adjacent_intervals
        (lowerIntegrand_intervalIntegrable hmono hx0 hxm)
        (lowerIntegrand_intervalIntegrable hmono (hx0.trans hxm) hmy)).symm
    have hfirst_nonneg : 0 ≤ ∫ t in x..m, min 1 (α₀ t) / (1 + t) ^ 2 :=
      intervalIntegral.integral_nonneg hxm fun t ht ↦
        lowerIntegrand_nonneg h0 hmono (hx0.trans ht.1)
    have hsecond_ge : ∫ _ in m..y, c ≤ ∫ t in m..y, min 1 (α₀ t) / (1 + t) ^ 2 := by
      refine intervalIntegral.integral_mono_on hmy intervalIntegrable_const
        (lowerIntegrand_intervalIntegrable hmono (hx0.trans hxm) hmy) fun t ht ↦ ?_
      have hαt : 0 ≤ α₀ t :=
        (hpos m hmpos).le.trans (hmono (hx0.trans hxm) (hx0.trans (hxm.trans ht.1)) ht.1)
      have hnum : min 1 (α₀ m) ≤ min 1 (α₀ t) :=
        min_le_min_left 1 (hmono (hx0.trans hxm) (hx0.trans (hxm.trans ht.1)) ht.1)
      have hden : (1 + t) ^ 2 ≤ (1 + y) ^ 2 := by
        have : 0 ≤ 1 + t := by linarith [hx0, hxm, ht.1]
        nlinarith [ht.2]
      exact div_le_div₀ (le_min zero_le_one hαt) hnum
        (sq_pos_of_pos (by linarith [hx0, hxm, ht.1])) hden
    rw [intervalIntegral.integral_const, smul_eq_mul] at hsecond_ge
    have hmy_pos : 0 < y - m := sub_pos.mpr (by dsimp [m]; linarith)
    linarith [mul_pos hmy_pos hcpos]

/-- `lowerClassKOfMono α₀` is a pointwise lower bound for `α₀` on `[0, ∞)`. -/
theorem lowerClassKOfMono_le {α₀ : ℝ → ℝ} (h0 : α₀ 0 = 0)
    (hmono : MonotoneOn α₀ (Ici 0)) {x : ℝ} (hx : 0 ≤ x) :
    lowerClassKOfMono α₀ x ≤ α₀ x := by
  have hx_eq : lowerClassKOfMono α₀ x = ∫ t in (0 : ℝ)..x, min 1 (α₀ t) / (1 + t) ^ 2 := by
    unfold lowerClassKOfMono; split_ifs; rfl
  rw [hx_eq]
  have hint_base : IntervalIntegrable (fun t : ℝ ↦ ((1 + t) ^ 2)⁻¹)
      MeasureTheory.volume 0 x := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hx]
    refine ContinuousOn.inv₀ ((continuous_const.add continuous_id).pow 2).continuousOn fun t ht ↦ ?_
    have : 0 < 1 + t := by linarith [ht.1]
    exact pow_ne_zero 2 this.ne'
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ α₀ x * ((1 + t) ^ 2)⁻¹)
      MeasureTheory.volume 0 x :=
    hint_base.const_mul (α₀ x)
  have hmono_int : ∫ t in (0 : ℝ)..x, min 1 (α₀ t) / (1 + t) ^ 2 ≤
      ∫ t in (0 : ℝ)..x, α₀ x * ((1 + t) ^ 2)⁻¹ := by
    refine intervalIntegral.integral_mono_on hx
      (lowerIntegrand_intervalIntegrable hmono le_rfl hx) hint_rhs fun t ht ↦ ?_
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (sq_nonneg (1 + t)))
    exact (min_le_right 1 (α₀ t)).trans (hmono ht.1 hx ht.2)
  rw [intervalIntegral.integral_const_mul] at hmono_int
  have hftc : ∫ t in (0 : ℝ)..x, ((1 + t) ^ 2)⁻¹ = -(1 + x)⁻¹ - -(1 + (0 : ℝ))⁻¹ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ -(1 + s)⁻¹)
      (fun t ht ↦ ?_) hint_base
    rw [Set.uIcc_of_le hx] at ht
    have hne : 1 + t ≠ 0 := by linarith [ht.1]
    have hraw := ((hasDerivAt_id t).const_add (1 : ℝ)).inv hne |>.neg
    have hfn : (-(fun s : ℝ ↦ 1 + id s)⁻¹) = fun s : ℝ ↦ -(1 + s)⁻¹ := rfl
    rw [hfn] at hraw
    refine hraw.congr_deriv ?_
    simp only [id_eq]
    ring
  have hftc_le : ∫ t in (0 : ℝ)..x, ((1 + t) ^ 2)⁻¹ ≤ 1 := by
    rw [hftc]
    have hinv_nonneg : 0 ≤ (1 + x)⁻¹ := inv_nonneg.mpr (by linarith)
    norm_num at hftc ⊢
    linarith
  have hαx_nonneg : 0 ≤ α₀ x := h0 ▸ hmono le_rfl hx hx
  exact hmono_int.trans (mul_le_of_le_one_right hαx_nonneg hftc_le)

/-- `lowerClassKInfOfMono α₀ M` belongs to class $\mathcal{K}_\infty$ for every `M ≥ 0`. -/
theorem isClassKInf_lowerClassKInfOfMono {α₀ : ℝ → ℝ} (h0 : α₀ 0 = 0)
    (hpos : ∀ x > 0, 0 < α₀ x) (hmono : MonotoneOn α₀ (Ici 0)) {M : ℝ} (hM : 0 ≤ M) :
    ODE.IsClassKInf (lowerClassKInfOfMono α₀ M) := by
  have hk := isClassK_lowerClassKOfMono h0 hpos hmono
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact hk.continuousOn.add
      (continuous_const.max (continuous_id.sub continuous_const)).continuousOn
  · simp only [lowerClassKInfOfMono, hk.map_zero, zero_sub, zero_add, max_eq_left_iff,
      Left.neg_nonpos_iff]
    exact hM
  · intro x hx y hy hxy
    dsimp only [lowerClassKInfOfMono]
    exact add_lt_add_of_lt_of_le (hk.strictMonoOn hx hy hxy) (max_le_max_left 0 (by linarith))
  · rw [Filter.tendsto_atTop]
    intro B
    refine Filter.eventually_atTop.mpr ⟨max 0 (B + M), fun x hx ↦ ?_⟩
    have hx0 : 0 ≤ x := (le_max_left 0 (B + M)).trans hx
    have hxB : B + M ≤ x := (le_max_right 0 (B + M)).trans hx
    have hnonneg : 0 ≤ lowerClassKOfMono α₀ x := hk.nonneg hx0
    have hmax : x - M ≤ max 0 (x - M) := le_max_right 0 (x - M)
    dsimp only [lowerClassKInfOfMono]
    linarith

/-- `lowerClassKInfOfMono α₀ M` agrees with `lowerClassKOfMono α₀` on `[0, M]` and therefore
lower-bounds `α₀` on `[0, M]`. -/
theorem lowerClassKInfOfMono_le_of_le {α₀ : ℝ → ℝ} (h0 : α₀ 0 = 0)
    (hmono : MonotoneOn α₀ (Ici 0)) {M x : ℝ} (hx₀ : 0 ≤ x) (hxM : x ≤ M) :
    lowerClassKInfOfMono α₀ M x ≤ α₀ x := by
  have hmax : max 0 (x - M) = 0 := max_eq_left (sub_nonpos.mpr hxM)
  simp only [lowerClassKInfOfMono, hmax, add_zero]
  exact lowerClassKOfMono_le h0 hmono hx₀

end SmoothIntegralLowerBound

/-! ## 3. One-Sided Class-$\mathcal{K}$ Lower-Bound Characterization -/

section Lemma1

/-- If `α (AStar (s, a)) ≤ AHat (s, a)` for a class-$\mathcal{K}$ function `α` and both
`AStar` and `AHat` are nonnegative and attain `0` at every state `s`, then every action
minimizer of `AHat (s, ·)` is an action minimizer of `AStar (s, ·)`. -/
theorem actionArgMinSet_subset_of_classK_le {S A : Type*} {AStar AHat : S × A → ℝ}
    {α : ℝ → ℝ} (hα : ODE.IsClassK α)
    (hA_nonneg : ∀ s a, 0 ≤ AStar (s, a)) (hA_zero : ∀ s, ∃ a, AStar (s, a) = 0)
    (hAHat_nonneg : ∀ s a, 0 ≤ AHat (s, a)) (hAHat_zero : ∀ s, ∃ a, AHat (s, a) = 0)
    (hle : ∀ s a, α (AStar (s, a)) ≤ AHat (s, a)) (s : S) :
    actionArgMinSet (fun a ↦ AHat (s, a)) ⊆ actionArgMinSet (fun a ↦ AStar (s, a)) := by
  intro a ha
  rw [mem_actionArgMinSet_iff_eq_zero (hAHat_nonneg s) (hAHat_zero s)] at ha
  rw [mem_actionArgMinSet_iff_eq_zero (hA_nonneg s) (hA_zero s)]
  have hα_zero : α (AStar (s, a)) = 0 :=
    le_antisymm ((hle s a).trans_eq ha) (hα.nonneg (hA_nonneg s a))
  refine le_antisymm ?_ (hA_nonneg s a)
  refine hα.le_of_apply_le (hA_nonneg s a) le_rfl ?_
  rw [hα_zero, hα.map_zero]

/-- On compact nonempty state-action spaces with continuous nonnegative advantage functions
attaining `0` at every state, action-minimizer inclusion
`actionArgMinSet (AHat (s, ·)) ⊆ actionArgMinSet (AStar (s, ·))` implies the existence of a
class-$\mathcal{K}_\infty$ function `α` with `α (AStar (s, a)) ≤ AHat (s, a)`. -/
theorem exists_classKInf_le_of_actionArgMinSet_subset {S A : Type*}
    [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {AStar AHat : S × A → ℝ} (hA_cont : Continuous AStar) (hAHat_cont : Continuous AHat)
    (hA_nonneg : ∀ p, 0 ≤ AStar p) (hA_zero : ∀ s, ∃ a, AStar (s, a) = 0)
    (hAHat_nonneg : ∀ p, 0 ≤ AHat p) (hAHat_zero : ∀ s, ∃ a, AHat (s, a) = 0)
    (hsub : ∀ s, actionArgMinSet (fun a ↦ AHat (s, a)) ⊆ actionArgMinSet (fun a ↦ AStar (s, a))) :
    ∃ α : ℝ → ℝ, ODE.IsClassKInf α ∧ ∀ s a, α (AStar (s, a)) ≤ AHat (s, a) := by
  have hrange_compact : IsCompact (Set.range AStar) := isCompact_range hA_cont
  have hrange_ne : (Set.range AStar).Nonempty := Set.range_nonempty AStar
  let ABar : ℝ := sSup (Set.range AStar)
  have hABar_mem : ABar ∈ Set.range AStar := hrange_compact.sSup_mem hrange_ne
  have hA_le_ABar : ∀ p, AStar p ≤ ABar := fun p ↦
    le_csSup hrange_compact.bddAbove (Set.mem_range_self p)
  have hABar_nonneg : 0 ≤ ABar := by
    obtain ⟨p₀, hp₀⟩ := hABar_mem
    exact hp₀ ▸ hA_nonneg p₀
  let C : ℝ → Set (S × A) := fun x ↦ {p : S × A | x ≤ AStar p}
  have hC_compact : ∀ x : ℝ, IsCompact (C x) := fun x ↦
    (isClosed_le continuous_const hA_cont).isCompact
  have hC_ne : ∀ x ≤ ABar, (C x).Nonempty := by
    intro x hx
    obtain ⟨pMax, hpMax⟩ := hABar_mem
    exact ⟨pMax, (hpMax ▸ hx : x ≤ AStar pMax)⟩
  have hImg_compact : ∀ x : ℝ, IsCompact (AHat '' C x) := fun x ↦ (hC_compact x).image hAHat_cont
  have hImg_ne : ∀ x ≤ ABar, (AHat '' C x).Nonempty := fun x hx ↦ (hC_ne x hx).image AHat
  let α₀ : ℝ → ℝ := fun x ↦
    if x ≤ ABar then sInf (AHat '' C x) else sInf (AHat '' C ABar) + (x - ABar)
  have hα₀_le_ABar : ∀ {x : ℝ}, x ≤ ABar → α₀ x = sInf (AHat '' C x) := by
    intro x hx; dsimp only [α₀]; split_ifs; rfl
  have hα₀_gt_ABar : ∀ {x : ℝ}, ABar < x → α₀ x = sInf (AHat '' C ABar) + (x - ABar) := by
    intro x hx
    dsimp only [α₀]
    split_ifs with hle
    · exact absurd hx (not_lt.mpr hle)
    · rfl
  have hα₀_zero : α₀ 0 = 0 := by
    rw [hα₀_le_ABar hABar_nonneg]
    refine le_antisymm ?_ ?_
    · obtain ⟨s₀⟩ := ‹Nonempty S›
      obtain ⟨a₀, ha₀⟩ := hAHat_zero s₀
      have hp0 : (s₀, a₀) ∈ C 0 := hA_nonneg (s₀, a₀)
      exact (csInf_le (hImg_compact 0).bddBelow ⟨(s₀, a₀), hp0, rfl⟩).trans_eq ha₀
    · refine le_csInf (hImg_ne 0 hABar_nonneg) ?_
      rintro _ ⟨p, _, rfl⟩
      exact hAHat_nonneg p
  have hα₀_pos : ∀ x > 0, 0 < α₀ x := by
    intro x hx
    by_cases hxBar : x ≤ ABar
    · rw [hα₀_le_ABar hxBar]
      obtain ⟨p, hpC, hpEq⟩ := (hImg_compact x).sInf_mem (hImg_ne x hxBar)
      rw [← hpEq]
      refine lt_of_le_of_ne (hAHat_nonneg p) (Ne.symm fun h0 ↦ ?_)
      have hminHat : p.2 ∈ actionArgMinSet (fun a ↦ AHat (p.1, a)) :=
        (mem_actionArgMinSet_iff_eq_zero (fun a ↦ hAHat_nonneg (p.1, a)) (hAHat_zero p.1)).mpr h0
      have hminStar : p.2 ∈ actionArgMinSet (fun a ↦ AStar (p.1, a)) := hsub p.1 hminHat
      have hStar0 : AStar p = 0 :=
        (mem_actionArgMinSet_iff_eq_zero (fun a ↦ hA_nonneg (p.1, a)) (hA_zero p.1)).mp hminStar
      have hxA : x ≤ AStar p := hpC
      linarith
    · push Not at hxBar
      rw [hα₀_gt_ABar hxBar]
      rcases eq_or_lt_of_le hABar_nonneg with hBar0 | hBarPos
      · have hinf0 : sInf (AHat '' C ABar) = 0 := by
          rw [← hBar0, ← hα₀_le_ABar hABar_nonneg, hα₀_zero]
        linarith
      · have hinfPos : 0 < sInf (AHat '' C ABar) := by
          obtain ⟨p, hpC, hpEq⟩ := (hImg_compact ABar).sInf_mem (hImg_ne ABar le_rfl)
          rw [← hpEq]
          refine lt_of_le_of_ne (hAHat_nonneg p) (Ne.symm fun h0 ↦ ?_)
          have hminHat : p.2 ∈ actionArgMinSet (fun a ↦ AHat (p.1, a)) :=
            (mem_actionArgMinSet_iff_eq_zero
              (fun a ↦ hAHat_nonneg (p.1, a)) (hAHat_zero p.1)).mpr h0
          have hminStar : p.2 ∈ actionArgMinSet (fun a ↦ AStar (p.1, a)) := hsub p.1 hminHat
          have hStar0 : AStar p = 0 :=
            (mem_actionArgMinSet_iff_eq_zero (fun a ↦ hA_nonneg (p.1, a)) (hA_zero p.1)).mp hminStar
          have hBarA : ABar ≤ AStar p := hpC
          linarith
        linarith
  have hα₀_mono : MonotoneOn α₀ (Ici 0) := by
    intro x₁ _ x₂ _ hle
    by_cases hx₂ : x₂ ≤ ABar
    · have hx₁ : x₁ ≤ ABar := hle.trans hx₂
      rw [hα₀_le_ABar hx₁, hα₀_le_ABar hx₂]
      refine csInf_le_csInf (hImg_compact x₁).bddBelow (hImg_ne x₂ hx₂) ?_
      exact Set.image_mono fun p hp ↦ hle.trans hp
    · push Not at hx₂
      by_cases hx₁ : x₁ ≤ ABar
      · rw [hα₀_le_ABar hx₁, hα₀_gt_ABar hx₂]
        have hstep : sInf (AHat '' C x₁) ≤ sInf (AHat '' C ABar) :=
          csInf_le_csInf (hImg_compact x₁).bddBelow (hImg_ne ABar le_rfl)
            (Set.image_mono fun p hp ↦ hx₁.trans hp)
        linarith
      · push Not at hx₁
        rw [hα₀_gt_ABar hx₁, hα₀_gt_ABar hx₂]
        linarith
  refine ⟨lowerClassKInfOfMono α₀ ABar,
    isClassKInf_lowerClassKInfOfMono hα₀_zero hα₀_pos hα₀_mono hABar_nonneg, fun s a ↦ ?_⟩
  have hle_α₀ : α₀ (AStar (s, a)) ≤ AHat (s, a) := by
    rw [hα₀_le_ABar (hA_le_ABar (s, a))]
    have hpMem : (s, a) ∈ C (AStar (s, a)) := (le_rfl : AStar (s, a) ≤ AStar (s, a))
    exact csInf_le (hImg_compact (AStar (s, a))).bddBelow ⟨(s, a), hpMem, rfl⟩
  exact (lowerClassKInfOfMono_le_of_le hα₀_zero hα₀_mono (hA_nonneg (s, a))
    (hA_le_ABar (s, a))).trans hle_α₀

/-- Necessary and sufficient class-$\mathcal{K}$ lower-bound condition for action-minimizer
inclusion `actionArgMinSet (AHat (s, ·)) ⊆ actionArgMinSet (AStar (s, ·))`. -/
theorem lemma1_necessary_condition_1 {S A : Type*}
    [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {AStar AHat : S × A → ℝ} (hA_cont : Continuous AStar) (hAHat_cont : Continuous AHat)
    (hA_nonneg : ∀ p, 0 ≤ AStar p) (hA_zero : ∀ s, ∃ a, AStar (s, a) = 0)
    (hAHat_nonneg : ∀ p, 0 ≤ AHat p) (hAHat_zero : ∀ s, ∃ a, AHat (s, a) = 0) :
    (∃ α : ℝ → ℝ, ODE.IsClassK α ∧ ∀ s a, α (AStar (s, a)) ≤ AHat (s, a)) ↔
      (∀ s, actionArgMinSet (fun a ↦ AHat (s, a)) ⊆ actionArgMinSet (fun a ↦ AStar (s, a))) := by
  constructor
  · rintro ⟨α, hα, hle⟩ s
    exact actionArgMinSet_subset_of_classK_le hα (fun s' a' ↦ hA_nonneg (s', a')) hA_zero
      (fun s' a' ↦ hAHat_nonneg (s', a')) hAHat_zero hle s
  · intro hsub
    obtain ⟨α, hαInf, hle⟩ := exists_classKInf_le_of_actionArgMinSet_subset
      hA_cont hAHat_cont hA_nonneg hA_zero hAHat_nonneg hAHat_zero hsub
    exact ⟨α, hαInf.isClassK, hle⟩

end Lemma1

/-! ## 4. One-Sided Class-$\mathcal{K}$ Upper-Bound Characterization -/

section Lemma2

/-- If `AHat (s, a) ≤ β (AStar (s, a))` for a class-$\mathcal{K}$ function `β` and both
`AStar` and `AHat` are nonnegative and attain `0` at every state `s`, then every action
minimizer of `AStar (s, ·)` is an action minimizer of `AHat (s, ·)`. -/
theorem actionArgMinSet_subset_of_le_classK {S A : Type*} {AStar AHat : S × A → ℝ}
    {β : ℝ → ℝ} (hβ : ODE.IsClassK β)
    (hA_nonneg : ∀ s a, 0 ≤ AStar (s, a)) (hA_zero : ∀ s, ∃ a, AStar (s, a) = 0)
    (hAHat_nonneg : ∀ s a, 0 ≤ AHat (s, a)) (hAHat_zero : ∀ s, ∃ a, AHat (s, a) = 0)
    (hle : ∀ s a, AHat (s, a) ≤ β (AStar (s, a))) (s : S) :
    actionArgMinSet (fun a ↦ AStar (s, a)) ⊆ actionArgMinSet (fun a ↦ AHat (s, a)) := by
  intro a ha
  rw [mem_actionArgMinSet_iff_eq_zero (hA_nonneg s) (hA_zero s)] at ha
  rw [mem_actionArgMinSet_iff_eq_zero (hAHat_nonneg s) (hAHat_zero s)]
  have hβ_zero : β (AStar (s, a)) = 0 := by rw [ha, hβ.map_zero]
  exact le_antisymm ((hle s a).trans_eq hβ_zero) (hAHat_nonneg s a)

/-- Necessary and sufficient class-$\mathcal{K}$ upper-bound condition for action-minimizer
inclusion `actionArgMinSet (AStar (s, ·)) ⊆ actionArgMinSet (AHat (s, ·))`. -/
theorem lemma2_necessary_condition_2 {S A : Type*}
    [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {AStar AHat : S × A → ℝ} (hA_cont : Continuous AStar) (hAHat_cont : Continuous AHat)
    (hA_nonneg : ∀ p, 0 ≤ AStar p) (hA_zero : ∀ s, ∃ a, AStar (s, a) = 0)
    (hAHat_nonneg : ∀ p, 0 ≤ AHat p) (hAHat_zero : ∀ s, ∃ a, AHat (s, a) = 0) :
    (∃ β : ℝ → ℝ, ODE.IsClassK β ∧ ∀ s a, AHat (s, a) ≤ β (AStar (s, a))) ↔
      (∀ s, actionArgMinSet (fun a ↦ AStar (s, a)) ⊆ actionArgMinSet (fun a ↦ AHat (s, a))) := by
  constructor
  · rintro ⟨β, hβ, hle⟩ s
    exact actionArgMinSet_subset_of_le_classK hβ (fun s' a' ↦ hA_nonneg (s', a')) hA_zero
      (fun s' a' ↦ hAHat_nonneg (s', a')) hAHat_zero hle s
  · intro hsub
    obtain ⟨βTilde, hβTilde, hrev⟩ := exists_classKInf_le_of_actionArgMinSet_subset
      hAHat_cont hA_cont hAHat_nonneg hAHat_zero hA_nonneg hA_zero hsub
    have hinvInf := isClassKInf_classKInfInv hβTilde
    refine ⟨classKInfInv βTilde, hinvInf.isClassK, fun s a ↦ ?_⟩
    have hmono := hinvInf.isClassK.monotoneOn
      (hβTilde.isClassK.nonneg (hAHat_nonneg (s, a))) (hA_nonneg (s, a)) (hrev s a)
    rwa [classKInfInv_apply hβTilde (hAHat_nonneg (s, a))] at hmono

end Lemma2

/-! ## 5. Two-Sided Class-$\mathcal{K}$ Sandwich Equivalence -/

section Corollary1

/-- Two-sided class-$\mathcal{K}$ sandwich equivalence: `AHat` is trapped between
`α ∘ AStar` and `β ∘ AStar` for class-$\mathcal{K}$ functions `α, β` if and only if
`AHat (s, ·)` and `AStar (s, ·)` share the exact same action-minimizer set at every state `s`. -/
theorem corollary1_advantage_sandwich {S A : Type*}
    [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {AStar AHat : S × A → ℝ} (hA_cont : Continuous AStar) (hAHat_cont : Continuous AHat)
    (hA_nonneg : ∀ p, 0 ≤ AStar p) (hA_zero : ∀ s, ∃ a, AStar (s, a) = 0)
    (hAHat_nonneg : ∀ p, 0 ≤ AHat p) (hAHat_zero : ∀ s, ∃ a, AHat (s, a) = 0) :
    (∃ α β : ℝ → ℝ, ODE.IsClassK α ∧ ODE.IsClassK β ∧
        ∀ s a, α (AStar (s, a)) ≤ AHat (s, a) ∧ AHat (s, a) ≤ β (AStar (s, a))) ↔
      (∀ s, actionArgMinSet (fun a ↦ AHat (s, a)) = actionArgMinSet (fun a ↦ AStar (s, a))) := by
  have h1 := lemma1_necessary_condition_1
    hA_cont hAHat_cont hA_nonneg hA_zero hAHat_nonneg hAHat_zero
  have h2 := lemma2_necessary_condition_2
    hA_cont hAHat_cont hA_nonneg hA_zero hAHat_nonneg hAHat_zero
  constructor
  · rintro ⟨α, β, hα, hβ, hsand⟩ s
    exact Set.Subset.antisymm
      (h1.mp ⟨α, hα, fun s' a' ↦ (hsand s' a').1⟩ s)
      (h2.mp ⟨β, hβ, fun s' a' ↦ (hsand s' a').2⟩ s)
  · intro heq
    obtain ⟨α, hα, hlow⟩ := h1.mpr fun s ↦ (heq s).subset
    obtain ⟨β, hβ, hhigh⟩ := h2.mpr fun s ↦ (heq s).symm.subset
    exact ⟨α, β, hα, hβ, fun s a ↦ ⟨hlow s a, hhigh s a⟩⟩

end Corollary1

end Papers.arxiv_2412_18268
