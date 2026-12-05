module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Paz, Camilo Rocha, Luis Tobòn, Frank
   Valencia, "Consensus in Models for Opinion Dynamics with Generalized-Bias", arXiv:2409.10809
   (v1), https://arxiv.org/abs/2409.10809. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10809.Defs
public import Papers.arxiv_2409_10809.Consensus

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Intergroup Bias Case Study

Formalization of the intergroup-bias case study (`inter.tex`) from Paz, Rocha, Tobón, and
Valencia (`arXiv:2409.10809v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2409.10809».progressiveSet`, `moderateSet`, `conservativeSet`: ideological
  subintervals `I₁ = [0, 0.45)`, `I₂ = [0.45, 0.55]`, and `I₃ = (0.55, 1]`.
* `Papers.«arxiv-2409.10809».intergroupAssessment`: the intergroup assessment function `a(x, y)`.
* `Papers.«arxiv-2409.10809».intergroupAssessment_eq_clamp`: closed-form identity
  `a(x, y) = 100 * (max 0.45 (min 0.55 x) - 0.5) * (max 0.45 (min 0.55 y) - 0.5) + 0.75` on
  `[0, 1] × [0, 1]`.
* `Papers.«arxiv-2409.10809».continuousOn_intergroupAssessment`: continuity of `a` on `[0, 1]²`.
* `Papers.«arxiv-2409.10809».intergroupBiasFactor`, `intergroupBiasUpdate`: intergroup bias factor
  and nonlinear opinion update.
* `Papers.«arxiv-2409.10809».intergroupBiasModel_convergesToConsensus` and
  `Papers.«arxiv-2409.10809».intergroupBiasModel_convergesToConsensus_of_selfWeight_pos`:
  consensus convergence for intergroup-bias models under non-saturation or positive self-influence.
* `Papers.«arxiv-2409.10809».sixAgentInfluenceGraph`, `sixAgentInitState`,
  `sixAgentIntergroupModel`: the six-agent case study from Example `exa.inter.example` and
  Figure `fig.inter.graph`.
* `Papers.«arxiv-2409.10809».sixAgentSelfLoopIntergroupModel_convergesToConsensus` and
  `Papers.«arxiv-2409.10809».sixAgentIntergroupModel_not_convergesToConsensus`: consensus
  convergence when self-loops are included versus asymptotic period-2 oscillation on the
  bipartite six-agent graph of Figure `fig.inter.graph` without self-loops.
-/

@[expose] public section

namespace Papers.arxiv_2409_10809

open Filter Finset Set
open scoped Topology

/-! ### Ideological opinion groups -/

/-- Progressive opinion interval `I₁ = [0, 0.45)`. -/
def progressiveSet : Set ℝ :=
  Set.Ico 0 0.45

/-- Moderate opinion interval `I₂ = [0.45, 0.55]`. -/
def moderateSet : Set ℝ :=
  Set.Icc 0.45 0.55

/-- Conservative opinion interval `I₃ = (0.55, 1]`. -/
def conservativeSet : Set ℝ :=
  Set.Ioc 0.55 1

/-- `progressiveSet` and `moderateSet` are disjoint. -/
lemma progressiveSet_disjoint_moderateSet : Disjoint progressiveSet moderateSet := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  linarith [hx₁.2, hx₂.1]

/-- `progressiveSet` and `conservativeSet` are disjoint. -/
lemma progressiveSet_disjoint_conservativeSet : Disjoint progressiveSet conservativeSet := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₃
  linarith [hx₁.2, hx₃.1]

/-- `moderateSet` and `conservativeSet` are disjoint. -/
lemma moderateSet_disjoint_conservativeSet : Disjoint moderateSet conservativeSet := by
  rw [Set.disjoint_left]
  intro x hx₂ hx₃
  linarith [hx₂.2, hx₃.1]

/-- The three ideological intervals partition `[0, 1]`. -/
lemma progressiveSet_union_moderateSet_union_conservativeSet :
    progressiveSet ∪ moderateSet ∪ conservativeSet = Set.Icc (0 : ℝ) 1 := by
  classical
  ext x
  simp only [Set.mem_union, progressiveSet, moderateSet, conservativeSet,
    Set.mem_Ico, Set.mem_Icc, Set.mem_Ioc]
  constructor
  · rintro ((⟨h0, h1⟩ | ⟨h0, h1⟩) | ⟨h0, h1⟩) <;> constructor <;> linarith
  · rintro ⟨h0, h1⟩
    by_cases h45 : x < 0.45
    · exact Or.inl (Or.inl ⟨h0, h45⟩)
    · by_cases h55 : x ≤ 0.55
      · exact Or.inl (Or.inr ⟨not_lt.mp h45, h55⟩)
      · exact Or.inr ⟨not_le.mp h55, h1⟩

/-- Every opinion value in `[0, 1]` belongs to one of the three ideological groups. -/
lemma mem_ideological_groups_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x ∈ progressiveSet ∨ x ∈ moderateSet ∨ x ∈ conservativeSet := by
  have hmem : x ∈ progressiveSet ∪ moderateSet ∪ conservativeSet := by
    rw [progressiveSet_union_moderateSet_union_conservativeSet]
    exact hx
  rcases hmem with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-! ### Characteristic and assessment functions -/

/-- Characteristic indicator function `w_i(x)` of an opinion group `S ⊆ ℝ`. -/
noncomputable def groupIndicator (S : Set ℝ) (x : ℝ) : ℝ := by
  classical
  exact if x ∈ S then 1 else 0

/-- Value of `groupIndicator` on members of `S`. -/
@[simp]
lemma groupIndicator_of_mem {S : Set ℝ} {x : ℝ} (hx : x ∈ S) : groupIndicator S x = 1 := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Value of `groupIndicator` outside `S`. -/
@[simp]
lemma groupIndicator_of_notMem {S : Set ℝ} {x : ℝ} (hx : x ∉ S) : groupIndicator S x = 0 := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- Pairwise group characteristic function `u_{ij}(x, y) = w_i(x) w_j(y)`. -/
noncomputable def pairGroupIndicator (S₁ S₂ : Set ℝ) (x y : ℝ) : ℝ :=
  groupIndicator S₁ x * groupIndicator S₂ y

/-- Pointwise expansion of `pairGroupIndicator`. -/
@[simp]
lemma pairGroupIndicator_apply (S₁ S₂ : Set ℝ) (x y : ℝ) :
    pairGroupIndicator S₁ S₂ x y = groupIndicator S₁ x * groupIndicator S₂ y :=
  rfl

/-- `pairGroupIndicator S₁ S₂ x y = 1` when `x ∈ S₁` and `y ∈ S₂`. -/
lemma pairGroupIndicator_of_mem {S₁ S₂ : Set ℝ} {x y : ℝ} (hx : x ∈ S₁) (hy : y ∈ S₂) :
    pairGroupIndicator S₁ S₂ x y = 1 := by
  simp [hx, hy]

/-- `pairGroupIndicator S₁ S₂ x y = 0` when `x ∉ S₁`. -/
lemma pairGroupIndicator_of_notMem_left {S₁ S₂ : Set ℝ} {x y : ℝ} (hx : x ∉ S₁) :
    pairGroupIndicator S₁ S₂ x y = 0 := by
  simp [hx]

/-- `pairGroupIndicator S₁ S₂ x y = 0` when `y ∉ S₂`. -/
lemma pairGroupIndicator_of_notMem_right {S₁ S₂ : Set ℝ} {x y : ℝ} (hy : y ∉ S₂) :
    pairGroupIndicator S₁ S₂ x y = 0 := by
  simp [hy]

/-- Linear transition weight `φ(y) = 1 - 5(y - 0.45)` between progressives and moderates. -/
def phiWeight (y : ℝ) : ℝ :=
  1 - 5 * (y - 0.45)

/-- Linear transition weight `ψ(x) = 0.5 + 5(x - 0.45)` between moderates and conservatives. -/
def psiWeight (x : ℝ) : ℝ :=
  0.5 + 5 * (x - 0.45)

/-- Bilinear intra-moderate assessment weight `κ(x, y) = 100 x y - 50 x - 50 y + 25.75`. -/
def kappaWeight (x y : ℝ) : ℝ :=
  100 * x * y - 50 * x - 50 * y + 25.75

/-- Progressive evaluator assessment function `a₁(x, y)`. -/
noncomputable def assessmentGroup1 (x y : ℝ) : ℝ :=
  pairGroupIndicator progressiveSet progressiveSet x y +
    pairGroupIndicator progressiveSet moderateSet x y * phiWeight y +
    0.5 * pairGroupIndicator progressiveSet conservativeSet x y

/-- Moderate evaluator assessment function `a₂(x, y)`. -/
noncomputable def assessmentGroup2 (x y : ℝ) : ℝ :=
  phiWeight x * pairGroupIndicator moderateSet progressiveSet x y +
    kappaWeight x y * pairGroupIndicator moderateSet moderateSet x y +
    psiWeight x * pairGroupIndicator moderateSet conservativeSet x y

/-- Conservative evaluator assessment function `a₃(x, y)`. -/
noncomputable def assessmentGroup3 (x y : ℝ) : ℝ :=
  0.5 * pairGroupIndicator conservativeSet progressiveSet x y +
    psiWeight y * pairGroupIndicator conservativeSet moderateSet x y +
    pairGroupIndicator conservativeSet conservativeSet x y

/-- Full intergroup assessment function `a(x, y)`. -/
noncomputable def intergroupAssessment (x y : ℝ) : ℝ :=
  groupIndicator progressiveSet x * assessmentGroup1 x y +
    groupIndicator moderateSet x * assessmentGroup2 x y +
    groupIndicator conservativeSet x * assessmentGroup3 x y

private lemma group_clamp_trichotomy {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (z ∈ progressiveSet ∧ z ∉ moderateSet ∧ z ∉ conservativeSet ∧
      max (0.45 : ℝ) (min 0.55 z) = 0.45) ∨
    (z ∉ progressiveSet ∧ z ∈ moderateSet ∧ z ∉ conservativeSet ∧
      max (0.45 : ℝ) (min 0.55 z) = z) ∨
    (z ∉ progressiveSet ∧ z ∉ moderateSet ∧ z ∈ conservativeSet ∧
      max (0.45 : ℝ) (min 0.55 z) = 0.55) := by
  have h12 := Set.disjoint_left.mp progressiveSet_disjoint_moderateSet
  have h13 := Set.disjoint_left.mp progressiveSet_disjoint_conservativeSet
  have h23 := Set.disjoint_left.mp moderateSet_disjoint_conservativeSet
  rcases mem_ideological_groups_of_mem_Icc hz with h1 | h2 | h3
  · have h45 : z < 0.45 := h1.2
    exact Or.inl ⟨h1, h12 h1, h13 h1, by rw [min_eq_right (by linarith), max_eq_left (by linarith)]⟩
  · exact Or.inr (Or.inl ⟨fun h ↦ h12 h h2, h2, h23 h2,
      by rw [min_eq_right h2.2, max_eq_right h2.1]⟩)
  · have h55 : 0.55 < z := h3.1
    exact Or.inr (Or.inr ⟨fun h ↦ h13 h h3, fun h ↦ h23 h h3, h3,
      by rw [min_eq_left (by linarith), max_eq_right (by linarith)]⟩)

/-- Closed-form identity expressing `intergroupAssessment x y` on `[0, 1] × [0, 1]` via clamping
of `x` and `y` to `[0.45, 0.55]`. -/
theorem intergroupAssessment_eq_clamp {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    intergroupAssessment x y =
      100 * (max 0.45 (min 0.55 x) - 0.5) * (max 0.45 (min 0.55 y) - 0.5) + 0.75 := by
  rcases group_clamp_trichotomy hx with
      ⟨hx1, hx2, hx3, hcx⟩ | ⟨hx1, hx2, hx3, hcx⟩ | ⟨hx1, hx2, hx3, hcx⟩ <;>
    rcases group_clamp_trichotomy hy with
      ⟨hy1, hy2, hy3, hcy⟩ | ⟨hy1, hy2, hy3, hcy⟩ | ⟨hy1, hy2, hy3, hcy⟩ <;>
    simp [intergroupAssessment, assessmentGroup1, assessmentGroup2, assessmentGroup3,
      pairGroupIndicator, phiWeight, psiWeight, kappaWeight,
      hx1, hx2, hx3, hy1, hy2, hy3, hcx, hcy] <;>
    ring

/-- Continuity of `intergroupAssessment` on `[0, 1] × [0, 1]`. -/
theorem continuousOn_intergroupAssessment :
    ContinuousOn (fun p : ℝ × ℝ ↦ intergroupAssessment p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦
      100 * (max 0.45 (min 0.55 p.1) - 0.5) * (max 0.45 (min 0.55 p.2) - 0.5) + 0.75) := by
    fun_prop
  refine hcont.continuousOn.congr fun p hp ↦ ?_
  exact intergroupAssessment_eq_clamp hp.1 hp.2

private lemma clamp_sub_half_bounds (z : ℝ) :
    -0.05 ≤ max (0.45 : ℝ) (min 0.55 z) - 0.5 ∧
      max (0.45 : ℝ) (min 0.55 z) - 0.5 ≤ 0.05 := by
  constructor
  · have h : (0.45 : ℝ) ≤ max 0.45 (min 0.55 z) := le_max_left _ _
    linarith
  · have h : max (0.45 : ℝ) (min 0.55 z) ≤ 0.55 :=
      max_le (by norm_num) (min_le_left _ _)
    linarith

private lemma clamp_sub_half_eq_neg_iff (z : ℝ) :
    max (0.45 : ℝ) (min 0.55 z) - 0.5 = -0.05 ↔ z ≤ 0.45 := by
  constructor
  · intro h
    have hmax : max (0.45 : ℝ) (min 0.55 z) ≤ 0.45 := by linarith
    have hmin : min (0.55 : ℝ) z ≤ 0.45 := le_trans (le_max_right _ _) hmax
    rcases min_cases (0.55 : ℝ) z with ⟨h1, _⟩ | ⟨h2, _⟩ <;> linarith
  · intro hz
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    norm_num

private lemma clamp_sub_half_eq_pos_iff (z : ℝ) :
    max (0.45 : ℝ) (min 0.55 z) - 0.5 = 0.05 ↔ 0.55 ≤ z := by
  constructor
  · intro h
    have hmax : (0.55 : ℝ) ≤ max 0.45 (min 0.55 z) := by linarith
    rcases max_cases (0.45 : ℝ) (min 0.55 z) with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · have hmin : (0.55 : ℝ) ≤ min 0.55 z := by linarith
      exact (le_min_iff.mp hmin).2
  · intro hz
    rw [min_eq_left hz, max_eq_right (by linarith)]
    norm_num

private lemma intergroupAssessment_eq_prod {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∃ u v : ℝ, (-0.05 ≤ u ∧ u ≤ 0.05) ∧ (-0.05 ≤ v ∧ v ≤ 0.05) ∧
      (u = -0.05 ↔ x ≤ 0.45) ∧ (v = -0.05 ↔ y ≤ 0.45) ∧
      (u = 0.05 ↔ 0.55 ≤ x) ∧ (v = 0.05 ↔ 0.55 ≤ y) ∧
      intergroupAssessment x y = 100 * u * v + 0.75 :=
  ⟨max (0.45 : ℝ) (min 0.55 x) - 0.5, max (0.45 : ℝ) (min 0.55 y) - 0.5,
    clamp_sub_half_bounds x, clamp_sub_half_bounds y,
    clamp_sub_half_eq_neg_iff x, clamp_sub_half_eq_neg_iff y,
    clamp_sub_half_eq_pos_iff x, clamp_sub_half_eq_pos_iff y,
    intergroupAssessment_eq_clamp hx hy⟩

/-- Lower bound `0.5 ≤ intergroupAssessment x y` for `(x, y) ∈ [0, 1]²`. -/
theorem half_le_intergroupAssessment {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0.5 ≤ intergroupAssessment x y := by
  obtain ⟨u, v, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩, _, _, _, _, heq⟩ := intergroupAssessment_eq_prod hx hy
  rw [heq]
  nlinarith

/-- Upper bound `intergroupAssessment x y ≤ 1` for `(x, y) ∈ [0, 1]²`. -/
theorem intergroupAssessment_le_one {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    intergroupAssessment x y ≤ 1 := by
  obtain ⟨u, v, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩, _, _, _, _, heq⟩ := intergroupAssessment_eq_prod hx hy
  rw [heq]
  nlinarith

/-- Strict positivity `0 < intergroupAssessment x y` for `(x, y) ∈ [0, 1]²`. -/
theorem intergroupAssessment_pos {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 < intergroupAssessment x y := by
  linarith [half_le_intergroupAssessment hx hy]

/-- Exact characterization of when `intergroupAssessment x y < 1` on `[0, 1]²`: this holds
precisely unless both `x, y ≤ 0.45` or both `0.55 ≤ x, y`. -/
theorem intergroupAssessment_lt_one_iff {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    intergroupAssessment x y < 1 ↔ ¬ ((x ≤ 0.45 ∧ y ≤ 0.45) ∨ (0.55 ≤ x ∧ 0.55 ≤ y)) := by
  obtain ⟨u, v, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩, huneg, hvneg, hupos, hvpos, heq⟩ :=
    intergroupAssessment_eq_prod hx hy
  rw [heq]
  constructor
  · intro hlt hcontra
    rcases hcontra with ⟨hx45, hy45⟩ | ⟨hx55, hy55⟩
    · rw [huneg.mpr hx45, hvneg.mpr hy45] at hlt
      linarith
    · rw [hupos.mpr hx55, hvpos.mpr hy55] at hlt
      linarith
  · intro hnot
    by_contra hge
    push Not at hge
    have huv : 0.0025 ≤ u * v := by linarith
    have hcases : (u = -0.05 ∧ v = -0.05) ∨ (u = 0.05 ∧ v = 0.05) := by
      by_cases hu_nonneg : 0 ≤ u
      · right
        have hv_pos : 0 < v := by nlinarith
        constructor <;> nlinarith
      · left
        have hu_neg : u < 0 := not_le.mp hu_nonneg
        have hv_neg : v < 0 := by nlinarith
        constructor <;> nlinarith
    rcases hcases with ⟨hu0, hv0⟩ | ⟨hu0, hv0⟩
    · exact hnot (Or.inl ⟨huneg.mp hu0, hvneg.mp hv0⟩)
    · exact hnot (Or.inr ⟨hupos.mp hu0, hvpos.mp hv0⟩)

/-- Whenever `x` lies strictly inside the moderate interval `(0.45, 0.55)`, `a(x, y) < 1` for
every `y ∈ [0, 1]`. -/
theorem intergroupAssessment_lt_one_of_moderate_left {x y : ℝ} (hx : x ∈ Set.Ioo (0.45 : ℝ) 0.55)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    intergroupAssessment x y < 1 := by
  rw [intergroupAssessment_lt_one_iff ⟨by linarith [hx.1], by linarith [hx.2]⟩ hy]
  rintro (⟨hx45, _⟩ | ⟨hx55, _⟩) <;> linarith [hx.1, hx.2]

/-- Whenever `x` is progressive (`[0, 0.45)`) and `y` is conservative (`(0.55, 1]`),
`a(x, y) < 1`. -/
theorem intergroupAssessment_lt_one_of_opposite_extreme {x y : ℝ} (hx : x ∈ progressiveSet)
    (hy : y ∈ conservativeSet) :
    intergroupAssessment x y < 1 := by
  rw [intergroupAssessment_lt_one_iff ⟨hx.1, by linarith [hx.2]⟩ ⟨by linarith [hy.1], hy.2⟩]
  rintro (⟨_, hy45⟩ | ⟨hx55, _⟩) <;> linarith [hx.2, hy.1]

/-! ### Intergroup bias factor, update map, and consensus criteria -/

/-- Intergroup bias factor `α_{i,j}(x) = a(x_i, x_j)`. -/
noncomputable def intergroupBiasFactor {V : Type*} (i j : V) (x : OpinionState V) : ℝ :=
  intergroupAssessment (x i : ℝ) (x j : ℝ)

/-- Continuity of `intergroupBiasFactor i j` on `OpinionState V`. -/
theorem continuous_intergroupBiasFactor {V : Type*} (i j : V) :
    Continuous (intergroupBiasFactor i j) := by
  have hpair : Continuous (fun x : OpinionState V ↦ ((x i : ℝ), (x j : ℝ))) :=
    (continuous_subtype_val.comp (continuous_apply i)).prodMk
      (continuous_subtype_val.comp (continuous_apply j))
  have hmem : ∀ x : OpinionState V,
      ((x i : ℝ), (x j : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
    fun x ↦ ⟨(x i).2, (x j).2⟩
  exact continuousOn_intergroupAssessment.comp_continuous hpair hmem

/-- Every intergroup bias factor takes values in `[0, 1]`. -/
theorem intergroupBiasFactor_mem_Icc {V : Type*} (i j : V) (x : OpinionState V) :
    intergroupBiasFactor i j x ∈ Set.Icc (0 : ℝ) 1 := by
  have hlo := half_le_intergroupAssessment (x i).2 (x j).2
  have hhi := intergroupAssessment_le_one (x i).2 (x j).2
  dsimp only [intergroupBiasFactor]
  exact ⟨by linarith, hhi⟩

/-- Every intergroup bias factor is strictly positive on `OpinionState V`. -/
theorem intergroupBiasFactor_pos {V : Type*} (i j : V) (x : OpinionState V) :
    0 < intergroupBiasFactor i j x :=
  intergroupAssessment_pos (x i).2 (x j).2

/-- State-level non-saturation condition: every agent `i` has an inbound neighbor `j` whose
opinion pair `(x_i, x_j)` does not lie in the same extreme closed region `[0, 0.45]^2` or
`[0.55, 1]^2`. -/
theorem intergroupBiasFactor_exists_lt_one_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : InfluenceGraph V) (x : OpinionState V) :
    (∀ i, ∃ j ∈ G.inNeighbors i, intergroupBiasFactor i j x < 1) ↔
      ∀ i, ∃ j ∈ G.inNeighbors i,
        ¬ (((x i : ℝ) ≤ 0.45 ∧ (x j : ℝ) ≤ 0.45) ∨ (0.55 ≤ (x i : ℝ) ∧ 0.55 ≤ (x j : ℝ))) := by
  refine forall_congr' fun i ↦ exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
  exact intergroupAssessment_lt_one_iff (x i).2 (x j).2

/-- Intergroup-bias opinion update function. -/
noncomputable def intergroupBiasUpdate {V : Type*} [Fintype V] [DecidableEq V]
    (G : InfluenceGraph V) : OpinionState V → OpinionState V :=
  G.generalizedBiasUpdate intergroupBiasFactor intergroupBiasFactor_mem_Icc

/-- Coordinatewise formula for `intergroupBiasUpdate`. -/
@[simp]
lemma intergroupBiasUpdate_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : InfluenceGraph V) (x : OpinionState V) (i : V) :
    (intergroupBiasUpdate G x i : ℝ) =
      (x i : ℝ) + ∑ j ∈ G.inNeighbors i,
        G.normWeight j i * intergroupBiasFactor i j x * ((x j : ℝ) - (x i : ℝ)) :=
  rfl

private lemma continuous_intergroupBiasUpdate {V : Type*} [Fintype V] [DecidableEq V]
    (G : InfluenceGraph V) : Continuous (intergroupBiasUpdate G) := by
  refine continuous_pi fun i ↦ Continuous.subtype_mk ?_ _
  refine (continuous_subtype_val.comp (continuous_apply i)).add ?_
  have hsum : Continuous (∑ j ∈ G.inNeighbors i, fun x : OpinionState V ↦
      G.normWeight j i * intergroupBiasFactor i j x * ((x j : ℝ) - (x i : ℝ))) :=
    Finset.sum_induction _ (fun g ↦ Continuous g) (fun _ _ ha hb ↦ ha.add hb)
      (continuous_const : Continuous fun _ : OpinionState V ↦ (0 : ℝ)) fun j _ ↦
      (continuous_const.mul (continuous_intergroupBiasFactor i j)).mul
        ((continuous_subtype_val.comp (continuous_apply j)).sub
          (continuous_subtype_val.comp (continuous_apply i)))
  convert hsum using 1
  ext x
  simp [Finset.sum_apply]

/-- If `G` is strongly connected and every agent retains a non-saturated inbound neighbor at
every state, then the intergroup-bias opinion model converges to consensus. -/
theorem intergroupBiasModel_convergesToConsensus
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : InfluenceGraph V) (x₀ : OpinionState V) (hG : G.IsStronglyConnected)
    (hlt : ∀ i (x : OpinionState V), ∃ j ∈ G.inNeighbors i, intergroupBiasFactor i j x < 1) :
    OpinionModel.ConvergesToConsensus ⟨G, x₀, intergroupBiasUpdate G⟩ Set.univ := by
  let hα : G.IsGeneralizedBiasFactor intergroupBiasFactor :=
    { continuous := continuous_intergroupBiasFactor
      mem_Icc := intergroupBiasFactor_mem_Icc
      pos_of_ne := fun i j x _ ↦ intergroupBiasFactor_pos i j x
      exists_lt_one := hlt }
  exact consensus_of_isGeneralizedBiasModel ⟨G, x₀, intergroupBiasUpdate G⟩ hG
    ⟨intergroupBiasFactor, hα, rfl⟩

/-- If `G` is strongly connected and every agent has positive self-influence (`0 < G.weight i i`),
then the intergroup-bias opinion model converges to consensus unconditionally via
`consensus_of_rowStochastic_update`. -/
theorem intergroupBiasModel_convergesToConsensus_of_selfWeight_pos
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : InfluenceGraph V) (x₀ : OpinionState V) (hG : G.IsStronglyConnected)
    (hself : ∀ i, 0 < G.weight i i) :
    OpinionModel.ConvergesToConsensus ⟨G, x₀, intergroupBiasUpdate G⟩ Set.univ := by
  refine @consensus_of_rowStochastic_update V _ _ _ G x₀
    (intergroupBiasUpdate G) (continuous_intergroupBiasUpdate G)
    (G.updateMatrix intergroupBiasFactor)
    (G.updateMatrix_mem_rowStochastic hG.inNeighbors_nonempty intergroupBiasFactor_mem_Icc)
    (fun x i ↦ ?_)
    (G.generalizedBiasUpdate_eq_mulVec intergroupBiasFactor intergroupBiasFactor_mem_Icc)
    (fun x hne ↦ ?_)
  · have hi_in : i ∈ G.inNeighbors i := (G.mem_inNeighbors_iff i i).mpr (hself i)
    have hi_pos : 0 < G.normWeight i i := (G.normWeight_pos_iff ⟨i, hi_in⟩ i).mpr hi_in
    have hsum_univ : G.normWeight i i + ∑ k ∈ Finset.univ.erase i, G.normWeight k i = 1 := by
      rw [Finset.add_sum_erase Finset.univ (fun k ↦ G.normWeight k i) (Finset.mem_univ i)]
      exact G.sum_normWeight_univ ⟨i, hi_in⟩
    have hsum_le :
        ∑ k ∈ (G.inNeighbors i).erase i, G.normWeight k i * intergroupBiasFactor i k x ≤
          ∑ k ∈ Finset.univ.erase i, G.normWeight k i := by
      calc
        ∑ k ∈ (G.inNeighbors i).erase i, G.normWeight k i * intergroupBiasFactor i k x
          ≤ ∑ k ∈ (G.inNeighbors i).erase i, G.normWeight k i * 1 :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
              (intergroupBiasFactor_mem_Icc i k x).2 (G.normWeight_nonneg k i)
        _ = ∑ k ∈ (G.inNeighbors i).erase i, G.normWeight k i := by simp
        _ ≤ ∑ k ∈ Finset.univ.erase i, G.normWeight k i :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.erase_subset_erase i (Finset.subset_univ _))
              fun k _ _ ↦ G.normWeight_nonneg k i
    rw [G.updateMatrix_diag]
    linarith
  · obtain ⟨a, b, hab⟩ := hne
    obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x.toVec
    have hSuniv : {i : V | (x i : ℝ) = maxOpinion x} ≠ Set.univ := by
      intro huniv
      have ha : (x a : ℝ) = maxOpinion x := show a ∈ {i | (x i : ℝ) = maxOpinion x} by
        rw [huniv]; trivial
      have hb : (x b : ℝ) = maxOpinion x := show b ∈ {i | (x i : ℝ) = maxOpinion x} by
        rw [huniv]; trivial
      exact hab (ha.trans hb.symm)
    obtain ⟨c, hc⟩ :=
      Set.not_subset.mp fun hsub ↦ hSuniv (Set.eq_univ_of_forall fun i ↦ hsub (Set.mem_univ i))
    obtain ⟨p, hp⟩ := hG c m
    clear hp
    let _ : Quiver V := G.toQuiver
    have hex_edge : ∀ {z : V} (q : @Quiver.Path V G.toQuiver c z),
        (x z : ℝ) = maxOpinion x →
        ∃ j i : V, (x j : ℝ) ≠ maxOpinion x ∧ (x i : ℝ) = maxOpinion x ∧ (j, i) ∈ G.edges := by
      intro z q
      induction q with
      | nil => intro h; exact absurd h hc.2
      | @cons u w _ e ih =>
        intro hw
        by_cases hu : (x u : ℝ) = maxOpinion x
        · exact ih hu
        · exact ⟨u, w, hu, hw, e.down⟩
    obtain ⟨j, i, hj_ne, hi_eq, hji⟩ := hex_edge p hm.symm
    have hj_lt : (x j : ℝ) < (x i : ℝ) := by
      rw [hi_eq]
      exact lt_of_le_of_ne (Finset.le_sup' (f := x.toVec) (Finset.mem_univ j)) hj_ne
    have hij : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hj_lt
    have hj_in : j ∈ G.inNeighbors i :=
      (G.mem_inNeighbors_iff i j).mpr ((G.mem_edges_iff_weight_pos j i).mp hji)
    refine ⟨i, j, hi_eq, ?_, hj_lt⟩
    rw [G.updateMatrix_offDiag intergroupBiasFactor x hij]
    exact mul_pos ((G.normWeight_pos_iff ⟨j, hj_in⟩ j).mpr hj_in)
      (intergroupBiasFactor_pos i j x)

/-! ### Six-agent case study (`exa.inter.example`, Figure `fig.inter.graph`) -/

/-- Edge list for the six-agent influence graph, with vertices `{1}..{6}` indexed by
`0..5 : Fin 6`. -/
def sixAgentEdges : Finset (Fin 6 × Fin 6) :=
  {(0, 1), (1, 0), (1, 3), (3, 5), (0, 2), (2, 4), (4, 5), (3, 2), (2, 3), (5, 0)}

/-- Edge weight function `I(i, j)` for the six-agent influence graph. -/
def sixAgentWeight : Fin 6 → Fin 6 → ℝ
  | 0, 1 => 0.6
  | 1, 0 => 0.6
  | 1, 3 => 0.4
  | 3, 5 => 0.4
  | 0, 2 => 0.4
  | 2, 4 => 0.6
  | 4, 5 => 0.6
  | 3, 2 => 0.2
  | 2, 3 => 0.2
  | 5, 0 => 1.0
  | _, _ => 0

/-- The six-agent influence graph on `Fin 6` from Figure `fig.inter.graph` (without self-loops). -/
def sixAgentInfluenceGraph : InfluenceGraph (Fin 6) where
  edges := sixAgentEdges
  weight := sixAgentWeight
  weight_nonneg i j := by
    fin_cases i <;> fin_cases j <;> simp [sixAgentWeight] <;> norm_num
  weight_le_one i j := by
    fin_cases i <;> fin_cases j <;> simp [sixAgentWeight] <;> norm_num
  weight_eq_zero_iff i j := by
    fin_cases i <;> fin_cases j <;> simp [sixAgentEdges, sixAgentWeight] <;> norm_num

private lemma sixAgent_path_from_0 (j : Fin 6) :
    ∃ p : @Quiver.Path (Fin 6) sixAgentInfluenceGraph.toQuiver 0 j,
      0 < @Quiver.Path.length (Fin 6) sixAgentInfluenceGraph.toQuiver _ _ p := by
  let _ : Quiver (Fin 6) := sixAgentInfluenceGraph.toQuiver
  let e : ∀ (a b : Fin 6), (a, b) ∈ sixAgentEdges → sixAgentInfluenceGraph.toQuiver.Hom a b :=
    fun _ _ h ↦ ⟨h⟩
  fin_cases j
  · exact ⟨(Quiver.Path.nil.cons (e 0 1 (by decide))).cons (e 1 0 (by decide)), by decide⟩
  · exact ⟨Quiver.Path.nil.cons (e 0 1 (by decide)), by decide⟩
  · exact ⟨Quiver.Path.nil.cons (e 0 2 (by decide)), by decide⟩
  · exact ⟨(Quiver.Path.nil.cons (e 0 1 (by decide))).cons (e 1 3 (by decide)), by decide⟩
  · exact ⟨(Quiver.Path.nil.cons (e 0 2 (by decide))).cons (e 2 4 (by decide)), by decide⟩
  · exact ⟨((Quiver.Path.nil.cons (e 0 1 (by decide))).cons (e 1 3 (by decide))).cons
      (e 3 5 (by decide)), by decide⟩

private lemma sixAgent_path_to_0 (i : Fin 6) :
    ∃ p : @Quiver.Path (Fin 6) sixAgentInfluenceGraph.toQuiver i 0,
      0 < @Quiver.Path.length (Fin 6) sixAgentInfluenceGraph.toQuiver _ _ p := by
  let _ : Quiver (Fin 6) := sixAgentInfluenceGraph.toQuiver
  let e : ∀ (a b : Fin 6), (a, b) ∈ sixAgentEdges → sixAgentInfluenceGraph.toQuiver.Hom a b :=
    fun _ _ h ↦ ⟨h⟩
  fin_cases i
  · exact sixAgent_path_from_0 0
  · exact ⟨Quiver.Path.nil.cons (e 1 0 (by decide)), by decide⟩
  · exact ⟨((Quiver.Path.nil.cons (e 2 4 (by decide))).cons (e 4 5 (by decide))).cons
      (e 5 0 (by decide)), by decide⟩
  · exact ⟨(Quiver.Path.nil.cons (e 3 5 (by decide))).cons (e 5 0 (by decide)), by decide⟩
  · exact ⟨(Quiver.Path.nil.cons (e 4 5 (by decide))).cons (e 5 0 (by decide)), by decide⟩
  · exact ⟨Quiver.Path.nil.cons (e 5 0 (by decide)), by decide⟩

/-- The six-agent influence graph `sixAgentInfluenceGraph` is strongly connected. -/
theorem sixAgentInfluenceGraph_isStronglyConnected :
    sixAgentInfluenceGraph.IsStronglyConnected := by
  intro i j
  let _ : Quiver (Fin 6) := sixAgentInfluenceGraph.toQuiver
  obtain ⟨p₁, hp₁⟩ := sixAgent_path_to_0 i
  obtain ⟨p₂, _⟩ := sixAgent_path_from_0 j
  refine ⟨p₁.comp p₂, ?_⟩
  rw [Quiver.Path.length_comp]
  exact Nat.add_pos_left hp₁ _

/-- Initial opinion vector `x⁰ = [0.0, 0.75, 0.1, 0.48, 0.52, 1.0]`. -/
def sixAgentInitVec : Fin 6 → ℝ :=
  ![0.0, 0.75, 0.1, 0.48, 0.52, 1.0]

/-- Initial opinion state `x⁰ ∈ [0, 1]^6` for the six-agent case study. -/
def sixAgentInitState : OpinionState (Fin 6) :=
  fun i ↦ ⟨sixAgentInitVec i, by fin_cases i <;> simp [sixAgentInitVec] <;> norm_num⟩

/-- Agent `0` (TikZ `{1}`) starts in `progressiveSet`. -/
theorem sixAgentInitState_mem_progressiveSet_zero :
    (sixAgentInitState 0 : ℝ) ∈ progressiveSet := by
  simp [sixAgentInitState, sixAgentInitVec, progressiveSet]; norm_num

/-- Agent `2` (TikZ `{3}`) starts in `progressiveSet`. -/
theorem sixAgentInitState_mem_progressiveSet_two :
    (sixAgentInitState 2 : ℝ) ∈ progressiveSet := by
  simp [sixAgentInitState, sixAgentInitVec, progressiveSet]; norm_num

/-- Agent `3` (TikZ `{4}`) starts in `moderateSet`. -/
theorem sixAgentInitState_mem_moderateSet_three :
    (sixAgentInitState 3 : ℝ) ∈ moderateSet := by
  simp [sixAgentInitState, sixAgentInitVec, moderateSet]; norm_num

/-- Agent `4` (TikZ `{5}`) starts in `moderateSet`. -/
theorem sixAgentInitState_mem_moderateSet_four :
    (sixAgentInitState 4 : ℝ) ∈ moderateSet := by
  simp [sixAgentInitState, sixAgentInitVec, moderateSet]; norm_num

/-- Agent `1` (TikZ `{2}`) starts in `conservativeSet`. -/
theorem sixAgentInitState_mem_conservativeSet_one :
    (sixAgentInitState 1 : ℝ) ∈ conservativeSet := by
  simp [sixAgentInitState, sixAgentInitVec, conservativeSet]; norm_num

/-- Agent `5` (TikZ `{6}`) starts in `conservativeSet`. -/
theorem sixAgentInitState_mem_conservativeSet_five :
    (sixAgentInitState 5 : ℝ) ∈ conservativeSet := by
  simp [sixAgentInitState, sixAgentInitVec, conservativeSet]; norm_num

/-- The six-agent intergroup bias opinion model on `sixAgentInfluenceGraph`. -/
noncomputable def sixAgentIntergroupModel : OpinionModel (Fin 6) where
  graph := sixAgentInfluenceGraph
  init := sixAgentInitState
  update := intergroupBiasUpdate sixAgentInfluenceGraph

/-- At the initial state `x⁰`, every agent has an inbound neighbor with `α_{i,j}(x⁰) < 1`. -/
theorem sixAgentIntergroupModel_init_exists_lt_one (i : Fin 6) :
    ∃ j ∈ sixAgentInfluenceGraph.inNeighbors i,
      intergroupBiasFactor i j sixAgentInitState < 1 := by
  revert i
  rw [intergroupBiasFactor_exists_lt_one_iff]
  intro i
  fin_cases i
  · exact ⟨1, by decide, by simp [sixAgentInitState, sixAgentInitVec]; norm_num⟩
  · exact ⟨0, by decide, by simp [sixAgentInitState, sixAgentInitVec]; norm_num⟩
  · exact ⟨3, by decide, by simp [sixAgentInitState, sixAgentInitVec]; norm_num⟩
  · exact ⟨1, by decide, by simp [sixAgentInitState, sixAgentInitVec]; norm_num⟩
  · exact ⟨2, by decide, by simp [sixAgentInitState, sixAgentInitVec]; norm_num⟩
  · exact ⟨3, by decide, by simp [sixAgentInitState, sixAgentInitVec]; norm_num⟩

/-- Variant of the six-agent influence graph with unit self-influence loops `(i, i)` added,
corresponding to positive diagonal self-weight in `consensus_of_rowStochastic_update`. -/
def sixAgentSelfLoopInfluenceGraph : InfluenceGraph (Fin 6) where
  edges := sixAgentEdges ∪ Finset.univ.image fun i : Fin 6 ↦ (i, i)
  weight i j := if i = j then 1 else sixAgentWeight i j
  weight_nonneg i j := by
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      exact sixAgentInfluenceGraph.weight_nonneg i j
  weight_le_one i j := by
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      exact sixAgentInfluenceGraph.weight_le_one i j
  weight_eq_zero_iff i j := by
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and, Prod.mk.injEq, not_or, not_exists, not_and]
      refine ⟨fun h ↦ ⟨(sixAgentInfluenceGraph.weight_eq_zero_iff i j).mp h,
        fun a ha1 ha2 ↦ hij (ha1.symm.trans ha2)⟩,
        fun ⟨h, _⟩ ↦ (sixAgentInfluenceGraph.weight_eq_zero_iff i j).mpr h⟩

private def liftQuiverPath {V : Type*} (q₁ q₂ : Quiver V)
    (hsub : ∀ {a b : V}, q₁.Hom a b → q₂.Hom a b)
    {a b : V} (p : @Quiver.Path V q₁ a b) : @Quiver.Path V q₂ a b :=
  @Quiver.Path.rec V q₁ a
    (fun b _ ↦ @Quiver.Path V q₂ a b)
    (@Quiver.Path.nil V q₂ a)
    (fun _ e ih ↦ @Quiver.Path.cons V q₂ _ _ _ ih (hsub e))
    b p

private lemma length_liftQuiverPath {V : Type*} (q₁ q₂ : Quiver V)
    (hsub : ∀ {a b : V}, q₁.Hom a b → q₂.Hom a b)
    {a b : V} (p : @Quiver.Path V q₁ a b) :
    @Quiver.Path.length V q₂ a b (liftQuiverPath q₁ q₂ hsub p) =
      @Quiver.Path.length V q₁ a b p :=
  @Quiver.Path.rec V q₁ a
    (fun b p ↦
      @Quiver.Path.length V q₂ a b (liftQuiverPath q₁ q₂ hsub p) =
        @Quiver.Path.length V q₁ a b p)
    rfl
    (fun _ _ ih ↦ congrArg Nat.succ ih)
    b p

private lemma isStronglyConnected_of_edges_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : InfluenceGraph V} (hsub : G₁.edges ⊆ G₂.edges) (hG₁ : G₁.IsStronglyConnected) :
    G₂.IsStronglyConnected := by
  intro i j
  obtain ⟨p, hp⟩ := hG₁ i j
  exact ⟨liftQuiverPath G₁.toQuiver G₂.toQuiver (fun e ↦ ⟨hsub e.down⟩) p, by
    rw [length_liftQuiverPath]; exact hp⟩

/-- `sixAgentSelfLoopInfluenceGraph` is strongly connected. -/
theorem sixAgentSelfLoopInfluenceGraph_isStronglyConnected :
    sixAgentSelfLoopInfluenceGraph.IsStronglyConnected :=
  isStronglyConnected_of_edges_subset
    (fun _ h ↦ Finset.mem_union_left _ h)
    sixAgentInfluenceGraph_isStronglyConnected

/-- Six-agent intergroup bias model on `sixAgentSelfLoopInfluenceGraph`. -/
noncomputable def sixAgentSelfLoopIntergroupModel : OpinionModel (Fin 6) where
  graph := sixAgentSelfLoopInfluenceGraph
  init := sixAgentInitState
  update := intergroupBiasUpdate sixAgentSelfLoopInfluenceGraph

/-- With positive self-influence loops included, the six-agent intergroup bias model converges
to consensus via `intergroupBiasModel_convergesToConsensus_of_selfWeight_pos` and
`consensus_of_rowStochastic_update`. -/
theorem sixAgentSelfLoopIntergroupModel_convergesToConsensus :
    sixAgentSelfLoopIntergroupModel.ConvergesToConsensus Set.univ :=
  intergroupBiasModel_convergesToConsensus_of_selfWeight_pos
    sixAgentSelfLoopInfluenceGraph sixAgentInitState
    sixAgentSelfLoopInfluenceGraph_isStronglyConnected
    fun i ↦ by simp [sixAgentSelfLoopInfluenceGraph]

/-! ### Bipartite period-2 oscillation of `sixAgentIntergroupModel` -/

private lemma sixAgent_normWeight_pair {i j k : Fin 6} (hjk : j ≠ k)
    (hN : sixAgentInfluenceGraph.inNeighbors i = {j, k}) :
    sixAgentInfluenceGraph.normWeight j i =
      sixAgentWeight j i / (sixAgentWeight j i + sixAgentWeight k i) := by
  rw [InfluenceGraph.normWeight_def, InfluenceGraph.totalInWeight_def, hN, Finset.sum_pair hjk]
  rfl

private lemma sixAgent_update_0 (x : OpinionState (Fin 6)) :
    (sixAgentIntergroupModel.update x 0 : ℝ) =
      (3 / 8 : ℝ) * ((1 - intergroupBiasFactor 0 1 x) * (x 0 : ℝ) +
          intergroupBiasFactor 0 1 x * (x 1 : ℝ)) +
        (5 / 8 : ℝ) * ((1 - intergroupBiasFactor 0 5 x) * (x 0 : ℝ) +
          intergroupBiasFactor 0 5 x * (x 5 : ℝ)) := by
  have hN : sixAgentInfluenceGraph.inNeighbors 0 = {1, 5} := by decide
  have hw1 : sixAgentInfluenceGraph.normWeight 1 0 = 3 / 8 := by
    rw [sixAgent_normWeight_pair (by decide) hN]; simp [sixAgentWeight]; norm_num
  have hw5 : sixAgentInfluenceGraph.normWeight 5 0 = 5 / 8 := by
    rw [sixAgent_normWeight_pair (by decide) (hN.trans (Finset.pair_comm 1 5))]
    simp [sixAgentWeight]; norm_num
  simp only [sixAgentIntergroupModel, intergroupBiasUpdate_apply, hN]
  rw [Finset.sum_pair (by decide), hw1, hw5]; ring

private lemma sixAgent_update_1 (x : OpinionState (Fin 6)) :
    (sixAgentIntergroupModel.update x 1 : ℝ) =
      (1 - intergroupBiasFactor 1 0 x) * (x 1 : ℝ) +
        intergroupBiasFactor 1 0 x * (x 0 : ℝ) := by
  have hN : sixAgentInfluenceGraph.inNeighbors 1 = {0} := by decide
  have hw0 : sixAgentInfluenceGraph.normWeight 0 1 = 1 := by
    rw [InfluenceGraph.normWeight_def, InfluenceGraph.totalInWeight_def, hN, Finset.sum_singleton]
    simp [sixAgentInfluenceGraph, sixAgentWeight]; norm_num
  simp only [sixAgentIntergroupModel, intergroupBiasUpdate_apply, hN, Finset.sum_singleton, hw0]
  ring

private lemma sixAgent_update_2 (x : OpinionState (Fin 6)) :
    (sixAgentIntergroupModel.update x 2 : ℝ) =
      (2 / 3 : ℝ) * ((1 - intergroupBiasFactor 2 0 x) * (x 2 : ℝ) +
          intergroupBiasFactor 2 0 x * (x 0 : ℝ)) +
        (1 / 3 : ℝ) * ((1 - intergroupBiasFactor 2 3 x) * (x 2 : ℝ) +
          intergroupBiasFactor 2 3 x * (x 3 : ℝ)) := by
  have hN : sixAgentInfluenceGraph.inNeighbors 2 = {0, 3} := by decide
  have hw0 : sixAgentInfluenceGraph.normWeight 0 2 = 2 / 3 := by
    rw [sixAgent_normWeight_pair (by decide) hN]; simp [sixAgentWeight]; norm_num
  have hw3 : sixAgentInfluenceGraph.normWeight 3 2 = 1 / 3 := by
    rw [sixAgent_normWeight_pair (by decide) (hN.trans (Finset.pair_comm 0 3))]
    simp [sixAgentWeight]; norm_num
  simp only [sixAgentIntergroupModel, intergroupBiasUpdate_apply, hN]
  rw [Finset.sum_pair (by decide), hw0, hw3]; ring

private lemma sixAgent_update_3 (x : OpinionState (Fin 6)) :
    (sixAgentIntergroupModel.update x 3 : ℝ) =
      (2 / 3 : ℝ) * ((1 - intergroupBiasFactor 3 1 x) * (x 3 : ℝ) +
          intergroupBiasFactor 3 1 x * (x 1 : ℝ)) +
        (1 / 3 : ℝ) * ((1 - intergroupBiasFactor 3 2 x) * (x 3 : ℝ) +
          intergroupBiasFactor 3 2 x * (x 2 : ℝ)) := by
  have hN : sixAgentInfluenceGraph.inNeighbors 3 = {1, 2} := by decide
  have hw1 : sixAgentInfluenceGraph.normWeight 1 3 = 2 / 3 := by
    rw [sixAgent_normWeight_pair (by decide) hN]; simp [sixAgentWeight]; norm_num
  have hw2 : sixAgentInfluenceGraph.normWeight 2 3 = 1 / 3 := by
    rw [sixAgent_normWeight_pair (by decide) (hN.trans (Finset.pair_comm 1 2))]
    simp [sixAgentWeight]; norm_num
  simp only [sixAgentIntergroupModel, intergroupBiasUpdate_apply, hN]
  rw [Finset.sum_pair (by decide), hw1, hw2]; ring

private lemma sixAgent_update_4 (x : OpinionState (Fin 6)) :
    (sixAgentIntergroupModel.update x 4 : ℝ) =
      (1 - intergroupBiasFactor 4 2 x) * (x 4 : ℝ) +
        intergroupBiasFactor 4 2 x * (x 2 : ℝ) := by
  have hN : sixAgentInfluenceGraph.inNeighbors 4 = {2} := by decide
  have hw2 : sixAgentInfluenceGraph.normWeight 2 4 = 1 := by
    rw [InfluenceGraph.normWeight_def, InfluenceGraph.totalInWeight_def, hN, Finset.sum_singleton]
    simp [sixAgentInfluenceGraph, sixAgentWeight]; norm_num
  simp only [sixAgentIntergroupModel, intergroupBiasUpdate_apply, hN, Finset.sum_singleton, hw2]
  ring

private lemma sixAgent_update_5 (x : OpinionState (Fin 6)) :
    (sixAgentIntergroupModel.update x 5 : ℝ) =
      (2 / 5 : ℝ) * ((1 - intergroupBiasFactor 5 3 x) * (x 5 : ℝ) +
          intergroupBiasFactor 5 3 x * (x 3 : ℝ)) +
        (3 / 5 : ℝ) * ((1 - intergroupBiasFactor 5 4 x) * (x 5 : ℝ) +
          intergroupBiasFactor 5 4 x * (x 4 : ℝ)) := by
  have hN : sixAgentInfluenceGraph.inNeighbors 5 = {3, 4} := by decide
  have hw3 : sixAgentInfluenceGraph.normWeight 3 5 = 2 / 5 := by
    rw [sixAgent_normWeight_pair (by decide) hN]; simp [sixAgentWeight]; norm_num
  have hw4 : sixAgentInfluenceGraph.normWeight 4 5 = 3 / 5 := by
    rw [sixAgent_normWeight_pair (by decide) (hN.trans (Finset.pair_comm 3 4))]
    simp [sixAgentWeight]; norm_num
  simp only [sixAgentIntergroupModel, intergroupBiasUpdate_apply, hN]
  rw [Finset.sum_pair (by decide), hw3, hw4]; ring

private lemma intergroupAssessment_eq_phi_of_le_of_mem {x y : ℝ}
    (hx0 : 0 ≤ x) (hx45 : x ≤ 0.45) (hy45 : 0.45 ≤ y) (hy55 : y ≤ 0.55) :
    intergroupAssessment x y = 1 - 5 * (y - 0.45) := by
  rw [intergroupAssessment_eq_clamp ⟨hx0, by linarith⟩ ⟨by linarith, by linarith⟩,
    min_eq_right (by linarith), max_eq_left (by linarith), min_eq_right hy55, max_eq_right hy45]
  ring

private lemma intergroupAssessment_eq_phi_symm {x y : ℝ}
    (hx45 : 0.45 ≤ x) (hx55 : x ≤ 0.55) (hy0 : 0 ≤ y) (hy45 : y ≤ 0.45) :
    intergroupAssessment x y = 1 - 5 * (x - 0.45) := by
  rw [intergroupAssessment_eq_clamp ⟨by linarith, by linarith⟩ ⟨hy0, by linarith⟩,
    min_eq_right hx55, max_eq_right hx45, min_eq_right (by linarith), max_eq_left (by linarith)]
  ring

private lemma intergroupAssessment_eq_one_of_le {x y : ℝ}
    (hx0 : 0 ≤ x) (hx45 : x ≤ 0.45) (hy0 : 0 ≤ y) (hy45 : y ≤ 0.45) :
    intergroupAssessment x y = 1 := by
  rw [intergroupAssessment_eq_clamp ⟨hx0, by linarith⟩ ⟨hy0, by linarith⟩,
    min_eq_right (by linarith), max_eq_left (by linarith),
    min_eq_right (by linarith), max_eq_left (by linarith)]
  norm_num

private lemma intergroupBiasFactor_symm {V : Type*} (i j : V) (x : OpinionState V) :
    intergroupBiasFactor j i x = intergroupBiasFactor i j x := by
  simp only [intergroupBiasFactor, intergroupAssessment_eq_clamp (x j).2 (x i).2,
    intergroupAssessment_eq_clamp (x i).2 (x j).2]
  ring

private lemma a_eq_one_of_Icc {xi xj li ui lj uj : ℝ}
    (hxi : xi ∈ Set.Icc li ui) (hxj : xj ∈ Set.Icc lj uj)
    (hside : 0 ≤ li ∧ ui ≤ 0.45 ∧ 0 ≤ lj ∧ uj ≤ 0.45 := by norm_num) :
    intergroupAssessment xi xj = 1 :=
  intergroupAssessment_eq_one_of_le (by linarith [hxi.1]) (by linarith [hxi.2])
    (by linarith [hxj.1]) (by linarith [hxj.2])

private lemma a_Icc_of_phi_le {xi xj li ui lj uj : ℝ}
    (hxi : xi ∈ Set.Icc li ui) (hxj : xj ∈ Set.Icc lj uj) (alo ahi : ℝ)
    (hside : 0 ≤ li ∧ ui ≤ 0.45 ∧ 0.45 ≤ lj ∧ uj ≤ 0.55 ∧
      alo ≤ 1 - 5 * (uj - 0.45) ∧ 1 - 5 * (lj - 0.45) ≤ ahi := by norm_num) :
    intergroupAssessment xi xj ∈ Set.Icc alo ahi := by
  rw [intergroupAssessment_eq_phi_of_le_of_mem (by linarith [hxi.1]) (by linarith [hxi.2])
    (by linarith [hxj.1]) (by linarith [hxj.2])]
  constructor <;> linarith [hxj.1, hxj.2]

private lemma a_Icc_of_phi_ge {xi xj li ui lj uj : ℝ}
    (hxi : xi ∈ Set.Icc li ui) (hxj : xj ∈ Set.Icc lj uj) (alo ahi : ℝ)
    (hside : 0.45 ≤ li ∧ ui ≤ 0.55 ∧ 0 ≤ lj ∧ uj ≤ 0.45 ∧
      alo ≤ 1 - 5 * (ui - 0.45) ∧ 1 - 5 * (li - 0.45) ≤ ahi := by norm_num) :
    intergroupAssessment xi xj ∈ Set.Icc alo ahi := by
  rw [intergroupAssessment_eq_phi_symm (by linarith [hxi.1]) (by linarith [hxi.2])
    (by linarith [hxj.1]) (by linarith [hxj.2])]
  constructor <;> linarith [hxi.1, hxi.2]

private lemma a_Icc_of_clamp_le {xi xj li ui lj uj : ℝ}
    (hxi : xi ∈ Set.Icc li ui) (hxj : xj ∈ Set.Icc lj uj) (alo ahi : ℝ)
    (hside : 0 ≤ li ∧ ui ≤ 0.45 ∧ 0 ≤ lj ∧ 0.45 ≤ uj ∧ uj ≤ 0.55 ∧
      alo ≤ 1 - 5 * (uj - 0.45) ∧ 1 ≤ ahi := by norm_num) :
    intergroupAssessment xi xj ∈ Set.Icc alo ahi := by
  rw [intergroupAssessment_eq_clamp ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
    ⟨by linarith [hxj.1], by linarith [hxj.2]⟩,
    min_eq_right (by linarith [hxi.2] : xi ≤ 0.55),
    max_eq_left (by linarith [hxi.2] : xi ≤ 0.45),
    min_eq_right (by linarith [hxj.2] : xj ≤ 0.55)]
  have hmax1 : max (0.45 : ℝ) xj - 0.5 ∈ Set.Icc (-0.05) (uj - 0.5) :=
    ⟨by linarith [le_max_left (0.45 : ℝ) xj], by linarith [max_le hside.2.2.2.1 hxj.2]⟩
  constructor <;> nlinarith [hmax1.1, hmax1.2]

private lemma a_Icc_of_clamp_ge {xi xj li ui lj uj : ℝ}
    (hxi : xi ∈ Set.Icc li ui) (hxj : xj ∈ Set.Icc lj uj) (alo ahi : ℝ)
    (hside : 0 ≤ li ∧ 0.45 ≤ ui ∧ ui ≤ 0.55 ∧ 0 ≤ lj ∧ uj ≤ 0.45 ∧
      alo ≤ 1 - 5 * (ui - 0.45) ∧ 1 ≤ ahi := by norm_num) :
    intergroupAssessment xi xj ∈ Set.Icc alo ahi := by
  have h := a_Icc_of_clamp_le hxj hxi alo ahi
    ⟨hside.2.2.2.1, hside.2.2.2.2.1, hside.1, hside.2.1, hside.2.2.1,
      hside.2.2.2.2.2.1, hside.2.2.2.2.2.2⟩
  rw [intergroupAssessment_eq_clamp ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
    ⟨by linarith [hxj.1], by linarith [hxj.2]⟩]
  rw [intergroupAssessment_eq_clamp ⟨by linarith [hxj.1], by linarith [hxj.2]⟩
    ⟨by linarith [hxi.1], by linarith [hxi.2]⟩] at h
  have hcomm : (100 : ℝ) * (max 0.45 (min 0.55 xi) - 0.5) * (max 0.45 (min 0.55 xj) - 0.5) + 0.75 =
      100 * (max 0.45 (min 0.55 xj) - 0.5) * (max 0.45 (min 0.55 xi) - 0.5) + 0.75 := by ring
  constructor <;> linarith [h.1, h.2]

private lemma a_Icc_of_clamp_mid {xi xj li ui lj uj : ℝ}
    (hxi : xi ∈ Set.Icc li ui) (hxj : xj ∈ Set.Icc lj uj) (alo ahi : ℝ)
    (hside : 0.45 ≤ li ∧ ui ≤ 0.5 ∧ 0.45 ≤ lj ∧ uj ≤ 0.5 ∧
      alo ≤ 100 * (ui - 0.5) * (uj - 0.5) + 0.75 ∧
      100 * (li - 0.5) * (lj - 0.5) + 0.75 ≤ ahi := by norm_num) :
    intergroupAssessment xi xj ∈ Set.Icc alo ahi := by
  rw [intergroupAssessment_eq_clamp ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
    ⟨by linarith [hxj.1], by linarith [hxj.2]⟩,
    min_eq_right (by linarith [hxi.2] : xi ≤ 0.55), max_eq_right (by linarith [hxi.1] : 0.45 ≤ xi),
    min_eq_right (by linarith [hxj.2] : xj ≤ 0.55), max_eq_right (by linarith [hxj.1] : 0.45 ≤ xj)]
  have h1 : 0 ≤ 0.5 - ui := by linarith
  have h2 : 0 ≤ 0.5 - uj := by linarith
  have h3 : 0.5 - ui ≤ 0.5 - xi := by linarith [hxi.2]
  have h4 : 0.5 - uj ≤ 0.5 - xj := by linarith [hxj.2]
  have h5 : 0.5 - xi ≤ 0.5 - li := by linarith [hxi.1]
  have h6 : 0.5 - xj ≤ 0.5 - lj := by linarith [hxj.1]
  have hmul_lo := mul_le_mul h3 h4 h2 (by linarith)
  have hmul_hi := mul_le_mul h5 h6 (by linarith) (by linarith)
  have heq1 : 100 * (xi - 0.5) * (xj - 0.5) = 100 * ((0.5 - xi) * (0.5 - xj)) := by ring
  have heq2 : 100 * (li - 0.5) * (lj - 0.5) = 100 * ((0.5 - li) * (0.5 - lj)) := by ring
  have heq3 : 100 * (ui - 0.5) * (uj - 0.5) = 100 * ((0.5 - ui) * (0.5 - uj)) := by ring
  rw [heq1]; rw [heq2] at hside; rw [heq3] at hside
  constructor <;> linarith

private lemma convex_edge_sharp_le {xi xj a li ui lj uj alo ahi : ℝ}
    (hxi : xi ∈ Set.Icc li ui) (hxj : xj ∈ Set.Icc lj uj) (ha : alo ≤ a ∧ a ≤ ahi)
    (hside : 0 ≤ alo ∧ ahi ≤ 1 ∧ li ≤ lj ∧ ui ≤ uj := by norm_num) :
    (1 - alo) * li + alo * lj ≤ (1 - a) * xi + a * xj ∧
      (1 - a) * xi + a * xj ≤ (1 - ahi) * ui + ahi * uj := by
  have ha_nonneg : 0 ≤ a := by linarith
  have h1a_nonneg : 0 ≤ 1 - a := by linarith
  have hlow1 : (1 - a) * li + a * lj ≤ (1 - a) * xi + a * xj := by nlinarith [hxi.1, hxj.1]
  have hlow2 : (1 - alo) * li + alo * lj ≤ (1 - a) * li + a * lj := by nlinarith [ha.1]
  have hhigh1 : (1 - a) * xi + a * xj ≤ (1 - a) * ui + a * uj := by nlinarith [hxi.2, hxj.2]
  have hhigh2 : (1 - a) * ui + a * uj ≤ (1 - ahi) * ui + ahi * uj := by nlinarith [ha.2]
  exact ⟨by linarith, by linarith⟩

private lemma convex_edge_sharp_ge {xi xj a li ui lj uj alo ahi : ℝ}
    (hxi : xi ∈ Set.Icc li ui) (hxj : xj ∈ Set.Icc lj uj) (ha : alo ≤ a ∧ a ≤ ahi)
    (hside : 0 ≤ alo ∧ ahi ≤ 1 ∧ lj ≤ li ∧ uj ≤ ui := by norm_num) :
    (1 - ahi) * li + ahi * lj ≤ (1 - a) * xi + a * xj ∧
      (1 - a) * xi + a * xj ≤ (1 - alo) * ui + alo * uj := by
  have ha_nonneg : 0 ≤ a := by linarith
  have h1a_nonneg : 0 ≤ 1 - a := by linarith
  have hlow1 : (1 - a) * li + a * lj ≤ (1 - a) * xi + a * xj := by nlinarith [hxi.1, hxj.1]
  have hlow2 : (1 - ahi) * li + ahi * lj ≤ (1 - a) * li + a * lj := by nlinarith [ha.2]
  have hhigh1 : (1 - a) * xi + a * xj ≤ (1 - a) * ui + a * uj := by nlinarith [hxi.2, hxj.2]
  have hhigh2 : (1 - a) * ui + a * uj ≤ (1 - alo) * ui + alo * uj := by nlinarith [ha.1]
  exact ⟨by linarith, by linarith⟩

private lemma edge_phi_upper_step {xi xj li ui lo hi : ℝ}
    (hxi : xi ∈ Set.Icc li ui) (hxj : xj ∈ Set.Icc (0.45 + lo) (0.45 + hi))
    (hside : 0.26 ≤ li ∧ ui ≤ 0.45 ∧ 0 < lo ∧ hi ≤ 0.01 := by norm_num) :
    let a := intergroupAssessment xi xj
    (1 - a) * xi + a * xj ∈
      Set.Icc (0.45 + lo * (1 - 5 * (0.45 - li) - 5 * hi))
        (0.45 + hi * (1 - 5 * (0.45 - ui) - 5 * lo)) := by
  intro a
  have ha : a = 1 - 5 * (xj - 0.45) :=
    intergroupAssessment_eq_phi_of_le_of_mem (by linarith [hxi.1]) (by linarith [hxi.2])
      (by linarith [hxj.1]) (by linarith [hxj.2])
  set ε := xj - 0.45
  have hε1 : lo ≤ ε := by simp only [ε]; linarith [hxj.1]
  have hε2 : ε ≤ hi := by simp only [ε]; linarith [hxj.2]
  rw [show (1 - a) * xi + a * xj = 0.45 + ε * (1 - 5 * (0.45 - xi) - 5 * ε) by
    rw [ha]; simp only [ε]; ring]
  have hε_nonneg : 0 ≤ ε := by linarith
  have hc_nonneg : 0 ≤ 1 - 5 * (0.45 - xi) - 5 * ε := by linarith [hxi.1]
  have hc1 : 1 - 5 * (0.45 - li) - 5 * hi ≤ 1 - 5 * (0.45 - xi) - 5 * ε := by linarith [hxi.1]
  have hc2 : 1 - 5 * (0.45 - xi) - 5 * ε ≤ 1 - 5 * (0.45 - ui) - 5 * lo := by linarith [hxi.2]
  constructor <;> nlinarith [hxi.1, hxi.2]

private lemma a_eval_clamp {x y : ℝ}
    (hside : 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 := by norm_num) :
    intergroupAssessment x y =
      100 * (max 0.45 (min 0.55 x) - 0.5) * (max 0.45 (min 0.55 y) - 0.5) + 0.75 :=
  intergroupAssessment_eq_clamp ⟨hside.1, hside.2.1⟩ ⟨hside.2.2.1, hside.2.2.2⟩

private lemma state_one_eq :
    (sixAgentIntergroupModel.state 1 0 : ℝ) = 29 / 64 ∧
    (sixAgentIntergroupModel.state 1 1 : ℝ) = 3 / 8 ∧
    (sixAgentIntergroupModel.state 1 2 : ℝ) = 141 / 1000 ∧
    (sixAgentIntergroupModel.state 1 3 : ℝ) = 367 / 750 ∧
    (sixAgentIntergroupModel.state 1 4 : ℝ) = 247 / 1000 ∧
    (sixAgentIntergroupModel.state 1 5 : ℝ) = 31 / 50 := by
  have hx1 :
      sixAgentIntergroupModel.state 1 = sixAgentIntergroupModel.update sixAgentInitState := rfl
  have hv0 : (sixAgentInitState 0 : ℝ) = 0 := by simp [sixAgentInitState, sixAgentInitVec]; norm_num
  have hv1 : (sixAgentInitState 1 : ℝ) = 0.75 := by simp [sixAgentInitState, sixAgentInitVec]
  have hv2 : (sixAgentInitState 2 : ℝ) = 0.1 := by simp [sixAgentInitState, sixAgentInitVec]
  have hv3 : (sixAgentInitState 3 : ℝ) = 0.48 := by simp [sixAgentInitState, sixAgentInitVec]
  have hv4 : (sixAgentInitState 4 : ℝ) = 0.52 := by simp [sixAgentInitState, sixAgentInitVec]
  have hv5 : (sixAgentInitState 5 : ℝ) = 1 := by simp [sixAgentInitState, sixAgentInitVec]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx1, sixAgent_update_0]; dsimp only [intergroupBiasFactor]
    rw [hv0, hv1, hv5, a_eval_clamp, a_eval_clamp]; norm_num
  · rw [hx1, sixAgent_update_1]; dsimp only [intergroupBiasFactor]
    rw [hv1, hv0, a_eval_clamp]; norm_num
  · rw [hx1, sixAgent_update_2]; dsimp only [intergroupBiasFactor]
    rw [hv2, hv0, hv3, a_eval_clamp, a_eval_clamp]; norm_num
  · rw [hx1, sixAgent_update_3]; dsimp only [intergroupBiasFactor]
    rw [hv3, hv1, hv2, a_eval_clamp, a_eval_clamp]; norm_num
  · rw [hx1, sixAgent_update_4]; dsimp only [intergroupBiasFactor]
    rw [hv4, hv2, a_eval_clamp]; norm_num
  · rw [hx1, sixAgent_update_5]; dsimp only [intergroupBiasFactor]
    rw [hv5, hv3, hv4, a_eval_clamp, a_eval_clamp]; norm_num

private lemma state_two_bounds :
    (sixAgentIntergroupModel.state 2 0 : ℝ) ∈ Set.Icc (0.478 : ℝ) 0.479 ∧
    (sixAgentIntergroupModel.state 2 1 : ℝ) ∈ Set.Icc (0.4515 : ℝ) 0.4525 ∧
    (sixAgentIntergroupModel.state 2 2 : ℝ) ∈ Set.Icc (0.439 : ℝ) 0.440 ∧
    (sixAgentIntergroupModel.state 2 3 : ℝ) ∈ Set.Icc (0.334 : ℝ) 0.335 ∧
    (sixAgentIntergroupModel.state 2 4 : ℝ) ∈ Set.Icc (0.141 : ℝ) 0.141 ∧
    (sixAgentIntergroupModel.state 2 5 : ℝ) ∈ Set.Icc (0.471 : ℝ) 0.472 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := state_one_eq
  have hx2 := sixAgentIntergroupModel.state_succ 1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx2, sixAgent_update_0]; dsimp only [intergroupBiasFactor]
    rw [h0, h1, h5, a_eval_clamp, a_eval_clamp]; constructor <;> norm_num
  · rw [hx2, sixAgent_update_1]; dsimp only [intergroupBiasFactor]
    rw [h1, h0, a_eval_clamp]; constructor <;> norm_num
  · rw [hx2, sixAgent_update_2]; dsimp only [intergroupBiasFactor]
    rw [h2, h0, h3, a_eval_clamp, a_eval_clamp]; constructor <;> norm_num
  · rw [hx2, sixAgent_update_3]; dsimp only [intergroupBiasFactor]
    rw [h3, h1, h2, a_eval_clamp, a_eval_clamp]; constructor <;> norm_num
  · rw [hx2, sixAgent_update_4]; dsimp only [intergroupBiasFactor]
    rw [h4, h2, a_eval_clamp]; constructor <;> norm_num
  · rw [hx2, sixAgent_update_5]; dsimp only [intergroupBiasFactor]
    rw [h5, h3, h4, a_eval_clamp, a_eval_clamp]; constructor <;> norm_num

private lemma state_three_bounds :
    (sixAgentIntergroupModel.state 3 0 : ℝ) ∈ Set.Icc (0.4651 : ℝ) 0.4706 ∧
    (sixAgentIntergroupModel.state 3 1 : ℝ) ∈ Set.Icc (0.4740 : ℝ) 0.4753 ∧
    (sixAgentIntergroupModel.state 3 2 : ℝ) ∈ Set.Icc (0.4261 : ℝ) 0.4275 ∧
    (sixAgentIntergroupModel.state 3 3 : ℝ) ∈ Set.Icc (0.4463 : ℝ) 0.4478 ∧
    (sixAgentIntergroupModel.state 3 4 : ℝ) ∈ Set.Icc (0.4389 : ℝ) 0.4401 ∧
    (sixAgentIntergroupModel.state 3 5 : ℝ) ∈ Set.Icc (0.2446 : ℝ) 0.2466 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := state_two_bounds
  have hx3 := sixAgentIntergroupModel.state_succ 2
  have ha01 := a_Icc_of_clamp_mid h0 h1 0.8497 0.8567
  have ha20 := a_Icc_of_phi_le h2 h0 0.855 0.86
  have ha23 := a_eq_one_of_Icc h2 h3
  have ha31 := a_Icc_of_phi_le h3 h1 0.9875 0.9925
  have ha32 := a_eq_one_of_Icc h3 h2
  have ha42 := a_eq_one_of_Icc h4 h2
  have ha53 := a_Icc_of_phi_ge h5 h3 0.89 0.895
  have ha54 := a_Icc_of_phi_ge h5 h4 0.89 0.895
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx3, sixAgent_update_0]; dsimp only [intergroupBiasFactor]
    have b1 := convex_edge_sharp_ge h0 h1 ha01
    have ha05 := intergroupBiasFactor_mem_Icc 0 5 (sixAgentIntergroupModel.state 2)
    dsimp only [intergroupBiasFactor] at ha05
    have h05_lo : (0.471 : ℝ) ≤ (1 - intergroupAssessment (sixAgentIntergroupModel.state 2 0 : ℝ)
        (sixAgentIntergroupModel.state 2 5 : ℝ)) * (sixAgentIntergroupModel.state 2 0 : ℝ) +
        intergroupAssessment (sixAgentIntergroupModel.state 2 0 : ℝ)
          (sixAgentIntergroupModel.state 2 5 : ℝ) * (sixAgentIntergroupModel.state 2 5 : ℝ) := by
      nlinarith [h0.1, h5.1, ha05.1, ha05.2]
    have h05_hi : (1 - intergroupAssessment (sixAgentIntergroupModel.state 2 0 : ℝ)
        (sixAgentIntergroupModel.state 2 5 : ℝ)) * (sixAgentIntergroupModel.state 2 0 : ℝ) +
        intergroupAssessment (sixAgentIntergroupModel.state 2 0 : ℝ)
          (sixAgentIntergroupModel.state 2 5 : ℝ) * (sixAgentIntergroupModel.state 2 5 : ℝ) ≤
        0.479 := by
      nlinarith [h0.2, h5.2, ha05.1, ha05.2]
    constructor <;> linarith [b1.1, b1.2]
  · rw [hx3, sixAgent_update_1, intergroupBiasFactor_symm]; dsimp only [intergroupBiasFactor]
    have b0 := convex_edge_sharp_le h1 h0 ha01
    constructor <;> linarith [b0.1, b0.2]
  · rw [hx3, sixAgent_update_2]; dsimp only [intergroupBiasFactor]; rw [ha23]
    have b0 := convex_edge_sharp_le h2 h0 ha20
    constructor <;> linarith [b0.1, b0.2, h3.1, h3.2]
  · rw [hx3, sixAgent_update_3]; dsimp only [intergroupBiasFactor]; rw [ha32]
    have b1 := convex_edge_sharp_le h3 h1 ha31
    constructor <;> linarith [b1.1, b1.2, h2.1, h2.2]
  · rw [hx3, sixAgent_update_4]; dsimp only [intergroupBiasFactor]; rw [ha42]
    constructor <;> linarith [h2.1, h2.2]
  · rw [hx3, sixAgent_update_5]; dsimp only [intergroupBiasFactor]
    have b3 := convex_edge_sharp_ge h5 h3 ha53
    have b4 := convex_edge_sharp_ge h5 h4 ha54
    constructor <;> linarith [b3.1, b3.2, b4.1, b4.2]

private lemma state_four_bounds :
    (sixAgentIntergroupModel.state 4 0 : ℝ) ∈ Set.Icc (0.3404 : ℝ) 0.3466 ∧
    (sixAgentIntergroupModel.state 4 1 : ℝ) ∈ Set.Icc (0.4665 : ℝ) 0.4719 ∧
    (sixAgentIntergroupModel.state 4 2 : ℝ) ∈ Set.Icc (0.4561 : ℝ) 0.4609 ∧
    (sixAgentIntergroupModel.state 4 3 : ℝ) ∈ Set.Icc (0.45565 : ℝ) 0.4572 ∧
    (sixAgentIntergroupModel.state 4 4 : ℝ) ∈ Set.Icc (0.4260 : ℝ) 0.4276 ∧
    (sixAgentIntergroupModel.state 4 5 : ℝ) ∈ Set.Icc (0.4418 : ℝ) 0.4433 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := state_three_bounds
  have hx4 := sixAgentIntergroupModel.state_succ 3
  have ha01 := a_Icc_of_clamp_mid h0 h1 0.8226 0.8408
  have ha05 := a_Icc_of_phi_ge h0 h5 0.897 0.9245
  have ha20 := a_Icc_of_phi_le h2 h0 0.897 0.9245
  have ha23 := a_eq_one_of_Icc h2 h3
  have ha31 := a_Icc_of_phi_le h3 h1 0.8735 0.88
  have ha32 := a_eq_one_of_Icc h3 h2
  have ha42 := a_eq_one_of_Icc h4 h2
  have ha53 := a_eq_one_of_Icc h5 h3
  have ha54 := a_eq_one_of_Icc h5 h4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx4, sixAgent_update_0]; dsimp only [intergroupBiasFactor]
    have b1 := convex_edge_sharp_le h0 h1 ha01; have b5 := convex_edge_sharp_ge h0 h5 ha05
    constructor <;> linarith [b1.1, b1.2, b5.1, b5.2]
  · rw [hx4, sixAgent_update_1, intergroupBiasFactor_symm]; dsimp only [intergroupBiasFactor]
    have b0 := convex_edge_sharp_ge h1 h0 ha01; constructor <;> linarith [b0.1, b0.2]
  · rw [hx4, sixAgent_update_2]; dsimp only [intergroupBiasFactor]; rw [ha23]
    have b0 := convex_edge_sharp_le h2 h0 ha20; constructor <;> linarith [b0.1, b0.2, h3.1, h3.2]
  · rw [hx4, sixAgent_update_3]; dsimp only [intergroupBiasFactor]; rw [ha32]
    have b1 := convex_edge_sharp_le h3 h1 ha31; constructor <;> linarith [b1.1, b1.2, h2.1, h2.2]
  · rw [hx4, sixAgent_update_4]; dsimp only [intergroupBiasFactor]; rw [ha42]
    constructor <;> linarith [h2.1, h2.2]
  · rw [hx4, sixAgent_update_5]; dsimp only [intergroupBiasFactor]; rw [ha53, ha54]
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

private lemma state_five_bounds :
    (sixAgentIntergroupModel.state 5 0 : ℝ) ∈ Set.Icc (0.4458 : ℝ) 0.4502 ∧
    (sixAgentIntergroupModel.state 5 1 : ℝ) ∈ Set.Icc (0.3508 : ℝ) 0.3604 ∧
    (sixAgentIntergroupModel.state 5 2 : ℝ) ∈ Set.Icc (0.3811 : ℝ) 0.3889 ∧
    (sixAgentIntergroupModel.state 5 3 : ℝ) ∈ Set.Icc (0.4618 : ℝ) 0.4680 ∧
    (sixAgentIntergroupModel.state 5 4 : ℝ) ∈ Set.Icc (0.4544 : ℝ) 0.4600 ∧
    (sixAgentIntergroupModel.state 5 5 : ℝ) ∈ Set.Icc (0.4376 : ℝ) 0.4393 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := state_four_bounds
  have hx5 := sixAgentIntergroupModel.state_succ 4
  have ha01 := a_Icc_of_phi_le h0 h1 0.8905 0.9175
  have ha05 := a_eq_one_of_Icc h0 h5
  have ha20 := a_Icc_of_phi_ge h2 h0 0.9455 0.9695
  have ha31 := a_Icc_of_clamp_mid h3 h1 0.8702 0.8986
  have ha42 := a_Icc_of_phi_le h4 h2 0.9455 0.9695
  have ha53 := a_Icc_of_phi_le h5 h3 0.964 0.97175
  have ha54 := a_eq_one_of_Icc h5 h4
  have ha23 := intergroupBiasFactor_mem_Icc 2 3 (sixAgentIntergroupModel.state 4)
  dsimp only [intergroupBiasFactor] at ha23
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx5, sixAgent_update_0]; dsimp only [intergroupBiasFactor]; rw [ha05]
    have b1 := convex_edge_sharp_le h0 h1 ha01; constructor <;> linarith [b1.1, b1.2, h5.1, h5.2]
  · rw [hx5, sixAgent_update_1, intergroupBiasFactor_symm]; dsimp only [intergroupBiasFactor]
    have b0 := convex_edge_sharp_ge h1 h0 ha01; constructor <;> linarith [b0.1, b0.2]
  · rw [hx5, sixAgent_update_2]; dsimp only [intergroupBiasFactor]
    have b0 := convex_edge_sharp_ge h2 h0 ha20
    have h23_lo : (0.45565 : ℝ) ≤ (1 - intergroupAssessment (sixAgentIntergroupModel.state 4 2 : ℝ)
        (sixAgentIntergroupModel.state 4 3 : ℝ)) * (sixAgentIntergroupModel.state 4 2 : ℝ) +
        intergroupAssessment (sixAgentIntergroupModel.state 4 2 : ℝ)
          (sixAgentIntergroupModel.state 4 3 : ℝ) * (sixAgentIntergroupModel.state 4 3 : ℝ) := by
      nlinarith [h2.1, h3.1, ha23.1, ha23.2]
    have h23_hi : (1 - intergroupAssessment (sixAgentIntergroupModel.state 4 2 : ℝ)
        (sixAgentIntergroupModel.state 4 3 : ℝ)) * (sixAgentIntergroupModel.state 4 2 : ℝ) +
        intergroupAssessment (sixAgentIntergroupModel.state 4 2 : ℝ)
          (sixAgentIntergroupModel.state 4 3 : ℝ) * (sixAgentIntergroupModel.state 4 3 : ℝ) ≤
        0.4609 := by
      nlinarith [h2.2, h3.2, ha23.1, ha23.2]
    constructor <;> linarith [b0.1, b0.2]
  · rw [hx5, sixAgent_update_3, intergroupBiasFactor_symm 2 3]; dsimp only [intergroupBiasFactor]
    have b1 := convex_edge_sharp_le h3 h1 ha31
    have h32_lo : (0.45565 : ℝ) ≤ (1 - intergroupAssessment (sixAgentIntergroupModel.state 4 2 : ℝ)
        (sixAgentIntergroupModel.state 4 3 : ℝ)) * (sixAgentIntergroupModel.state 4 3 : ℝ) +
        intergroupAssessment (sixAgentIntergroupModel.state 4 2 : ℝ)
          (sixAgentIntergroupModel.state 4 3 : ℝ) * (sixAgentIntergroupModel.state 4 2 : ℝ) := by
      nlinarith [h2.1, h3.1, ha23.1, ha23.2]
    have h32_hi : (1 - intergroupAssessment (sixAgentIntergroupModel.state 4 2 : ℝ)
        (sixAgentIntergroupModel.state 4 3 : ℝ)) * (sixAgentIntergroupModel.state 4 3 : ℝ) +
        intergroupAssessment (sixAgentIntergroupModel.state 4 2 : ℝ)
          (sixAgentIntergroupModel.state 4 3 : ℝ) * (sixAgentIntergroupModel.state 4 2 : ℝ) ≤
        0.4609 := by
      nlinarith [h2.2, h3.2, ha23.1, ha23.2]
    constructor <;> linarith [b1.1, b1.2]
  · rw [hx5, sixAgent_update_4]; dsimp only [intergroupBiasFactor]
    have b2 := convex_edge_sharp_le h4 h2 ha42; constructor <;> linarith [b2.1, b2.2]
  · rw [hx5, sixAgent_update_5]; dsimp only [intergroupBiasFactor]; rw [ha54]
    have b3 := convex_edge_sharp_le h5 h3 ha53; constructor <;> linarith [b3.1, b3.2, h4.1, h4.2]

private lemma state_six_bounds :
    (sixAgentIntergroupModel.state 6 0 : ℝ) ∈ Set.Icc (0.4049 : ℝ) 0.4098 ∧
    (sixAgentIntergroupModel.state 6 1 : ℝ) ∈ Set.Icc (0.4457 : ℝ) 0.4502 ∧
    (sixAgentIntergroupModel.state 6 2 : ℝ) ∈ Set.Icc (0.4486 : ℝ) 0.4546 ∧
    (sixAgentIntergroupModel.state 6 3 : ℝ) ∈ Set.Icc (0.3668 : ℝ) 0.3788 ∧
    (sixAgentIntergroupModel.state 6 4 : ℝ) ∈ Set.Icc (0.3826 : ℝ) 0.3926 ∧
    (sixAgentIntergroupModel.state 6 5 : ℝ) ∈ Set.Icc (0.4559 : ℝ) 0.4623 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := state_five_bounds
  have hx6 := sixAgentIntergroupModel.state_succ 5
  have ha01 := a_Icc_of_clamp_ge h0 h1 0.999 1
  have ha05 := a_Icc_of_clamp_ge h0 h5 0.999 1
  have ha10 := a_Icc_of_clamp_le h1 h0 0.999 1
  have ha20 := a_Icc_of_clamp_le h2 h0 0.999 1
  have ha23 := a_Icc_of_phi_le h2 h3 0.91 0.941
  have ha31 := a_Icc_of_phi_ge h3 h1 0.91 0.941
  have ha32 := a_Icc_of_phi_ge h3 h2 0.91 0.941
  have ha42 := a_Icc_of_phi_ge h4 h2 0.95 0.978
  have ha53 := a_Icc_of_phi_le h5 h3 0.91 0.941
  have ha54 := a_Icc_of_phi_le h5 h4 0.95 0.978
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx6, sixAgent_update_0]; dsimp only [intergroupBiasFactor]
    have b1 := convex_edge_sharp_ge h0 h1 ha01; have b5 := convex_edge_sharp_ge h0 h5 ha05
    constructor <;> linarith [b1.1, b1.2, b5.1, b5.2]
  · rw [hx6, sixAgent_update_1]; dsimp only [intergroupBiasFactor]
    have b0 := convex_edge_sharp_le h1 h0 ha10; constructor <;> linarith [b0.1, b0.2]
  · rw [hx6, sixAgent_update_2]; dsimp only [intergroupBiasFactor]
    have b0 := convex_edge_sharp_le h2 h0 ha20; have b3 := convex_edge_sharp_le h2 h3 ha23
    constructor <;> linarith [b0.1, b0.2, b3.1, b3.2]
  · rw [hx6, sixAgent_update_3]; dsimp only [intergroupBiasFactor]
    have b1 := convex_edge_sharp_ge h3 h1 ha31; have b2 := convex_edge_sharp_ge h3 h2 ha32
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  · rw [hx6, sixAgent_update_4]; dsimp only [intergroupBiasFactor]
    have b2 := convex_edge_sharp_ge h4 h2 ha42; constructor <;> linarith [b2.1, b2.2]
  · rw [hx6, sixAgent_update_5]; dsimp only [intergroupBiasFactor]
    have b3 := convex_edge_sharp_le h5 h3 ha53; have b4 := convex_edge_sharp_le h5 h4 ha54
    constructor <;> linarith [b3.1, b3.2, b4.1, b4.2]

private lemma state_seven_bounds :
    (sixAgentIntergroupModel.state 7 0 : ℝ) ∈ Set.Icc (0.45005 : ℝ) 0.4568 ∧
    (sixAgentIntergroupModel.state 7 1 : ℝ) ∈ Set.Icc (0.4048 : ℝ) 0.4099 ∧
    (sixAgentIntergroupModel.state 7 2 : ℝ) ∈ Set.Icc (0.3922 : ℝ) 0.4008 ∧
    (sixAgentIntergroupModel.state 7 3 : ℝ) ∈ Set.Icc (0.4459 : ℝ) 0.4517 ∧
    (sixAgentIntergroupModel.state 7 4 : ℝ) ∈ Set.Icc (0.4470 : ℝ) 0.4546 ∧
    (sixAgentIntergroupModel.state 7 5 : ℝ) ∈ Set.Icc (0.3786 : ℝ) 0.3918 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := state_six_bounds
  have hx7 := sixAgentIntergroupModel.state_succ 6
  have ha01 := a_Icc_of_clamp_le h0 h1 0.999 1
  have ha05 := a_Icc_of_phi_le h0 h5 0.9385 0.9705
  have ha10 := a_Icc_of_clamp_ge h1 h0 0.999 1
  have ha20 := a_Icc_of_clamp_ge h2 h0 0.977 1
  have ha23 := a_Icc_of_clamp_ge h2 h3 0.977 1
  have ha31 := a_Icc_of_clamp_le h3 h1 0.999 1
  have ha42 := a_Icc_of_clamp_le h4 h2 0.977 1
  have ha53 := a_Icc_of_phi_ge h5 h3 0.9385 0.9705
  have ha54 := a_Icc_of_phi_ge h5 h4 0.9385 0.9705
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx7, sixAgent_update_0]; dsimp only [intergroupBiasFactor]
    have b1 := convex_edge_sharp_le h0 h1 ha01; have b5 := convex_edge_sharp_le h0 h5 ha05
    constructor <;> linarith [b1.1, b1.2, b5.1, b5.2]
  · rw [hx7, sixAgent_update_1]; dsimp only [intergroupBiasFactor]
    have b0 := convex_edge_sharp_ge h1 h0 ha10; constructor <;> linarith [b0.1, b0.2]
  · rw [hx7, sixAgent_update_2]; dsimp only [intergroupBiasFactor]
    have b0 := convex_edge_sharp_ge h2 h0 ha20; have b3 := convex_edge_sharp_ge h2 h3 ha23
    constructor <;> linarith [b0.1, b0.2, b3.1, b3.2]
  · rw [hx7, sixAgent_update_3, intergroupBiasFactor_symm 2 3]; dsimp only [intergroupBiasFactor]
    have b1 := convex_edge_sharp_le h3 h1 ha31; have b2 := convex_edge_sharp_le h3 h2 ha23
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  · rw [hx7, sixAgent_update_4]; dsimp only [intergroupBiasFactor]
    have b2 := convex_edge_sharp_le h4 h2 ha42; constructor <;> linarith [b2.1, b2.2]
  · rw [hx7, sixAgent_update_5]; dsimp only [intergroupBiasFactor]
    have b3 := convex_edge_sharp_ge h5 h3 ha53; have b4 := convex_edge_sharp_ge h5 h4 ha54
    constructor <;> linarith [b3.1, b3.2, b4.1, b4.2]

private lemma state_eight_bounds :
    (sixAgentIntergroupModel.state 8 0 : ℝ) ∈ Set.Icc (0.3884 : ℝ) 0.4006 ∧
    (sixAgentIntergroupModel.state 8 1 : ℝ) ∈ Set.Icc (0.4500 : ℝ) 0.4555 ∧
    (sixAgentIntergroupModel.state 8 2 : ℝ) ∈ Set.Icc (0.4485 : ℝ) 0.4540 ∧
    (sixAgentIntergroupModel.state 8 3 : ℝ) ∈ Set.Icc (0.4005 : ℝ) 0.4073 ∧
    (sixAgentIntergroupModel.state 8 4 : ℝ) ∈ Set.Icc (0.3921 : ℝ) 0.4021 ∧
    (sixAgentIntergroupModel.state 8 5 : ℝ) ∈ Set.Icc (0.4453 : ℝ) 0.4535 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := state_seven_bounds
  have hx8 := sixAgentIntergroupModel.state_succ 7
  have ha01 := a_Icc_of_phi_ge h0 h1 0.966 0.9998
  have ha05 := a_Icc_of_phi_ge h0 h5 0.966 0.9998
  have ha23 := a_Icc_of_clamp_le h2 h3 0.9915 1
  have ha31 := a_Icc_of_clamp_ge h3 h1 0.9915 1
  have ha42 := a_Icc_of_clamp_ge h4 h2 0.977 1
  have ha53 := a_Icc_of_clamp_le h5 h3 0.9915 1
  have ha54 := a_Icc_of_clamp_le h5 h4 0.977 1
  have h0' :
      (sixAgentIntergroupModel.state 7 0 : ℝ) ∈ Set.Icc (0.45 + 0.00005) (0.45 + 0.0068) :=
    ⟨by linarith [h0.1], by linarith [h0.2]⟩
  have h10 := edge_phi_upper_step h1 h0'
  have h20 := edge_phi_upper_step h2 h0'
  simp only [Set.mem_Icc] at h10 h20
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx8, sixAgent_update_0]; dsimp only [intergroupBiasFactor]
    have b1 := convex_edge_sharp_ge h0 h1 ha01; have b5 := convex_edge_sharp_ge h0 h5 ha05
    constructor <;> linarith [b1.1, b1.2, b5.1, b5.2]
  · rw [hx8, sixAgent_update_1]; dsimp only [intergroupBiasFactor]
    constructor <;> linarith [h10.1, h10.2]
  · rw [hx8, sixAgent_update_2]; dsimp only [intergroupBiasFactor]
    have b3 := convex_edge_sharp_le h2 h3 ha23; constructor <;> linarith [h20.1, h20.2, b3.1, b3.2]
  · rw [hx8, sixAgent_update_3, intergroupBiasFactor_symm 2 3]; dsimp only [intergroupBiasFactor]
    have b1 := convex_edge_sharp_ge h3 h1 ha31; have b2 := convex_edge_sharp_ge h3 h2 ha23
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  · rw [hx8, sixAgent_update_4]; dsimp only [intergroupBiasFactor]
    have b2 := convex_edge_sharp_ge h4 h2 ha42; constructor <;> linarith [b2.1, b2.2]
  · rw [hx8, sixAgent_update_5]; dsimp only [intergroupBiasFactor]
    have b3 := convex_edge_sharp_le h5 h3 ha53; have b4 := convex_edge_sharp_le h5 h4 ha54
    constructor <;> linarith [b3.1, b3.2, b4.1, b4.2]

private def InAlternatingRegime (x : OpinionState (Fin 6)) (m δ : ℝ) : Prop :=
  0 < δ ∧ δ ≤ 0.005 ∧ 9 * m + 50 * δ ≤ 3.89785 ∧
    (∀ i : Fin 6, i = 0 ∨ i = 3 ∨ i = 4 → 0.373 ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ m) ∧
    (∀ j : Fin 6, j = 1 ∨ j = 2 ∨ j = 5 → 0.4331 ≤ (x j : ℝ) ∧ (x j : ℝ) ≤ 0.45 + δ)

private def InSwappedRegime (x : OpinionState (Fin 6)) (m δ : ℝ) : Prop :=
  0 < δ ∧ δ ≤ 0.005 ∧ 9 * m + 50 * δ ≤ 3.89785 ∧
    (∀ i : Fin 6, i = 0 ∨ i = 3 ∨ i = 4 → 0.4331 ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ 0.45 + δ) ∧
    (∀ j : Fin 6, j = 1 ∨ j = 2 ∨ j = 5 → 0.373 ≤ (x j : ℝ) ∧ (x j : ℝ) ≤ m)

private lemma state_nine_inSwappedRegime :
    InSwappedRegime (sixAgentIntergroupModel.state 9) 0.4051 0.0050 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := state_eight_bounds
  have hx9 := sixAgentIntergroupModel.state_succ 8
  have ha01 := a_Icc_of_phi_le h0 h1 0.9725 1
  have ha05 := a_Icc_of_clamp_le h0 h5 0.9825 1
  have ha10 := a_Icc_of_phi_ge h1 h0 0.9725 1
  have ha20 := a_Icc_of_clamp_ge h2 h0 0.98 1
  have ha23 := a_Icc_of_clamp_ge h2 h3 0.98 1
  have ha31 := a_Icc_of_phi_le h3 h1 0.9725 1
  have ha42 := a_Icc_of_clamp_le h4 h2 0.98 1
  have ha53 := a_Icc_of_clamp_ge h5 h3 0.9825 1
  have ha54 := a_Icc_of_clamp_ge h5 h4 0.9825 1
  have hs0 : (sixAgentIntergroupModel.state 9 0 : ℝ) ∈ Set.Icc (0.4331 : ℝ) (0.45 + 0.0050) := by
    rw [hx9, sixAgent_update_0]; dsimp only [intergroupBiasFactor]
    have b1 := convex_edge_sharp_le h0 h1 ha01
    have b5 := convex_edge_sharp_le h0 h5 ha05
    constructor <;> linarith [b1.1, b1.2, b5.1, b5.2]
  have hs3 : (sixAgentIntergroupModel.state 9 3 : ℝ) ∈ Set.Icc (0.4331 : ℝ) (0.45 + 0.0050) := by
    rw [hx9, sixAgent_update_3, intergroupBiasFactor_symm 2 3]
    dsimp only [intergroupBiasFactor]
    have b1 := convex_edge_sharp_le h3 h1 ha31
    have b2 := convex_edge_sharp_le h3 h2 ha23
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  have hs4 : (sixAgentIntergroupModel.state 9 4 : ℝ) ∈ Set.Icc (0.4331 : ℝ) (0.45 + 0.0050) := by
    rw [hx9, sixAgent_update_4]; dsimp only [intergroupBiasFactor]
    have b2 := convex_edge_sharp_le h4 h2 ha42
    constructor <;> linarith [b2.1, b2.2]
  have hs1 : (sixAgentIntergroupModel.state 9 1 : ℝ) ∈ Set.Icc (0.373 : ℝ) 0.4051 := by
    rw [hx9, sixAgent_update_1]; dsimp only [intergroupBiasFactor]
    have b0 := convex_edge_sharp_ge h1 h0 ha10
    constructor <;> linarith [b0.1, b0.2]
  have hs2 : (sixAgentIntergroupModel.state 9 2 : ℝ) ∈ Set.Icc (0.373 : ℝ) 0.4051 := by
    rw [hx9, sixAgent_update_2]; dsimp only [intergroupBiasFactor]
    have b0 := convex_edge_sharp_ge h2 h0 ha20
    have b3 := convex_edge_sharp_ge h2 h3 ha23
    constructor <;> linarith [b0.1, b0.2, b3.1, b3.2]
  have hs5 : (sixAgentIntergroupModel.state 9 5 : ℝ) ∈ Set.Icc (0.373 : ℝ) 0.4051 := by
    rw [hx9, sixAgent_update_5]; dsimp only [intergroupBiasFactor]
    have b3 := convex_edge_sharp_ge h5 h3 ha53
    have b4 := convex_edge_sharp_ge h5 h4 ha54
    constructor <;> linarith [b3.1, b3.2, b4.1, b4.2]
  exact ⟨by norm_num, by norm_num, by norm_num,
    fun i hi ↦ by rcases hi with rfl | rfl | rfl <;> assumption,
    fun j hj ↦ by rcases hj with rfl | rfl | rfl <;> assumption⟩

private lemma sixAgent_bipartite_step {x : OpinionState (Fin 6)} {lE uE lO uO lE' uE' lO' uO' : ℝ}
    (hE : ∀ i : Fin 6, i = 0 ∨ i = 3 ∨ i = 4 → (x i : ℝ) ∈ Set.Icc lE uE)
    (hO : ∀ j : Fin 6, j = 1 ∨ j = 2 ∨ j = 5 → (x j : ℝ) ∈ Set.Icc lO uO)
    (hEO : ∀ {xi xj : ℝ}, xi ∈ Set.Icc lE uE → xj ∈ Set.Icc lO uO →
      (1 - intergroupAssessment xi xj) * xi + intergroupAssessment xi xj * xj ∈ Set.Icc lE' uE')
    (hOE : ∀ {xi xj : ℝ}, xi ∈ Set.Icc lE uE → xj ∈ Set.Icc lO uO →
      (1 - intergroupAssessment xi xj) * xj + intergroupAssessment xi xj * xi ∈ Set.Icc lO' uO') :
    (∀ i : Fin 6, i = 0 ∨ i = 3 ∨ i = 4 →
      (sixAgentIntergroupModel.update x i : ℝ) ∈ Set.Icc lE' uE') ∧
    (∀ j : Fin 6, j = 1 ∨ j = 2 ∨ j = 5 →
      (sixAgentIntergroupModel.update x j : ℝ) ∈ Set.Icc lO' uO') := by
  have h0 := hE 0 (Or.inl rfl)
  have h3 := hE 3 (Or.inr (Or.inl rfl))
  have h4 := hE 4 (Or.inr (Or.inr rfl))
  have h1 := hO 1 (Or.inl rfl)
  have h2 := hO 2 (Or.inr (Or.inl rfl))
  have h5 := hO 5 (Or.inr (Or.inr rfl))
  refine ⟨?_, ?_⟩
  · intro i hi
    rcases hi with rfl | rfl | rfl
    · rw [sixAgent_update_0]; dsimp only [intergroupBiasFactor]
      have b1 := hEO h0 h1
      have b5 := hEO h0 h5
      constructor <;> linarith [b1.1, b1.2, b5.1, b5.2]
    · rw [sixAgent_update_3]; dsimp only [intergroupBiasFactor]
      have b1 := hEO h3 h1
      have b2 := hEO h3 h2
      constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
    · rw [sixAgent_update_4]; dsimp only [intergroupBiasFactor]
      exact hEO h4 h2
  · intro j hj
    rcases hj with rfl | rfl | rfl
    · rw [sixAgent_update_1, intergroupBiasFactor_symm 0 1]
      dsimp only [intergroupBiasFactor]
      exact hOE h0 h1
    · rw [sixAgent_update_2, intergroupBiasFactor_symm 0 2, intergroupBiasFactor_symm 3 2]
      dsimp only [intergroupBiasFactor]
      have b0 := hOE h0 h2
      have b3 := hOE h3 h2
      constructor <;> linarith [b0.1, b0.2, b3.1, b3.2]
    · rw [sixAgent_update_5, intergroupBiasFactor_symm 3 5, intergroupBiasFactor_symm 4 5]
      dsimp only [intergroupBiasFactor]
      have b3 := hOE h3 h5
      have b4 := hOE h4 h5
      constructor <;> linarith [b3.1, b3.2, b4.1, b4.2]

private lemma intergroupAssessment_symm {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    intergroupAssessment y x = intergroupAssessment x y := by
  rw [intergroupAssessment_eq_clamp hy hx, intergroupAssessment_eq_clamp hx hy]
  ring

private lemma alternating_edge_step {xi xj m δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 0.005) (hmδ : 9 * m + 50 * δ ≤ 3.89785)
    (hxi : xi ∈ Set.Icc (0.373 : ℝ) m) (hxj : xj ∈ Set.Icc (0.4331 : ℝ) (0.45 + δ)) :
    let a := intergroupAssessment xi xj
    ((1 - a) * xi + a * xj ∈ Set.Icc (0.4331 : ℝ) (0.45 + (92 / 100 : ℝ) * δ)) ∧
    ((1 - a) * xj + a * xi ∈ Set.Icc (0.373 : ℝ) (m + (41 / 100 : ℝ) * δ)) := by
  intro a
  have hm4331 : m ≤ 0.4331 := by linarith
  by_cases hxj45 : xj ≤ 0.45
  · have ha : a = 1 :=
      intergroupAssessment_eq_one_of_le (by linarith [hxi.1]) (by linarith [hxi.2])
        (by linarith [hxj.1]) hxj45
    rw [ha]
    exact ⟨⟨by linarith [hxj.1], by linarith⟩, ⟨by linarith [hxi.1], by linarith [hxi.2]⟩⟩
  · push Not at hxj45
    have ha : a = 1 - 5 * (xj - 0.45) :=
      intergroupAssessment_eq_phi_of_le_of_mem
        (by linarith [hxi.1]) (by linarith [hxi.2]) (by linarith) (by linarith [hxj.2])
    set ε := xj - 0.45
    have hε0 : 0 < ε := by simp only [ε]; linarith
    have hεδ : ε ≤ δ := by simp only [ε]; linarith [hxj.2]
    have hid_i : (1 - a) * xi + a * xj = 0.45 + ε * (1 - 5 * (0.45 - xi) - 5 * ε) := by
      rw [ha]; simp only [ε]; ring
    have hid_j : (1 - a) * xj + a * xi = xi + 5 * ε * (xj - xi) := by
      rw [ha]; simp only [ε]; ring
    refine ⟨⟨by rw [hid_i]; nlinarith [hxi.1], by rw [hid_i]; nlinarith [hxi.2]⟩,
      ⟨by rw [hid_j]; nlinarith [hxi.1, hxi.2, hxj.1],
       by rw [hid_j]; nlinarith [hxi.1, hxi.2, hxj.2]⟩⟩

private lemma alternating_to_swapped {x : OpinionState (Fin 6)} {m δ : ℝ}
    (hx : InAlternatingRegime x m δ) :
    InSwappedRegime (sixAgentIntergroupModel.update x)
      (m + (41 / 100 : ℝ) * δ) ((92 / 100 : ℝ) * δ) := by
  obtain ⟨hδ0, hδ1, hmδ, hE, hO⟩ := hx
  obtain ⟨hE', hO'⟩ := sixAgent_bipartite_step hE hO
    (fun hxi hxj ↦ (alternating_edge_step hδ0 hδ1 hmδ hxi hxj).1)
    (fun hxi hxj ↦ (alternating_edge_step hδ0 hδ1 hmδ hxi hxj).2)
  exact ⟨by linarith, by linarith, by linarith, hE', hO'⟩

private lemma swapped_to_alternating {x : OpinionState (Fin 6)} {m δ : ℝ}
    (hx : InSwappedRegime x m δ) :
    InAlternatingRegime (sixAgentIntergroupModel.update x)
      (m + (41 / 100 : ℝ) * δ) ((92 / 100 : ℝ) * δ) := by
  obtain ⟨hδ0, hδ1, hmδ, hE, hO⟩ := hx
  have hm0 : 0.373 ≤ m := le_trans (hO 1 (Or.inl rfl)).1 (hO 1 (Or.inl rfl)).2
  obtain ⟨hE', hO'⟩ := sixAgent_bipartite_step hE hO
    (fun hxi hxj ↦ by
      have h := (alternating_edge_step hδ0 hδ1 hmδ hxj hxi).2
      rwa [intergroupAssessment_symm
        ⟨by linarith [hxi.1], by linarith [hδ1, hxi.2]⟩
        ⟨by linarith [hxj.1], by linarith [hδ0, hmδ, hm0, hxj.2]⟩] at h)
    (fun hxi hxj ↦ by
      have h := (alternating_edge_step hδ0 hδ1 hmδ hxj hxi).1
      rwa [intergroupAssessment_symm
        ⟨by linarith [hxi.1], by linarith [hδ1, hxi.2]⟩
        ⟨by linarith [hxj.1], by linarith [hδ0, hmδ, hm0, hxj.2]⟩] at h)
  exact ⟨by linarith, by linarith, by linarith, hE', hO'⟩

private lemma sixAgent_oscillation (k : ℕ) :
    ∃ m δ : ℝ, InSwappedRegime (sixAgentIntergroupModel.state (9 + 2 * k)) m δ ∧
      InAlternatingRegime (sixAgentIntergroupModel.state (9 + 2 * k + 1))
        (m + (41 / 100 : ℝ) * δ) ((92 / 100 : ℝ) * δ) := by
  induction k with
  | zero =>
    refine ⟨_, _, state_nine_inSwappedRegime, ?_⟩
    have ht : 9 + 2 * 0 + 1 = (9 + 2 * 0) + 1 := by omega
    rw [ht, sixAgentIntergroupModel.state_succ]
    exact swapped_to_alternating state_nine_inSwappedRegime
  | succ k ih =>
    obtain ⟨m, δ, hSwap, hAlt⟩ := ih
    have hSwap' : InSwappedRegime (sixAgentIntergroupModel.state (9 + 2 * (k + 1)))
        ((m + (41 / 100 : ℝ) * δ) + (41 / 100 : ℝ) * ((92 / 100 : ℝ) * δ))
        ((92 / 100 : ℝ) * ((92 / 100 : ℝ) * δ)) := by
      have ht : 9 + 2 * (k + 1) = (9 + 2 * k + 1) + 1 := by omega
      rw [ht, sixAgentIntergroupModel.state_succ]
      exact alternating_to_swapped hAlt
    refine ⟨_, _, hSwap', ?_⟩
    have ht : 9 + 2 * (k + 1) + 1 = (9 + 2 * (k + 1)) + 1 := by omega
    rw [ht, sixAgentIntergroupModel.state_succ]
    exact swapped_to_alternating hSwap'

/-- On the bipartite six-agent graph of Figure `fig.inter.graph` without self-loops,
`sixAgentIntergroupModel` does not converge to consensus: from `t = 9` onward, agent `0`'s
opinion alternates forever between `≥ 0.4331` at odd times `9 + 2k` and `≤ 0.433095` at even
times `10 + 2k`. -/
theorem sixAgentIntergroupModel_not_convergesToConsensus :
    ¬ sixAgentIntergroupModel.ConvergesToConsensus Set.univ := by
  rintro ⟨v, hv⟩
  have hlim := hv 0 (Set.mem_univ 0)
  have hodd :
      Tendsto (fun k ↦ (sixAgentIntergroupModel.state (9 + 2 * k) 0 : ℝ)) atTop (𝓝 v) :=
    hlim.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  have heven :
      Tendsto (fun k ↦ (sixAgentIntergroupModel.state (9 + 2 * k + 1) 0 : ℝ)) atTop (𝓝 v) :=
    hlim.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  have hv_ge : 0.4331 ≤ v := ge_of_tendsto' hodd fun k ↦ by
    obtain ⟨m, δ, ⟨_, _, _, hE, _⟩, _⟩ := sixAgent_oscillation k
    exact (hE 0 (Or.inl rfl)).1
  have hv_le : v ≤ 0.433095 := le_of_tendsto' heven fun k ↦ by
    obtain ⟨m, δ, _, ⟨_, _, hmδ, hE, _⟩⟩ := sixAgent_oscillation k
    linarith [(hE 0 (Or.inl rfl)).2]
  linarith

end Papers.arxiv_2409_10809
