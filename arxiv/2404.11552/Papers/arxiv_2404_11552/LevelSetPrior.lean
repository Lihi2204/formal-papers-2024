module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Abhishek, Thilo Strauss, Taufiquar
   Khan, "Simultaneous Estimation of Piecewise Constant Coefficients in Elliptic PDEs via
   Bayesian Level-Set Methods", arXiv:2404.11552 (v2), https://arxiv.org/abs/2404.11552.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11552.EllipticForward
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.MeasureTheory.Measure.Prod

/-!
# Level-Set Parametrization, Continuity in Measure, and Product Prior

This module formalizes Section 4 of the paper: the piecewise-constant level-set parametrization
of diffusive and absorptive coefficients $a(x) = H_1(u_1)(x)$ and $b(x) = H_2(u_2)(x)$ via
strictly ordered thresholds $c_0 < c_1 < \dots < c_M$ and positive region values, the
measurability and uniform strict positivity/boundedness of $H_l(u)$, the continuity-in-measure
theorem (Proposition 2, cited from Iglesias–Lu–Stuart 2016, Proposition 3.5) whenever the
level-set boundaries have zero Lebesgue measure, and the product prior measure
$\mu^0 = \mu_1^0 \times \mu_2^0$ on $C(\overline{\Omega}) \times C(\overline{\Omega})$.

## Main declarations

* `Papers.«arxiv-2404.11552».LevelSetSpec`: strictly increasing threshold sequence
  $c_0 < c_1 < \dots < c_M$ paired with strictly positive region values.
* `Papers.«arxiv-2404.11552».levelSetRegion`, `Papers.«arxiv-2404.11552».levelSetThresholdSet`:
  level-set subdomains $\Omega_i = \{x \in \Omega : c_{i-1} \le u(x) < c_i\}$ and boundary
  level sets $L_j = \{x \in \Omega : u(x) = c_j\}$.
* `Papers.«arxiv-2404.11552».levelSetMap`: piecewise-constant level-set coefficient operator
  $H : C(\overline{\Omega}) \to (\mathbb{R} \times E \to \mathbb{R})$ with uniform strict
  positive lower and upper bounds (`levelSetLowerBound`, `levelSetUpperBound`).
* `Papers.«arxiv-2404.11552».proposition_4_1`: if $u_n \to u$ uniformly on $\overline{\Omega}$
  and every level set $L_j$ of $u$ has zero Lebesgue measure in $\Omega$, then $H(u_n) \to H(u)$
  in measure on $\Omega$ (Proposition 2).
* `Papers.«arxiv-2404.11552».jointPrior`, `Papers.«arxiv-2404.11552».ae_jointPrior_levelSetNull`:
  product prior measure $\mu^0 = \mu_1^0 \times \mu_2^0$ and almost-sure simultaneous zero
  Lebesgue measure of level-set boundaries under $\mu^0$.

## Source correspondence

* `interacttfssample.tex`:
  Section 4 (Eqs. `(4.1)`–`(4.8)`), Proposition 2.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_11552

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

noncomputable section

section LevelSetDefinitions

/-- Specification of an $M$-region piecewise-constant level-set parametrization: strictly
increasing thresholds $c_0 < c_1 < \dots < c_M$ and strictly positive region values. -/
structure LevelSetSpec (M : ℕ) where
  /-- Strictly increasing level-set thresholds $c_0 < c_1 < \dots < c_M$. -/
  thresholds : Fin (M + 1) → ℝ
  /-- Strict monotonicity of the thresholds. -/
  strictMono_thresholds : StrictMono thresholds
  /-- Strictly positive constant values assigned to each level-set region. -/
  values : Fin M → ℝ
  /-- Positivity of each region value. -/
  values_pos : ∀ i : Fin M, 0 < values i

/-- Minimum region value of a nonempty level-set specification (`0 < M`). -/
def LevelSetSpec.minValue {M : ℕ} (S : LevelSetSpec M) (hM : 0 < M) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)) S.values

/-- Maximum region value of a nonempty level-set specification (`0 < M`). -/
def LevelSetSpec.maxValue {M : ℕ} (S : LevelSetSpec M) (hM : 0 < M) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)) S.values

/-- Strict positivity of `LevelSetSpec.minValue` when `0 < M`. -/
theorem LevelSetSpec.minValue_pos {M : ℕ} (S : LevelSetSpec M) (hM : 0 < M) :
    0 < S.minValue hM := by
  rw [LevelSetSpec.minValue, Finset.lt_inf'_iff]
  exact fun i _ ↦ S.values_pos i

/-- Strict positivity of `LevelSetSpec.maxValue` when `0 < M`. -/
theorem LevelSetSpec.maxValue_pos {M : ℕ} (S : LevelSetSpec M) (hM : 0 < M) :
    0 < S.maxValue hM := by
  let i₀ : Fin M := ⟨0, hM⟩
  have hle : S.values i₀ ≤ S.maxValue hM :=
    Finset.le_sup' S.values (Finset.mem_univ i₀)
  exact lt_of_lt_of_le (S.values_pos i₀) hle

/-- Every region value is bounded below by `LevelSetSpec.minValue`. -/
theorem LevelSetSpec.minValue_le {M : ℕ} (S : LevelSetSpec M) (hM : 0 < M) (i : Fin M) :
    S.minValue hM ≤ S.values i :=
  Finset.inf'_le S.values (Finset.mem_univ i)

/-- Every region value is bounded above by `LevelSetSpec.maxValue`. -/
theorem LevelSetSpec.le_maxValue {M : ℕ} (S : LevelSetSpec M) (hM : 0 < M) (i : Fin M) :
    S.values i ≤ S.maxValue hM :=
  Finset.le_sup' S.values (Finset.mem_univ i)

/-- Uniform lower bound for `levelSetMap` on $\Omega$ given a positive background value `bgVal`. -/
def levelSetLowerBound {M : ℕ} (S : LevelSetSpec M) (bgVal : ℝ) : ℝ :=
  if hM : 0 < M then min bgVal (S.minValue hM) else bgVal

/-- Unfolding equation for `levelSetLowerBound`. -/
theorem levelSetLowerBound_def {M : ℕ} (S : LevelSetSpec M) (bgVal : ℝ) :
    levelSetLowerBound S bgVal = if hM : 0 < M then min bgVal (S.minValue hM) else bgVal := by
  rfl

/-- Uniform upper bound for `levelSetMap` on $\Omega$ given a positive background value `bgVal`. -/
def levelSetUpperBound {M : ℕ} (S : LevelSetSpec M) (bgVal : ℝ) : ℝ :=
  if hM : 0 < M then max bgVal (S.maxValue hM) else bgVal

/-- Unfolding equation for `levelSetUpperBound`. -/
theorem levelSetUpperBound_def {M : ℕ} (S : LevelSetSpec M) (bgVal : ℝ) :
    levelSetUpperBound S bgVal = if hM : 0 < M then max bgVal (S.maxValue hM) else bgVal := by
  rfl

/-- Strict positivity of `levelSetLowerBound` when `0 < bgVal`. -/
theorem levelSetLowerBound_pos {M : ℕ} (S : LevelSetSpec M) {bgVal : ℝ} (hbg : 0 < bgVal) :
    0 < levelSetLowerBound S bgVal := by
  rw [levelSetLowerBound_def]
  split_ifs with hM
  · exact lt_min hbg (S.minValue_pos hM)
  · exact hbg

/-- Strict positivity of `levelSetUpperBound` when `0 < bgVal`. -/
theorem levelSetUpperBound_pos {M : ℕ} (S : LevelSetSpec M) {bgVal : ℝ} (hbg : 0 < bgVal) :
    0 < levelSetUpperBound S bgVal := by
  rw [levelSetUpperBound_def]
  split_ifs with hM
  · exact lt_max_of_lt_left hbg
  · exact hbg

/-- `levelSetLowerBound` is bounded above by `bgVal`. -/
theorem levelSetLowerBound_le_bgVal {M : ℕ} (S : LevelSetSpec M) (bgVal : ℝ) :
    levelSetLowerBound S bgVal ≤ bgVal := by
  rw [levelSetLowerBound_def]
  split_ifs with hM
  · exact min_le_left _ _
  · exact le_rfl

/-- `levelSetLowerBound` is bounded above by every region value `S.values i`. -/
theorem levelSetLowerBound_le_values {M : ℕ} (S : LevelSetSpec M) (bgVal : ℝ) (i : Fin M) :
    levelSetLowerBound S bgVal ≤ S.values i := by
  have hM : 0 < M := Fin.pos i
  rw [levelSetLowerBound_def]
  split_ifs
  exact (min_le_right _ _).trans (S.minValue_le hM i)

/-- `bgVal` is bounded above by `levelSetUpperBound`. -/
theorem bgVal_le_levelSetUpperBound {M : ℕ} (S : LevelSetSpec M) (bgVal : ℝ) :
    bgVal ≤ levelSetUpperBound S bgVal := by
  rw [levelSetUpperBound_def]
  split_ifs with hM
  · exact le_max_left _ _
  · exact le_rfl

/-- Every region value `S.values i` is bounded above by `levelSetUpperBound`. -/
theorem values_le_levelSetUpperBound {M : ℕ} (S : LevelSetSpec M) (bgVal : ℝ) (i : Fin M) :
    S.values i ≤ levelSetUpperBound S bgVal := by
  have hM : 0 < M := Fin.pos i
  rw [levelSetUpperBound_def]
  split_ifs
  exact (S.le_maxValue hM i).trans (le_max_right _ _)

/-- `levelSetLowerBound` is bounded above by `levelSetUpperBound`. -/
theorem levelSetLowerBound_le_upperBound {M : ℕ} (S : LevelSetSpec M) (bgVal : ℝ) :
    levelSetLowerBound S bgVal ≤ levelSetUpperBound S bgVal :=
  (levelSetLowerBound_le_bgVal S bgVal).trans (bgVal_le_levelSetUpperBound S bgVal)

end LevelSetDefinitions

section RegionsAndThresholds

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- The $i$-th level-set region $\{x \in \Omega : c_i \le u(x) < c_{i+1}\}$ of Eqs. (4.2)–(4.3). -/
def levelSetRegion {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    (u : C(closure (D.omega : Set (Amb E)), ℝ)) (i : Fin M) : Set (Amb E) :=
  {x : Amb E | ∃ hx : x ∈ (D.omega : Set (Amb E)),
    S.thresholds i.castSucc ≤ u ⟨x, subset_closure hx⟩ ∧
    u ⟨x, subset_closure hx⟩ < S.thresholds i.succ}

/-- Unfolding equation for `levelSetRegion`. -/
theorem levelSetRegion_def {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    (u : C(closure (D.omega : Set (Amb E)), ℝ)) (i : Fin M) :
    levelSetRegion D S u i =
      {x : Amb E | ∃ hx : x ∈ (D.omega : Set (Amb E)),
        S.thresholds i.castSucc ≤ u ⟨x, subset_closure hx⟩ ∧
        u ⟨x, subset_closure hx⟩ < S.thresholds i.succ} := by
  rfl

/-- Membership characterization for `levelSetRegion`. -/
@[simp]
theorem mem_levelSetRegion_iff {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    (u : C(closure (D.omega : Set (Amb E)), ℝ)) (i : Fin M) (x : Amb E) :
    x ∈ levelSetRegion D S u i ↔
      ∃ hx : x ∈ (D.omega : Set (Amb E)),
        S.thresholds i.castSucc ≤ u ⟨x, subset_closure hx⟩ ∧
        u ⟨x, subset_closure hx⟩ < S.thresholds i.succ := by
  rw [levelSetRegion_def]
  rfl

/-- Each level-set region is a subset of $\Omega$. -/
theorem levelSetRegion_subset_omega {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    (u : C(closure (D.omega : Set (Amb E)), ℝ)) (i : Fin M) :
    levelSetRegion D S u i ⊆ (D.omega : Set (Amb E)) := by
  intro x hx
  exact ((mem_levelSetRegion_iff D S u i x).mp hx).1

/-- The $j$-th threshold level set $\{x \in \Omega : u(x) = c_j\}$ of Eqs. (4.4). -/
def levelSetThresholdSet {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    (u : C(closure (D.omega : Set (Amb E)), ℝ)) (j : Fin (M + 1)) : Set (Amb E) :=
  {x : Amb E | ∃ hx : x ∈ (D.omega : Set (Amb E)),
    u ⟨x, subset_closure hx⟩ = S.thresholds j}

/-- Unfolding equation for `levelSetThresholdSet`. -/
theorem levelSetThresholdSet_def {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    (u : C(closure (D.omega : Set (Amb E)), ℝ)) (j : Fin (M + 1)) :
    levelSetThresholdSet D S u j =
      {x : Amb E | ∃ hx : x ∈ (D.omega : Set (Amb E)),
        u ⟨x, subset_closure hx⟩ = S.thresholds j} := by
  rfl

/-- Membership characterization for `levelSetThresholdSet`. -/
@[simp]
theorem mem_levelSetThresholdSet_iff {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    (u : C(closure (D.omega : Set (Amb E)), ℝ)) (j : Fin (M + 1)) (x : Amb E) :
    x ∈ levelSetThresholdSet D S u j ↔
      ∃ hx : x ∈ (D.omega : Set (Amb E)),
        u ⟨x, subset_closure hx⟩ = S.thresholds j := by
  rw [levelSetThresholdSet_def]
  rfl

/-- Each threshold level set is a subset of $\Omega$. -/
theorem levelSetThresholdSet_subset_omega {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    (u : C(closure (D.omega : Set (Amb E)), ℝ)) (j : Fin (M + 1)) :
    levelSetThresholdSet D S u j ⊆ (D.omega : Set (Amb E)) := by
  intro x hx
  exact ((mem_levelSetThresholdSet_iff D S u j x).mp hx).1

/-- Each level-set region `levelSetRegion D S u i` is Borel measurable. -/
theorem measurableSet_levelSetRegion {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    (u : C(closure (D.omega : Set (Amb E)), ℝ)) (i : Fin M) :
    MeasurableSet (levelSetRegion D S u i) := by
  have hsub : MeasurableSet
      (u ⁻¹' Ico (S.thresholds i.castSucc) (S.thresholds i.succ)) :=
    u.continuous.measurable measurableSet_Ico
  have himg : MeasurableSet
      (Subtype.val '' (u ⁻¹' Ico (S.thresholds i.castSucc) (S.thresholds i.succ))) :=
    isClosed_closure.measurableSet.subtype_image hsub
  have heq : levelSetRegion D S u i =
      (D.omega : Set (Amb E)) ∩
        (Subtype.val '' (u ⁻¹' Ico (S.thresholds i.castSucc) (S.thresholds i.succ))) := by
    ext x
    simp only [mem_levelSetRegion_iff, mem_inter_iff, mem_image, mem_preimage, mem_Ico,
      Subtype.exists, exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨hx, hlo, hhi⟩
      exact ⟨hx, subset_closure hx, hlo, hhi⟩
    · rintro ⟨hx, _, hlo, hhi⟩
      exact ⟨hx, hlo, hhi⟩
  rw [heq]
  exact D.omega.isOpen.measurableSet.inter himg

/-- Each threshold level set `levelSetThresholdSet D S u j` is Borel measurable. -/
theorem measurableSet_levelSetThresholdSet {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    (u : C(closure (D.omega : Set (Amb E)), ℝ)) (j : Fin (M + 1)) :
    MeasurableSet (levelSetThresholdSet D S u j) := by
  have hsub : MeasurableSet (u ⁻¹' {S.thresholds j}) :=
    u.continuous.measurable (measurableSet_singleton _)
  have himg : MeasurableSet (Subtype.val '' (u ⁻¹' {S.thresholds j})) :=
    isClosed_closure.measurableSet.subtype_image hsub
  have heq : levelSetThresholdSet D S u j =
      (D.omega : Set (Amb E)) ∩ (Subtype.val '' (u ⁻¹' {S.thresholds j})) := by
    ext x
    simp only [mem_levelSetThresholdSet_iff, mem_inter_iff, mem_image, mem_preimage,
      mem_singleton_iff, Subtype.exists, exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨hx, hval⟩
      exact ⟨hx, subset_closure hx, hval⟩
    · rintro ⟨hx, _, hval⟩
      exact ⟨hx, hval⟩
  rw [heq]
  exact D.omega.isOpen.measurableSet.inter himg

/-- Distinct level-set regions $\Omega_i$ and $\Omega_k$ ($i \neq k$) are disjoint. -/
theorem pairwise_disjoint_levelSetRegion {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    (u : C(closure (D.omega : Set (Amb E)), ℝ)) :
    Pairwise fun i k ↦ Disjoint (levelSetRegion D S u i) (levelSetRegion D S u k) := by
  intro i k hik
  rw [Set.disjoint_left]
  intro x hxi hxk
  obtain ⟨_, _, hhi_i⟩ := (mem_levelSetRegion_iff D S u i x).mp hxi
  obtain ⟨_, hlo_k, _⟩ := (mem_levelSetRegion_iff D S u k x).mp hxk
  rcases lt_or_gt_of_ne hik with hlt | hgt
  · have hle : i.succ ≤ k.castSucc :=
      Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hlt))
    have hthr : S.thresholds i.succ ≤ S.thresholds k.castSucc :=
      S.strictMono_thresholds.monotone hle
    linarith
  · obtain ⟨_, hlo_i, _⟩ := (mem_levelSetRegion_iff D S u i x).mp hxi
    obtain ⟨_, _, hhi_k⟩ := (mem_levelSetRegion_iff D S u k x).mp hxk
    have hle : k.succ ≤ i.castSucc :=
      Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hgt))
    have hthr : S.thresholds k.succ ≤ S.thresholds i.castSucc :=
      S.strictMono_thresholds.monotone hle
    linarith

/-- When $u(x) \in [c_0, c_M)$ for all $x \in \Omega$, the level-set regions partition $\Omega$:
$\bigcup_{i=0}^{M-1} \Omega_i = \Omega$. -/
theorem iUnion_levelSetRegion_eq_of_mem_Ico {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    (u : C(closure (D.omega : Set (Amb E)), ℝ))
    (hu : ∀ x (hx : x ∈ (D.omega : Set (Amb E))),
      S.thresholds 0 ≤ u ⟨x, subset_closure hx⟩ ∧
      u ⟨x, subset_closure hx⟩ < S.thresholds (Fin.last M)) :
    (⋃ i : Fin M, levelSetRegion D S u i) = (D.omega : Set (Amb E)) := by
  apply Subset.antisymm
  · exact iUnion_subset fun i ↦ levelSetRegion_subset_omega D S u i
  · intro x hx
    obtain ⟨h0, hM⟩ := hu x hx
    let y : ℝ := u ⟨x, subset_closure hx⟩
    let s : Finset (Fin (M + 1)) := Finset.univ.filter fun j ↦ S.thresholds j ≤ y
    have hs_nonempty : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h0⟩⟩
    let j₀ : Fin (M + 1) := s.max' hs_nonempty
    have hj₀_mem : j₀ ∈ s := Finset.max'_mem s hs_nonempty
    have hj₀_le : S.thresholds j₀ ≤ y := (Finset.mem_filter.mp hj₀_mem).2
    have hj₀_ne_last : j₀ ≠ Fin.last M := by
      intro heq
      rw [heq] at hj₀_le
      linarith
    have hj₀_lt : (j₀ : ℕ) < M := lt_of_le_of_ne (Nat.le_of_lt_succ j₀.isLt)
      (fun h ↦ hj₀_ne_last (Fin.ext h))
    let i : Fin M := ⟨j₀, hj₀_lt⟩
    have hi_cast : i.castSucc = j₀ := Fin.ext rfl
    have hi_succ_not_mem : i.succ ∉ s := by
      intro hmem
      have hle : i.succ ≤ j₀ := Finset.le_max' s i.succ hmem
      have hlt : j₀ < i.succ := Fin.lt_def.mpr (Nat.lt_succ_self _)
      exact not_lt_of_ge hle hlt
    have hi_gt : y < S.thresholds i.succ := by
      by_contra hnot
      push Not at hnot
      exact hi_succ_not_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
    rw [mem_iUnion]
    refine ⟨i, (mem_levelSetRegion_iff D S u i x).mpr ⟨hx, ?_, hi_gt⟩⟩
    rwa [hi_cast]

end RegionsAndThresholds

section LevelSetOperator

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Piecewise-constant level-set coefficient operator $H : C(\overline{\Omega}) \to
(\mathbb{R} \times E \to \mathbb{R})$ of Eq. (4.5), assigning `S.values i` on
`levelSetRegion D S u i`, `bgVal` on $\Omega \setminus \bigcup_i \Omega_i$, and `0` outside
$\Omega$. -/
def levelSetMap {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    (bgVal : ℝ) (u : C(closure (D.omega : Set (Amb E)), ℝ)) (x : Amb E) : ℝ :=
  @dite ℝ (x ∈ (D.omega : Set (Amb E))) (Classical.propDecidable _)
    (fun _ ↦ @dite ℝ (∃ i : Fin M, x ∈ levelSetRegion D S u i) (Classical.propDecidable _)
      (fun h_in ↦ S.values h_in.choose)
      (fun _ ↦ bgVal))
    (fun _ ↦ 0)

/-- Unfolding equation for `levelSetMap`. -/
theorem levelSetMap_def {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    (bgVal : ℝ) (u : C(closure (D.omega : Set (Amb E)), ℝ)) (x : Amb E) :
    levelSetMap D S bgVal u x =
      @dite ℝ (x ∈ (D.omega : Set (Amb E))) (Classical.propDecidable _)
        (fun _ ↦ @dite ℝ (∃ i : Fin M, x ∈ levelSetRegion D S u i) (Classical.propDecidable _)
          (fun h_in ↦ S.values h_in.choose)
          (fun _ ↦ bgVal))
        (fun _ ↦ 0) := by
  rfl

/-- Evaluation of `levelSetMap` on the $i$-th level-set region. -/
theorem levelSetMap_eq_of_mem_region {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    (bgVal : ℝ) (u : C(closure (D.omega : Set (Amb E)), ℝ)) {i : Fin M} {x : Amb E}
    (hx : x ∈ levelSetRegion D S u i) :
    levelSetMap D S bgVal u x = S.values i := by
  classical
  have hxΩ : x ∈ (D.omega : Set (Amb E)) := levelSetRegion_subset_omega D S u i hx
  rw [levelSetMap_def]
  split_ifs with h_in
  · have hchoose : h_in.choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwise_disjoint_levelSetRegion D S u hne) h_in.choose_spec hx
    rw [hchoose]
  · exact absurd ⟨i, hx⟩ h_in

/-- Evaluation of `levelSetMap` on $\Omega \setminus \bigcup_{i=0}^{M-1} \Omega_i$. -/
theorem levelSetMap_eq_bgVal {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    (bgVal : ℝ) (u : C(closure (D.omega : Set (Amb E)), ℝ)) {x : Amb E}
    (hxΩ : x ∈ (D.omega : Set (Amb E))) (hout : ∀ i : Fin M, x ∉ levelSetRegion D S u i) :
    levelSetMap D S bgVal u x = bgVal := by
  classical
  have hnot : ¬ ∃ i : Fin M, x ∈ levelSetRegion D S u i := by
    rintro ⟨i, hi⟩
    exact hout i hi
  rw [levelSetMap_def]
  split_ifs
  rfl

/-- `levelSetMap` vanishes outside $\Omega$. -/
theorem levelSetMap_eq_zero_of_not_mem {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    (bgVal : ℝ) (u : C(closure (D.omega : Set (Amb E)), ℝ)) {x : Amb E}
    (hxΩ : x ∉ (D.omega : Set (Amb E))) :
    levelSetMap D S bgVal u x = 0 := by
  classical
  rw [levelSetMap_def]
  split_ifs
  rfl

/-- Indicator decomposition of `levelSetMap` on the entire ambient space $\mathbb{R} \times E$. -/
theorem levelSetMap_eq_sum_indicator_add {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    (bgVal : ℝ) (u : C(closure (D.omega : Set (Amb E)), ℝ)) (x : Amb E) :
    levelSetMap D S bgVal u x =
      (∑ i : Fin M, (levelSetRegion D S u i).indicator (fun _ ↦ S.values i) x) +
        ((D.omega : Set (Amb E)) \ ⋃ i : Fin M, levelSetRegion D S u i).indicator
          (fun _ ↦ bgVal) x := by
  by_cases hxΩ : x ∈ (D.omega : Set (Amb E))
  · by_cases h_in : ∃ i : Fin M, x ∈ levelSetRegion D S u i
    · obtain ⟨i₀, hi₀⟩ := h_in
      rw [levelSetMap_eq_of_mem_region D S bgVal u hi₀]
      have hsum : (∑ i : Fin M, (levelSetRegion D S u i).indicator (fun _ ↦ S.values i) x) =
          S.values i₀ := by
        rw [Finset.sum_eq_single i₀]
        · exact indicator_of_mem hi₀ _
        · intro i _ hne
          have hnot : x ∉ levelSetRegion D S u i :=
            Set.disjoint_right.mp (pairwise_disjoint_levelSetRegion D S u hne) hi₀
          exact indicator_of_notMem hnot _
        · intro hnot
          exact absurd (Finset.mem_univ i₀) hnot
      have hbg_zero :
          ((D.omega : Set (Amb E)) \ ⋃ i : Fin M, levelSetRegion D S u i).indicator
            (fun _ ↦ bgVal) x = 0 := by
        refine indicator_of_notMem ?_ _
        rintro ⟨_, hnot⟩
        exact hnot (mem_iUnion.mpr ⟨i₀, hi₀⟩)
      rw [hsum, hbg_zero, add_zero]
    · have hout : ∀ i : Fin M, x ∉ levelSetRegion D S u i := fun i hi ↦ h_in ⟨i, hi⟩
      rw [levelSetMap_eq_bgVal D S bgVal u hxΩ hout]
      have hsum_zero :
          (∑ i : Fin M, (levelSetRegion D S u i).indicator (fun _ ↦ S.values i) x) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        exact indicator_of_notMem (hout i) _
      have hmem_diff : x ∈ (D.omega : Set (Amb E)) \ ⋃ i : Fin M, levelSetRegion D S u i := by
        rw [Set.mem_sdiff, mem_iUnion, not_exists]
        exact ⟨hxΩ, hout⟩
      rw [hsum_zero, zero_add, indicator_of_mem hmem_diff]
  · rw [levelSetMap_eq_zero_of_not_mem D S bgVal u hxΩ]
    have hsum_zero :
        (∑ i : Fin M, (levelSetRegion D S u i).indicator (fun _ ↦ S.values i) x) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      refine indicator_of_notMem ?_ _
      exact fun hi ↦ hxΩ (levelSetRegion_subset_omega D S u i hi)
    have hbg_zero :
        ((D.omega : Set (Amb E)) \ ⋃ i : Fin M, levelSetRegion D S u i).indicator
          (fun _ ↦ bgVal) x = 0 := by
      refine indicator_of_notMem ?_ _
      rw [Set.mem_sdiff]
      exact fun h ↦ hxΩ h.1
    rw [hsum_zero, hbg_zero, add_zero]

/-- Borel measurability of `levelSetMap D S bgVal u`. -/
theorem measurable_levelSetMap {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    (bgVal : ℝ) (u : C(closure (D.omega : Set (Amb E)), ℝ)) :
    Measurable (levelSetMap D S bgVal u) := by
  have heq : levelSetMap D S bgVal u = fun x ↦
      (∑ i : Fin M, (levelSetRegion D S u i).indicator (fun _ ↦ S.values i) x) +
        ((D.omega : Set (Amb E)) \ ⋃ i : Fin M, levelSetRegion D S u i).indicator
          (fun _ ↦ bgVal) x :=
    funext (levelSetMap_eq_sum_indicator_add D S bgVal u)
  rw [heq]
  refine Measurable.add ?_ ?_
  · refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact measurable_const.indicator (measurableSet_levelSetRegion D S u i)
  · refine measurable_const.indicator ?_
    exact D.omega.isOpen.measurableSet.diff
      (MeasurableSet.iUnion fun i ↦ measurableSet_levelSetRegion D S u i)

/-- Exact finite-sum indicator representation (Eq. (4.5)) when $u(\Omega) \subseteq [c_0, c_M)$. -/
theorem levelSetMap_eq_sum_indicator {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    (bgVal : ℝ) (u : C(closure (D.omega : Set (Amb E)), ℝ))
    (hu : ∀ x (hx : x ∈ (D.omega : Set (Amb E))),
      S.thresholds 0 ≤ u ⟨x, subset_closure hx⟩ ∧
      u ⟨x, subset_closure hx⟩ < S.thresholds (Fin.last M))
    (x : Amb E) :
    levelSetMap D S bgVal u x =
      ∑ i : Fin M, (levelSetRegion D S u i).indicator (fun _ ↦ S.values i) x := by
  rw [levelSetMap_eq_sum_indicator_add, iUnion_levelSetRegion_eq_of_mem_Ico D S u hu, sdiff_self,
    indicator_empty, add_zero]

/-- Uniform strict positive lower and upper bounds on $\Omega$ for `levelSetMap D S bgVal u`
valid for every unconstrained continuous level-set function $u \in C(\overline{\Omega})$. -/
theorem levelSetMap_pos_and_le {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    {bgVal : ℝ} (hbg : 0 < bgVal) (u : C(closure (D.omega : Set (Amb E)), ℝ))
    {x : Amb E} (hx : x ∈ (D.omega : Set (Amb E))) :
    0 < levelSetLowerBound S bgVal ∧
      levelSetLowerBound S bgVal ≤ levelSetMap D S bgVal u x ∧
      levelSetMap D S bgVal u x ≤ levelSetUpperBound S bgVal := by
  refine ⟨levelSetLowerBound_pos S hbg, ?_, ?_⟩
  · by_cases h_in : ∃ i : Fin M, x ∈ levelSetRegion D S u i
    · obtain ⟨i, hi⟩ := h_in
      rw [levelSetMap_eq_of_mem_region D S bgVal u hi]
      exact levelSetLowerBound_le_values S bgVal i
    · have hout : ∀ i : Fin M, x ∉ levelSetRegion D S u i := fun i hi ↦ h_in ⟨i, hi⟩
      rw [levelSetMap_eq_bgVal D S bgVal u hx hout]
      exact levelSetLowerBound_le_bgVal S bgVal
  · by_cases h_in : ∃ i : Fin M, x ∈ levelSetRegion D S u i
    · obtain ⟨i, hi⟩ := h_in
      rw [levelSetMap_eq_of_mem_region D S bgVal u hi]
      exact values_le_levelSetUpperBound S bgVal i
    · have hout : ∀ i : Fin M, x ∉ levelSetRegion D S u i := fun i hi ↦ h_in ⟨i, hi⟩
      rw [levelSetMap_eq_bgVal D S bgVal u hx hout]
      exact bgVal_le_levelSetUpperBound S bgVal

/-- Uniform bound on `|levelSetMap D S bgVal u x|` across the entire ambient space. -/
theorem abs_levelSetMap_le {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    {bgVal : ℝ} (hbg : 0 < bgVal) (u : C(closure (D.omega : Set (Amb E)), ℝ)) (x : Amb E) :
    |levelSetMap D S bgVal u x| ≤ levelSetUpperBound S bgVal := by
  by_cases hx : x ∈ (D.omega : Set (Amb E))
  · obtain ⟨hlo_pos, hlo, hhi⟩ := levelSetMap_pos_and_le D S hbg u hx
    rw [abs_of_pos (lt_of_lt_of_le hlo_pos hlo)]
    exact hhi
  · rw [levelSetMap_eq_zero_of_not_mem D S bgVal u hx, abs_zero]
    exact (levelSetUpperBound_pos S hbg).le

end LevelSetOperator

section ContinuityInMeasure

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Pointwise eventual stabilization of `levelSetMap D S bgVal (u_n n) x` at any point
$x \in \Omega$ not lying on any threshold level set $\{u = c_j\}$. -/
theorem eventually_levelSetMap_apply_eq_of_not_mem_thresholdSet {L M : ℕ}
    (D : ElectrodeDomain E L) (S : LevelSetSpec M) (bgVal : ℝ)
    (u : C(closure (D.omega : Set (Amb E)), ℝ)) {x : Amb E}
    (hx : x ∈ (D.omega : Set (Amb E)))
    (h_not_thr : ∀ j : Fin (M + 1), x ∉ levelSetThresholdSet D S u j)
    (u_n : ℕ → C(closure (D.omega : Set (Amb E)), ℝ))
    (hu_tendsto : Tendsto u_n atTop (𝓝 u)) :
    ∀ᶠ n in atTop, levelSetMap D S bgVal (u_n n) x = levelSetMap D S bgVal u x := by
  have : CompactSpace (closure (D.omega : Set (Amb E))) :=
    isCompact_iff_compactSpace.mp D.isBounded.isCompact_closure
  let x' : closure (D.omega : Set (Amb E)) := ⟨x, subset_closure hx⟩
  have hne : ∀ j : Fin (M + 1), u x' ≠ S.thresholds j := by
    intro j heq
    exact h_not_thr j ((mem_levelSetThresholdSet_iff D S u j x).mpr ⟨hx, heq⟩)
  let s : Finset ℝ :=
    Finset.univ.image fun j : Fin (M + 1) ↦ |u x' - S.thresholds j|
  have hs_nonempty : s.Nonempty := Finset.univ_nonempty.image _
  let δ : ℝ := s.min' hs_nonempty
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
    exact abs_pos.mpr (sub_ne_zero.mpr (hne j))
  have hδ_le : ∀ j : Fin (M + 1), δ ≤ |u x' - S.thresholds j| := by
    intro j
    exact Finset.min'_le s _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  have hdist : ∀ᶠ n in atTop, dist (u_n n) u < δ :=
    (tendsto_iff_dist_tendsto_zero.mp hu_tendsto).eventually (gt_mem_nhds hδ_pos)
  filter_upwards [hdist] with n hn
  have hpt : |u_n n x' - u x'| < δ := by
    simpa only [Real.dist_eq] using (ContinuousMap.dist_apply_le_dist x').trans_lt hn
  have hge_iff : ∀ j : Fin (M + 1), S.thresholds j ≤ u_n n x' ↔ S.thresholds j ≤ u x' := by
    intro j
    have hlt := hpt.trans_le (hδ_le j)
    rw [abs_lt] at hlt
    constructor
    · intro hle
      by_contra hnot
      push Not at hnot
      have habs : |u x' - S.thresholds j| = -(u x' - S.thresholds j) :=
        abs_of_neg (sub_neg.mpr hnot)
      linarith
    · intro hle
      have habs : |u x' - S.thresholds j| = u x' - S.thresholds j :=
        abs_of_nonneg (sub_nonneg.mpr hle)
      linarith
  have hlt_iff : ∀ j : Fin (M + 1), u_n n x' < S.thresholds j ↔ u x' < S.thresholds j := by
    intro j
    rw [← not_le, ← not_le, hge_iff j]
  have hreg_iff : ∀ i : Fin M, x ∈ levelSetRegion D S (u_n n) i ↔ x ∈ levelSetRegion D S u i := by
    intro i
    simp only [mem_levelSetRegion_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, hlo, hhi⟩
      exact ⟨hx, (hge_iff i.castSucc).mp hlo, (hlt_iff i.succ).mp hhi⟩
    · rintro ⟨_, hlo, hhi⟩
      exact ⟨hx, (hge_iff i.castSucc).mpr hlo, (hlt_iff i.succ).mpr hhi⟩
  by_cases h_in : ∃ i : Fin M, x ∈ levelSetRegion D S u i
  · obtain ⟨i, hi⟩ := h_in
    rw [levelSetMap_eq_of_mem_region D S bgVal (u_n n) ((hreg_iff i).mpr hi),
      levelSetMap_eq_of_mem_region D S bgVal u hi]
  · have hout : ∀ i : Fin M, x ∉ levelSetRegion D S u i := fun i hi ↦ h_in ⟨i, hi⟩
    have hout_n : ∀ i : Fin M, x ∉ levelSetRegion D S (u_n n) i :=
      fun i hi ↦ hout i ((hreg_iff i).mp hi)
    rw [levelSetMap_eq_bgVal D S bgVal (u_n n) hx hout_n,
      levelSetMap_eq_bgVal D S bgVal u hx hout]

/-- Almost-everywhere pointwise convergence of `levelSetMap D S bgVal (u_n n)` to
`levelSetMap D S bgVal u` on $\Omega$ when every threshold level set of $u$ is null. -/
theorem ae_tendsto_levelSetMap {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    (bgVal : ℝ) (u : C(closure (D.omega : Set (Amb E)), ℝ))
    (h_null : ∀ j : Fin (M + 1),
      (volume.restrict (D.omega : Set (Amb E))) (levelSetThresholdSet D S u j) = 0)
    (u_n : ℕ → C(closure (D.omega : Set (Amb E)), ℝ))
    (hu_tendsto : Tendsto u_n atTop (𝓝 u)) :
    ∀ᵐ x ∂volume.restrict (D.omega : Set (Amb E)),
      Tendsto (fun n ↦ levelSetMap D S bgVal (u_n n) x) atTop (𝓝 (levelSetMap D S bgVal u x)) := by
  have h_union_null :
      (volume.restrict (D.omega : Set (Amb E)))
        (⋃ j : Fin (M + 1), levelSetThresholdSet D S u j) = 0 :=
    measure_iUnion_null h_null
  have hae_not_thr :
      ∀ᵐ x ∂volume.restrict (D.omega : Set (Amb E)),
        x ∉ ⋃ j : Fin (M + 1), levelSetThresholdSet D S u j :=
    compl_mem_ae_iff.mpr h_union_null
  filter_upwards [ae_restrict_mem D.omega.isOpen.measurableSet, hae_not_thr] with x hxΩ hx_not
  have h_not_j : ∀ j : Fin (M + 1), x ∉ levelSetThresholdSet D S u j := by
    intro j hj
    exact hx_not (mem_iUnion.mpr ⟨j, hj⟩)
  have hev : ∀ᶠ n in atTop, levelSetMap D S bgVal u x = levelSetMap D S bgVal (u_n n) x := by
    filter_upwards [eventually_levelSetMap_apply_eq_of_not_mem_thresholdSet D S bgVal u hxΩ
      h_not_j u_n hu_tendsto] with n hn
    exact hn.symm
  exact tendsto_const_nhds.congr' hev

/-- **Proposition 2 (Iglesias–Lu–Stuart 2016, Proposition 3.5)**: if every threshold level set
$L_j = \{x \in \Omega : u(x) = c_j\}$ has zero Lebesgue measure in $\Omega$ and
$\|u_n - u\|_{C(\overline{\Omega})} \to 0$, then $H(u_n) \to H(u)$ in measure on $\Omega$. -/
theorem proposition_4_1 {L M : ℕ} (D : ElectrodeDomain E L) (S : LevelSetSpec M)
    (bgVal : ℝ) (u : C(closure (D.omega : Set (Amb E)), ℝ))
    (h_null : ∀ j : Fin (M + 1),
      (volume.restrict (D.omega : Set (Amb E))) (levelSetThresholdSet D S u j) = 0)
    (u_n : ℕ → C(closure (D.omega : Set (Amb E)), ℝ))
    (hu_tendsto : Tendsto u_n atTop (𝓝 u)) :
    TendstoInMeasure (volume.restrict (D.omega : Set (Amb E)))
      (fun n ↦ levelSetMap D S bgVal (u_n n)) atTop (levelSetMap D S bgVal u) := by
  have : IsFiniteMeasure (volume.restrict (D.omega : Set (Amb E))) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using D.isBounded.measure_lt_top⟩
  exact tendstoInMeasure_of_tendsto_ae
    (fun n ↦ (measurable_levelSetMap D S bgVal (u_n n)).aestronglyMeasurable)
    (ae_tendsto_levelSetMap D S bgVal u h_null u_n hu_tendsto)

/-- Simultaneous two-parameter version of Proposition 2 for $(H_1(u_{1,n}), H_2(u_{2,n}))$. -/
theorem proposition_4_1_pair {L M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂) (bgVal₁ bgVal₂ : ℝ)
    (u₁ u₂ : C(closure (D.omega : Set (Amb E)), ℝ))
    (h_null₁ : ∀ j : Fin (M₁ + 1),
      (volume.restrict (D.omega : Set (Amb E))) (levelSetThresholdSet D S₁ u₁ j) = 0)
    (h_null₂ : ∀ j : Fin (M₂ + 1),
      (volume.restrict (D.omega : Set (Amb E))) (levelSetThresholdSet D S₂ u₂ j) = 0)
    (u₁_n u₂_n : ℕ → C(closure (D.omega : Set (Amb E)), ℝ))
    (hu₁_tendsto : Tendsto u₁_n atTop (𝓝 u₁))
    (hu₂_tendsto : Tendsto u₂_n atTop (𝓝 u₂)) :
    TendstoInMeasure (volume.restrict (D.omega : Set (Amb E)))
        (fun n ↦ levelSetMap D S₁ bgVal₁ (u₁_n n)) atTop (levelSetMap D S₁ bgVal₁ u₁) ∧
      TendstoInMeasure (volume.restrict (D.omega : Set (Amb E)))
        (fun n ↦ levelSetMap D S₂ bgVal₂ (u₂_n n)) atTop (levelSetMap D S₂ bgVal₂ u₂) :=
  ⟨proposition_4_1 D S₁ bgVal₁ u₁ h_null₁ u₁_n hu₁_tendsto,
   proposition_4_1 D S₂ bgVal₂ u₂ h_null₂ u₂_n hu₂_tendsto⟩

end ContinuityInMeasure

section ProductPrior

/-- Joint product prior measure $\mu^0 = \mu_1^0 \times \mu_2^0$ of Eq. (4.8). -/
def jointPrior {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (μ₁ : Measure X₁) (μ₂ : Measure X₂) : Measure (X₁ × X₂) :=
  μ₁.prod μ₂

/-- Unfolding equation for `jointPrior`. -/
theorem jointPrior_def {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (μ₁ : Measure X₁) (μ₂ : Measure X₂) :
    jointPrior μ₁ μ₂ = μ₁.prod μ₂ := by
  rfl

/-- Evaluation of `jointPrior` on measurable rectangles $A \times B$. -/
@[simp]
theorem jointPrior_prod_apply {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (μ₁ : Measure X₁) (μ₂ : Measure X₂) [SFinite μ₂] (s : Set X₁) (t : Set X₂) :
    jointPrior μ₁ μ₂ (s ×ˢ t) = μ₁ s * μ₂ t := by
  rw [jointPrior_def, Measure.prod_prod]

/-- The product of two probability measures is a probability measure. -/
instance instIsProbabilityMeasureJointPrior {X₁ X₂ : Type*} [MeasurableSpace X₁]
    [MeasurableSpace X₂] (μ₁ : Measure X₁) (μ₂ : Measure X₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    IsProbabilityMeasure (jointPrior μ₁ μ₂) := by
  rw [jointPrior_def]
  infer_instance

section LevelSetPriorNull

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Under independent priors $\mu_1, \mu_2$ whose samples almost surely have zero-measure level
sets, almost every pair $(u_1, u_2)$ under $\mu^0 = \mu_1 \times \mu_2$ has zero-measure level
sets for both components. -/
theorem ae_jointPrior_levelSetNull {L M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂)
    [MeasurableSpace (C(closure (D.omega : Set (Amb E)), ℝ))]
    (μ₁ : Measure (C(closure (D.omega : Set (Amb E)), ℝ)))
    (μ₂ : Measure (C(closure (D.omega : Set (Amb E)), ℝ)))
    (h₁ : ∀ᵐ u₁ ∂μ₁, ∀ j : Fin (M₁ + 1),
      (volume.restrict (D.omega : Set (Amb E))) (levelSetThresholdSet D S₁ u₁ j) = 0)
    (h₂ : ∀ᵐ u₂ ∂μ₂, ∀ j : Fin (M₂ + 1),
      (volume.restrict (D.omega : Set (Amb E))) (levelSetThresholdSet D S₂ u₂ j) = 0) :
    ∀ᵐ p ∂jointPrior μ₁ μ₂,
      (∀ j : Fin (M₁ + 1),
        (volume.restrict (D.omega : Set (Amb E))) (levelSetThresholdSet D S₁ p.1 j) = 0) ∧
      (∀ j : Fin (M₂ + 1),
        (volume.restrict (D.omega : Set (Amb E))) (levelSetThresholdSet D S₂ p.2 j) = 0) := by
  rw [jointPrior_def]
  exact ((Measure.quasiMeasurePreserving_fst (μ := μ₁) (ν := μ₂)).ae h₁).and
    ((Measure.quasiMeasurePreserving_snd (μ := μ₁) (ν := μ₂)).ae h₂)

/-- Almost-sure sequential continuity in measure of $(H_1, H_2)$ under the product prior
$\mu^0 = \mu_1 \times \mu_2$. -/
theorem ae_jointPrior_tendstoInMeasure {L M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂) (bgVal₁ bgVal₂ : ℝ)
    [MeasurableSpace (C(closure (D.omega : Set (Amb E)), ℝ))]
    (μ₁ : Measure (C(closure (D.omega : Set (Amb E)), ℝ)))
    (μ₂ : Measure (C(closure (D.omega : Set (Amb E)), ℝ)))
    (h₁ : ∀ᵐ u₁ ∂μ₁, ∀ j : Fin (M₁ + 1),
      (volume.restrict (D.omega : Set (Amb E))) (levelSetThresholdSet D S₁ u₁ j) = 0)
    (h₂ : ∀ᵐ u₂ ∂μ₂, ∀ j : Fin (M₂ + 1),
      (volume.restrict (D.omega : Set (Amb E))) (levelSetThresholdSet D S₂ u₂ j) = 0) :
    ∀ᵐ p ∂jointPrior μ₁ μ₂,
      ∀ (u₁_n u₂_n : ℕ → C(closure (D.omega : Set (Amb E)), ℝ)),
        Tendsto u₁_n atTop (𝓝 p.1) →
        Tendsto u₂_n atTop (𝓝 p.2) →
        TendstoInMeasure (volume.restrict (D.omega : Set (Amb E)))
            (fun n ↦ levelSetMap D S₁ bgVal₁ (u₁_n n)) atTop (levelSetMap D S₁ bgVal₁ p.1) ∧
          TendstoInMeasure (volume.restrict (D.omega : Set (Amb E)))
            (fun n ↦ levelSetMap D S₂ bgVal₂ (u₂_n n)) atTop (levelSetMap D S₂ bgVal₂ p.2) := by
  filter_upwards [ae_jointPrior_levelSetNull D S₁ S₂ μ₁ μ₂ h₁ h₂] with p ⟨hp₁, hp₂⟩
  intro u₁_n u₂_n hu₁ hu₂
  exact proposition_4_1_pair D S₁ S₂ bgVal₁ bgVal₂ p.1 p.2 hp₁ hp₂ u₁_n u₂_n hu₁ hu₂

end LevelSetPriorNull

end ProductPrior

end

end Papers.arxiv_2404_11552

end
