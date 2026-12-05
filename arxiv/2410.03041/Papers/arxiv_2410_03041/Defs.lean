module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabyasachi Chatterjee, "Minmax Trend
   Filtering: Generalizations of Total Variation Denoising via a Local Minmax/Maxmin Formula",
   arXiv:2410.03041 (v4), https://arxiv.org/abs/2410.03041. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Definitions and Canonical API for Minmax Trend Filtering (`arXiv:2410.03041v4`)

Core definitions and helper APIs for Sabyasachi Chatterjee's paper *Minmax Trend Filtering:
Generalizations of Total Variation Denoising via a Pointwise Formula* (`arXiv:2410.03041v4`),
organized strictly on canonical `Mathlib` carriers (`EuclideanSpace ℝ (Fin n)`,
`Submodule.starProjection`, `Finset`, `fwdDiff`, `ProbabilityTheory.HasSubgaussianMGF`).

## Main declarations

- **Discrete intervals and boundary geometry**: `discreteIntervals`, `distBoundary`,
  `intervalCoeff`, `symmInterval`, `dsmtfIntervals`, `IsClosedIntervalAt`,
  `IsClosedIntervalFamily`, `interiorIndicator`.
- **Discrete polynomial subspaces and local projections**: `monomialVec`, `polySubspace`,
  `intervalMonomialVec`, `polyOnInterval`, `localPolyProj`, `localMean`.
- **Total variation denoising (Fused Lasso) and higher-order total variation**: `tv`,
  `tvdObjective`, `IsTvdMinimizer`, `discreteDiff`, `totalVariation`, `intervalTotalVariation`.
- **Minmax Trend Filtering estimators and bias-variance terms**: `minmaxLower`, `minmaxUpper`,
  `IsMinmaxTrendFilter`, `familyLower`, `familyUpper`, `IsFamilyMinmaxTrendFilter`, `biasPos`,
  `biasNeg`, `familyBiasPos`, `familyBiasNeg`, `localEffNoise`, `effNoise`, `localSEOfNoise`,
  `localSE`, `localSD`.

## Source correspondence

- `intro.tex` (`\label{def:cij}`, `\label{eq:tvd}`, `\label{def1:mtf}`), `mtf.tex`
  (`\label{defn:minmaxfgen}`, `\label{eq:dsmtfclass}`), and `mainresults.tex`
  (`\label{sec:mainresult}`) of `arXiv:2410.03041v4`.
-/

public section

namespace Papers.arxiv_2410_03041

open Finset Real
open scoped BigOperators

/-! ### 1. Discrete Intervals, Boundary Distance, and Interval Coefficients -/

section DiscreteIntervals

/-- The finite set of all contiguous nonempty discrete intervals `I = [a : b] ⊆ Fin n`. -/
def discreteIntervals (n : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 ≤ p.2).image
    fun p ↦ Finset.Icc p.1 p.2

theorem discreteIntervals_def (n : ℕ) :
    discreteIntervals n =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 ≤ p.2).image
        fun p ↦ Finset.Icc p.1 p.2 := by
  rw [discreteIntervals]

/-- Characterization of membership in `discreteIntervals n` as `I = Finset.Icc a b` with
`a ≤ b`. -/
theorem mem_discreteIntervals_iff {n : ℕ} {I : Finset (Fin n)} :
    I ∈ discreteIntervals n ↔ ∃ a b : Fin n, a ≤ b ∧ I = Finset.Icc a b := by
  simp only [discreteIntervals_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Prod.exists]
  constructor
  · rintro ⟨a, b, hab, rfl⟩; exact ⟨a, b, hab, rfl⟩
  · rintro ⟨a, b, hab, rfl⟩; exact ⟨a, b, hab, rfl⟩

/-- Any discrete interval `[a : b]` with `a ≤ b` belongs to `discreteIntervals n`. -/
theorem Icc_mem_discreteIntervals {n : ℕ} {a b : Fin n} (hab : a ≤ b) :
    Finset.Icc a b ∈ discreteIntervals n :=
  mem_discreteIntervals_iff.mpr ⟨a, b, hab, rfl⟩

/-- Every singleton `{i}` belongs to `discreteIntervals n`. -/
@[simp]
theorem singleton_mem_discreteIntervals {n : ℕ} (i : Fin n) :
    ({i} : Finset (Fin n)) ∈ discreteIntervals n :=
  mem_discreteIntervals_iff.mpr ⟨i, i, le_rfl, (Finset.Icc_self i).symm⟩

/-- For `n > 0`, the full index set `Finset.univ` belongs to `discreteIntervals n`. -/
theorem univ_mem_discreteIntervals {n : ℕ} (hn : 0 < n) :
    (Finset.univ : Finset (Fin n)) ∈ discreteIntervals n := by
  refine mem_discreteIntervals_iff.mpr
    ⟨⟨0, hn⟩, ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, Fin.mk_le_mk.mpr (Nat.zero_le _), ?_⟩
  ext i
  simp only [Finset.mem_univ, Finset.mem_Icc, Fin.le_def, Nat.zero_le, true_and, true_iff]
  omega

/-- Every member of `discreteIntervals n` is nonempty. -/
theorem nonempty_of_mem_discreteIntervals {n : ℕ} {I : Finset (Fin n)}
    (hI : I ∈ discreteIntervals n) : I.Nonempty := by
  obtain ⟨a, b, hab, rfl⟩ := mem_discreteIntervals_iff.mp hI
  exact ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩

/-- Every member of `discreteIntervals n` has positive cardinality. -/
theorem card_pos_of_mem_discreteIntervals {n : ℕ} {I : Finset (Fin n)}
    (hI : I ∈ discreteIntervals n) : 0 < I.card :=
  (nonempty_of_mem_discreteIntervals hI).card_pos

/-- Any `I ∈ discreteIntervals n` equals `[I.min', I.max']`. -/
theorem eq_Icc_min'_max' {n : ℕ} {I : Finset (Fin n)} (hI : I ∈ discreteIntervals n) :
    I = Finset.Icc (I.min' (nonempty_of_mem_discreteIntervals hI))
      (I.max' (nonempty_of_mem_discreteIntervals hI)) := by
  obtain ⟨a, b, hab, hEq⟩ := mem_discreteIntervals_iff.mp hI
  have hne : I.Nonempty := nonempty_of_mem_discreteIntervals hI
  have hmin : I.min' hne = a := by
    refine le_antisymm (Finset.min'_le I a (by rw [hEq]; exact Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)) ?_
    have hmem : I.min' hne ∈ Finset.Icc a b := hEq ▸ Finset.min'_mem I hne
    exact (Finset.mem_Icc.mp hmem).1
  have hmax : I.max' hne = b := by
    refine le_antisymm ?_ (Finset.le_max' I b (by rw [hEq]; exact Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))
    have hmem : I.max' hne ∈ Finset.Icc a b := hEq ▸ Finset.max'_mem I hne
    exact (Finset.mem_Icc.mp hmem).2
  rw [hmin, hmax, hEq]

/-- Convexity of discrete intervals: any index between two elements of `I` lies in `I`. -/
theorem mem_of_mem_discreteIntervals {n : ℕ} {I : Finset (Fin n)}
    (hI : I ∈ discreteIntervals n) {x y z : Fin n} (hx : x ∈ I) (hz : z ∈ I)
    (hxy : x ≤ y) (hyz : y ≤ z) : y ∈ I := by
  obtain ⟨a, b, _, rfl⟩ := mem_discreteIntervals_iff.mp hI
  rw [Finset.mem_Icc] at hx hz ⊢
  exact ⟨hx.1.trans hxy, hyz.trans hz.2⟩

/-- Cardinality of a discrete interval `[a : b]` equals `b - a + 1`. -/
theorem card_Icc_fin {n : ℕ} {a b : Fin n} (hab : a ≤ b) :
    (Finset.Icc a b).card = b.val - a.val + 1 := by
  have hbij : (Finset.Icc a b).card = (Finset.Icc a.val b.val).card := by
    refine Finset.card_bij (fun x _ ↦ x.val) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      fun k hk ↦ ?_
    · rw [Finset.mem_Icc] at hx ⊢; exact hx
    · rw [Finset.mem_Icc] at hk
      exact ⟨⟨k, lt_of_le_of_lt hk.2 b.isLt⟩, Finset.mem_Icc.mpr hk, rfl⟩
  rw [hbij, Nat.card_Icc]
  have hle : a.val ≤ b.val := hab
  omega

/-- Nonempty intersection of two discrete intervals is a discrete interval. -/
theorem inter_mem_discreteIntervals {n : ℕ} {I J : Finset (Fin n)}
    (hI : I ∈ discreteIntervals n) (hJ : J ∈ discreteIntervals n)
    (hne : (I ∩ J).Nonempty) : I ∩ J ∈ discreteIntervals n := by
  obtain ⟨a₁, b₁, _, rfl⟩ := mem_discreteIntervals_iff.mp hI
  obtain ⟨a₂, b₂, _, rfl⟩ := mem_discreteIntervals_iff.mp hJ
  obtain ⟨x, hx⟩ := hne
  rw [Finset.mem_inter, Finset.mem_Icc, Finset.mem_Icc] at hx
  refine mem_discreteIntervals_iff.mpr ⟨max a₁ a₂, min b₁ b₂, ?_, ?_⟩
  · exact max_le (le_min (hx.1.1.trans hx.1.2) (hx.1.1.trans hx.2.2))
      (le_min (hx.2.1.trans hx.1.2) (hx.2.1.trans hx.2.2))
  · ext y
    simp only [Finset.mem_inter, Finset.mem_Icc, max_le_iff, le_min_iff]
    tauto

/-- Discrete distance `Dist(i, ∂J) = min(i - j₁ + 1, j₂ - i + 1)` when
`J ∈ discreteIntervals n` and `i ∈ J`, and `0` otherwise. -/
def distBoundary {n : ℕ} (i : Fin n) (J : Finset (Fin n)) : ℕ :=
  if h : J ∈ discreteIntervals n ∧ i ∈ J then
    let hne := nonempty_of_mem_discreteIntervals h.1
    min (i.val - (J.min' hne).val + 1) ((J.max' hne).val - i.val + 1)
  else 0

theorem distBoundary_def {n : ℕ} (i : Fin n) (J : Finset (Fin n)) :
    distBoundary i J =
      if h : J ∈ discreteIntervals n ∧ i ∈ J then
        let hne := nonempty_of_mem_discreteIntervals h.1
        min (i.val - (J.min' hne).val + 1) ((J.max' hne).val - i.val + 1)
      else 0 := by
  rw [distBoundary]

/-- Evaluation of `distBoundary i (Finset.Icc a b)` when `a ≤ i ≤ b`. -/
@[simp]
theorem distBoundary_Icc {n : ℕ} {a b i : Fin n} (hai : a ≤ i) (hib : i ≤ b) :
    distBoundary i (Finset.Icc a b) = min (i.val - a.val + 1) (b.val - i.val + 1) := by
  have hab : a ≤ b := hai.trans hib
  have hJ : Finset.Icc a b ∈ discreteIntervals n := Icc_mem_discreteIntervals hab
  have hi : i ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨hai, hib⟩
  have hne : (Finset.Icc a b).Nonempty := ⟨i, hi⟩
  have hmin : (Finset.Icc a b).min' hne = a :=
    le_antisymm (Finset.min'_le _ a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩))
      (Finset.mem_Icc.mp (Finset.min'_mem _ hne)).1
  have hmax : (Finset.Icc a b).max' hne = b :=
    le_antisymm (Finset.mem_Icc.mp (Finset.max'_mem _ hne)).2
      (Finset.le_max' _ b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))
  rw [distBoundary_def]
  split_ifs with h
  · simp only [hmin, hmax]
  · exact absurd ⟨hJ, hi⟩ h

/-- Positivity of `distBoundary i J` whenever `J ∈ discreteIntervals n` and `i ∈ J`. -/
theorem distBoundary_pos {n : ℕ} {i : Fin n} {J : Finset (Fin n)}
    (hJ : J ∈ discreteIntervals n) (hi : i ∈ J) : 0 < distBoundary i J := by
  rw [distBoundary_def]
  split_ifs with h
  · exact lt_min (Nat.succ_pos _) (Nat.succ_pos _)
  · exact absurd ⟨hJ, hi⟩ h

/-- `distBoundary i J ≤ J.card` whenever `J ∈ discreteIntervals n` and `i ∈ J`. -/
theorem distBoundary_le_card {n : ℕ} {i : Fin n} {J : Finset (Fin n)}
    (hJ : J ∈ discreteIntervals n) (hi : i ∈ J) : distBoundary i J ≤ J.card := by
  have hEq := eq_Icc_min'_max' hJ
  have hne := nonempty_of_mem_discreteIntervals hJ
  have hmin : J.min' hne ≤ i := Finset.min'_le J i hi
  have hmax : i ≤ J.max' hne := Finset.le_max' J i hi
  have hcard : J.card = (J.max' hne).val - (J.min' hne).val + 1 := by
    conv_lhs => rw [hEq]
    exact card_Icc_fin (hmin.trans hmax)
  rw [distBoundary_def]
  split_ifs with h
  · rw [hcard]; exact (min_le_left _ _).trans (by omega)
  · exact absurd ⟨hJ, hi⟩ h

/-- At the right boundary index `n - 1`, `distBoundary` equals `1`. -/
theorem distBoundary_last {n : ℕ} (hn : 0 < n) {J : Finset (Fin n)}
    (hJ : J ∈ discreteIntervals n) (hlast : ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ∈ J) :
    distBoundary ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ J = 1 := by
  rw [distBoundary_def]
  split_ifs with h
  · have hne := nonempty_of_mem_discreteIntervals h.1
    have hmax_le : (J.max' hne).val ≤ n - 1 := by omega
    have hlast_le : n - 1 ≤ (J.max' hne).val := Finset.le_max' J _ hlast
    have hge1 : 1 ≤ n - 1 - (J.min' hne).val + 1 := Nat.le_add_left 1 _
    have hright : (J.max' hne).val - (n - 1) + 1 = 1 := by omega
    simp only [hright, min_eq_right hge1]
  · exact absurd ⟨hJ, hlast⟩ h

/-- Boundary-aware penalty coefficient `C_{I,J}` for general Minmax Trend Filtering
(`\label{def:cij}`), with the convention `C_{∅, J} = 0`. -/
noncomputable def intervalCoeff {n : ℕ} (I J : Finset (Fin n)) : ℝ :=
  if h : I.Nonempty ∧ J.Nonempty then
    let j₁ := J.min' h.2
    let j₂ := J.max' h.2
    if j₁.val = 0 ∧ j₂.val = n - 1 then
      if j₁ ∉ I ∧ j₂ ∉ I then 1 else if I = J then 0 else 1 / 2
    else if j₁.val = 0 then
      if j₁ ∉ I ∧ j₂ ∉ I then 1 else if I = J then -1 / 2 else if j₁ ∈ I then 1 / 2 else 0
    else if j₂.val = n - 1 then
      if j₁ ∉ I ∧ j₂ ∉ I then 1 else if I = J then -1 / 2 else if j₂ ∈ I then 1 / 2 else 0
    else
      if j₁ ∉ I ∧ j₂ ∉ I then 1 else if I = J then -1 else 0
  else 0

theorem intervalCoeff_def {n : ℕ} (I J : Finset (Fin n)) :
    intervalCoeff I J =
      if h : I.Nonempty ∧ J.Nonempty then
        let j₁ := J.min' h.2
        let j₂ := J.max' h.2
        if j₁.val = 0 ∧ j₂.val = n - 1 then
          if j₁ ∉ I ∧ j₂ ∉ I then 1 else if I = J then 0 else 1 / 2
        else if j₁.val = 0 then
          if j₁ ∉ I ∧ j₂ ∉ I then 1 else if I = J then -1 / 2 else if j₁ ∈ I then 1 / 2 else 0
        else if j₂.val = n - 1 then
          if j₁ ∉ I ∧ j₂ ∉ I then 1 else if I = J then -1 / 2 else if j₂ ∈ I then 1 / 2 else 0
        else
          if j₁ ∉ I ∧ j₂ ∉ I then 1 else if I = J then -1 else 0
      else 0 := by
  rw [intervalCoeff]

@[simp]
theorem intervalCoeff_empty_left {n : ℕ} (J : Finset (Fin n)) : intervalCoeff ∅ J = 0 := by
  rw [intervalCoeff_def, dite_eq_right]; simp

@[simp]
theorem intervalCoeff_empty_right {n : ℕ} (I : Finset (Fin n)) : intervalCoeff I ∅ = 0 := by
  rw [intervalCoeff_def, dite_eq_right]; simp

theorem intervalCoeff_interior {n : ℕ} {I J : Finset (Fin n)} (hI : I.Nonempty)
    (hJ : J.Nonempty) (hmin : J.min' hJ ∉ I) (hmax : J.max' hJ ∉ I) :
    intervalCoeff I J = 1 := by
  rw [intervalCoeff_def, dite_eq_left ⟨hI, hJ⟩]
  dsimp only
  split_ifs <;> simp_all

theorem intervalCoeff_self_eq {n : ℕ} {J : Finset (Fin n)} (hJ : J.Nonempty) :
    intervalCoeff J J =
      (if (J.min' hJ).val = 0 then (0 : ℝ) else -1 / 2) +
        (if (J.max' hJ).val = n - 1 then (0 : ℝ) else -1 / 2) := by
  have hmin : J.min' hJ ∈ J := Finset.min'_mem J hJ
  have hmax : J.max' hJ ∈ J := Finset.max'_mem J hJ
  rw [intervalCoeff_def, dite_eq_left ⟨hJ, hJ⟩]
  dsimp only
  by_cases hj1 : (J.min' hJ).val = 0 <;> by_cases hj2 : (J.max' hJ).val = n - 1 <;>
    simp [hj1, hj2, hmin, hmax]

theorem intervalCoeff_self_nonpos {n : ℕ} (J : Finset (Fin n)) : intervalCoeff J J ≤ 0 := by
  by_cases hJ : J.Nonempty
  · rw [intervalCoeff_self_eq hJ]
    split_ifs <;> norm_num
  · rw [Finset.not_nonempty_iff_eq_empty.mp hJ, intervalCoeff_empty_left]

theorem intervalCoeff_nonneg_of_ne {n : ℕ} {I J : Finset (Fin n)} (hne : I ≠ J) :
    0 ≤ intervalCoeff I J := by
  by_cases h : I.Nonempty ∧ J.Nonempty
  · rw [intervalCoeff_def, dite_eq_left h]
    dsimp only
    simp only [hne, ↓reduceIte]
    repeat' split_ifs
    all_goals norm_num
  · rw [intervalCoeff_def, dite_eq_right h]

theorem intervalCoeff_le_one {n : ℕ} (I J : Finset (Fin n)) : intervalCoeff I J ≤ 1 := by
  by_cases h : I.Nonempty ∧ J.Nonempty
  · rw [intervalCoeff_def, dite_eq_left h]
    dsimp only
    repeat' split_ifs
    all_goals norm_num
  · rw [intervalCoeff_def, dite_eq_right h]; exact zero_le_one

theorem neg_one_le_intervalCoeff {n : ℕ} (I J : Finset (Fin n)) : -1 ≤ intervalCoeff I J := by
  by_cases h : I.Nonempty ∧ J.Nonempty
  · rw [intervalCoeff_def, dite_eq_left h]
    dsimp only
    repeat' split_ifs
    all_goals norm_num
  · rw [intervalCoeff_def, dite_eq_right h]; norm_num

theorem abs_intervalCoeff_le_one {n : ℕ} (I J : Finset (Fin n)) : |intervalCoeff I J| ≤ 1 :=
  abs_le.mpr ⟨neg_one_le_intervalCoeff I J, intervalCoeff_le_one I J⟩

/-- Additive left/right boundary decomposition of `C_{I,J}` for `I, J ∈ discreteIntervals n`
with `I ⊆ J`: each endpoint contributes `+1/2` when absent from `I`, `0` when present as a global
boundary (`0` or `n - 1`), and `-1/2` when present as an interior boundary. -/
theorem intervalCoeff_eq_endpoint_sum {n : ℕ} {I J : Finset (Fin n)}
    (hI : I ∈ discreteIntervals n) (hJ : J ∈ discreteIntervals n) (hIJ : I ⊆ J)
    (hJne : J.Nonempty) :
    intervalCoeff I J =
      (if J.min' hJne ∉ I then (1 / 2 : ℝ) else if (J.min' hJne).val = 0 then 0 else -1 / 2) +
        (if J.max' hJne ∉ I then (1 / 2 : ℝ)
          else if (J.max' hJne).val = n - 1 then 0 else -1 / 2) := by
  have hIne := nonempty_of_mem_discreteIntervals hI
  have hEq_iff : I = J ↔ J.min' hJne ∈ I ∧ J.max' hJne ∈ I := by
    refine ⟨?_, fun ⟨hm1, hm2⟩ ↦ ?_⟩
    · rintro rfl; exact ⟨Finset.min'_mem _ _, Finset.max'_mem _ _⟩
    · refine Finset.Subset.antisymm hIJ fun x hx ↦ ?_
      rw [eq_Icc_min'_max' hJ, Finset.mem_Icc] at hx
      exact mem_of_mem_discreteIntervals hI hm1 hm2 hx.1 hx.2
  rw [intervalCoeff_def, dite_eq_left ⟨hIne, hJne⟩]
  dsimp only
  by_cases hj1 : (J.min' hJne).val = 0 <;> by_cases hj2 : (J.max' hJne).val = n - 1 <;>
    by_cases hm1 : J.min' hJne ∈ I <;> by_cases hm2 : J.max' hJne ∈ I <;>
    simp [hj1, hj2, hm1, hm2, hEq_iff] <;> norm_num

/-- For incomparable discrete intervals `I, J` with nonempty intersection, `I ∩ J` shares one
interior endpoint with `I` while avoiding the other, so `intervalCoeff (I ∩ J) I = 0`. -/
theorem intervalCoeff_inter_eq_zero_left {n : ℕ} {I J : Finset (Fin n)}
    (hI : I ∈ discreteIntervals n) (hJ : J ∈ discreteIntervals n)
    (hIJ : ¬ I ⊆ J) (hJI : ¬ J ⊆ I) (hne : (I ∩ J).Nonempty) :
    intervalCoeff (I ∩ J) I = 0 := by
  have hIne := nonempty_of_mem_discreteIntervals hI
  have hJne := nonempty_of_mem_discreteIntervals hJ
  have hIJ_int : I ∩ J ∈ discreteIntervals n := inter_mem_discreteIntervals hI hJ hne
  rw [intervalCoeff_eq_endpoint_sum hIJ_int hI Finset.inter_subset_left hIne]
  obtain ⟨x, hx⟩ := hne
  rw [Finset.mem_inter] at hx
  rcases le_total (I.min' hIne) (J.min' hJne) with hmin | hmin
  · rcases le_or_gt (I.max' hIne) (J.max' hJne) with hmax | hmax
    · rcases eq_or_lt_of_le hmin with hmin_eq | hmin_lt
      · exfalso; apply hIJ; intro w hw
        rw [eq_Icc_min'_max' hI, Finset.mem_Icc] at hw
        rw [eq_Icc_min'_max' hJ, Finset.mem_Icc]
        exact ⟨hmin_eq ▸ hw.1, hw.2.trans hmax⟩
      · have hmin_not : I.min' hIne ∉ I ∩ J := fun h ↦ by
          have := Finset.min'_le J _ (Finset.mem_inter.mp h).2
          exact not_lt_of_ge this hmin_lt
        have hmax_in : I.max' hIne ∈ I ∩ J :=
          Finset.mem_inter.mpr ⟨Finset.max'_mem I hIne,
            mem_of_mem_discreteIntervals hJ hx.2 (Finset.max'_mem J hJne)
              (Finset.le_max' I x hx.1) hmax⟩
        have hmax_lt : (I.max' hIne).val < n - 1 := by
          rcases eq_or_lt_of_le hmax with hmax_eq | hmax_lt
          · exfalso; apply hJI; intro w hw
            rw [eq_Icc_min'_max' hJ, Finset.mem_Icc] at hw
            rw [eq_Icc_min'_max' hI, Finset.mem_Icc]
            exact ⟨hmin_lt.le.trans hw.1, hmax_eq ▸ hw.2⟩
          · have : (J.max' hJne).val ≤ n - 1 := Nat.le_sub_one_of_lt (J.max' hJne).isLt
            have : (I.max' hIne).val < (J.max' hJne).val := hmax_lt
            omega
        rw [ite_eq_left hmin_not, ite_eq_right (not_not.mpr hmax_in), ite_eq_right hmax_lt.ne]
        norm_num
    · exfalso; apply hJI; intro w hw
      rw [eq_Icc_min'_max' hJ, Finset.mem_Icc] at hw
      rw [eq_Icc_min'_max' hI, Finset.mem_Icc]
      exact ⟨hmin.trans hw.1, hw.2.trans hmax.le⟩
  · rcases eq_or_lt_of_le hmin with hmin_eq | hmin_lt
    · exfalso
      rcases le_total (I.max' hIne) (J.max' hJne) with hmax | hmax
      · apply hIJ; intro w hw
        rw [eq_Icc_min'_max' hI, Finset.mem_Icc] at hw
        rw [eq_Icc_min'_max' hJ, Finset.mem_Icc]
        exact ⟨hmin_eq.symm ▸ hw.1, hw.2.trans hmax⟩
      · apply hJI; intro w hw
        rw [eq_Icc_min'_max' hJ, Finset.mem_Icc] at hw
        rw [eq_Icc_min'_max' hI, Finset.mem_Icc]
        exact ⟨hmin_eq ▸ hw.1, hw.2.trans hmax⟩
    · have hmin_pos : (I.min' hIne).val ≠ 0 := by
        have : (J.min' hJne).val < (I.min' hIne).val := hmin_lt
        omega
      have hmin_in : I.min' hIne ∈ I ∩ J :=
        Finset.mem_inter.mpr ⟨Finset.min'_mem I hIne,
          mem_of_mem_discreteIntervals hJ (Finset.min'_mem J hJne) hx.2 hmin
            (Finset.min'_le I x hx.1)⟩
      have hmax_not : I.max' hIne ∉ I ∩ J := fun h ↦ by
        have hmax_J := (Finset.mem_inter.mp h).2
        apply hIJ; intro w hw
        rw [eq_Icc_min'_max' hI, Finset.mem_Icc] at hw
        exact mem_of_mem_discreteIntervals hJ
          (Finset.mem_inter.mp hmin_in).2 hmax_J hw.1 hw.2
      rw [ite_eq_right (not_not.mpr hmin_in), ite_eq_right hmin_pos, ite_eq_left hmax_not]
      norm_num

end DiscreteIntervals

/-! ### 2. Discrete Polynomial Subspaces and Orthogonal Projections -/

section DiscretePolynomials

/-- Discrete monomial vector `b_j = (1^j, 2^j, ..., m^j)` in `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def monomialVec (m j : ℕ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun t : Fin m ↦ ((t.val + 1 : ℕ) : ℝ) ^ j)

theorem monomialVec_def (m j : ℕ) :
    monomialVec m j = WithLp.toLp 2 (fun t : Fin m ↦ ((t.val + 1 : ℕ) : ℝ) ^ j) := by
  rw [monomialVec]

@[simp]
theorem monomialVec_apply (m j : ℕ) (t : Fin m) :
    monomialVec m j t = ((t.val + 1 : ℕ) : ℝ) ^ j := by
  rw [monomialVec_def]

/-- Discrete polynomial subspace `S^{(r)}_m = Span(b_0, ..., b_r) ⊆ ℝ^m`. -/
noncomputable def polySubspace (m r : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
  Submodule.span ℝ (Set.range fun j : Fin (r + 1) ↦ monomialVec m j.val)

theorem polySubspace_def (m r : ℕ) :
    polySubspace m r = Submodule.span ℝ (Set.range fun j : Fin (r + 1) ↦ monomialVec m j.val) := by
  rw [polySubspace]

/-- Discrete monomial vector restricted to `I ⊆ Fin n` (zero off `I`). -/
noncomputable def intervalMonomialVec (n : ℕ) (I : Finset (Fin n)) (j : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun t : Fin n ↦ if t ∈ I then ((t.val + 1 : ℕ) : ℝ) ^ j else 0)

theorem intervalMonomialVec_def (n : ℕ) (I : Finset (Fin n)) (j : ℕ) :
    intervalMonomialVec n I j =
      WithLp.toLp 2 (fun t : Fin n ↦ if t ∈ I then ((t.val + 1 : ℕ) : ℝ) ^ j else 0) := by
  rw [intervalMonomialVec]

@[simp]
theorem intervalMonomialVec_apply (n : ℕ) (I : Finset (Fin n)) (j : ℕ) (t : Fin n) :
    intervalMonomialVec n I j t = if t ∈ I then ((t.val + 1 : ℕ) : ℝ) ^ j else 0 := by
  rw [intervalMonomialVec_def]

/-- Subspace of vectors supported on `I` whose restriction to `I` is a discrete polynomial of
degree at most `r`. -/
noncomputable def polyOnInterval (n r : ℕ) (I : Finset (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (Set.range fun j : Fin (r + 1) ↦ intervalMonomialVec n I j.val)

theorem polyOnInterval_def (n r : ℕ) (I : Finset (Fin n)) :
    polyOnInterval n r I =
      Submodule.span ℝ (Set.range fun j : Fin (r + 1) ↦ intervalMonomialVec n I j.val) := by
  rw [polyOnInterval]

theorem polyOnInterval_univ (n r : ℕ) :
    polyOnInterval n r Finset.univ = polySubspace n r := by
  rw [polyOnInterval_def, polySubspace_def]
  congr 1; ext v
  simp only [Set.mem_range]
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    ext t; simp
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    ext t; simp

/-- Monotonicity of `polySubspace` in the degree `r`. -/
theorem polySubspace_mono {m r s : ℕ} (hrs : r ≤ s) :
    polySubspace m r ≤ polySubspace m s := by
  rw [polySubspace_def, polySubspace_def, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact Submodule.subset_span ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.add_le_add_right hrs 1)⟩, rfl⟩

/-- Monotonicity of `polyOnInterval` in the degree `r`. -/
theorem polyOnInterval_mono {n r s : ℕ} (hrs : r ≤ s) (I : Finset (Fin n)) :
    polyOnInterval n r I ≤ polyOnInterval n s I := by
  rw [polyOnInterval_def, polyOnInterval_def, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact Submodule.subset_span ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.add_le_add_right hrs 1)⟩, rfl⟩

/-- Every vector in `polyOnInterval n r I` vanishes outside `I`. -/
theorem apply_eq_zero_of_mem_polyOnInterval {n r : ℕ} {I : Finset (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ polyOnInterval n r I) {t : Fin n} (ht : t ∉ I) :
    v t = 0 := by
  rw [polyOnInterval_def] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    simp [ht]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

/-- The `i`-th entry `(P^{(|I|, r)} y_I)_i` of the orthogonal projection of `y_I` onto discrete
polynomials of degree at most `r` on `I`. -/
noncomputable def localPolyProj {n : ℕ} (r : ℕ) (I : Finset (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  ((polyOnInterval n r I).starProjection y) i

theorem localPolyProj_def {n : ℕ} (r : ℕ) (I : Finset (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    localPolyProj r I y i = ((polyOnInterval n r I).starProjection y) i := by
  rw [localPolyProj]

@[simp]
theorem localPolyProj_add {n : ℕ} (r : ℕ) (I : Finset (Fin n))
    (y z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    localPolyProj r I (y + z) i = localPolyProj r I y i + localPolyProj r I z i := by
  simp only [localPolyProj_def, map_add, PiLp.add_apply]

@[simp]
theorem localPolyProj_sub {n : ℕ} (r : ℕ) (I : Finset (Fin n))
    (y z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    localPolyProj r I (y - z) i = localPolyProj r I y i - localPolyProj r I z i := by
  simp only [localPolyProj_def, map_sub, PiLp.sub_apply]

@[simp]
theorem localPolyProj_neg {n : ℕ} (r : ℕ) (I : Finset (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    localPolyProj r I (-y) i = -localPolyProj r I y i := by
  simp only [localPolyProj_def, map_neg, PiLp.neg_apply]

@[simp]
theorem localPolyProj_smul {n : ℕ} (r : ℕ) (I : Finset (Fin n))
    (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    localPolyProj r I (c • y) i = c * localPolyProj r I y i := by
  simp only [localPolyProj_def, map_smul, PiLp.smul_apply, smul_eq_mul]

/-- Local average `overline{y}_I = (∑ j ∈ I, y j) / |I|`. -/
noncomputable def localMean {n : ℕ} (I : Finset (Fin n)) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ j ∈ I, y j) / (I.card : ℝ)

theorem localMean_def {n : ℕ} (I : Finset (Fin n)) (y : EuclideanSpace ℝ (Fin n)) :
    localMean I y = (∑ j ∈ I, y j) / (I.card : ℝ) := by
  rw [localMean]

@[simp]
theorem localMean_neg {n : ℕ} (I : Finset (Fin n)) (y : EuclideanSpace ℝ (Fin n)) :
    localMean I (-y) = -localMean I y := by
  simp [localMean_def, Finset.sum_neg_distrib, neg_div]

/-- At degree `r = 0`, `localPolyProj 0 I y i` equals the local mean `localMean I y` for `i ∈ I`. -/
theorem localPolyProj_zero_eq_localMean {n : ℕ} {I : Finset (Fin n)} (hI : I.Nonempty)
    (y : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hi : i ∈ I) :
    localPolyProj 0 I y i = localMean I y := by
  rw [localPolyProj_def, localMean_def]
  let u : EuclideanSpace ℝ (Fin n) := intervalMonomialVec n I 0
  have hu_mem : u ∈ polyOnInterval n 0 I := by
    rw [polyOnInterval_def]
    exact Submodule.subset_span ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩
  have hu_span : polyOnInterval n 0 I = ℝ ∙ u := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem))
    rw [polyOnInterval_def, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hk : k = 0 := Fin.ext (by omega)
    subst hk; exact Submodule.mem_span_singleton_self u
  have hu_norm_sq : ‖u‖ ^ 2 = (I.card : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ t : Fin n, (u t) ^ 2
        = ∑ t : Fin n, (if t ∈ I then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          by_cases ht : t ∈ I <;> simp [u, ht]
      _ = (I.card : ℝ) := by simp
  have hproj : (polyOnInterval n 0 I).starProjection y =
      ((∑ j ∈ I, y j) / (I.card : ℝ)) • u := by
    have hmem : ((∑ j ∈ I, y j) / (I.card : ℝ)) • u ∈ polyOnInterval n 0 I :=
      Submodule.smul_mem _ _ hu_mem
    refine Submodule.eq_starProjection_of_mem_orthogonal hmem ?_
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [hu_span, Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    have huv : inner ℝ u y = ∑ j ∈ I, y j := by
      rw [PiLp.inner_apply]
      calc ∑ t : Fin n, inner ℝ (u t) (y t)
          = ∑ t : Fin n, (if t ∈ I then y t else 0) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            by_cases ht : t ∈ I <;> simp [u, ht, RCLike.inner_apply]
        _ = ∑ j ∈ I, y j := by simp [Finset.sum_ite_mem]
    have huu : inner ℝ u u = (I.card : ℝ) := by
      rw [real_inner_self_eq_norm_sq, hu_norm_sq]
    rw [inner_smul_left, inner_sub_right, real_inner_smul_right, huv, huu]
    have hcard_ne : (I.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hI.card_pos).ne'
    simp only [starRingEnd_apply, star_trivial]
    field_simp [hcard_ne]
    ring
  rw [hproj, PiLp.smul_apply, smul_eq_mul]
  simp [u, hi]

/-- Vectors in `polyOnInterval n r I` are fixed by `localPolyProj r I`. -/
theorem localPolyProj_eq_self_of_mem {n r : ℕ} {I : Finset (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ polyOnInterval n r I) (i : Fin n) :
    localPolyProj r I v i = v i := by
  rw [localPolyProj_def, Submodule.starProjection_eq_self_iff.mpr hv]

/-- At singleton `{i}`, for every `r ≥ 0`, `localPolyProj r {i} y i = y i`. -/
@[simp]
theorem localPolyProj_singleton {n r : ℕ} (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    localPolyProj r ({i} : Finset (Fin n)) y i = y i := by
  have he_mem : EuclideanSpace.single i (1 : ℝ) ∈ polyOnInterval n r {i} := by
    rw [polyOnInterval_def]
    have h0 : intervalMonomialVec n {i} 0 = EuclideanSpace.single i (1 : ℝ) := by
      ext t
      by_cases ht : t = i
      · subst ht; simp
      · simp [ht]
    rw [← h0]
    exact Submodule.subset_span ⟨⟨0, Nat.zero_lt_succ r⟩, rfl⟩
  have hsingle : (polyOnInterval n r {i}).starProjection y =
      y i • EuclideanSpace.single i (1 : ℝ) := by
    refine Submodule.eq_starProjection_of_mem_orthogonal (Submodule.smul_mem _ _ he_mem) ?_
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hv_zero : ∀ t ≠ i, v t = 0 := fun t ht ↦
      apply_eq_zero_of_mem_polyOnInterval hv (by simp [ht])
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp [RCLike.inner_apply]
    · intro t _ ht; simp [hv_zero t ht, RCLike.inner_apply]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [localPolyProj_def, hsingle, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  simp

end DiscretePolynomials

/-! ### 3. Total Variation Denoising and Higher-Order Total Variation -/

section TotalVariation

/-- First-order discrete total variation `TV(θ) = ∑_{i=1}^{n-1} |θ_{i+1} - θ_i|`. -/
noncomputable def tv {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k : Fin (n - 1), |θ ⟨k.val + 1, by omega⟩ - θ ⟨k.val, by omega⟩|

theorem tv_def {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    tv θ = ∑ k : Fin (n - 1), |θ ⟨k.val + 1, by omega⟩ - θ ⟨k.val, by omega⟩| := by
  rw [tv]

theorem tv_nonneg {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) : 0 ≤ tv θ :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp]
theorem tv_neg {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) : tv (-θ) = tv θ := by
  simp only [tv_def, PiLp.neg_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_sub_neg, abs_sub_comm]

/-- Univariate TVD / Fused Lasso objective `L(θ) = (1/2) ∑_i (y_i - θ_i)^2 + λ TV(θ)`. -/
noncomputable def tvdObjective {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, (y i - θ i) ^ 2 + lam * tv θ

theorem tvdObjective_def {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    tvdObjective y lam θ = (1 / 2 : ℝ) * ∑ i : Fin n, (y i - θ i) ^ 2 + lam * tv θ := by
  rw [tvdObjective]

@[simp]
theorem tvdObjective_neg {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    tvdObjective (-y) lam (-θ) = tvdObjective y lam θ := by
  simp only [tvdObjective_def, PiLp.neg_apply, tv_neg]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Predicate asserting `θhat` is a global minimizer of the TVD objective for `(y, lam)`. -/
def IsTvdMinimizer {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (θhat : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ θ : EuclideanSpace ℝ (Fin n), tvdObjective y lam θhat ≤ tvdObjective y lam θ

theorem isTvdMinimizer_def {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (θhat : EuclideanSpace ℝ (Fin n)) :
    IsTvdMinimizer y lam θhat ↔
      ∀ θ : EuclideanSpace ℝ (Fin n), tvdObjective y lam θhat ≤ tvdObjective y lam θ := by
  rw [IsTvdMinimizer]

theorem IsTvdMinimizer.neg {n : ℕ} {y θhat : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (h : IsTvdMinimizer y lam θhat) : IsTvdMinimizer (-y) lam (-θhat) := by
  rw [isTvdMinimizer_def] at h ⊢
  intro θ
  rw [tvdObjective_neg]
  conv_rhs => rw [← neg_neg θ, tvdObjective_neg]
  exact h (-θ)

/-- Restriction of `y : EuclideanSpace ℝ (Fin n)` to the discrete interval `[a : b]` (`a ≤ b`)
with cardinality `b.val - a.val + 1`. -/
noncomputable def restrictIcc {n : ℕ} (a b : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (b.val - a.val + 1)) :=
  WithLp.toLp 2 (fun t : Fin (b.val - a.val + 1) ↦ y ⟨a.val + t.val, by omega⟩)

theorem restrictIcc_def {n : ℕ} (a b : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    restrictIcc a b y =
      WithLp.toLp 2 (fun t : Fin (b.val - a.val + 1) ↦ y ⟨a.val + t.val, by omega⟩) := by
  rw [restrictIcc]

@[simp]
theorem restrictIcc_apply {n : ℕ} (a b : Fin n) (y : EuclideanSpace ℝ (Fin n))
    (t : Fin (b.val - a.val + 1)) :
    restrictIcc a b y t = y ⟨a.val + t.val, by omega⟩ := by
  rw [restrictIcc_def]

/-- Higher-order discrete difference vector `D^{(r)}(θ) ∈ ℝ^{n - r}`. -/
noncomputable def discreteDiff {n : ℕ} (r : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n - r)) :=
  WithLp.toLp 2 fun k : Fin (n - r) ↦
    (fwdDiff 1)^[r] (fun m : ℕ ↦ if h : m < n then θ ⟨m, h⟩ else 0) k.val

theorem discreteDiff_def {n : ℕ} (r : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    discreteDiff r θ = WithLp.toLp 2 fun k : Fin (n - r) ↦
      (fwdDiff 1)^[r] (fun m : ℕ ↦ if h : m < n then θ ⟨m, h⟩ else 0) k.val := by
  rw [discreteDiff]

@[simp]
theorem discreteDiff_apply {n : ℕ} (r : ℕ) (θ : EuclideanSpace ℝ (Fin n)) (k : Fin (n - r)) :
    discreteDiff r θ k =
      (fwdDiff 1)^[r] (fun m : ℕ ↦ if h : m < n then θ ⟨m, h⟩ else 0) k.val := by
  rw [discreteDiff_def]

theorem discreteDiff_zero_apply {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) (k : Fin (n - 0)) :
    discreteDiff 0 θ k = θ ⟨k.val, by omega⟩ := by
  simp [discreteDiff_apply]

theorem discreteDiff_succ_apply {n r : ℕ} (θ : EuclideanSpace ℝ (Fin n)) (k : Fin (n - (r + 1))) :
    discreteDiff (r + 1) θ k =
      discreteDiff r θ ⟨k.val + 1, by omega⟩ - discreteDiff r θ ⟨k.val, by omega⟩ := by
  simp only [discreteDiff_apply, Function.iterate_succ_apply', fwdDiff]

/-- Normalized `r`-th order total variation `TV^{(r)}(θ) = n^{r - 1} |D^{(r)}(θ)|_1`. -/
noncomputable def totalVariation {n : ℕ} (r : ℕ) (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (n : ℝ) ^ (r - 1) * ∑ k : Fin (n - r), |discreteDiff r θ k|

theorem totalVariation_def {n : ℕ} (r : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    totalVariation r θ = (n : ℝ) ^ (r - 1) * ∑ k : Fin (n - r), |discreteDiff r θ k| := by
  rw [totalVariation]

theorem totalVariation_nonneg {n : ℕ} (r : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ totalVariation r θ := by
  rw [totalVariation_def]
  exact mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

theorem totalVariation_one_eq_tv {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    totalVariation 1 θ = tv θ := by
  rw [totalVariation_def, tv_def, Nat.sub_self, pow_zero, one_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [discreteDiff_succ_apply, discreteDiff_zero_apply, discreteDiff_zero_apply]

/-- Interval-restricted `r`-th order total variation
`TV^{(r)}(θ_I) = |I|^{r-1} |D^{(r)}(θ_I)|_1`. -/
noncomputable def intervalTotalVariation {n : ℕ} (r : ℕ) (I : Finset (Fin n))
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if hI : I ∈ discreteIntervals n then
    let hne := nonempty_of_mem_discreteIntervals hI
    totalVariation r (restrictIcc (I.min' hne) (I.max' hne) θ)
  else 0

theorem intervalTotalVariation_def {n : ℕ} (r : ℕ) (I : Finset (Fin n))
    (θ : EuclideanSpace ℝ (Fin n)) :
    intervalTotalVariation r I θ =
      if hI : I ∈ discreteIntervals n then
        let hne := nonempty_of_mem_discreteIntervals hI
        totalVariation r (restrictIcc (I.min' hne) (I.max' hne) θ)
      else 0 := by
  rw [intervalTotalVariation]

theorem intervalTotalVariation_nonneg {n : ℕ} (r : ℕ) (I : Finset (Fin n))
    (θ : EuclideanSpace ℝ (Fin n)) : 0 ≤ intervalTotalVariation r I θ := by
  rw [intervalTotalVariation_def]
  split_ifs
  · exact totalVariation_nonneg _ _
  · exact le_rfl

end TotalVariation

/-! ### 4. Minmax Trend Filtering and Local Bias-Variance Quantities -/

section MinmaxTrendFiltering

/-- Nonempty finset of discrete intervals `J ⊆ Fin n` containing `i`. -/
def intervalsContaining {n : ℕ} (i : Fin n) : Finset (Finset (Fin n)) :=
  (discreteIntervals n).filter (fun J ↦ i ∈ J)

theorem intervalsContaining_def {n : ℕ} (i : Fin n) :
    intervalsContaining i = (discreteIntervals n).filter (fun J ↦ i ∈ J) := by
  rw [intervalsContaining]

theorem intervalsContaining_nonempty {n : ℕ} (i : Fin n) : (intervalsContaining i).Nonempty :=
  ⟨{i}, by
    rw [intervalsContaining_def, Finset.mem_filter]
    exact ⟨singleton_mem_discreteIntervals i, Finset.mem_singleton_self i⟩⟩

@[simp]
theorem mem_intervalsContaining {n : ℕ} {i : Fin n} {J : Finset (Fin n)} :
    J ∈ intervalsContaining i ↔ J ∈ discreteIntervals n ∧ i ∈ J := by
  rw [intervalsContaining_def, Finset.mem_filter]

/-- Nonempty finset of discrete subintervals `I ⊆ J` containing `i`. -/
def subintervalsContaining {n : ℕ} (i : Fin n) (J : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  (discreteIntervals n).filter (fun I ↦ i ∈ I ∧ I ⊆ J)

theorem subintervalsContaining_def {n : ℕ} (i : Fin n) (J : Finset (Fin n)) :
    subintervalsContaining i J = (discreteIntervals n).filter (fun I ↦ i ∈ I ∧ I ⊆ J) := by
  rw [subintervalsContaining]

theorem subintervalsContaining_nonempty {n : ℕ} {i : Fin n} {J : Finset (Fin n)} (hi : i ∈ J) :
    (subintervalsContaining i J).Nonempty :=
  ⟨{i}, by
    rw [subintervalsContaining_def, Finset.mem_filter]
    exact ⟨singleton_mem_discreteIntervals i, Finset.mem_singleton_self i,
      Finset.singleton_subset_iff.mpr hi⟩⟩

@[simp]
theorem mem_subintervalsContaining {n : ℕ} {i : Fin n} {I J : Finset (Fin n)} :
    I ∈ subintervalsContaining i J ↔ I ∈ discreteIntervals n ∧ i ∈ I ∧ I ⊆ J := by
  rw [subintervalsContaining_def, Finset.mem_filter]

/-- Symmetric discrete interval `[i ± h] = [max (i - h) 0 : min (i + h) (n - 1)]` in `Fin n`. -/
def symmInterval {n : ℕ} (i : Fin n) (h : ℕ) : Finset (Fin n) :=
  Finset.Icc ⟨i.val - h, by omega⟩ ⟨min (i.val + h) (n - 1), by omega⟩

theorem symmInterval_def {n : ℕ} (i : Fin n) (h : ℕ) :
    symmInterval i h =
      Finset.Icc ⟨i.val - h, by omega⟩ ⟨min (i.val + h) (n - 1), by omega⟩ := by
  rw [symmInterval]

@[simp]
theorem mem_symmInterval {n : ℕ} {i t : Fin n} {h : ℕ} :
    t ∈ symmInterval i h ↔ i.val - h ≤ t.val ∧ t.val ≤ min (i.val + h) (n - 1) := by
  simp [symmInterval_def, Finset.mem_Icc, Fin.le_def]

@[simp]
theorem symmInterval_zero {n : ℕ} (i : Fin n) : symmInterval i 0 = {i} := by
  ext t
  simp only [mem_symmInterval, Finset.mem_singleton, Fin.ext_iff, Nat.sub_zero, add_zero]
  omega

theorem self_mem_symmInterval {n : ℕ} (i : Fin n) (h : ℕ) : i ∈ symmInterval i h := by
  rw [mem_symmInterval]; have := i.isLt; omega

theorem symmInterval_mem_discreteIntervals {n : ℕ} (i : Fin n) (h : ℕ) :
    symmInterval i h ∈ discreteIntervals n :=
  Icc_mem_discreteIntervals (Fin.mk_le_mk.mpr (by have := i.isLt; omega))

theorem symmInterval_mono {n : ℕ} (i : Fin n) {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) :
    symmInterval i h₁ ⊆ symmInterval i h₂ := by
  intro t ht
  rw [mem_symmInterval] at ht ⊢
  omega

theorem symmInterval_eq_univ_of_le {n : ℕ} (i : Fin n) {h : ℕ} (hn : n ≤ h) :
    symmInterval i h = Finset.univ := by
  ext t
  simp only [mem_symmInterval, Finset.mem_univ, iff_true]
  have hi : i.val < n := i.isLt
  have ht : t.val < n := t.isLt
  omega

/-- Dyadic symmetric interval collection `I_i = {{i}} ∪ {[i ± 2^j] : j ∈ ℕ}` for DSMTF
(`\label{eq:dsmtfclass}`). -/
def dsmtfIntervals {n : ℕ} (i : Fin n) : Finset (Finset (Fin n)) :=
  insert ({i} : Finset (Fin n))
    ((Finset.range (Nat.clog 2 n + 1)).image fun j ↦ symmInterval i (2 ^ j))

theorem dsmtfIntervals_def {n : ℕ} (i : Fin n) :
    dsmtfIntervals i = insert ({i} : Finset (Fin n))
      ((Finset.range (Nat.clog 2 n + 1)).image fun j ↦ symmInterval i (2 ^ j)) := by
  rw [dsmtfIntervals]

theorem singleton_mem_dsmtfIntervals {n : ℕ} (i : Fin n) :
    ({i} : Finset (Fin n)) ∈ dsmtfIntervals i :=
  Finset.mem_insert_self _ _

theorem mem_dsmtfIntervals_iff {n : ℕ} {i : Fin n} {I : Finset (Fin n)} :
    I ∈ dsmtfIntervals i ↔ I = {i} ∨ ∃ j : ℕ, I = symmInterval i (2 ^ j) := by
  rw [dsmtfIntervals_def, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨j, _, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨j, rfl⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact Or.inl rfl
    · right
      by_cases hj : j < Nat.clog 2 n + 1
      · exact ⟨j, Finset.mem_range.mpr hj, rfl⟩
      · refine ⟨Nat.clog 2 n, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
        have h1 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog one_lt_two n
        have h2 : n ≤ 2 ^ j := h1.trans (Nat.pow_le_pow_right two_pos (by omega))
        rw [symmInterval_eq_univ_of_le i h1, symmInterval_eq_univ_of_le i h2]

theorem symmInterval_two_pow_mem_dsmtfIntervals {n : ℕ} (i : Fin n) (j : ℕ) :
    symmInterval i (2 ^ j) ∈ dsmtfIntervals i :=
  mem_dsmtfIntervals_iff.mpr (Or.inr ⟨j, rfl⟩)

/-- Admissibility of a finite collection `S_i` of discrete intervals at location `i`: nonempty,
every member is a discrete interval containing `i`, and `S_i` is closed under intersection. -/
def IsClosedIntervalAt {n : ℕ} (i : Fin n) (S : Finset (Finset (Fin n))) : Prop :=
  S.Nonempty ∧ (∀ I ∈ S, I ∈ discreteIntervals n ∧ i ∈ I) ∧
    (∀ J₁ ∈ S, ∀ J₂ ∈ S, J₁ ∩ J₂ ∈ S)

theorem isClosedIntervalAt_iff {n : ℕ} {i : Fin n} {S : Finset (Finset (Fin n))} :
    IsClosedIntervalAt i S ↔ S.Nonempty ∧ (∀ I ∈ S, I ∈ discreteIntervals n ∧ i ∈ I) ∧
      (∀ J₁ ∈ S, ∀ J₂ ∈ S, J₁ ∩ J₂ ∈ S) := by
  rw [IsClosedIntervalAt]

/-- Full MTF interval class `intervalsContaining i` is closed under intersection. -/
theorem isClosedIntervalAt_intervalsContaining {n : ℕ} (i : Fin n) :
    IsClosedIntervalAt i (intervalsContaining i) := by
  refine ⟨intervalsContaining_nonempty i, fun I hI ↦ mem_intervalsContaining.mp hI, ?_⟩
  intro J₁ h₁ J₂ h₂
  obtain ⟨hJ₁, hi₁⟩ := mem_intervalsContaining.mp h₁
  obtain ⟨hJ₂, hi₂⟩ := mem_intervalsContaining.mp h₂
  exact mem_intervalsContaining.mpr
    ⟨inter_mem_discreteIntervals hJ₁ hJ₂ ⟨i, Finset.mem_inter.mpr ⟨hi₁, hi₂⟩⟩,
      Finset.mem_inter.mpr ⟨hi₁, hi₂⟩⟩

/-- Admissibility of an interval family `S : Fin n → Finset (Finset (Fin n))` for general MTF
(`\label{defn:minmaxfgen}`). -/
def IsClosedIntervalFamily {n : ℕ} (S : Fin n → Finset (Finset (Fin n))) : Prop :=
  ∀ i : Fin n, IsClosedIntervalAt i (S i)

theorem isClosedIntervalFamily_iff {n : ℕ} {S : Fin n → Finset (Finset (Fin n))} :
    IsClosedIntervalFamily S ↔ ∀ i : Fin n, IsClosedIntervalAt i (S i) := by
  rw [IsClosedIntervalFamily]

theorem isClosedIntervalFamily_intervalsContaining (n : ℕ) :
    IsClosedIntervalFamily (intervalsContaining (n := n)) :=
  fun i ↦ isClosedIntervalAt_intervalsContaining i

/-- Subcollection `{I ∈ S | I ⊆ J}`. -/
def familySubintervals {n : ℕ} (S : Finset (Finset (Fin n))) (J : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  S.filter (fun I ↦ I ⊆ J)

theorem familySubintervals_def {n : ℕ} (S : Finset (Finset (Fin n))) (J : Finset (Fin n)) :
    familySubintervals S J = S.filter (fun I ↦ I ⊆ J) := by
  rw [familySubintervals]

@[simp]
theorem mem_familySubintervals {n : ℕ} {S : Finset (Finset (Fin n))} {I J : Finset (Fin n)} :
    I ∈ familySubintervals S J ↔ I ∈ S ∧ I ⊆ J := by
  rw [familySubintervals_def, Finset.mem_filter]

theorem familySubintervals_nonempty {n : ℕ} {S : Finset (Finset (Fin n))}
    {J : Finset (Fin n)} (hJ : J ∈ S) : (familySubintervals S J).Nonempty :=
  ⟨J, mem_familySubintervals.mpr ⟨hJ, Finset.Subset.rfl⟩⟩

theorem familySubintervals_intervalsContaining {n : ℕ} (i : Fin n) (J : Finset (Fin n)) :
    familySubintervals (intervalsContaining i) J = subintervalsContaining i J := by
  ext I
  simp only [mem_familySubintervals, mem_intervalsContaining, mem_subintervalsContaining]
  tauto

/-- Penalized local polynomial projection term `(P^{(|I|, r)} y_I)_i + sgn * 2λ C_{I,J} / |I|`. -/
noncomputable def minmaxIntervalTerm {n : ℕ} (r : ℕ) (lam sgn : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) (I J : Finset (Fin n)) : ℝ :=
  localPolyProj r I y i + sgn * (2 * lam) * intervalCoeff I J / (I.card : ℝ)

theorem minmaxIntervalTerm_def {n : ℕ} (r : ℕ) (lam sgn : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) (I J : Finset (Fin n)) :
    minmaxIntervalTerm r lam sgn y i I J =
      localPolyProj r I y i + sgn * (2 * lam) * intervalCoeff I J / (I.card : ℝ) := by
  rw [minmaxIntervalTerm]

/-- Inner minimum over `I ∈ S_i, I ⊆ J` for general-family MTF (`\label{eq:defn}`). -/
noncomputable def familyInnerMin {n : ℕ} (S_i : Finset (Finset (Fin n))) (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) (J : Finset (Fin n)) : ℝ :=
  if h : J ∈ S_i then
    (familySubintervals S_i J).inf' (familySubintervals_nonempty h)
      fun I ↦ minmaxIntervalTerm r lam 1 y i I J
  else 0

/-- Inner maximum over `I ∈ S_i, I ⊆ J` for general-family MTF (`\label{eq:defn}`). -/
noncomputable def familyInnerMax {n : ℕ} (S_i : Finset (Finset (Fin n))) (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) (J : Finset (Fin n)) : ℝ :=
  if h : J ∈ S_i then
    (familySubintervals S_i J).sup' (familySubintervals_nonempty h)
      fun I ↦ minmaxIntervalTerm r lam (-1) y i I J
  else 0

theorem familyInnerMin_def {n : ℕ} (S_i : Finset (Finset (Fin n))) (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) (J : Finset (Fin n)) :
    familyInnerMin S_i r lam y i J =
      if h : J ∈ S_i then
        (familySubintervals S_i J).inf' (familySubintervals_nonempty h)
          fun I ↦ minmaxIntervalTerm r lam 1 y i I J
      else 0 := by
  rw [familyInnerMin]

theorem familyInnerMax_def {n : ℕ} (S_i : Finset (Finset (Fin n))) (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) (J : Finset (Fin n)) :
    familyInnerMax S_i r lam y i J =
      if h : J ∈ S_i then
        (familySubintervals S_i J).sup' (familySubintervals_nonempty h)
          fun I ↦ minmaxIntervalTerm r lam (-1) y i I J
      else 0 := by
  rw [familyInnerMax]

/-- Max-min lower bound for general-family MTF over `S_i` (`\label{eq:defn}`). -/
noncomputable def familyLower {n : ℕ} (S_i : Finset (Finset (Fin n))) (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  if h : S_i.Nonempty then
    S_i.sup' h fun J ↦ familyInnerMin S_i r lam y i J
  else 0

/-- Min-max upper bound for general-family MTF over `S_i` (`\label{eq:defn}`). -/
noncomputable def familyUpper {n : ℕ} (S_i : Finset (Finset (Fin n))) (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  if h : S_i.Nonempty then
    S_i.inf' h fun J ↦ familyInnerMax S_i r lam y i J
  else 0

theorem familyLower_def {n : ℕ} (S_i : Finset (Finset (Fin n))) (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    familyLower S_i r lam y i =
      if h : S_i.Nonempty then S_i.sup' h fun J ↦ familyInnerMin S_i r lam y i J else 0 := by
  rw [familyLower]

theorem familyUpper_def {n : ℕ} (S_i : Finset (Finset (Fin n))) (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    familyUpper S_i r lam y i =
      if h : S_i.Nonempty then S_i.inf' h fun J ↦ familyInnerMax S_i r lam y i J else 0 := by
  rw [familyUpper]

/-- Predicate defining a Minmax Trend Filtering estimator over interval family `S`
(`\label{defn:minmaxfgen}`). -/
def IsFamilyMinmaxTrendFilter {n : ℕ} (S : Fin n → Finset (Finset (Fin n))) (r : ℕ)
    (lam : ℝ) (y θhat : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin n, familyLower (S i) r lam y i ≤ θhat i ∧ θhat i ≤ familyUpper (S i) r lam y i

theorem isFamilyMinmaxTrendFilter_iff {n : ℕ} {S : Fin n → Finset (Finset (Fin n))} {r : ℕ}
    {lam : ℝ} {y θhat : EuclideanSpace ℝ (Fin n)} :
    IsFamilyMinmaxTrendFilter S r lam y θhat ↔
      ∀ i : Fin n, familyLower (S i) r lam y i ≤ θhat i ∧ θhat i ≤ familyUpper (S i) r lam y i := by
  rw [IsFamilyMinmaxTrendFilter]

/-- Inner minimum over `I ⊆ J` (`i ∈ I`) for the max-min lower bound. -/
noncomputable def minmaxInnerMin {n : ℕ} (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) (J : Finset (Fin n)) : ℝ :=
  if h : i ∈ J then
    (subintervalsContaining i J).inf' (subintervalsContaining_nonempty h)
      fun I ↦ minmaxIntervalTerm r lam 1 y i I J
  else 0

/-- Inner maximum over `I ⊆ J` (`i ∈ I`) for the min-max upper bound. -/
noncomputable def minmaxInnerMax {n : ℕ} (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) (J : Finset (Fin n)) : ℝ :=
  if h : i ∈ J then
    (subintervalsContaining i J).sup' (subintervalsContaining_nonempty h)
      fun I ↦ minmaxIntervalTerm r lam (-1) y i I J
  else 0

theorem minmaxInnerMin_def {n : ℕ} (r : ℕ) (lam : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (i : Fin n) (J : Finset (Fin n)) :
    minmaxInnerMin r lam y i J =
      if h : i ∈ J then
        (subintervalsContaining i J).inf' (subintervalsContaining_nonempty h)
          fun I ↦ minmaxIntervalTerm r lam 1 y i I J
      else 0 := by
  rw [minmaxInnerMin]

theorem minmaxInnerMax_def {n : ℕ} (r : ℕ) (lam : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (i : Fin n) (J : Finset (Fin n)) :
    minmaxInnerMax r lam y i J =
      if h : i ∈ J then
        (subintervalsContaining i J).sup' (subintervalsContaining_nonempty h)
          fun I ↦ minmaxIntervalTerm r lam (-1) y i I J
      else 0 := by
  rw [minmaxInnerMax]

/-- Max-min lower bound of full Minmax Trend Filtering at `i`. -/
noncomputable def minmaxLower {n : ℕ} (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  (intervalsContaining i).sup' (intervalsContaining_nonempty i) fun J ↦
    minmaxInnerMin r lam y i J

/-- Min-max upper bound of full Minmax Trend Filtering at `i`. -/
noncomputable def minmaxUpper {n : ℕ} (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  (intervalsContaining i).inf' (intervalsContaining_nonempty i) fun J ↦
    minmaxInnerMax r lam y i J

theorem minmaxLower_def {n : ℕ} (r : ℕ) (lam : ℝ) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    minmaxLower r lam y i =
      (intervalsContaining i).sup' (intervalsContaining_nonempty i) fun J ↦
        minmaxInnerMin r lam y i J := by
  rw [minmaxLower]

theorem minmaxUpper_def {n : ℕ} (r : ℕ) (lam : ℝ) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    minmaxUpper r lam y i =
      (intervalsContaining i).inf' (intervalsContaining_nonempty i) fun J ↦
        minmaxInnerMax r lam y i J := by
  rw [minmaxUpper]

/-- Predicate defining a full Minmax Trend Filtering estimator of order `r` and parameter `lam`. -/
def IsMinmaxTrendFilter {n : ℕ} (r : ℕ) (lam : ℝ)
    (y θhat : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin n, minmaxLower r lam y i ≤ θhat i ∧ θhat i ≤ minmaxUpper r lam y i

theorem isMinmaxTrendFilter_iff {n : ℕ} (r : ℕ) (lam : ℝ)
    (y θhat : EuclideanSpace ℝ (Fin n)) :
    IsMinmaxTrendFilter r lam y θhat ↔
      ∀ i : Fin n, minmaxLower r lam y i ≤ θhat i ∧ θhat i ≤ minmaxUpper r lam y i := by
  rw [IsMinmaxTrendFilter]

/-- General-family positive `r`-th order bias `Bias^{(r)}_+(i, J, θ^*)` over `S_i`. -/
noncomputable def familyBiasPos {n : ℕ} (S_i : Finset (Finset (Fin n))) (r : ℕ) (i : Fin n)
    (J : Finset (Fin n)) (θstar : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : J ∈ S_i then
    (familySubintervals S_i J).sup' (familySubintervals_nonempty h)
      fun I ↦ localPolyProj r I θstar i - θstar i
  else 0

/-- General-family negative `r`-th order bias `Bias^{(r)}_-(i, J, θ^*)` over `S_i`. -/
noncomputable def familyBiasNeg {n : ℕ} (S_i : Finset (Finset (Fin n))) (r : ℕ) (i : Fin n)
    (J : Finset (Fin n)) (θstar : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : J ∈ S_i then
    (familySubintervals S_i J).inf' (familySubintervals_nonempty h)
      fun I ↦ localPolyProj r I θstar i - θstar i
  else 0

theorem familyBiasPos_def {n : ℕ} (S_i : Finset (Finset (Fin n))) (r : ℕ) (i : Fin n)
    (J : Finset (Fin n)) (θstar : EuclideanSpace ℝ (Fin n)) :
    familyBiasPos S_i r i J θstar =
      if h : J ∈ S_i then
        (familySubintervals S_i J).sup' (familySubintervals_nonempty h)
          fun I ↦ localPolyProj r I θstar i - θstar i
      else 0 := by
  rw [familyBiasPos]

theorem familyBiasNeg_def {n : ℕ} (S_i : Finset (Finset (Fin n))) (r : ℕ) (i : Fin n)
    (J : Finset (Fin n)) (θstar : EuclideanSpace ℝ (Fin n)) :
    familyBiasNeg S_i r i J θstar =
      if h : J ∈ S_i then
        (familySubintervals S_i J).inf' (familySubintervals_nonempty h)
          fun I ↦ localPolyProj r I θstar i - θstar i
      else 0 := by
  rw [familyBiasNeg]

/-- Local positive `r`-th order bias `Bias^{(r)}_+(i, J, θ^*)`. -/
noncomputable def biasPos {n : ℕ} (r : ℕ) (i : Fin n) (J : Finset (Fin n))
    (θstar : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : i ∈ J then
    (subintervalsContaining i J).sup' (subintervalsContaining_nonempty h)
      fun I ↦ localPolyProj r I θstar i - θstar i
  else 0

/-- Local negative `r`-th order bias `Bias^{(r)}_-(i, J, θ^*)`. -/
noncomputable def biasNeg {n : ℕ} (r : ℕ) (i : Fin n) (J : Finset (Fin n))
    (θstar : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : i ∈ J then
    (subintervalsContaining i J).inf' (subintervalsContaining_nonempty h)
      fun I ↦ localPolyProj r I θstar i - θstar i
  else 0

theorem biasPos_def {n : ℕ} (r : ℕ) (i : Fin n) (J : Finset (Fin n))
    (θstar : EuclideanSpace ℝ (Fin n)) :
    biasPos r i J θstar =
      if h : i ∈ J then
        (subintervalsContaining i J).sup' (subintervalsContaining_nonempty h)
          fun I ↦ localPolyProj r I θstar i - θstar i
      else 0 := by
  rw [biasPos]

theorem biasNeg_def {n : ℕ} (r : ℕ) (i : Fin n) (J : Finset (Fin n))
    (θstar : EuclideanSpace ℝ (Fin n)) :
    biasNeg r i J θstar =
      if h : i ∈ J then
        (subintervalsContaining i J).inf' (subintervalsContaining_nonempty h)
          fun I ↦ localPolyProj r I θstar i - θstar i
      else 0 := by
  rw [biasNeg]

theorem biasPos_nonneg {n : ℕ} (r : ℕ) {i : Fin n} {J : Finset (Fin n)} (hi : i ∈ J)
    (θstar : EuclideanSpace ℝ (Fin n)) : 0 ≤ biasPos r i J θstar := by
  rw [biasPos_def]
  split_ifs
  have hmem : ({i} : Finset (Fin n)) ∈ subintervalsContaining i J :=
    mem_subintervalsContaining.mpr ⟨singleton_mem_discreteIntervals i,
      Finset.mem_singleton_self i, Finset.singleton_subset_iff.mpr hi⟩
  have h0 : localPolyProj r {i} θstar i - θstar i = 0 := by simp
  exact h0.symm.trans_le (Finset.le_sup' (fun I ↦ localPolyProj r I θstar i - θstar i) hmem)

theorem biasNeg_nonpos {n : ℕ} (r : ℕ) {i : Fin n} {J : Finset (Fin n)} (hi : i ∈ J)
    (θstar : EuclideanSpace ℝ (Fin n)) : biasNeg r i J θstar ≤ 0 := by
  rw [biasNeg_def]
  split_ifs
  have hmem : ({i} : Finset (Fin n)) ∈ subintervalsContaining i J :=
    mem_subintervalsContaining.mpr ⟨singleton_mem_discreteIntervals i,
      Finset.mem_singleton_self i, Finset.singleton_subset_iff.mpr hi⟩
  have h0 : localPolyProj r {i} θstar i - θstar i = 0 := by simp
  exact (Finset.inf'_le (fun I ↦ localPolyProj r I θstar i - θstar i) hmem).trans h0.le

/-- Finite set of all interval-index pairs `(I, j)` with `I ∈ discreteIntervals n` and `j ∈ I`. -/
def effPairs (n : ℕ) : Finset (Finset (Fin n) × Fin n) :=
  (discreteIntervals n).biUnion fun I ↦ I.image (fun j ↦ (I, j))

theorem effPairs_def (n : ℕ) :
    effPairs n = (discreteIntervals n).biUnion fun I ↦ I.image (fun j ↦ (I, j)) := by
  rw [effPairs]

theorem effPairs_nonempty {n : ℕ} (hn : 0 < n) : (effPairs n).Nonempty := by
  let i0 : Fin n := ⟨0, hn⟩
  refine ⟨({i0}, i0), ?_⟩
  rw [effPairs_def, Finset.mem_biUnion]
  exact ⟨{i0}, singleton_mem_discreteIntervals i0,
    Finset.mem_image.mpr ⟨i0, Finset.mem_singleton_self i0, rfl⟩⟩

theorem mem_effPairs {n : ℕ} {I : Finset (Fin n)} {j : Fin n} :
    (I, j) ∈ effPairs n ↔ I ∈ discreteIntervals n ∧ j ∈ I := by
  rw [effPairs_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨I', hI', hj⟩
    rw [Finset.mem_image] at hj
    rcases hj with ⟨k, hk, hEq⟩
    cases hEq
    exact ⟨hI', hk⟩
  · rintro ⟨hI, hj⟩
    exact ⟨I, hI, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩

/-- Location-specific effective noise `M_i^{(r)} = max_{I ∈ S_i} |(P^{(|I|, r)} ε_I)_i| √|I|`. -/
noncomputable def localEffNoise {n : ℕ} (S_i : Finset (Finset (Fin n))) (r : ℕ) (i : Fin n)
    (eps : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : S_i.Nonempty then
    S_i.sup' h fun I ↦ |localPolyProj r I eps i| * Real.sqrt (I.card : ℝ)
  else 0

theorem localEffNoise_def {n : ℕ} (S_i : Finset (Finset (Fin n))) (r : ℕ) (i : Fin n)
    (eps : EuclideanSpace ℝ (Fin n)) :
    localEffNoise S_i r i eps =
      if h : S_i.Nonempty then
        S_i.sup' h fun I ↦ |localPolyProj r I eps i| * Real.sqrt (I.card : ℝ)
      else 0 := by
  rw [localEffNoise]

theorem localEffNoise_nonneg {n : ℕ} (S_i : Finset (Finset (Fin n))) (r : ℕ) (i : Fin n)
    (eps : EuclideanSpace ℝ (Fin n)) : 0 ≤ localEffNoise S_i r i eps := by
  rw [localEffNoise_def]
  split_ifs with h
  · obtain ⟨I, hI⟩ := h
    exact (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)).trans
      (Finset.le_sup' (fun K ↦ |localPolyProj r K eps i| * Real.sqrt (K.card : ℝ)) hI)
  · exact le_rfl

/-- Effective noise variable `M^{(r)} = max_{I ∈ I, j ∈ I} |(P^{(|I|, r)} ε_I)_j| √|I|`. -/
noncomputable def effNoise {n : ℕ} (r : ℕ) (eps : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : 0 < n then
    (effPairs n).sup' (effPairs_nonempty h) fun p ↦
      |localPolyProj r p.1 eps p.2| * Real.sqrt (p.1.card : ℝ)
  else 0

theorem effNoise_def {n : ℕ} (r : ℕ) (eps : EuclideanSpace ℝ (Fin n)) :
    effNoise r eps =
      if h : 0 < n then
        (effPairs n).sup' (effPairs_nonempty h) fun p ↦
          |localPolyProj r p.1 eps p.2| * Real.sqrt (p.1.card : ℝ)
      else 0 := by
  rw [effNoise]

theorem effNoise_nonneg {n : ℕ} (r : ℕ) (eps : EuclideanSpace ℝ (Fin n)) :
    0 ≤ effNoise r eps := by
  rw [effNoise_def]
  split_ifs with hn
  · let i0 : Fin n := ⟨0, hn⟩
    let f : Finset (Fin n) × Fin n → ℝ :=
      fun p ↦ |localPolyProj r p.1 eps p.2| * Real.sqrt (p.1.card : ℝ)
    have hi0 : ({i0}, i0) ∈ effPairs n :=
      mem_effPairs.mpr ⟨singleton_mem_discreteIntervals i0, Finset.mem_singleton_self i0⟩
    calc (0 : ℝ) ≤ f ({i0}, i0) := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
      _ ≤ (effPairs n).sup' (effPairs_nonempty hn) f := Finset.le_sup' f hi0
  · exact le_rfl

theorem abs_localPolyProj_mul_sqrt_le_effNoise {n : ℕ} (r : ℕ)
    (eps : EuclideanSpace ℝ (Fin n)) {I : Finset (Fin n)} (hI : I ∈ discreteIntervals n)
    {j : Fin n} (hj : j ∈ I) :
    |localPolyProj r I eps j| * Real.sqrt (I.card : ℝ) ≤ effNoise r eps := by
  have hn : 0 < n := Fin.pos j
  rw [effNoise_def]
  split_ifs
  let f : Finset (Fin n) × Fin n → ℝ :=
    fun p ↦ |localPolyProj r p.1 eps p.2| * Real.sqrt (p.1.card : ℝ)
  exact Finset.le_sup' f (mem_effPairs.mpr ⟨hI, hj⟩)

theorem localEffNoise_le_effNoise {n : ℕ} {S_i : Finset (Finset (Fin n))} (r : ℕ) (i : Fin n)
    (hS : ∀ I ∈ S_i, I ∈ discreteIntervals n ∧ i ∈ I) (eps : EuclideanSpace ℝ (Fin n)) :
    localEffNoise S_i r i eps ≤ effNoise r eps := by
  rw [localEffNoise_def]
  split_ifs with h
  · refine Finset.sup'_le h _ fun I hI ↦ ?_
    obtain ⟨hI_int, hiI⟩ := hS I hI
    exact abs_localPolyProj_mul_sqrt_le_effNoise r eps hI_int hiI
  · exact effNoise_nonneg r eps

/-- Interior indicator `1(i ∉ {1, n})`, equal to `1` when `0 < i.val ∧ i.val + 1 < n` and `0`
at the global endpoints. -/
noncomputable def interiorIndicator {n : ℕ} (i : Fin n) : ℝ :=
  if 0 < i.val ∧ i.val + 1 < n then 1 else 0

theorem interiorIndicator_def {n : ℕ} (i : Fin n) :
    interiorIndicator i = if 0 < i.val ∧ i.val + 1 < n then 1 else 0 := by
  rw [interiorIndicator]

theorem interiorIndicator_nonneg {n : ℕ} (i : Fin n) : 0 ≤ interiorIndicator i := by
  rw [interiorIndicator_def]; split_ifs <;> norm_num

theorem interiorIndicator_le_one {n : ℕ} (i : Fin n) : interiorIndicator i ≤ 1 := by
  rw [interiorIndicator_def]; split_ifs <;> norm_num

/-- Standard-error formula parameterized by a noise-bound scalar `M`:
`M * 1(i ∉ {1, n}) / √Dist(i, ∂J) + M / √|J| + M^2 / (4λ) + 2λ / |J|`. -/
noncomputable def localSEOfNoise {n : ℕ} (M : ℝ) (i : Fin n) (J : Finset (Fin n))
    (lam : ℝ) : ℝ :=
  interiorIndicator i * (M / Real.sqrt (distBoundary i J : ℝ)) +
    M / Real.sqrt (J.card : ℝ) + M ^ 2 / (4 * lam) + 2 * lam / (J.card : ℝ)

theorem localSEOfNoise_def {n : ℕ} (M : ℝ) (i : Fin n) (J : Finset (Fin n)) (lam : ℝ) :
    localSEOfNoise M i J lam =
      interiorIndicator i * (M / Real.sqrt (distBoundary i J : ℝ)) +
        M / Real.sqrt (J.card : ℝ) + M ^ 2 / (4 * lam) + 2 * lam / (J.card : ℝ) := by
  rw [localSEOfNoise]

/-- Local standard error `SE^{(r)}(i, J, λ)` from Proposition `prop:determ`. -/
noncomputable def localSE {n : ℕ} (r : ℕ) (i : Fin n) (J : Finset (Fin n)) (lam : ℝ)
    (eps : EuclideanSpace ℝ (Fin n)) : ℝ :=
  localSEOfNoise (effNoise r eps) i J lam

theorem localSE_def {n : ℕ} (r : ℕ) (i : Fin n) (J : Finset (Fin n)) (lam : ℝ)
    (eps : EuclideanSpace ℝ (Fin n)) :
    localSE r i J lam eps =
      interiorIndicator i * (effNoise r eps / Real.sqrt (distBoundary i J : ℝ)) +
        effNoise r eps / Real.sqrt (J.card : ℝ) +
        (effNoise r eps) ^ 2 / (4 * lam) + 2 * lam / (J.card : ℝ) := by
  rw [localSE, localSEOfNoise_def]

/-- Local standard deviation `SD^{(r)}(i, J, λ)` from Theorem `thm:maingeneral`
(`\label{sec:mainresult}`). -/
noncomputable def localSD {n : ℕ} (C_r sigma : ℝ) (i : Fin n) (J : Finset (Fin n))
    (lam : ℝ) : ℝ :=
  C_r * sigma * Real.sqrt (Real.log (n : ℝ)) *
      (interiorIndicator i / Real.sqrt (distBoundary i J : ℝ) +
        1 / Real.sqrt (J.card : ℝ)) +
    C_r * sigma ^ 2 * Real.log (n : ℝ) / lam + 2 * lam / (J.card : ℝ)

theorem localSD_def {n : ℕ} (C_r sigma : ℝ) (i : Fin n) (J : Finset (Fin n)) (lam : ℝ) :
    localSD C_r sigma i J lam =
      C_r * sigma * Real.sqrt (Real.log (n : ℝ)) *
          (interiorIndicator i / Real.sqrt (distBoundary i J : ℝ) +
            1 / Real.sqrt (J.card : ℝ)) +
        C_r * sigma ^ 2 * Real.log (n : ℝ) / lam + 2 * lam / (J.card : ℝ) := by
  rw [localSD]

end MinmaxTrendFiltering

end Papers.arxiv_2410_03041

end
