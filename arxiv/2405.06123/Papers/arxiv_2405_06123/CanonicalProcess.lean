module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Crescenzo, Paola Paraggio,
   "Modelling the random spreading of fake news through a two-dimensional time-inhomogeneous
   birth-death process", arXiv:2405.06123v1, https://arxiv.org/abs/2405.06123. Original paper
   copyright (c) 2024 the author(s); accepted in Mathematical Methods in the Applied Sciences,
   copyright John Wiley & Sons Ltd., licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06123.KolmogorovKernel
public import Papers.arxiv_2405_06123.Model
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension

import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Moment Integrability and Canonical Markov Path-Space Realization (`arXiv:2405.06123v1`)

This module establishes discrete expectation summation (`hasSum_integral_stateProb`) and all-order
`MemLp` integrability (`memLp_spreaders`, `memLp_inactives`) for any
`IsTwoDimBirthDeathProcess`, and constructs a genuine continuous-time Markov path-space
probability measure `(canonicalMeasure, canonicalSpreaders, canonicalInactives)` via
`MeasureTheory.projectiveLimitExtension` applied to the consistent finite-dimensional
Markov cylinder distributions built from `transKernel`.

## Main declarations

* `Papers.arxiv_2405_06123.hasSum_integral_stateProb`:
  discrete `HasSum` expectation formula against `stateProb`.
* `Papers.arxiv_2405_06123.memLp_spreaders` and `Papers.arxiv_2405_06123.memLp_inactives`:
  finite-`Lp` integrability of `X(t)` and `Y(t)` for every `p : ℝ≥0`.
* `Papers.arxiv_2405_06123.CanonicalSpace`, `canonicalMeasure`,
  `canonicalSpreaders`, `canonicalInactives`, `instIsTwoDimBirthDeathProcessCanonical`:
  canonical Markovian realization of `IsTwoDimBirthDeathProcess` for all continuous nonnegative
  intensities.

## Source correspondence

* `Paper-MMAS-arXiv.tex`, Section 2,
  existence and moment integrability of the Markov process `(X(t), Y(t))` governed by Eq. (1)
  and Eqs. (2)–(3).
-/

public section

open MeasureTheory Filter
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal

namespace Papers.arxiv_2405_06123

section MomentIntegrability

/-- Discrete expectation representation for functions of `(X(t), Y(t))` that are summable
against `stateProb`. -/
theorem hasSum_integral_stateProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ) {t : ℝ}
    (hX : Measurable (X t)) (hY : Measurable (Y t)) (f : ℕ × ℕ → ℝ)
    (hf : Summable (fun p : ℕ × ℕ ↦ |f p| * stateProb P X Y t p.1 p.2)) :
    Integrable (fun ω ↦ f (X t ω, Y t ω)) P ∧
      HasSum (fun p : ℕ × ℕ ↦ f p * stateProb P X Y t p.1 p.2)
        (∫ ω, f (X t ω, Y t ω) ∂P) := by
  have hXY : Measurable (fun ω ↦ (X t ω, Y t ω)) := hX.prodMk hY
  let ν : Measure (ℕ × ℕ) := P.map fun ω ↦ (X t ω, Y t ω)
  have hmass : ∀ p : ℕ × ℕ, ν {p} = ENNReal.ofReal (stateProb P X Y t p.1 p.2) := fun p ↦ by
    rw [Measure.map_apply hXY (measurableSet_singleton p), stateProb_def,
      MeasureTheory.ofReal_measureReal]
    congr 1; ext ω; simp [Prod.ext_iff]
  have hint_ν : Integrable f ν := by
    refine ⟨AEStronglyMeasurable.of_discrete, ?_⟩
    rw [hasFiniteIntegral_def, lintegral_countable']
    have hle : (∑' p : ℕ × ℕ, (‖f p‖ₑ : ℝ≥0∞) * ν {p}) =
        ∑' p : ℕ × ℕ, ENNReal.ofReal (|f p| * stateProb P X Y t p.1 p.2) :=
      tsum_congr fun p ↦ by
        rw [hmass p, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _)]
    have htsum_eq :
        (∑' p : ℕ × ℕ, ENNReal.ofReal (|f p| * stateProb P X Y t p.1 p.2)) =
          ENNReal.ofReal (∑' p : ℕ × ℕ, |f p| * stateProb P X Y t p.1 p.2) :=
      (ENNReal.ofReal_tsum_of_nonneg
        (fun p : ℕ × ℕ ↦ mul_nonneg (abs_nonneg _) (stateProb_nonneg P X Y t p.1 p.2)) hf).symm
    rw [hle, htsum_eq]
    exact ENNReal.ofReal_lt_top
  have hint_P : Integrable (fun ω ↦ f (X t ω, Y t ω)) P :=
    (integrable_map_measure hint_ν.aestronglyMeasurable hXY.aemeasurable).mp hint_ν
  refine ⟨hint_P, ?_⟩
  have hsum_f : Summable (fun p : ℕ × ℕ ↦ f p * stateProb P X Y t p.1 p.2) :=
    Summable.of_norm_bounded hf fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stateProb_nonneg P X Y t p.1 p.2)]
  have hint_eq : ∫ ω, f (X t ω, Y t ω) ∂P =
      ∑' p : ℕ × ℕ, f p * stateProb P X Y t p.1 p.2 := by
    rw [← integral_map hXY.aemeasurable hint_ν.aestronglyMeasurable, integral_countable hint_ν]
    exact tsum_congr fun p ↦ by
      rw [smul_eq_mul, mul_comm, measureReal_def, hmass p,
        ENNReal.toReal_ofReal (stateProb_nonneg P X Y t p.1 p.2)]
  simpa [hint_eq] using hsum_f.hasSum

private lemma memLp_coord_of_le_add {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    (coord : ℕ × ℕ → ℕ) (hcoord : ∀ q : ℕ × ℕ, coord q ≤ q.1 + q.2)
    (p : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun ω ↦ (coord (X t ω, Y t ω) : ℝ)) (p : ℝ≥0∞) P := by
  have hX := IsTwoDimBirthDeathProcess.measurable_X (P := P) (X := X) (Y := Y)
    (lam := lam) (mu := mu) (j := j) t ht
  have hY := IsTwoDimBirthDeathProcess.measurable_Y (P := P) (X := X) (Y := Y)
    (lam := lam) (mu := mu) (j := j) t ht
  let r : ℕ := max 1 ⌈(p : ℝ)⌉₊
  have hp_le_r : (p : ℝ≥0∞) ≤ (r : ℝ≥0∞) := by
    have hpr : (p : ℝ) ≤ (r : ℝ) :=
      (Nat.le_ceil (p : ℝ)).trans (by exact_mod_cast le_max_right 1 ⌈(p : ℝ)⌉₊)
    exact ENNReal.coe_le_coe.mpr (by exact_mod_cast hpr)
  suffices hmem_r : MemLp (fun ω ↦ (coord (X t ω, Y t ω) : ℝ)) (r : ℝ≥0∞) P from
    hmem_r.mono_exponent hp_le_r
  obtain ⟨_, _, hmom⟩ := uniform_moment_bound_stateProb P X Y hlam hmu hlam_nn hmu_nn j r ht
  obtain ⟨hsum, _⟩ := hmom t ⟨ht, le_rfl⟩
  have hsum_c : Summable (fun q : ℕ × ℕ ↦ |(coord q : ℝ) ^ r| * stateProb P X Y t q.1 q.2) := by
    refine Summable.of_nonneg_of_le (fun q ↦ mul_nonneg (abs_nonneg _)
      (stateProb_nonneg P X Y t q.1 q.2)) (fun q ↦ ?_) hsum
    rw [abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) r)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hcoord q) r)
      (stateProb_nonneg P X Y t q.1 q.2)
  have hint := (hasSum_integral_stateProb P X Y hX hY (fun q ↦ (coord q : ℝ) ^ r) hsum_c).1
  have hr0 : (r : ℝ≥0∞) ≠ 0 := mod_cast (show r ≠ 0 by positivity)
  have hmeas : Measurable (fun ω ↦ (coord (X t ω, Y t ω) : ℝ)) :=
    (Measurable.of_discrete (f := fun q : ℕ × ℕ ↦ (coord q : ℝ))).comp (hX.prodMk hY)
  rw [← integrable_norm_rpow_iff hmeas.aestronglyMeasurable hr0 (ENNReal.natCast_ne_top r)]
  refine hint.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _), ENNReal.toReal_natCast, Real.rpow_natCast]

/-- Finite-`Lp` integrability `MemLp (fun ω ↦ (X t ω : ℝ)) p P` of the spreader count for every
finite exponent `p : ℝ≥0` and `t ≥ 0`. -/
theorem memLp_spreaders {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    (p : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun ω ↦ (X t ω : ℝ)) (p : ℝ≥0∞) P :=
  memLp_coord_of_le_add P X Y hlam hmu hlam_nn hmu_nn j Prod.fst (fun q ↦ Nat.le_add_right q.1 q.2)
    p ht

/-- Finite-`Lp` integrability `MemLp (fun ω ↦ (Y t ω : ℝ)) p P` of the inactive count for every
finite exponent `p : ℝ≥0` and `t ≥ 0`. -/
theorem memLp_inactives {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    (p : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun ω ↦ (Y t ω : ℝ)) (p : ℝ≥0∞) P :=
  memLp_coord_of_le_add P X Y hlam hmu hlam_nn hmu_nn j Prod.snd (fun q ↦ Nat.le_add_left q.2 q.1)
    p ht

end MomentIntegrability

/-! ### Concrete continuous-time Markov path-space realization via Kolmogorov extension -/

section CanonicalRealization

/-- Canonical path space `ℝ → ℕ × ℕ` for the continuous-time Markov process realization. -/
abbrev CanonicalSpace : Type := ℝ → ℕ × ℕ

private noncomputable def sortedPathPairs (I : Finset ℝ) (y : ∀ _ : I, ℕ × ℕ) :
    List (ℝ × (ℕ × ℕ)) :=
  (I.sort (· ≤ ·)).attach.map fun s ↦ (s.1, y ⟨s.1, (Finset.mem_sort (· ≤ ·)).mp s.2⟩)

private lemma sortedPathPairs_map_fst (I : Finset ℝ) (y : ∀ _ : I, ℕ × ℕ) :
    (sortedPathPairs I y).map Prod.fst = I.sort (· ≤ ·) := by
  refine List.ext_getElem (by simp [sortedPathPairs]) fun i hi₁ hi₂ ↦ ?_
  simp [sortedPathPairs]

private lemma sortedPathPairs_pairwise (I : Finset ℝ) (y : ∀ _ : I, ℕ × ℕ) :
    ((sortedPathPairs I y).map Prod.fst).Pairwise (· ≤ ·) := by
  rw [sortedPathPairs_map_fst]
  exact I.pairwise_sort (· ≤ ·)

private lemma sortedPathPairs_pairwise_lt (I : Finset ℝ) (y : ∀ _ : I, ℕ × ℕ) :
    ((sortedPathPairs I y).map Prod.fst).Pairwise (· < ·) := by
  rw [sortedPathPairs_map_fst]
  exact I.sortedLT_sort.pairwise

private lemma mem_sortedPathPairs {I : Finset ℝ} {y : ∀ _ : I, ℕ × ℕ} {p : ℝ × (ℕ × ℕ)} :
    p ∈ sortedPathPairs I y ↔ ∃ h : p.1 ∈ I, p.2 = y ⟨p.1, h⟩ := by
  simp only [sortedPathPairs, List.mem_map, List.mem_attach, true_and]
  constructor
  · rintro ⟨⟨s, hs⟩, rfl⟩; exact ⟨(Finset.mem_sort (· ≤ ·)).mp hs, rfl⟩
  · rintro ⟨h, hp2⟩
    exact ⟨⟨p.1, (Finset.mem_sort (· ≤ ·)).mpr h⟩, Prod.ext rfl hp2.symm⟩

private noncomputable def insertTimeState (u : ℝ) (x : ℕ × ℕ) :
    List (ℝ × (ℕ × ℕ)) → List (ℝ × (ℕ × ℕ))
  | [] => [(u, x)]
  | (v, y) :: l => if u ≤ v then (u, x) :: (v, y) :: l else (v, y) :: insertTimeState u x l

private lemma insertTimeState_map_fst (u : ℝ) (x : ℕ × ℕ) (l : List (ℝ × (ℕ × ℕ))) :
    (insertTimeState u x l).map Prod.fst = (l.map Prod.fst).orderedInsert (· ≤ ·) u := by
  induction l with
  | nil => simp [insertTimeState]
  | cons p rest ih =>
    rcases p with ⟨v, y⟩
    dsimp only [insertTimeState, List.map_cons]
    split_ifs with h <;> simp [List.orderedInsert_cons, h, ih]

private lemma mem_insertTimeState {u : ℝ} {x : ℕ × ℕ} {l : List (ℝ × (ℕ × ℕ))}
    {p : ℝ × (ℕ × ℕ)} : p ∈ insertTimeState u x l ↔ p = (u, x) ∨ p ∈ l := by
  induction l with
  | nil => simp [insertTimeState]
  | cons q rest ih =>
    rcases q with ⟨v, y⟩; dsimp only [insertTimeState]
    split_ifs <;> [simp [or_left_comm, or_comm]; (simp only [List.mem_cons, ih]; tauto)]

private lemma finset_sort_insert {I : Finset ℝ} {u : ℝ} (hu : u ∉ I) :
    (insert u I).sort (· ≤ ·) = (I.sort (· ≤ ·)).orderedInsert (· ≤ ·) u := by
  refine ((Finset.sort_perm_toList (insert u I) (· ≤ ·)).trans ?_).eq_of_pairwise'
    (Finset.pairwise_sort _ _) ((Finset.pairwise_sort I (· ≤ ·)).orderedInsert u _)
  have hperm : List.Perm (insert u I).toList (u :: I.toList) := by
    rw [← Multiset.coe_eq_coe, Finset.coe_toList]
    change (insert u I).val = u ::ₘ (I.toList : Multiset ℝ)
    rw [Finset.coe_toList, Finset.insert_val_of_notMem hu]
  exact hperm.trans (((Finset.sort_perm_toList I (· ≤ ·)).symm.cons u).trans
    (List.perm_orderedInsert (· ≤ ·) u (I.sort (· ≤ ·))).symm)

private lemma list_pair_eq_of_map_fst_eq {L₁ L₂ : List (ℝ × (ℕ × ℕ))}
    (hfst : L₁.map Prod.fst = L₂.map Prod.fst)
    (hsnd : ∀ p ∈ L₁, ∀ q ∈ L₂, p.1 = q.1 → p.2 = q.2) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons _ _ => simp at hfst
  | cons p₁ rest₁ ih =>
    cases L₂ with
    | nil => simp at hfst
    | cons p₂ rest₂ =>
      simp only [List.map_cons, List.cons.injEq] at hfst
      have hp : p₁ = p₂ := Prod.ext hfst.1 (hsnd p₁ (by simp) p₂ (by simp) hfst.1)
      have hrest : rest₁ = rest₂ := ih hfst.2 fun p hp1 q hq2 heq ↦
        hsnd p (List.mem_cons_of_mem _ hp1) q (List.mem_cons_of_mem _ hq2) heq
      rw [hp, hrest]

private noncomputable def insertPathVal {I : Finset ℝ} (u : ℝ) (y : ∀ _ : I, ℕ × ℕ)
    (x : ℕ × ℕ) : ∀ _ : ↥(insert u I), ℕ × ℕ :=
  fun s ↦ if h : s.1 = u then x else y ⟨s.1, (Finset.mem_insert.mp s.2).resolve_left h⟩

private lemma sortedPathPairs_insert {I : Finset ℝ} {u : ℝ} (hu : u ∉ I)
    (y : ∀ _ : I, ℕ × ℕ) (x : ℕ × ℕ) :
    sortedPathPairs (insert u I) (insertPathVal u y x) =
      insertTimeState u x (sortedPathPairs I y) := by
  refine list_pair_eq_of_map_fst_eq ?_ ?_
  · rw [sortedPathPairs_map_fst, insertTimeState_map_fst, sortedPathPairs_map_fst]
    exact finset_sort_insert hu
  · intro p hp q hq hpq
    obtain ⟨hpI, hp2⟩ := mem_sortedPathPairs.mp hp
    rw [hp2]
    rcases mem_insertTimeState.mp hq with rfl | hqI
    · simp [insertPathVal, hpq]
    · obtain ⟨hqI, hq2⟩ := mem_sortedPathPairs.mp hqI
      have hne : p.1 ≠ u := fun heq ↦ hu (heq ▸ hpq ▸ hqI)
      simp only [insertPathVal, dite_eq_right hne, hq2]
      exact congrArg y (Subtype.ext hpq)

private noncomputable def piInsertEquiv {I : Finset ℝ} {u : ℝ} (hu : u ∉ I) :
    (∀ _ : ↥(insert u I), ℕ × ℕ) ≃ (ℕ × ℕ) × (∀ _ : I, ℕ × ℕ) where
  toFun z := (z ⟨u, Finset.mem_insert_self u I⟩,
    Finset.restrict₂ (π := fun _ : ℝ ↦ ℕ × ℕ) (I.subset_insert u) z)
  invFun p := insertPathVal u p.2 p.1
  left_inv z := by
    funext s
    dsimp only [insertPathVal, Finset.restrict₂_def]
    split_ifs with h
    · exact congrArg z (Subtype.ext h).symm
    · rfl
  right_inv p := by
    rcases p with ⟨x, y⟩
    refine Prod.ext (by simp [insertPathVal]) ?_
    funext s
    have hs : s.1 ≠ u := fun h ↦ hu (h ▸ s.2)
    simp [insertPathVal, hs]

private noncomputable def bdChainProd (lam mu : ℝ → ℝ) (s : ℝ) (x : ℕ × ℕ) :
    List (ℝ × (ℕ × ℕ)) → ℝ
  | [] => 1
  | (u, y) :: l => transKernel lam mu (max 0 s) (max 0 u) x y * bdChainProd lam mu u y l

private lemma bdChainProd_nonneg {lam mu : ℝ → ℝ}
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (s : ℝ) (x : ℕ × ℕ) (l : List (ℝ × (ℕ × ℕ))) :
    0 ≤ bdChainProd lam mu s x l := by
  induction l generalizing s x with
  | nil => simp [bdChainProd]
  | cons p rest ih =>
    rcases p with ⟨u, y⟩
    exact mul_nonneg (transKernel_nonneg hlam_nn hmu_nn (le_max_left 0 s) _ x y) (ih u y)

private lemma hasSum_bdChainProd_insertTimeState {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (s u : ℝ) (hsu : max 0 s ≤ max 0 u) (x : ℕ × ℕ) (l : List (ℝ × (ℕ × ℕ)))
    (hs_l : ∀ p ∈ l, max 0 s ≤ max 0 p.1) (hl : (l.map Prod.fst).Pairwise (· ≤ ·)) :
    HasSum (fun z : ℕ × ℕ ↦ bdChainProd lam mu s x (insertTimeState u z l))
      (bdChainProd lam mu s x l) := by
  induction l generalizing s x with
  | nil =>
    simp only [insertTimeState, bdChainProd, mul_one]
    exact hasSum_transKernel_eq_one hlam hmu hlam_nn hmu_nn (le_max_left 0 s) hsu x
  | cons p rest ih =>
    rcases p with ⟨v, y⟩
    dsimp only [insertTimeState]
    have hsv : max 0 s ≤ max 0 v := hs_l (v, y) List.mem_cons_self
    split_ifs with huv
    · simp only [bdChainProd]
      simpa only [mul_assoc] using (hasSum_transKernel_mul_transKernel hlam hmu
        (le_max_left 0 s) hsu (max_le_max_left 0 huv) x y).mul_right
        (bdChainProd lam mu v y rest)
    · have hvu : v ≤ u := le_of_not_ge huv
      simp only [bdChainProd]
      have hv_rest : ∀ q ∈ rest, max 0 v ≤ max 0 q.1 := fun q hq ↦
        max_le_max_left 0 ((List.pairwise_cons.mp hl).1 q.1 (List.mem_map_of_mem hq))
      exact (ih v (max_le_max_left 0 hvu) y hv_rest (List.pairwise_cons.mp hl).2).mul_left _

private noncomputable def bdSortedWeight (lam mu : ℝ → ℝ) (j : ℕ) (I : Finset ℝ)
    (y : ∀ _ : I, ℕ × ℕ) : ℝ :=
  bdChainProd lam mu 0 (j, 0) (sortedPathPairs I y)

private lemma bdSortedWeight_nonneg {lam mu : ℝ → ℝ}
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) (I : Finset ℝ) (y : ∀ _ : I, ℕ × ℕ) :
    0 ≤ bdSortedWeight lam mu j I y :=
  bdChainProd_nonneg hlam_nn hmu_nn 0 (j, 0) (sortedPathPairs I y)

private noncomputable def canonicalProjectiveFamily (lam mu : ℝ → ℝ) (j : ℕ)
    (I : Finset ℝ) : Measure (∀ _ : I, ℕ × ℕ) :=
  Measure.sum fun y : (∀ _ : I, ℕ × ℕ) ↦
    ENNReal.ofReal (bdSortedWeight lam mu j I y) • Measure.dirac y

private lemma canonicalProjectiveFamily_singleton (lam mu : ℝ → ℝ) (j : ℕ)
    (I : Finset ℝ) (y : ∀ _ : I, ℕ × ℕ) :
    canonicalProjectiveFamily lam mu j I {y} =
      ENNReal.ofReal (bdSortedWeight lam mu j I y) := by
  rw [canonicalProjectiveFamily]
  exact Measure.sum_smul_dirac_singleton

private lemma canonicalProjectiveFamily_insert {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) (I : Finset ℝ) {u : ℝ} (hu : u ∉ I) :
    canonicalProjectiveFamily lam mu j I =
      (canonicalProjectiveFamily lam mu j (insert u I)).map
        (Finset.restrict₂ (π := fun _ : ℝ ↦ ℕ × ℕ) (I.subset_insert u)) := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  have hm : Measurable (Finset.restrict₂ (π := fun _ : ℝ ↦ ℕ × ℕ) (I.subset_insert u)) :=
    Finset.measurable_restrict₂ (I.subset_insert u)
  rw [canonicalProjectiveFamily_singleton, Measure.map_apply hm (measurableSet_singleton y),
    canonicalProjectiveFamily, Measure.sum_apply _ (hm (measurableSet_singleton y))]
  have hpre : ∀ z : (∀ _ : ↥(insert u I), ℕ × ℕ),
      (ENNReal.ofReal (bdSortedWeight lam mu j (insert u I) z) • Measure.dirac z)
        (Finset.restrict₂ (π := fun _ : ℝ ↦ ℕ × ℕ) (I.subset_insert u) ⁻¹' {y}) =
        if Finset.restrict₂ (π := fun _ : ℝ ↦ ℕ × ℕ) (I.subset_insert u) z = y
          then ENNReal.ofReal (bdSortedWeight lam mu j (insert u I) z) else 0 := fun z ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hm (measurableSet_singleton y))]
    by_cases h : Finset.restrict₂ (π := fun _ : ℝ ↦ ℕ × ℕ) (I.subset_insert u) z = y <;> simp [h]
  simp_rw [hpre]
  rw [← (piInsertEquiv hu).symm.tsum_eq, tsum_prod']
  have hcond : ∀ x : ℕ × ℕ,
      (∑' y' : (∀ _ : I, ℕ × ℕ),
        if Finset.restrict₂ (π := fun _ : ℝ ↦ ℕ × ℕ) (I.subset_insert u)
            ((piInsertEquiv hu).symm (x, y')) = y
          then ENNReal.ofReal (bdSortedWeight lam mu j (insert u I)
            ((piInsertEquiv hu).symm (x, y')))
          else 0) =
        ENNReal.ofReal (bdSortedWeight lam mu j (insert u I) (insertPathVal u y x)) := fun x ↦ by
    have hrest : ∀ y' : (∀ _ : I, ℕ × ℕ),
        Finset.restrict₂ (π := fun _ : ℝ ↦ ℕ × ℕ) (I.subset_insert u)
          ((piInsertEquiv hu).symm (x, y')) = y' :=
      fun y' ↦ congrArg Prod.snd ((piInsertEquiv hu).right_inv (x, y'))
    simp_rw [hrest, tsum_ite_eq]
    rfl
  simp_rw [hcond]
  have hhs : HasSum
      (fun x : ℕ × ℕ ↦ bdSortedWeight lam mu j (insert u I) (insertPathVal u y x))
      (bdSortedWeight lam mu j I y) := by
    simp only [bdSortedWeight, sortedPathPairs_insert hu y]
    exact hasSum_bdChainProd_insertTimeState hlam hmu hlam_nn hmu_nn 0 u
      (by simp) (j, 0) (sortedPathPairs I y)
      (fun p _ ↦ by simp) (sortedPathPairs_pairwise I y)
  rw [← hhs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun x ↦ bdSortedWeight_nonneg hlam_nn hmu_nn j (insert u I) (insertPathVal u y x))
    hhs.summable]

private lemma isProjectiveMeasureFamily_canonical {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) (j : ℕ) :
    IsProjectiveMeasureFamily (α := fun _ : ℝ ↦ ℕ × ℕ)
      (canonicalProjectiveFamily lam mu j) := by
  intro I J hJI
  have hrec : ∀ n : ℕ, ∀ J I : Finset ℝ, ∀ hJI : J ⊆ I, (I \ J).card = n →
      canonicalProjectiveFamily lam mu j J =
        (canonicalProjectiveFamily lam mu j I).map
          (Finset.restrict₂ (π := fun _ : ℝ ↦ ℕ × ℕ) hJI) := by
    intro n
    induction n with
    | zero =>
      intro J I hJI hcard
      obtain rfl : J = I := Finset.Subset.antisymm hJI
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard))
      have hrid : Finset.restrict₂ (π := fun _ : ℝ ↦ ℕ × ℕ) hJI = id := by funext x s; rfl
      rw [hrid, Measure.map_id]
    | succ n ih =>
      intro J I hJI hcard
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (I \ J).card)
      rw [Finset.mem_sdiff] at hu
      have hins_sub : insert u J ⊆ I := Finset.insert_subset hu.1 hJI
      have hcard_ins : (I \ insert u J).card = n := by
        have h1 : I \ J = insert u (I \ insert u J) := by
          ext v; simp only [Finset.mem_sdiff, Finset.mem_insert]
          exact ⟨fun ⟨hvI, hvJ⟩ ↦ by by_cases h : v = u <;> simp_all,
            by rintro (rfl | ⟨hvI, hv⟩) <;> simp_all⟩
        have hu_not : u ∉ I \ insert u J := by simp
        rw [h1, Finset.card_insert_of_notMem hu_not] at hcard
        exact Nat.succ.inj hcard
      rw [canonicalProjectiveFamily_insert hlam hmu hlam_nn hmu_nn j J hu.2,
        ih (insert u J) I hins_sub hcard_ins, Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
  exact hrec (I \ J).card J I hJI rfl

private lemma isProbabilityMeasure_canonicalProjectiveFamily {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) (j : ℕ) (I : Finset ℝ) :
    IsProbabilityMeasure (canonicalProjectiveFamily lam mu j I) := by
  refine ⟨?_⟩
  rw [(isProjectiveMeasureFamily_canonical hlam hmu hlam_nn hmu_nn j).measure_univ_eq_of_subset
    (Finset.empty_subset I)]
  let y₀ : ∀ _ : (∅ : Finset ℝ), ℕ × ℕ := fun s ↦ (Finset.notMem_empty s.1 s.2).elim
  have huniv : (Set.univ : Set (∀ _ : (∅ : Finset ℝ), ℕ × ℕ)) = {y₀} := by
    ext y; simp only [Set.mem_univ, Set.mem_singleton_iff, true_iff]; funext s
    exact (Finset.notMem_empty s.1 s.2).elim
  have hempty : sortedPathPairs (∅ : Finset ℝ) y₀ = [] := by
    rw [← List.length_eq_zero_iff]; simp [sortedPathPairs]
  rw [huniv, canonicalProjectiveFamily_singleton]
  change ENNReal.ofReal (bdChainProd lam mu 0 (j, 0) (sortedPathPairs ∅ y₀)) = 1
  rw [hempty, bdChainProd, ENNReal.ofReal_one]

/-- Canonical continuous-time Markov path-space probability measure on
`CanonicalSpace = (ℝ → ℕ × ℕ)`, constructed via Kolmogorov's projective extension theorem
(`MeasureTheory.projectiveLimitExtension`) from the finite-dimensional Markov cylinder laws of
`transKernel lam mu`. -/
noncomputable def canonicalMeasure (lam mu : ℝ → ℝ)
    (hlam_cont : ContinuousOn lam (Set.Ici 0)) (hmu_cont : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) : Measure CanonicalSpace :=
  have : StandardBorelSpace (ℕ × ℕ) := by
    let _ : TopologicalSpace (ℕ × ℕ) := ⊥
    have : DiscreteTopology (ℕ × ℕ) := ⟨rfl⟩
    have : BorelSpace (ℕ × ℕ) := inferInstance
    infer_instance
  have (I : Finset ℝ) : IsProbabilityMeasure (canonicalProjectiveFamily lam mu j I) :=
    isProbabilityMeasure_canonicalProjectiveFamily hlam_cont hmu_cont hlam_nn hmu_nn j I
  MeasureTheory.projectiveLimitExtension (α := fun _ : ℝ ↦ ℕ × ℕ)
    (canonicalProjectiveFamily lam mu j)
    (isProjectiveMeasureFamily_canonical hlam_cont hmu_cont hlam_nn hmu_nn j)

private lemma isProjectiveLimit_canonicalMeasure (lam mu : ℝ → ℝ)
    (hlam_cont : ContinuousOn lam (Set.Ici 0)) (hmu_cont : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) (j : ℕ) :
    IsProjectiveLimit (α := fun _ : ℝ ↦ ℕ × ℕ)
      (canonicalMeasure lam mu hlam_cont hmu_cont hlam_nn hmu_nn j)
      (canonicalProjectiveFamily lam mu j) := by
  let _ : StandardBorelSpace (ℕ × ℕ) := by
    let _ : TopologicalSpace (ℕ × ℕ) := ⊥
    have : DiscreteTopology (ℕ × ℕ) := ⟨rfl⟩
    have : BorelSpace (ℕ × ℕ) := inferInstance
    infer_instance
  let _ (I : Finset ℝ) : IsProbabilityMeasure (canonicalProjectiveFamily lam mu j I) :=
    isProbabilityMeasure_canonicalProjectiveFamily hlam_cont hmu_cont hlam_nn hmu_nn j I
  exact isProjectiveLimit_projectiveLimit_extension _ _

/-- `canonicalMeasure` is a probability measure. -/
instance instIsProbabilityMeasureCanonicalMeasure (lam mu : ℝ → ℝ)
    (hlam_cont : ContinuousOn lam (Set.Ici 0)) (hmu_cont : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) (j : ℕ) :
    IsProbabilityMeasure (canonicalMeasure lam mu hlam_cont hmu_cont hlam_nn hmu_nn j) :=
  let _ (I : Finset ℝ) : IsProbabilityMeasure (canonicalProjectiveFamily lam mu j I) :=
    isProbabilityMeasure_canonicalProjectiveFamily hlam_cont hmu_cont hlam_nn hmu_nn j I
  (isProjectiveLimit_canonicalMeasure
    lam mu hlam_cont hmu_cont hlam_nn hmu_nn j).isProbabilityMeasure

/-- Canonical spreader coordinate process `X(t, ω) = (ω t).1` on `CanonicalSpace`. -/
def canonicalSpreaders (t : ℝ) (ω : CanonicalSpace) : ℕ := (ω t).1

/-- Unapplied definitional unfolding of `canonicalSpreaders`. -/
theorem canonicalSpreaders_def :
    canonicalSpreaders = fun (t : ℝ) (ω : CanonicalSpace) ↦ (ω t).1 := by rfl

/-- Pointwise evaluation of `canonicalSpreaders`. -/
@[simp, grind =]
theorem canonicalSpreaders_apply (t : ℝ) (ω : CanonicalSpace) :
    canonicalSpreaders t ω = (ω t).1 := by rfl

/-- Canonical inactive coordinate process `Y(t, ω) = (ω t).2` on `CanonicalSpace`. -/
def canonicalInactives (t : ℝ) (ω : CanonicalSpace) : ℕ := (ω t).2

/-- Unapplied definitional unfolding of `canonicalInactives`. -/
theorem canonicalInactives_def :
    canonicalInactives = fun (t : ℝ) (ω : CanonicalSpace) ↦ (ω t).2 := by rfl

/-- Pointwise evaluation of `canonicalInactives`. -/
@[simp, grind =]
theorem canonicalInactives_apply (t : ℝ) (ω : CanonicalSpace) :
    canonicalInactives t ω = (ω t).2 := by rfl

private lemma canonicalMeasure_eval_singleton (lam mu : ℝ → ℝ)
    (hlam_cont : ContinuousOn lam (Set.Ici 0)) (hmu_cont : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) (t : ℝ) (p : ℕ × ℕ) :
    canonicalMeasure lam mu hlam_cont hmu_cont hlam_nn hmu_nn j {ω : CanonicalSpace | ω t = p} =
      ENNReal.ofReal (transKernel lam mu 0 (max 0 t) (j, 0) p) := by
  let y : ∀ _ : ({t} : Finset ℝ), ℕ × ℕ := fun _ ↦ p
  have hcyl : {ω : CanonicalSpace | ω t = p} =
      cylinder (α := fun _ : ℝ ↦ ℕ × ℕ) ({t} : Finset ℝ) {y} := by
    ext ω
    simp only [Set.mem_ofPred_eq, cylinder, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h; funext s
      have hs : s = ⟨t, Finset.mem_singleton_self t⟩ := Subtype.ext (Finset.mem_singleton.mp s.2)
      rw [hs]; exact h
    · intro h; exact congrFun h ⟨t, Finset.mem_singleton_self t⟩
  have hproj := isProjectiveLimit_canonicalMeasure lam mu hlam_cont hmu_cont hlam_nn hmu_nn j
  rw [hcyl, hproj.measure_cylinder {t} (measurableSet_singleton y),
    canonicalProjectiveFamily_singleton]
  have hsingle : sortedPathPairs ({t} : Finset ℝ) y = [(t, p)] := by
    refine list_pair_eq_of_map_fst_eq ?_ ?_
    · rw [sortedPathPairs_map_fst, List.map_singleton, Finset.sort_singleton]
    · intro a ha b hb _
      obtain ⟨_, rfl⟩ := mem_sortedPathPairs.mp ha
      simp only [List.mem_singleton] at hb; rw [hb]
  change ENNReal.ofReal (bdChainProd lam mu 0 (j, 0) (sortedPathPairs ({t} : Finset ℝ) y)) = _
  simp [hsingle, bdChainProd]

private lemma stateProb_canonicalMeasure (lam mu : ℝ → ℝ)
    (hlam_cont : ContinuousOn lam (Set.Ici 0)) (hmu_cont : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) {t : ℝ} (ht : 0 ≤ t) (n k : ℕ) :
    stateProb (canonicalMeasure lam mu hlam_cont hmu_cont hlam_nn hmu_nn j)
        canonicalSpreaders canonicalInactives t n k =
      kolmogorovKernel lam mu j t n k := by
  rw [stateProb_def, measureReal_def]
  have hset : {ω : CanonicalSpace | canonicalSpreaders t ω = n ∧ canonicalInactives t ω = k} =
      {ω : CanonicalSpace | ω t = (n, k)} := by ext ω; simp [Prod.ext_iff]
  rw [hset, canonicalMeasure_eval_singleton, max_eq_right ht,
    transKernel_zero_left lam mu j ht n k]
  exact ENNReal.toReal_ofReal (kolmogorovKernel_nonneg hlam_nn hmu_nn j n k ht)

private lemma ae_canonicalMeasure_zero_eq (lam mu : ℝ → ℝ)
    (hlam_cont : ContinuousOn lam (Set.Ici 0)) (hmu_cont : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) (j : ℕ) :
    ∀ᵐ ω ∂canonicalMeasure lam mu hlam_cont hmu_cont hlam_nn hmu_nn j, ω 0 = (j, 0) := by
  rw [ae_iff]
  have hset : {ω : CanonicalSpace | ¬ ω 0 = (j, 0)} =
      ⋃ p : {p : ℕ × ℕ // p ≠ (j, 0)}, {ω : CanonicalSpace | ω 0 = p.1} := by
    ext ω; simp [Set.mem_iUnion, eq_comm]
  rw [hset]
  refine measure_iUnion_null fun p ↦ ?_
  rw [canonicalMeasure_eval_singleton, max_eq_right le_rfl, transKernel_self]
  simp [p.2.symm]

private lemma bdChainProd_insertTimeState_last (lam mu : ℝ → ℝ) {s u : ℝ} (hs : 0 ≤ s)
    (hsu : s ≤ u) (p q : ℕ × ℕ) (t₀ : ℝ) (x₀ : ℕ × ℕ) (L : List (ℝ × (ℕ × ℕ)))
    (hle : ∀ r ∈ L, r.1 ≤ s) (hlt : ∀ r ∈ L, r.1 < u) (hex : ∃ r ∈ L, r.1 = s)
    (huniq : ∀ r ∈ L, r.1 = s → r.2 = p) (hpw : (L.map Prod.fst).Pairwise (· < ·)) :
    bdChainProd lam mu t₀ x₀ (insertTimeState u q L) =
      bdChainProd lam mu t₀ x₀ L * transKernel lam mu s u p q := by
  induction L generalizing t₀ x₀ with
  | nil => obtain ⟨_, h, _⟩ := hex; cases h
  | cons a rest ih =>
    rcases a with ⟨v, w⟩
    have hvu : v < u := hlt (v, w) List.mem_cons_self
    have hnot : ¬ u ≤ v := not_le.mpr hvu
    dsimp only [insertTimeState]
    rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), bdChainProd]
    cases rest with
    | nil =>
      obtain ⟨r, hr, hrs⟩ := hex
      rcases List.mem_singleton.mp hr with rfl
      dsimp only at hrs; subst hrs
      obtain rfl : w = p := huniq (v, w) List.mem_cons_self rfl
      simp [insertTimeState, bdChainProd, max_eq_right hs, max_eq_right (hs.trans hsu)]
    | cons b rest' =>
      have hvb : v < b.1 := (List.pairwise_cons.mp hpw).1 b.1 (by simp)
      have hbs : b.1 ≤ s := hle b (by simp)
      have hvne : v ≠ s := ne_of_lt (lt_of_lt_of_le hvb hbs)
      have hex' : ∃ r ∈ b :: rest', r.1 = s := by
        obtain ⟨r, hr, hrs⟩ := hex
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact absurd hrs hvne
        · exact ⟨r, hr', hrs⟩
      rw [bdChainProd, ih v w (fun r hr ↦ hle r (List.mem_cons_of_mem _ hr))
        (fun r hr ↦ hlt r (List.mem_cons_of_mem _ hr)) hex'
        (fun r hr ↦ huniq r (List.mem_cons_of_mem _ hr)) (List.pairwise_cons.mp hpw).2]
      ring

private lemma isMarkovProcessWithKernel_canonical (lam mu : ℝ → ℝ)
    (hlam_cont : ContinuousOn lam (Set.Ici 0)) (hmu_cont : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) (j : ℕ) :
    IsMarkovProcessWithKernel
      (canonicalMeasure lam mu hlam_cont hmu_cont hlam_nn hmu_nn j)
      canonicalSpreaders canonicalInactives (transKernel lam mu) := by
  let P₀ := canonicalMeasure lam mu hlam_cont hmu_cont hlam_nn hmu_nn j
  intro m t z s u p q hts hs hsu
  by_cases heq : u = s
  · rw [heq, transKernel_self]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hemp : {ω : CanonicalSpace |
          (∀ i, (canonicalSpreaders (t i) ω, canonicalInactives (t i) ω) = z i) ∧
            (canonicalSpreaders s ω, canonicalInactives s ω) = p ∧
            (canonicalSpreaders s ω, canonicalInactives s ω) = q} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, h1, h2⟩; exact hpq (h1.symm.trans h2)
      rw [hemp]; simp [hpq]
  · have hsu_lt : s < u := lt_of_le_of_ne hsu (Ne.symm heq)
    let I₀ : Finset ℝ := insert s (Finset.univ.image t)
    let I : Finset ℝ := insert u I₀
    have hu_not : u ∉ I₀ := by
      intro hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hsu_lt.false
      · rcases Finset.mem_image.mp hu' with ⟨i, _, rfl⟩
        exact absurd (hts i).2 (not_le.mpr hsu_lt)
    let A₀ : Set (∀ _ : I₀, ℕ × ℕ) := {y |
      (∀ i, y ⟨t i,
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem t (Finset.mem_univ i))⟩ = z i) ∧
      y ⟨s, Finset.mem_insert_self s _⟩ = p}
    let A : Set (∀ _ : I, ℕ × ℕ) := {w |
      (∀ i, w ⟨t i, Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem t (Finset.mem_univ i)))⟩ = z i) ∧
      w ⟨s, Finset.mem_insert_of_mem (Finset.mem_insert_self s _)⟩ = p ∧
      w ⟨u, Finset.mem_insert_self u I₀⟩ = q}
    have hcyl0 : {ω : CanonicalSpace |
        (∀ i, (canonicalSpreaders (t i) ω, canonicalInactives (t i) ω) = z i) ∧
          (canonicalSpreaders s ω, canonicalInactives s ω) = p} = cylinder I₀ A₀ := by
      ext ω; simp [cylinder, A₀]
    have hcyl : {ω : CanonicalSpace |
        (∀ i, (canonicalSpreaders (t i) ω, canonicalInactives (t i) ω) = z i) ∧
          (canonicalSpreaders s ω, canonicalInactives s ω) = p ∧
          (canonicalSpreaders u ω, canonicalInactives u ω) = q} = cylinder I A := by
      ext ω; simp [cylinder, A]
    have hproj := isProjectiveLimit_canonicalMeasure lam mu hlam_cont hmu_cont hlam_nn hmu_nn j
    have hPA₀ : P₀ (cylinder I₀ A₀) =
        ∑' y : (∀ _ : I₀, ℕ × ℕ), if y ∈ A₀ then
          ENNReal.ofReal (bdSortedWeight lam mu j I₀ y) else 0 := by
      rw [hproj.measure_cylinder I₀ MeasurableSet.of_discrete, canonicalProjectiveFamily,
        Measure.sum_apply _ MeasurableSet.of_discrete]
      refine tsum_congr fun y ↦ ?_
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]
      by_cases hy : y ∈ A₀ <;> simp [hy]
    have hPA : P₀ (cylinder I A) =
        ∑' w : (∀ _ : I, ℕ × ℕ), if w ∈ A then
          ENNReal.ofReal (bdSortedWeight lam mu j I w) else 0 := by
      rw [hproj.measure_cylinder I MeasurableSet.of_discrete, canonicalProjectiveFamily,
        Measure.sum_apply _ MeasurableSet.of_discrete]
      refine tsum_congr fun w ↦ ?_
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]
      by_cases hw : w ∈ A <;> simp [hw]
    have hPA_eq : P₀ (cylinder I A) =
        P₀ (cylinder I₀ A₀) * ENNReal.ofReal (transKernel lam mu s u p q) := by
      rw [hPA, ← (piInsertEquiv hu_not).symm.tsum_eq, tsum_prod']
      change (∑' x : ℕ × ℕ, ∑' y : (∀ _ : I₀, ℕ × ℕ),
        if insertPathVal u y x ∈ A then
          ENNReal.ofReal (bdSortedWeight lam mu j I (insertPathVal u y x)) else 0) = _
      have hmem : ∀ (x : ℕ × ℕ) (y : ∀ _ : I₀, ℕ × ℕ),
          (insertPathVal u y x ∈ A ↔ x = q ∧ y ∈ A₀) := by
        intro x y
        dsimp only [A, A₀, Set.mem_ofPred_eq]
        have htu : ∀ i, t i ≠ u := fun i h ↦
          hu_not (h ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem t (Finset.mem_univ i)))
        have hsu_ne : s ≠ u := hsu_lt.ne
        have hu_val : insertPathVal u y x ⟨u, Finset.mem_insert_self u I₀⟩ = x := by
          simp [insertPathVal]
        have hs_val : insertPathVal u y x
            ⟨s, Finset.mem_insert_of_mem (Finset.mem_insert_self s _)⟩ =
            y ⟨s, Finset.mem_insert_self s _⟩ := by
          dsimp only [insertPathVal]; exact dite_eq_right (fun h ↦ (hsu_ne h).elim)
        have ht_val : ∀ i, insertPathVal u y x ⟨t i, Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem t (Finset.mem_univ i)))⟩ =
            y ⟨t i, Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem t (Finset.mem_univ i))⟩ := fun i ↦ by
          dsimp only [insertPathVal]; exact dite_eq_right (fun h ↦ (htu i h).elim)
        refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨hu_val.symm.trans h3, fun i ↦ ?_, hs_val.symm.trans h2⟩,
          fun ⟨hx, hy1, hy2⟩ ↦ ⟨fun i ↦ ?_, hs_val.trans hy2, hu_val.trans hx⟩⟩
        · exact (ht_val i).symm.trans (h1 i)
        · exact (ht_val i).trans (hy1 i)
      have hrewrite :
          (∑' x : ℕ × ℕ, ∑' y : (∀ _ : I₀, ℕ × ℕ),
            if insertPathVal u y x ∈ A then
              ENNReal.ofReal (bdSortedWeight lam mu j I (insertPathVal u y x))
            else 0) =
          ∑' x : ℕ × ℕ, if x = q then
            (∑' y : (∀ _ : I₀, ℕ × ℕ), if y ∈ A₀ then
              ENNReal.ofReal (bdSortedWeight lam mu j I (insertPathVal u y x)) else 0) else 0 := by
        refine tsum_congr fun x ↦ ?_
        by_cases hxq : x = q
        · subst hxq; simp only [↓reduceIte]
          refine tsum_congr fun y ↦ ?_
          have hy := hmem x y
          by_cases hy0 : y ∈ A₀ <;> simp [hy, hy0]
        · simp only [hxq, ↓reduceIte, tsum_eq_zero_iff]
          intro y
          have hy := hmem x y
          simp [hy, hxq]
      rw [hrewrite, tsum_ite_eq]
      have hfactor : ∀ y ∈ A₀,
          ENNReal.ofReal (bdSortedWeight lam mu j I (insertPathVal u y q)) =
            ENNReal.ofReal (bdSortedWeight lam mu j I₀ y) *
              ENNReal.ofReal (transKernel lam mu s u p q) := by
        intro y hy
        have hys : y ⟨s, Finset.mem_insert_self s _⟩ = p := hy.2
        have hbw : bdSortedWeight lam mu j I (insertPathVal u y q) =
            bdSortedWeight lam mu j I₀ y * transKernel lam mu s u p q := by
          change bdChainProd lam mu 0 (j, 0) (sortedPathPairs (insert u I₀) (insertPathVal u y q)) =
            bdChainProd lam mu 0 (j, 0) (sortedPathPairs I₀ y) * transKernel lam mu s u p q
          rw [sortedPathPairs_insert hu_not y q]
          refine bdChainProd_insertTimeState_last lam mu hs hsu p q 0 (j, 0)
            (sortedPathPairs I₀ y) ?_ ?_ ?_ ?_ (sortedPathPairs_pairwise_lt I₀ y)
          · intro r hr
            obtain ⟨hrI, _⟩ := mem_sortedPathPairs.mp hr
            rcases Finset.mem_insert.mp hrI with hrs | hr'
            · exact hrs.le
            · rcases Finset.mem_image.mp hr' with ⟨i, _, hi⟩; rw [← hi]; exact (hts i).2
          · intro r hr
            obtain ⟨hrI, _⟩ := mem_sortedPathPairs.mp hr
            rcases Finset.mem_insert.mp hrI with hrs | hr'
            · exact hrs.symm ▸ hsu_lt
            · rcases Finset.mem_image.mp hr' with ⟨i, _, hi⟩
              rw [← hi]; exact lt_of_le_of_lt (hts i).2 hsu_lt
          · refine ⟨(s, y ⟨s, Finset.mem_insert_self s _⟩), ?_, rfl⟩
            exact mem_sortedPathPairs.mpr ⟨Finset.mem_insert_self s _, rfl⟩
          · intro r hr hrs
            obtain ⟨hrI, hr2⟩ := mem_sortedPathPairs.mp hr
            exact hr2.trans ((congrArg y (Subtype.ext hrs)).trans hys)
        rw [hbw, ENNReal.ofReal_mul (bdSortedWeight_nonneg hlam_nn hmu_nn j I₀ y)]
      have hcongr :
          (∑' y : (∀ _ : I₀, ℕ × ℕ), if y ∈ A₀ then
            ENNReal.ofReal (bdSortedWeight lam mu j I (insertPathVal u y q)) else 0) =
          ∑' y : (∀ _ : I₀, ℕ × ℕ), (if y ∈ A₀ then
            ENNReal.ofReal (bdSortedWeight lam mu j I₀ y) else 0) *
              ENNReal.ofReal (transKernel lam mu s u p q) := by
        refine tsum_congr fun y ↦ ?_
        split_ifs with hy
        · exact hfactor y hy
        · rw [zero_mul]
      rw [hcongr, ENNReal.tsum_mul_right, ← hPA₀]
    rw [hcyl, hcyl0, measureReal_def, measureReal_def, hPA_eq, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (transKernel_nonneg hlam_nn hmu_nn hs u p q)]

/-- Concrete instantiation of `IsTwoDimBirthDeathProcess` on `CanonicalSpace` for any continuous
nonnegative rate functions `lam` and `mu` on `[0, ∞)` and any initial spreader count `j : ℕ`. -/
instance instIsTwoDimBirthDeathProcessCanonical (lam mu : ℝ → ℝ)
    (hlam_cont : ContinuousOn lam (Set.Ici 0)) (hmu_cont : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) (j : ℕ) :
    IsTwoDimBirthDeathProcess
      (canonicalMeasure lam mu hlam_cont hmu_cont hlam_nn hmu_nn j)
      canonicalSpreaders canonicalInactives lam mu j where
  measurable_X := fun t _ ↦ (measurable_pi_apply t).fst
  measurable_Y := fun t _ ↦ (measurable_pi_apply t).snd
  ae_mem_reachable := by
    intro t ht
    rw [ae_iff]
    have hset : {ω : CanonicalSpace |
        (canonicalSpreaders t ω, canonicalInactives t ω) ∉ reachableStateSpace j} =
        ⋃ p : {p : ℕ × ℕ // p ∉ reachableStateSpace j}, {ω : CanonicalSpace | ω t = p.1} := by
      ext ω; simp [Set.mem_iUnion]
    rw [hset]
    refine measure_iUnion_null fun p ↦ ?_
    rw [canonicalMeasure_eval_singleton, max_eq_right ht, transKernel_zero_left lam mu j ht,
      kolmogorovKernel_eq_zero_of_not_mem_reachable lam mu j t p.2, ENNReal.ofReal_zero]
  init_X := by
    filter_upwards [ae_canonicalMeasure_zero_eq lam mu hlam_cont hmu_cont hlam_nn hmu_nn j]
      with ω hω
    simp [hω]
  init_Y := by
    filter_upwards [ae_canonicalMeasure_zero_eq lam mu hlam_cont hmu_cont hlam_nn hmu_nn j]
      with ω hω
    simp [hω]
  kolmogorov_forward := by
    intro t ht n k
    let P₀ := canonicalMeasure lam mu hlam_cont hmu_cont hlam_nn hmu_nn j
    have hd := hasDerivWithinAt_kolmogorovKernel hlam_cont hmu_cont j n k ht
    have hrhs :
        ((if 1 ≤ n then
            ((n - 1 : ℕ) : ℝ) * lam t *
              stateProb P₀ canonicalSpreaders canonicalInactives t (n - 1) k
          else 0) +
         (if 1 ≤ k then
            ((n + 1 : ℕ) : ℝ) * mu t *
              stateProb P₀ canonicalSpreaders canonicalInactives t (n + 1) (k - 1)
          else 0) -
         (n : ℝ) * (lam t + mu t) * stateProb P₀ canonicalSpreaders canonicalInactives t n k) =
        ((if 1 ≤ n then ((n - 1 : ℕ) : ℝ) * lam t * kolmogorovKernel lam mu j t (n - 1) k else 0) +
         (if 1 ≤ k then
            ((n + 1 : ℕ) : ℝ) * mu t * kolmogorovKernel lam mu j t (n + 1) (k - 1) else 0) -
         (n : ℝ) * (lam t + mu t) * kolmogorovKernel lam mu j t n k) := by
      simp only [P₀, stateProb_canonicalMeasure lam mu hlam_cont hmu_cont hlam_nn hmu_nn j ht]
    rw [hrhs]
    exact hd.congr
      (fun s hs ↦ stateProb_canonicalMeasure lam mu hlam_cont hmu_cont hlam_nn hmu_nn j hs n k)
      (stateProb_canonicalMeasure lam mu hlam_cont hmu_cont hlam_nn hmu_nn j ht n k)
  markov_kernel :=
    ⟨transKernel lam mu,
      isMarkovTransitionKernel_transKernel hlam_cont hmu_cont hlam_nn hmu_nn,
      isMarkovProcessWithKernel_canonical lam mu hlam_cont hmu_cont hlam_nn hmu_nn j⟩

end CanonicalRealization

end Papers.arxiv_2405_06123
