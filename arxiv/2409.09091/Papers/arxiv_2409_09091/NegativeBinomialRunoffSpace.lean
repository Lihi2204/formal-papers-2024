module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Lindskog, Mario V. Wüthrich, "Claims
   processing and costs under capacity constraints", arXiv:2409.09091 (v1),
   https://arxiv.org/abs/2409.09091. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.KingmanBound
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2409_09091.NegativeBinomialModel
import PaperLib.Probability.Queueing.LindleyRecursion
import PaperLib.Probability.Queueing.StationaryLindley
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Negative Binomial Cell Product Space and Pathwise Claims Runoff Construction

Constructs `NegBinCellSpace J` carrying independent `NegBin(α_j, β / (β + 1))` reporting cells,
defines `(nbRawB, nbRawR, nbRawP)` via the aggregate Lindley recursion, proves block
measurability, and establishes the almost-sure runoff-closure event `nbNullDriftEvent`
(`NegBinRunoffOmega`).

## Main declarations

- `Papers.«arxiv-2409.09091».NegBinCellSpace`, `Papers.«arxiv-2409.09091».NegBinRunoffOmega`,
  `Papers.«arxiv-2409.09091».pastCellSet`, `Papers.«arxiv-2409.09091».futureCellSet`,
  `Papers.«arxiv-2409.09091».sliceCellSet`, `Papers.«arxiv-2409.09091».cellBlockSigma`.
- `Papers.«arxiv-2409.09091».nbRawMeasure`, `Papers.«arxiv-2409.09091».nbRawR`,
  `Papers.«arxiv-2409.09091».nbRawAggWait`, `Papers.«arxiv-2409.09091».nbRawBP`,
  `Papers.«arxiv-2409.09091».nbRawB`, `Papers.«arxiv-2409.09091».nbRawP`,
  `Papers.«arxiv-2409.09091».detBacklogProcProb`, `Papers.«arxiv-2409.09091».detReportedProcProb`.
- `Papers.«arxiv-2409.09091».nbNullDriftEvent`,
  `Papers.«arxiv-2409.09091».ae_mem_nbNullDriftEvent`.

## Source correspondence

`Backlog_v5.tex:673-728` (supporting `NegativeBinomialWitness`). None; standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2409_09091

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped BigOperators

section CellSpaceAndBlocks

/-- Raw coordinate space of integer reporting counts indexed by `(i, j) : ℤ × Fin (J + 1)`. -/
abbrev NegBinCellSpace (J : ℕ) : Type := ℤ × Fin (J + 1) → ℕ

/-- Cell coordinates `(i, j)` observed on or before calendar period `t`. -/
def pastCellSet (t : ℤ) (J : ℕ) : Set (ℤ × Fin (J + 1)) := {p | p.1 + (p.2 : ℤ) ≤ t}

/-- Definitional equation for `pastCellSet`. -/
theorem pastCellSet_def (t : ℤ) (J : ℕ) : pastCellSet t J = {p | p.1 + (p.2 : ℤ) ≤ t} := by rfl

@[simp, grind =]
theorem mem_pastCellSet_iff (t : ℤ) (J : ℕ) (p : ℤ × Fin (J + 1)) :
    p ∈ pastCellSet t J ↔ p.1 + (p.2 : ℤ) ≤ t := by rfl

/-- Cell coordinates `(i, j)` observed strictly after calendar period `t`. -/
def futureCellSet (t : ℤ) (J : ℕ) : Set (ℤ × Fin (J + 1)) := {p | t < p.1 + (p.2 : ℤ)}

/-- Definitional equation for `futureCellSet`. -/
theorem futureCellSet_def (t : ℤ) (J : ℕ) :
    futureCellSet t J = {p | t < p.1 + (p.2 : ℤ)} := by rfl

@[simp, grind =]
theorem mem_futureCellSet_iff (t : ℤ) (J : ℕ) (p : ℤ × Fin (J + 1)) :
    p ∈ futureCellSet t J ↔ t < p.1 + (p.2 : ℤ) := by rfl

/-- Cell coordinates `(i, j)` observed during calendar period `t`. -/
def sliceCellSet (t : ℤ) (J : ℕ) : Set (ℤ × Fin (J + 1)) := {p | p.1 + (p.2 : ℤ) = t}

/-- Definitional equation for `sliceCellSet`. -/
theorem sliceCellSet_def (t : ℤ) (J : ℕ) :
    sliceCellSet t J = {p | p.1 + (p.2 : ℤ) = t} := by rfl

@[simp, grind =]
theorem mem_sliceCellSet_iff (t : ℤ) (J : ℕ) (p : ℤ × Fin (J + 1)) :
    p ∈ sliceCellSet t J ↔ p.1 + (p.2 : ℤ) = t := by rfl

/-- Monotonicity of `pastCellSet` in the calendar period cutoff. -/
theorem pastCellSet_mono {s t : ℤ} (hst : s ≤ t) (J : ℕ) :
    pastCellSet s J ⊆ pastCellSet t J := fun _ hp ↦ by rw [mem_pastCellSet_iff] at hp ⊢; omega

/-- A calendar slice at `s ≤ t` lies inside `pastCellSet t J`. -/
theorem sliceCellSet_subset_pastCellSet {s t : ℤ} (hst : s ≤ t) (J : ℕ) :
    sliceCellSet s J ⊆ pastCellSet t J :=
  fun _ hp ↦ by rw [mem_sliceCellSet_iff] at hp; rw [mem_pastCellSet_iff]; omega

/-- A calendar slice at `s > t` lies inside `futureCellSet t J`. -/
theorem sliceCellSet_subset_futureCellSet {s t : ℤ} (hst : t < s) (J : ℕ) :
    sliceCellSet s J ⊆ futureCellSet t J :=
  fun _ hp ↦ by rw [mem_sliceCellSet_iff] at hp; rw [mem_futureCellSet_iff]; omega

/-- Past and strictly future cell sets relative to `t` are disjoint. -/
theorem disjoint_pastCellSet_futureCellSet (t : ℤ) (J : ℕ) :
    Disjoint (pastCellSet t J) (futureCellSet t J) := Set.disjoint_left.mpr
  fun _ h₁ h₂ ↦ by rw [mem_pastCellSet_iff] at h₁; rw [mem_futureCellSet_iff] at h₂; omega

/-- The calendar slice at `t` is disjoint from the past cell set up to `t - 1`. -/
theorem disjoint_sliceCellSet_pastCellSet (t : ℤ) (J : ℕ) :
    Disjoint (sliceCellSet t J) (pastCellSet (t - 1) J) := Set.disjoint_left.mpr
  fun _ h₁ h₂ ↦ by rw [mem_sliceCellSet_iff] at h₁; rw [mem_pastCellSet_iff] at h₂; omega

/-- Distinct calendar slices `t₀ + n` (`n : ℕ`) are pairwise disjoint. -/
theorem pairwise_disjoint_sliceCellSet (t₀ : ℤ) (J : ℕ) :
    Pairwise (Function.onFun Disjoint fun n : ℕ ↦ sliceCellSet (t₀ + (n : ℤ)) J) :=
  fun _ _ hmn ↦ Set.disjoint_left.mpr fun _ hm hn ↦ by
    rw [mem_sliceCellSet_iff] at hm hn; exact hmn (by omega)

/-- Sub-$\sigma$-algebra of `NegBinCellSpace J` generated by coordinates in `S`. -/
@[instance_reducible]
def cellBlockSigma (J : ℕ) (S : Set (ℤ × Fin (J + 1))) : MeasurableSpace (NegBinCellSpace J) :=
  ⨆ p ∈ S, MeasurableSpace.comap (fun ω : NegBinCellSpace J ↦ ω p) inferInstance

/-- Definitional equation for `cellBlockSigma`. -/
theorem cellBlockSigma_def (J : ℕ) (S : Set (ℤ × Fin (J + 1))) : cellBlockSigma J S =
    ⨆ p ∈ S, MeasurableSpace.comap (fun ω : NegBinCellSpace J ↦ ω p) inferInstance := by rfl

@[simp, grind =]
theorem cellBlockSigma_le_iff (J : ℕ) (S : Set (ℤ × Fin (J + 1)))
    (m : MeasurableSpace (NegBinCellSpace J)) :
    cellBlockSigma J S ≤ m ↔ ∀ p ∈ S, Measurable[m] (fun ω : NegBinCellSpace J ↦ ω p) := by
  rw [show cellBlockSigma J S = blockSigma
    (fun (p : ℤ × Fin (J + 1)) (ω : NegBinCellSpace J) ↦ ω p) S from (blockSigma_def _ S).symm]
  exact blockSigma_le_iff

/-- `cellBlockSigma J S` is a sub-$\sigma$-algebra of the ambient product $\sigma$-algebra. -/
theorem cellBlockSigma_le (J : ℕ) (S : Set (ℤ × Fin (J + 1))) :
    cellBlockSigma J S ≤ (inferInstance : MeasurableSpace (NegBinCellSpace J)) :=
  (cellBlockSigma_le_iff J S _).mpr fun p _ ↦ measurable_pi_apply p

/-- Monotonicity of `cellBlockSigma` with respect to set inclusion. -/
theorem cellBlockSigma_mono {J : ℕ} {S T : Set (ℤ × Fin (J + 1))} (hST : S ⊆ T) :
    cellBlockSigma J S ≤ cellBlockSigma J T :=
  (cellBlockSigma_le_iff J S _).mpr fun p hp ↦ (cellBlockSigma_le_iff J T _).mp le_rfl p (hST hp)

end CellSpaceAndBlocks

section RawRunoffProcesses

/-- Product probability measure on `NegBinCellSpace J` with independent
`NegBin(α_vec j, β / (β + 1))` marginals. -/
noncomputable def nbRawMeasure (J : ℕ) (α_vec : Fin (J + 1) → ℝ) (β : ℝ) :
    Measure (NegBinCellSpace J) :=
  Measure.infinitePi fun p : ℤ × Fin (J + 1) ↦
    negativeBinomialMeasure (α_vec p.2) (negBinSuccessProb β)

/-- Definitional equation for `nbRawMeasure`. -/
theorem nbRawMeasure_def (J : ℕ) (α_vec : Fin (J + 1) → ℝ) (β : ℝ) :
    nbRawMeasure J α_vec β = Measure.infinitePi fun p : ℤ × Fin (J + 1) ↦
      negativeBinomialMeasure (α_vec p.2) (negBinSuccessProb β) := by rfl

/-- Raw cell reported claims process on `NegBinCellSpace J`, truncated to `i ≥ i₀`, `j ≤ J`. -/
noncomputable def nbRawR (i₀ : ℤ) (J : ℕ) (i : ℤ) (j : ℕ) (ω : NegBinCellSpace J) : ℝ :=
  if i₀ ≤ i then if hj : j ≤ J then (ω (i, ⟨j, Nat.lt_succ_of_le hj⟩) : ℝ) else 0 else 0

/-- Unapplied definitional equation for `nbRawR`. -/
theorem nbRawR_def (i₀ : ℤ) (J : ℕ) (i : ℤ) (j : ℕ) : nbRawR i₀ J i j = fun ω ↦
    if i₀ ≤ i then if hj : j ≤ J then (ω (i, ⟨j, Nat.lt_succ_of_le hj⟩) : ℝ) else 0 else 0 := by
  rfl

@[simp, grind =]
theorem nbRawR_apply (i₀ : ℤ) (J : ℕ) (i : ℤ) (j : ℕ) (ω : NegBinCellSpace J) :
    nbRawR i₀ J i j ω = if i₀ ≤ i then
      if hj : j ≤ J then (ω (i, ⟨j, Nat.lt_succ_of_le hj⟩) : ℝ) else 0 else 0 := by rfl

/-- Active-cell simplification of `nbRawR` when `i₀ ≤ i` and `j ≤ J`. -/
theorem nbRawR_of_le {i₀ : ℤ} {J : ℕ} {i : ℤ} (hi : i₀ ≤ i) {j : ℕ} (hj : j ≤ J)
    (ω : NegBinCellSpace J) : nbRawR i₀ J i j ω = (ω (i, ⟨j, Nat.lt_succ_of_le hj⟩) : ℝ) := by
  rw [nbRawR_apply]; split_ifs; rfl

/-- Non-negativity of `nbRawR`. -/
theorem nbRawR_nonneg (i₀ : ℤ) (J : ℕ) (i : ℤ) (j : ℕ) (ω : NegBinCellSpace J) :
    0 ≤ nbRawR i₀ J i j ω := by
  rw [nbRawR_apply]; split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl; exact le_rfl]

/-- `nbRawR` vanishes for occurrence periods before `i₀`. -/
theorem nbRawR_lt_i₀ {i₀ : ℤ} (J : ℕ) {i : ℤ} (hi : i < i₀) (j : ℕ) (ω : NegBinCellSpace J) :
    nbRawR i₀ J i j ω = 0 := by
  rw [nbRawR_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hi)]

/-- `nbRawR` vanishes beyond maximal delay `J`. -/
theorem nbRawR_gt_J (i₀ : ℤ) {J : ℕ} (i : ℤ) {j : ℕ} (hj : J < j) (ω : NegBinCellSpace J) :
    nbRawR i₀ J i j ω = 0 := by
  rw [nbRawR_apply]; split_ifs with h1 h2 <;> [exact absurd h2 (not_le.mpr hj); rfl; rfl]

/-- Non-negativity of raw aggregate reportings. -/
theorem reportedAgg_nbRawR_nonneg (i₀ : ℤ) (J : ℕ) (t : ℤ) (ω : NegBinCellSpace J) :
    0 ≤ reportedAgg J (nbRawR i₀ J) t ω := by
  rw [reportedAgg_apply]; exact Finset.sum_nonneg fun j _ ↦ nbRawR_nonneg i₀ J (t - (j : ℤ)) j ω

/-- Reindexing of raw aggregate reportings over active occurrence periods `[i₀, t]`. -/
theorem reportedAgg_nbRawR_eq_sum_Icc_i₀ (i₀ : ℤ) (J : ℕ) (t : ℤ) (ω : NegBinCellSpace J) :
    reportedAgg J (nbRawR i₀ J) t ω = ∑ i ∈ Finset.Icc i₀ t, nbRawR i₀ J i (t - i).toNat ω := by
  rw [reportedAgg_eq_sum_Icc]
  have hsub {a b : ℤ} (hab : a ≤ b)
      (hz : ∀ i ∈ Finset.Icc a t, i ∉ Finset.Icc b t → nbRawR i₀ J i (t - i).toNat ω = 0) :=
    (Finset.sum_subset (fun i hi ↦ Finset.mem_Icc.mpr ⟨hab.trans (Finset.mem_Icc.mp hi).1,
      (Finset.mem_Icc.mp hi).2⟩) hz).symm
  exact (hsub (le_max_right i₀ (t - J)) fun i hi hni ↦ nbRawR_lt_i₀ J
    (by rw [Finset.mem_Icc] at hi hni; omega) _ ω).trans (hsub (le_max_left i₀ (t - J))
    fun i hi hni ↦ nbRawR_gt_J i₀ i (by rw [Finset.mem_Icc] at hi hni; omega) ω).symm

/-- Deterministic-capacity backlog processing fraction `1` if `Bagg ≤ c`, else `c / Bagg`. -/
noncomputable def detBacklogProcProb (Bagg c : ℝ) : ℝ := if Bagg ≤ c then 1 else c / Bagg

/-- Unapplied definitional equation for `detBacklogProcProb`. -/
theorem detBacklogProcProb_def :
    detBacklogProcProb = fun Bagg c ↦ if Bagg ≤ c then 1 else c / Bagg := by rfl

@[simp, grind =]
theorem detBacklogProcProb_apply (Bagg c : ℝ) :
    detBacklogProcProb Bagg c = if Bagg ≤ c then 1 else c / Bagg := by rfl

/-- Deterministic-capacity new-reporting processing fraction. -/
noncomputable def detReportedProcProb (Bagg Ragg c : ℝ) : ℝ :=
  if Bagg + Ragg ≤ c then 1 else if Bagg ≤ c then (c - Bagg) / Ragg else 0

/-- Unapplied definitional equation for `detReportedProcProb`. -/
theorem detReportedProcProb_def : detReportedProcProb = fun Bagg Ragg c ↦
    if Bagg + Ragg ≤ c then 1 else if Bagg ≤ c then (c - Bagg) / Ragg else 0 := by rfl

@[simp, grind =]
theorem detReportedProcProb_apply (Bagg Ragg c : ℝ) : detReportedProcProb Bagg Ragg c =
    if Bagg + Ragg ≤ c then 1 else if Bagg ≤ c then (c - Bagg) / Ragg else 0 := by rfl

private lemma detBacklogProcProb_nonneg_le_one {Bagg c : ℝ} (hB : 0 ≤ Bagg) (hc : 0 < c) :
    0 ≤ detBacklogProcProb Bagg c ∧ detBacklogProcProb Bagg c ≤ 1 := by
  rw [detBacklogProcProb_apply]; split_ifs with h
  exacts [⟨zero_le_one, le_rfl⟩, ⟨div_nonneg hc.le hB, div_le_one_of_le₀ (le_of_not_ge h) hB⟩]

private lemma detReportedProcProb_nonneg_le_one {Bagg Ragg c : ℝ} (hR : 0 ≤ Ragg) :
    0 ≤ detReportedProcProb Bagg Ragg c ∧ detReportedProcProb Bagg Ragg c ≤ 1 := by
  rw [detReportedProcProb_apply]; split_ifs with h1 h2
  exacts [⟨zero_le_one, le_rfl⟩,
    ⟨div_nonneg (sub_nonneg.mpr h2) hR, div_le_one_of_le₀ (by linarith [not_le.mp h1]) hR⟩,
    ⟨le_rfl, zero_le_one⟩]

private lemma detProcProb_balance {Bagg Ragg c : ℝ} (hR : 0 ≤ Ragg) (hc : 0 < c) :
    Bagg * detBacklogProcProb Bagg c + Ragg * detReportedProcProb Bagg Ragg c =
      min (Bagg + Ragg) c := by
  rw [detBacklogProcProb_apply, detReportedProcProb_apply]
  by_cases h1 : Bagg + Ragg ≤ c <;> by_cases h2 : Bagg ≤ c
  · simp only [h1, h2, ↓reduceIte, mul_one, min_eq_left h1]
  · linarith
  · simp only [h1, h2, ↓reduceIte, mul_one, mul_div_cancel₀ _ (by linarith : (0 : ℝ) < Ragg).ne',
      min_eq_right (le_of_not_ge h1)]; ring
  · simp only [h1, h2, ↓reduceIte, mul_zero, add_zero,
      mul_div_cancel₀ _ (lt_trans hc (lt_of_not_ge h2)).ne', min_eq_right (le_of_not_ge h1)]

/-- Aggregate Lindley waiting-time sequence driven by `nbRawR` and constant capacity `c`. -/
noncomputable def nbRawAggWait (i₀ : ℤ) (J : ℕ) (c : ℝ) (ω : NegBinCellSpace J) (n : ℕ) : ℝ :=
  lindleyWait 0 (fun k ↦ reportedAgg J (nbRawR i₀ J) (i₀ + (k : ℤ)) ω) (fun _ ↦ c) n

/-- Unapplied definitional equation for `nbRawAggWait`. -/
theorem nbRawAggWait_def (i₀ : ℤ) (J : ℕ) (c : ℝ) : nbRawAggWait i₀ J c = fun ω n ↦
    lindleyWait 0 (fun k ↦ reportedAgg J (nbRawR i₀ J) (i₀ + (k : ℤ)) ω) (fun _ ↦ c) n := by rfl

/-- Applied definitional equation for `nbRawAggWait`. -/
theorem nbRawAggWait_apply (i₀ : ℤ) (J : ℕ) (c : ℝ) (ω : NegBinCellSpace J) (n : ℕ) :
    nbRawAggWait i₀ J c ω n =
      lindleyWait 0 (fun k ↦ reportedAgg J (nbRawR i₀ J) (i₀ + (k : ℤ)) ω) (fun _ ↦ c) n := by rfl

/-- Non-negativity of `nbRawAggWait`. -/
theorem nbRawAggWait_nonneg (i₀ : ℤ) (J : ℕ) (c : ℝ) (ω : NegBinCellSpace J) (n : ℕ) :
    0 ≤ nbRawAggWait i₀ J c ω n := lindleyWait_nonneg le_rfl _ _ n

/-- Joint recursive construction of raw cell `(B_{i,j}, P_{i,j})` under backlog-first sharing. -/
noncomputable def nbRawBP (i₀ : ℤ) (J : ℕ) (c : ℝ) (i : ℤ) :
    ℕ → NegBinCellSpace J → ℝ × ℝ
  | 0, ω => if i₀ ≤ i then (0, nbRawR i₀ J i 0 ω *
      detReportedProcProb (nbRawAggWait i₀ J c ω (i - i₀).toNat)
        (reportedAgg J (nbRawR i₀ J) i ω) c) else (0, 0)
  | j + 1, ω => if i₀ ≤ i then
      let prev := nbRawBP i₀ J c i j ω; let b_next := prev.1 + nbRawR i₀ J i j ω - prev.2
      let t := i + ((j + 1 : ℕ) : ℤ); let Bagg := nbRawAggWait i₀ J c ω (t - i₀).toNat
      (b_next, b_next * detBacklogProcProb Bagg c + nbRawR i₀ J i (j + 1) ω *
        detReportedProcProb Bagg (reportedAgg J (nbRawR i₀ J) t ω) c) else (0, 0)

/-- Base equation for `nbRawBP` at delay `0`. -/
theorem nbRawBP_zero (i₀ : ℤ) (J : ℕ) (c : ℝ) (i : ℤ) (ω : NegBinCellSpace J) :
    nbRawBP i₀ J c i 0 ω = if i₀ ≤ i then (0, nbRawR i₀ J i 0 ω * detReportedProcProb
      (nbRawAggWait i₀ J c ω (i - i₀).toNat) (reportedAgg J (nbRawR i₀ J) i ω) c)
      else (0, 0) := by rfl

/-- Inductive step equation for `nbRawBP` at delay `j + 1`. -/
theorem nbRawBP_succ (i₀ : ℤ) (J : ℕ) (c : ℝ) (i : ℤ) (j : ℕ) (ω : NegBinCellSpace J) :
    nbRawBP i₀ J c i (j + 1) ω = if i₀ ≤ i then
      let prev := nbRawBP i₀ J c i j ω; let b_next := prev.1 + nbRawR i₀ J i j ω - prev.2
      let t := i + ((j + 1 : ℕ) : ℤ); let Bagg := nbRawAggWait i₀ J c ω (t - i₀).toNat
      (b_next, b_next * detBacklogProcProb Bagg c + nbRawR i₀ J i (j + 1) ω *
        detReportedProcProb Bagg (reportedAgg J (nbRawR i₀ J) t ω) c) else (0, 0) := by rfl

/-- Raw cell backlog process `B_{i,j}` extracted from `nbRawBP`. -/
noncomputable def nbRawB (i₀ : ℤ) (J : ℕ) (c : ℝ) (i : ℤ) (j : ℕ)
    (ω : NegBinCellSpace J) : ℝ := (nbRawBP i₀ J c i j ω).1

/-- Unapplied definitional equation for `nbRawB`. -/
theorem nbRawB_def (i₀ : ℤ) (J : ℕ) (c : ℝ) (i : ℤ) (j : ℕ) :
    nbRawB i₀ J c i j = fun ω : NegBinCellSpace J ↦ (nbRawBP i₀ J c i j ω).1 := by rfl

@[simp, grind =]
theorem nbRawB_apply (i₀ : ℤ) (J : ℕ) (c : ℝ) (i : ℤ) (j : ℕ) (ω : NegBinCellSpace J) :
    nbRawB i₀ J c i j ω = (nbRawBP i₀ J c i j ω).1 := by rfl

/-- Raw cell processed process `P_{i,j}` extracted from `nbRawBP`. -/
noncomputable def nbRawP (i₀ : ℤ) (J : ℕ) (c : ℝ) (i : ℤ) (j : ℕ)
    (ω : NegBinCellSpace J) : ℝ := (nbRawBP i₀ J c i j ω).2

/-- Unapplied definitional equation for `nbRawP`. -/
theorem nbRawP_def (i₀ : ℤ) (J : ℕ) (c : ℝ) (i : ℤ) (j : ℕ) :
    nbRawP i₀ J c i j = fun ω : NegBinCellSpace J ↦ (nbRawBP i₀ J c i j ω).2 := by rfl

@[simp, grind =]
theorem nbRawP_apply (i₀ : ℤ) (J : ℕ) (c : ℝ) (i : ℤ) (j : ℕ) (ω : NegBinCellSpace J) :
    nbRawP i₀ J c i j ω = (nbRawBP i₀ J c i j ω).2 := by rfl

/-- Initial cell backlog `nbRawB i₀ J c i 0` is identically zero. -/
theorem nbRawB_zero (i₀ : ℤ) (J : ℕ) (c : ℝ) (i : ℤ) (ω : NegBinCellSpace J) :
    nbRawB i₀ J c i 0 ω = 0 := by dsimp only [nbRawB, nbRawBP]; split_ifs <;> rfl

/-- All raw cell processes vanish for occurrence periods `i < i₀`. -/
theorem nbRaw_lt_i₀ {i₀ : ℤ} (J : ℕ) (c : ℝ) {i : ℤ} (hi : i < i₀) (j : ℕ)
    (ω : NegBinCellSpace J) :
    nbRawR i₀ J i j ω = 0 ∧ nbRawB i₀ J c i j ω = 0 ∧ nbRawP i₀ J c i j ω = 0 := by
  refine ⟨nbRawR_lt_i₀ J hi j ω, ?_⟩; cases j <;> simp [nbRawB, nbRawP, nbRawBP, not_le.mpr hi]

/-- Cell-level backlog recursion for `nbRawB` when `i₀ ≤ i`. -/
theorem nbRawB_succ {i₀ : ℤ} (J : ℕ) (c : ℝ) {i : ℤ} (hi : i₀ ≤ i) (j : ℕ)
    (ω : NegBinCellSpace J) : nbRawB i₀ J c i (j + 1) ω =
      nbRawB i₀ J c i j ω + nbRawR i₀ J i j ω - nbRawP i₀ J c i j ω := by
  dsimp only [nbRawB, nbRawP, nbRawBP]; simp [hi]

/-- Explicit backlog-first sharing formula for `nbRawP` when `i₀ ≤ i`. -/
theorem nbRawP_eq {i₀ : ℤ} (J : ℕ) (c : ℝ) {i : ℤ} (hi : i₀ ≤ i) (j : ℕ)
    (ω : NegBinCellSpace J) : nbRawP i₀ J c i j ω =
      nbRawB i₀ J c i j ω *
          detBacklogProcProb (nbRawAggWait i₀ J c ω (i + (j : ℤ) - i₀).toNat) c +
        nbRawR i₀ J i j ω *
          detReportedProcProb (nbRawAggWait i₀ J c ω (i + (j : ℤ) - i₀).toNat)
            (reportedAgg J (nbRawR i₀ J) (i + (j : ℤ)) ω) c := by
  cases j <;> simp [nbRawB, nbRawP, nbRawBP, hi]

/-- Joint non-negativity of `nbRawB` and `nbRawP` whenever `0 < c`. -/
theorem nbRawB_nbRawP_nonneg (i₀ : ℤ) (J : ℕ) {c : ℝ} (hc : 0 < c) (i : ℤ) (j : ℕ)
    (ω : NegBinCellSpace J) : 0 ≤ nbRawB i₀ J c i j ω ∧ 0 ≤ nbRawP i₀ J c i j ω := by
  by_cases hi : i₀ ≤ i
  · induction j with
    | zero =>
      rw [nbRawB_zero, nbRawP_eq J c hi 0 ω, nbRawB_zero, zero_mul, zero_add]
      exact ⟨le_rfl, mul_nonneg (nbRawR_nonneg i₀ J i 0 ω)
        (detReportedProcProb_nonneg_le_one (reportedAgg_nbRawR_nonneg i₀ J _ ω)).1⟩
    | succ j ih =>
      have hbp (k : ℕ) := detBacklogProcProb_nonneg_le_one
        (nbRawAggWait_nonneg i₀ J c ω (i + (k : ℤ) - i₀).toNat) hc
      have hrp (k : ℕ) := detReportedProcProb_nonneg_le_one
        (Bagg := nbRawAggWait i₀ J c ω (i + (k : ℤ) - i₀).toNat)
        (reportedAgg_nbRawR_nonneg i₀ J (i + (k : ℤ)) ω) (c := c)
      have hB_succ : 0 ≤ nbRawB i₀ J c i (j + 1) ω := by
        rw [nbRawB_succ J c hi j ω, nbRawP_eq J c hi j ω]
        linarith [mul_le_of_le_one_right ih.1 (hbp j).2,
          mul_le_of_le_one_right (nbRawR_nonneg i₀ J i j ω) (hrp j).2]
      refine ⟨hB_succ, ?_⟩; rw [nbRawP_eq J c hi (j + 1) ω]
      exact add_nonneg (mul_nonneg hB_succ (hbp (j + 1)).1)
        (mul_nonneg (nbRawR_nonneg i₀ J i (j + 1) ω) (hrp (j + 1)).1)
  · obtain ⟨_, hB, hP⟩ := nbRaw_lt_i₀ J c (not_le.mp hi) j ω; exact ⟨hB.symm.le, hP.symm.le⟩

private lemma processedAgg_nbRawP_eq (i₀ : ℤ) (J : ℕ) (c : ℝ) (t : ℤ) (ω : NegBinCellSpace J) :
    processedAgg i₀ (nbRawP i₀ J c) t ω =
      backlogAgg i₀ (nbRawB i₀ J c) t ω *
          detBacklogProcProb (nbRawAggWait i₀ J c ω (t - i₀).toNat) c +
        reportedAgg J (nbRawR i₀ J) t ω * detReportedProcProb
          (nbRawAggWait i₀ J c ω (t - i₀).toNat) (reportedAgg J (nbRawR i₀ J) t ω) c := by
  rw [processedAgg_apply]
  have hterm : ∑ i ∈ Finset.Icc i₀ t, nbRawP i₀ J c i (t - i).toNat ω =
      ∑ i ∈ Finset.Icc i₀ t, (nbRawB i₀ J c i (t - i).toNat ω *
          detBacklogProcProb (nbRawAggWait i₀ J c ω (t - i₀).toNat) c +
        nbRawR i₀ J i (t - i).toNat ω * detReportedProcProb
          (nbRawAggWait i₀ J c ω (t - i₀).toNat) (reportedAgg J (nbRawR i₀ J) t ω) c) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      rw [nbRawP_eq J c hi.1 (t - i).toNat ω, show i + ((t - i).toNat : ℤ) = t by omega]
  rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← backlogAgg_apply, ← reportedAgg_nbRawR_eq_sum_Icc_i₀]

/-- Aggregate backlog `backlogAgg i₀ (nbRawB i₀ J c) (i₀ + n)` equals `nbRawAggWait` at `n`. -/
theorem backlogAgg_nbRawB_eq_wait (i₀ : ℤ) (J : ℕ) {c : ℝ} (hc : 0 < c)
    (ω : NegBinCellSpace J) (n : ℕ) :
    backlogAgg i₀ (nbRawB i₀ J c) (i₀ + (n : ℤ)) ω = nbRawAggWait i₀ J c ω n := by
  induction n with
  | zero =>
    rw [backlogAgg_apply, Nat.cast_zero, add_zero, Finset.Icc_self, Finset.sum_singleton,
      sub_self, Int.toNat_zero, nbRawB_zero, nbRawAggWait_apply, lindleyWait_zero]
  | succ n ih =>
    let t : ℤ := i₀ + (n : ℤ); rw [show i₀ + ((n + 1 : ℕ) : ℤ) = t + 1 by omega]
    have hIcc : Finset.Icc i₀ (t + 1) = insert (t + 1) (Finset.Icc i₀ t) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsum : ∑ i ∈ Finset.Icc i₀ t, nbRawB i₀ J c i (t + 1 - i).toNat ω =
        ∑ i ∈ Finset.Icc i₀ t,
          (nbRawB i₀ J c i (t - i).toNat ω + nbRawR i₀ J i (t - i).toNat ω -
            nbRawP i₀ J c i (t - i).toNat ω) := Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      rw [show (t + 1 - i).toNat = (t - i).toNat + 1 by omega, nbRawB_succ J c hi.1 _ ω]
    have hBsucc : backlogAgg i₀ (nbRawB i₀ J c) (t + 1) ω = nbRawAggWait i₀ J c ω n +
        reportedAgg J (nbRawR i₀ J) t ω - processedAgg i₀ (nbRawP i₀ J c) t ω := by
      rw [backlogAgg_apply, hIcc, Finset.sum_insert (by simp), sub_self, Int.toNat_zero,
        nbRawB_zero, zero_add, hsum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← backlogAgg_apply, ← reportedAgg_nbRawR_eq_sum_Icc_i₀, ← processedAgg_apply, ih]
    have hPmin : processedAgg i₀ (nbRawP i₀ J c) t ω =
        min (nbRawAggWait i₀ J c ω n + reportedAgg J (nbRawR i₀ J) t ω) c := by
      rw [processedAgg_nbRawP_eq i₀ J c t ω, show (t - i₀).toNat = n by simp [t], ih]
      exact detProcProb_balance (reportedAgg_nbRawR_nonneg i₀ J t ω) hc
    have hW : nbRawAggWait i₀ J c ω (n + 1) =
        max 0 (nbRawAggWait i₀ J c ω n + reportedAgg J (nbRawR i₀ J) t ω - c) := by
      rw [nbRawAggWait_apply, lindleyWait_succ, ← nbRawAggWait_apply]
    rw [hBsucc, hPmin, hW]
    rcases le_total (nbRawAggWait i₀ J c ω n + reportedAgg J (nbRawR i₀ J) t ω) c with h | h
    · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]

/-- Aggregate processed claims `processedAgg i₀ (nbRawP i₀ J c) t` satisfy
`min(B_t + R_t, c)` for `t ≥ i₀`. -/
theorem processedAgg_nbRawP_eq_min (i₀ : ℤ) (J : ℕ) {c : ℝ} (hc : 0 < c)
    {t : ℤ} (ht : i₀ ≤ t) (ω : NegBinCellSpace J) :
    processedAgg i₀ (nbRawP i₀ J c) t ω =
      min (backlogAgg i₀ (nbRawB i₀ J c) t ω + reportedAgg J (nbRawR i₀ J) t ω) c := by
  let n : ℕ := (t - i₀).toNat
  rw [processedAgg_nbRawP_eq i₀ J c t ω, show backlogAgg i₀ (nbRawB i₀ J c) t ω =
    nbRawAggWait i₀ J c ω n by rw [show t = i₀ + (n : ℤ) by omega]; exact
      backlogAgg_nbRawB_eq_wait i₀ J hc ω n]
  exact detProcProb_balance (reportedAgg_nbRawR_nonneg i₀ J t ω) hc

private lemma nbRawB_tail_zero {i₀ : ℤ} {J : ℕ} {c : ℝ} {i : ℤ} (hi : i₀ ≤ i)
    (ω : NegBinCellSpace J) {k₀ : ℕ} (hk₀ : J < k₀) (hB0 : nbRawB i₀ J c i k₀ ω = 0)
    (m : ℕ) : nbRawB i₀ J c i (k₀ + m) ω = 0 ∧ nbRawP i₀ J c i (k₀ + m) ω = 0 := by
  induction m with
  | zero =>
    exact ⟨hB0, by rw [Nat.add_zero, nbRawP_eq J c hi k₀ ω, hB0, nbRawR_gt_J i₀ i hk₀ ω]; ring⟩
  | succ m ih =>
    have hB1 : nbRawB i₀ J c i (k₀ + (m + 1)) ω = 0 := by
      rw [show k₀ + (m + 1) = (k₀ + m) + 1 by omega, nbRawB_succ J c hi (k₀ + m) ω,
        ih.1, ih.2, nbRawR_gt_J i₀ i (by omega) ω]; ring
    exact ⟨hB1, by
      rw [nbRawP_eq J c hi (k₀ + (m + 1)) ω, hB1, nbRawR_gt_J i₀ i (by omega) ω]; ring⟩

/-- Runoff closure for occurrence period `i ≥ i₀` whenever the net-drift random walk
diverges to `-∞`. -/
theorem nbRaw_closed_claims_of_tendsto_atBot {i₀ : ℤ} {J : ℕ} {c : ℝ} (hc : 0 < c)
    {ω : NegBinCellSpace J}
    (htend : Tendsto (fun n : ℕ ↦ ∑ s ∈ Finset.range n,
      (reportedAgg J (nbRawR i₀ J) (i₀ + (J : ℤ) + (s : ℤ)) ω - c)) atTop atBot)
    {i : ℤ} (hi : i₀ ≤ i) : (∑' j : ℕ, nbRawR i₀ J i j ω) = ∑' j : ℕ, nbRawP i₀ J c i j ω := by
  have hcons (k : ℕ) : ∑ j ∈ Finset.range k, nbRawR i₀ J i j ω =
      nbRawB i₀ J c i k ω + ∑ j ∈ Finset.range k, nbRawP i₀ J c i j ω := by
    induction k with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, nbRawB_zero, add_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, nbRawB_succ J c hi k ω]; ring
  let Ragg (k : ℤ) := reportedAgg J (nbRawR i₀ J) k ω
  let B_t (k : ℤ) := backlogAgg i₀ (nbRawB i₀ J c) k ω
  let T : ℤ := max (i + ((J + 1 : ℕ) : ℤ)) (i₀ + (J : ℤ))
  have hT_zero : ∃ n : ℕ, B_t (T + (n : ℤ)) = 0 := by
    by_contra hno; push Not at hno
    have hpos (n : ℕ) : 0 < B_t (T + (n : ℤ)) := lt_of_le_of_ne (by
      dsimp only [B_t]; rw [backlogAgg_apply]
      exact Finset.sum_nonneg fun i' _ ↦
        (nbRawB_nbRawP_nonneg i₀ J hc i' _ ω).1) (Ne.symm (hno n))
    have hwalk (n : ℕ) :
        B_t (T + (n : ℤ)) = B_t T + ∑ s ∈ Finset.range n, (Ragg (T + (s : ℤ)) - c) := by
      induction n with
      | zero => simp
      | succ n ih =>
        let m : ℕ := (T - i₀).toNat + n
        have hTm : T + (n : ℤ) = i₀ + (m : ℤ) := by omega
        have hw0 : B_t (T + (n : ℤ)) = nbRawAggWait i₀ J c ω m :=
          hTm ▸ backlogAgg_nbRawB_eq_wait i₀ J hc ω m
        have hw1 : B_t (T + ((n + 1 : ℕ) : ℤ)) = nbRawAggWait i₀ J c ω (m + 1) :=
          (show T + ((n + 1 : ℕ) : ℤ) = i₀ + ((m + 1 : ℕ) : ℤ) by omega) ▸
            backlogAgg_nbRawB_eq_wait i₀ J hc ω (m + 1)
        have hp1 := hpos (n + 1)
        rw [hw1, nbRawAggWait_apply, lindleyWait_succ, ← nbRawAggWait_apply, ← hw0] at hp1 ⊢
        rcases le_total 0 (B_t (T + (n : ℤ)) + Ragg (i₀ + (m : ℤ)) - c) with hle | hlt
        · rw [max_eq_right hle, Finset.sum_range_succ, ih, ← hTm]; ring
        · rw [max_eq_left hlt] at hp1; exact absurd hp1 (lt_irrefl 0)
    let n₀ : ℕ := (T - (i₀ + (J : ℤ))).toNat
    let R0 := ∑ s ∈ Finset.range n₀, (Ragg (i₀ + (J : ℤ) + (s : ℤ)) - c)
    have hshift : Tendsto (fun n : ℕ ↦ ∑ s ∈ Finset.range (n₀ + n),
        (Ragg (i₀ + (J : ℤ) + (s : ℤ)) - c)) atTop atBot := by
      simpa only [Nat.add_comm] using (Filter.tendsto_add_atTop_iff_nat n₀).mpr htend
    obtain ⟨n, hn⟩ := (((tendsto_const_nhds (x := B_t T - R0)).add_atBot hshift).eventually
      (eventually_lt_atBot (0 : ℝ))).exists
    have hsplit : ∑ s ∈ Finset.range (n₀ + n), (Ragg (i₀ + (J : ℤ) + (s : ℤ)) - c) =
        R0 + ∑ s ∈ Finset.range n, (Ragg (T + (s : ℤ)) - c) := by
      rw [Finset.sum_range_add]; refine congrArg (R0 + ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
      rw [show i₀ + (J : ℤ) + ((n₀ + s : ℕ) : ℤ) = T + (s : ℤ) by omega]
    rw [hsplit] at hn
    exact absurd (by linarith [hwalk n] : B_t (T + (n : ℤ)) < 0) (not_lt.mpr (hpos n).le)
  obtain ⟨n, hn⟩ := hT_zero; let t : ℤ := T + (n : ℤ); let k₀ : ℕ := (t - i).toNat
  have hk₀_gt : J < k₀ := by omega
  have hsum : ∑ i' ∈ Finset.Icc i₀ t, nbRawB i₀ J c i' (t - i').toNat ω = 0 := by
    dsimp only [B_t] at hn; rw [← backlogAgg_apply]; exact hn
  have hBk₀ : nbRawB i₀ J c i k₀ ω = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
    (nbRawB_nbRawP_nonneg i₀ J hc i' _ ω).1).mp hsum i (Finset.mem_Icc.mpr ⟨hi, by omega⟩)
  rw [tsum_eq_sum (f := fun j ↦ nbRawR i₀ J i j ω) fun j hj ↦ nbRawR_gt_J i₀ i
      (lt_of_lt_of_le hk₀_gt (Nat.le_of_not_lt (Finset.mem_range.not.mp hj))) ω,
    tsum_eq_sum (f := fun j ↦ nbRawP i₀ J c i j ω) fun j hj ↦ by
      have hj_ge : k₀ ≤ j := Nat.le_of_not_lt (Finset.mem_range.not.mp hj)
      rw [show j = k₀ + (j - k₀) by omega]; exact (nbRawB_tail_zero hi ω hk₀_gt hBk₀ _).2,
    hcons k₀, hBk₀, zero_add]

end RawRunoffProcesses

section RawMeasurability

/-- Active cell `nbRawR i₀ J i j` is measurable with respect to calendar slice `i + j`. -/
theorem measurable_nbRawR_slice {i₀ : ℤ} {J : ℕ} {i : ℤ} (hi : i₀ ≤ i) {j : ℕ} (hj : j ≤ J) :
    Measurable[cellBlockSigma J (sliceCellSet (i + (j : ℤ)) J)] (nbRawR i₀ J i j) := by
  rw [show nbRawR i₀ J i j = fun ω : NegBinCellSpace J ↦ (ω (i, ⟨j, Nat.lt_succ_of_le hj⟩) : ℝ)
    from funext fun ω ↦ nbRawR_of_le hi hj ω]
  exact (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
    ((cellBlockSigma_le_iff J _ _).mp le_rfl (i, ⟨j, Nat.lt_succ_of_le hj⟩)
      (by rw [mem_sliceCellSet_iff]))

/-- `nbRawR i₀ J i j` is measurable with respect to `pastCellSet t J` when `i + j ≤ t`. -/
theorem measurable_nbRawR_past (i₀ : ℤ) (J : ℕ) {i : ℤ} {j : ℕ} {t : ℤ} (hij : i + (j : ℤ) ≤ t) :
    Measurable[cellBlockSigma J (pastCellSet t J)] (nbRawR i₀ J i j) := by
  by_cases hi : i₀ ≤ i
  · by_cases hj : j ≤ J
    · exact (measurable_nbRawR_slice hi hj).mono
        (cellBlockSigma_mono (sliceCellSet_subset_pastCellSet hij J)) le_rfl
    · exact (funext fun ω ↦ nbRawR_gt_J i₀ i (not_le.mp hj) ω).symm ▸ measurable_const
  · exact (funext fun ω ↦ nbRawR_lt_i₀ J (not_le.mp hi) j ω).symm ▸ measurable_const

/-- Aggregate `reportedAgg J (nbRawR i₀ J) t` is measurable with respect to slice `t`. -/
theorem measurable_reportedAgg_nbRawR_slice (i₀ : ℤ) (J : ℕ) (t : ℤ) :
    Measurable[cellBlockSigma J (sliceCellSet t J)] (reportedAgg J (nbRawR i₀ J) t) :=
  (funext (reportedAgg_apply J (nbRawR i₀ J) t)).symm ▸ Finset.measurable_sum _ fun j hj ↦ by
    by_cases hi : i₀ ≤ t - (j : ℤ)
    · have h := measurable_nbRawR_slice (i₀ := i₀) (J := J) hi
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      rwa [show t - (j : ℤ) + (j : ℤ) = t by ring] at h
    · exact (funext fun ω ↦ nbRawR_lt_i₀ J (not_le.mp hi) j ω).symm ▸ measurable_const

private lemma measurable_reportedAgg_nbRawR_past (i₀ : ℤ) (J : ℕ) {s t : ℤ} (hst : s ≤ t) :
    Measurable[cellBlockSigma J (pastCellSet t J)] (reportedAgg J (nbRawR i₀ J) s) :=
  (measurable_reportedAgg_nbRawR_slice i₀ J s).mono
    (cellBlockSigma_mono (sliceCellSet_subset_pastCellSet hst J)) le_rfl

private lemma measurable_detBacklogProcProb {Ω : Type*} {m : MeasurableSpace Ω}
    {f : Ω → ℝ} (hf : Measurable[m] f) (c : ℝ) :
    Measurable[m] (fun ω ↦ detBacklogProcProb (f ω) c) := by
  simp_rw [detBacklogProcProb_apply]
  exact Measurable.ite (measurableSet_le hf measurable_const) measurable_const
    (measurable_const.div hf)

private lemma measurable_detReportedProcProb {Ω : Type*} {m : MeasurableSpace Ω}
    {f g : Ω → ℝ} (hf : Measurable[m] f) (hg : Measurable[m] g) (c : ℝ) :
    Measurable[m] (fun ω ↦ detReportedProcProb (f ω) (g ω) c) := by
  simp_rw [detReportedProcProb_apply]
  exact Measurable.ite (measurableSet_le (hf.add hg) measurable_const) measurable_const
    (Measurable.ite (measurableSet_le hf measurable_const) ((measurable_const.sub hf).div hg)
      measurable_const)

private lemma measurable_nbRawAggWait_past (i₀ : ℤ) (J : ℕ) (c : ℝ) {n : ℕ} {t : ℤ}
    (ht : i₀ + (n : ℤ) ≤ t + 1) :
    Measurable[cellBlockSigma J (pastCellSet t J)] (fun ω ↦ nbRawAggWait i₀ J c ω n) :=
  @measurable_lindleyWait _ (cellBlockSigma J (pastCellSet t J)) _ _ _ _ measurable_const
    (fun k hk ↦ measurable_reportedAgg_nbRawR_past i₀ J (by omega)) (fun _ _ ↦ measurable_const)

/-- Joint `pastCellSet (i + j) J`-measurability of `nbRawB` and `nbRawP`. -/
theorem measurable_nbRawBP_past (i₀ : ℤ) (J : ℕ) (c : ℝ) (i : ℤ) (j : ℕ) :
    Measurable[cellBlockSigma J (pastCellSet (i + (j : ℤ)) J)] (nbRawB i₀ J c i j) ∧
      Measurable[cellBlockSigma J (pastCellSet (i + (j : ℤ)) J)] (nbRawP i₀ J c i j) := by
  by_cases hi : i₀ ≤ i
  · induction j with
    | zero =>
      have hP0 := (measurable_nbRawR_past i₀ J (i := i) (j := 0) (t := i) (by omega)).mul
        (measurable_detReportedProcProb
          (measurable_nbRawAggWait_past i₀ J c (n := (i - i₀).toNat) (t := i) (by omega))
          (measurable_reportedAgg_nbRawR_past i₀ J (t := i) le_rfl) c)
      have heq : nbRawP i₀ J c i 0 = nbRawR i₀ J i 0 * fun ω ↦ detReportedProcProb
          (nbRawAggWait i₀ J c ω (i - i₀).toNat) (reportedAgg J (nbRawR i₀ J) i ω) c :=
        funext fun ω ↦ by
          rw [nbRawP_eq J c hi 0 ω, nbRawB_zero, zero_mul, zero_add, Nat.cast_zero, add_zero]; rfl
      rw [Nat.cast_zero, add_zero]
      exact ⟨(funext (nbRawB_zero i₀ J c i)).symm ▸ measurable_const, heq ▸ hP0⟩
    | succ j ih =>
      have hm := cellBlockSigma_mono
        (pastCellSet_mono (show i + (j : ℤ) ≤ i + ((j + 1 : ℕ) : ℤ) by omega) J)
      have hBnext : Measurable[cellBlockSigma J (pastCellSet (i + ((j + 1 : ℕ) : ℤ)) J)]
          (nbRawB i₀ J c i (j + 1)) := (funext (nbRawB_succ J c hi j)).symm ▸
        ((ih.1.mono hm le_rfl).add (measurable_nbRawR_past i₀ J (i := i) (j := j)
          (by omega))).sub (ih.2.mono hm le_rfl)
      have hW := measurable_nbRawAggWait_past i₀ J c (t := i + ((j + 1 : ℕ) : ℤ))
        (n := (i + ((j + 1 : ℕ) : ℤ) - i₀).toNat) (by omega)
      have hA := measurable_reportedAgg_nbRawR_past i₀ J (t := i + ((j + 1 : ℕ) : ℤ)) le_rfl
      have hPnext := (hBnext.mul (measurable_detBacklogProcProb hW c)).add
        ((measurable_nbRawR_past i₀ J (i := i) (j := j + 1) le_rfl).mul
          (measurable_detReportedProcProb hW hA c))
      exact ⟨hBnext, (funext (nbRawP_eq J c hi (j + 1))).symm ▸ hPnext⟩
  · exact ⟨(funext fun ω ↦ (nbRaw_lt_i₀ J c (not_le.mp hi) j ω).2.1).symm ▸ measurable_const,
      (funext fun ω ↦ (nbRaw_lt_i₀ J c (not_le.mp hi) j ω).2.2).symm ▸ measurable_const⟩

/-- Ambient measurability of `nbRawR i₀ J i j`. -/
theorem measurable_nbRawR (i₀ : ℤ) (J : ℕ) (i : ℤ) (j : ℕ) : Measurable (nbRawR i₀ J i j) :=
  (measurable_nbRawR_past i₀ J (t := i + (j : ℤ)) le_rfl).mono (cellBlockSigma_le J _) le_rfl

/-- Ambient measurability of `reportedAgg J (nbRawR i₀ J) t`. -/
theorem measurable_reportedAgg_nbRawR (i₀ : ℤ) (J : ℕ) (t : ℤ) :
    Measurable (reportedAgg J (nbRawR i₀ J) t) :=
  (funext (reportedAgg_apply J (nbRawR i₀ J) t)).symm ▸
    Finset.measurable_sum _ fun j _ ↦ measurable_nbRawR i₀ J _ j

/-- Ambient measurability of `nbRawB i₀ J c i j`. -/
theorem measurable_nbRawB (i₀ : ℤ) (J : ℕ) (c : ℝ) (i : ℤ) (j : ℕ) :
    Measurable (nbRawB i₀ J c i j) :=
  (measurable_nbRawBP_past i₀ J c i j).1.mono (cellBlockSigma_le J _) le_rfl

/-- Ambient measurability of `nbRawP i₀ J c i j`. -/
theorem measurable_nbRawP (i₀ : ℤ) (J : ℕ) (c : ℝ) (i : ℤ) (j : ℕ) :
    Measurable (nbRawP i₀ J c i j) :=
  (measurable_nbRawBP_past i₀ J c i j).2.mono (cellBlockSigma_le J _) le_rfl

end RawMeasurability

section RawLawAndNullDrift

private lemma isProbabilityMeasure_nbCells {J : ℕ} {α_vec : Fin (J + 1) → ℝ}
    (hα : ∀ j, 0 ≤ α_vec j) {β : ℝ} (hβ : 0 < β) :
    ∀ p : ℤ × Fin (J + 1),
      IsProbabilityMeasure (negativeBinomialMeasure (α_vec p.2) (negBinSuccessProb β)) :=
  fun p ↦ isProbabilityMeasure_negativeBinomialMeasure (hα p.2)
    (negBinSuccessProb_pos hβ) (negBinSuccessProb_lt_one hβ).le

/-- `nbRawMeasure J α_vec β` is a probability measure whenever `α_vec ≥ 0` and `β > 0`. -/
theorem isProbabilityMeasure_nbRawMeasure {J : ℕ} {α_vec : Fin (J + 1) → ℝ}
    (hα : ∀ j, 0 ≤ α_vec j) {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (nbRawMeasure J α_vec β) := by
  have := isProbabilityMeasure_nbCells hα hβ; rw [nbRawMeasure_def]; infer_instance

/-- Marginal law of coordinate `p` under `nbRawMeasure J α_vec β`. -/
theorem hasLaw_eval_nbRawMeasure {J : ℕ} {α_vec : Fin (J + 1) → ℝ}
    (hα : ∀ j, 0 ≤ α_vec j) {β : ℝ} (hβ : 0 < β) (p : ℤ × Fin (J + 1)) :
    HasLaw (fun ω : NegBinCellSpace J ↦ ω p)
      (negativeBinomialMeasure (α_vec p.2) (negBinSuccessProb β)) (nbRawMeasure J α_vec β) := by
  have := isProbabilityMeasure_nbCells hα hβ
  exact ⟨(measurable_pi_apply p).aemeasurable, Measure.infinitePi_map_eval _ p⟩

/-- Mutual independence of all cell coordinates under `nbRawMeasure J α_vec β`. -/
theorem iIndepFun_eval_nbRawMeasure {J : ℕ} {α_vec : Fin (J + 1) → ℝ}
    (hα : ∀ j, 0 ≤ α_vec j) {β : ℝ} (hβ : 0 < β) :
    iIndepFun (fun (p : ℤ × Fin (J + 1)) (ω : NegBinCellSpace J) ↦ ω p)
      (nbRawMeasure J α_vec β) := by
  have := isProbabilityMeasure_nbCells hα hβ
  exact iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id

/-- Disjoint coordinate sets generate independent `cellBlockSigma` sub-$\sigma$-algebras under
`nbRawMeasure`. -/
theorem indep_cellBlockSigma_of_disjoint {J : ℕ} {α_vec : Fin (J + 1) → ℝ}
    (hα : ∀ j, 0 ≤ α_vec j) {β : ℝ} (hβ : 0 < β)
    {S T : Set (ℤ × Fin (J + 1))} (hST : Disjoint S T) :
    Indep (cellBlockSigma J S) (cellBlockSigma J T) (nbRawMeasure J α_vec β) := by
  rw [show cellBlockSigma J S = blockSigma (fun p (ω : NegBinCellSpace J) ↦ ω p) S from
      (blockSigma_def _ S).symm,
    show cellBlockSigma J T = blockSigma (fun p (ω : NegBinCellSpace J) ↦ ω p) T from
      (blockSigma_def _ T).symm]
  exact indep_blockSigma_of_disjoint (iIndepFun_eval_nbRawMeasure hα hβ)
    (fun p ↦ measurable_pi_apply p) hST

/-- Pairwise disjoint cell blocks generate mutually independent `cellBlockSigma`
sub-$\sigma$-algebras under `nbRawMeasure`. -/
theorem iIndep_cellBlockSigma_of_disjoint {ι : Type*} {J : ℕ} {α_vec : Fin (J + 1) → ℝ}
    (hα : ∀ j, 0 ≤ α_vec j) {β : ℝ} (hβ : 0 < β)
    {blk : ι → Set (ℤ × Fin (J + 1))} (hdisj : Pairwise (Function.onFun Disjoint blk)) :
    iIndep (fun i ↦ cellBlockSigma J (blk i)) (nbRawMeasure J α_vec β) := by
  classical
  have := isProbabilityMeasure_nbRawMeasure hα hβ; rw [iIndep_iff]; intro S s hs
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hm_S : MeasurableSet[cellBlockSigma J (⋃ i ∈ S, blk i)] (⋂ i ∈ S, s i) :=
      Finset.measurableSet_biInter S fun i hi ↦ (cellBlockSigma_mono
        (Set.subset_biUnion_of_mem hi)) _ (hs i (Finset.mem_insert_of_mem hi))
    have hmul := ((indep_cellBlockSigma_of_disjoint hα hβ (Set.disjoint_iUnion₂_right.mpr
      fun i hi ↦ hdisj fun (h : a = i) ↦ ha (h ▸ hi))).indepSet_of_measurableSet
        (hs a (Finset.mem_insert_self a S)) hm_S).measure_inter_eq_mul
    rw [Finset.set_biInter_insert, Finset.prod_insert ha, hmul,
      ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)]

/-- Negative binomial law of `reportedAgg J (nbRawR i₀ J) t` for `t ≥ i₀ + J`. -/
theorem hasLaw_reportedAgg_nbRawR (i₀ : ℤ) (J : ℕ) {α_vec : Fin (J + 1) → ℝ}
    (hα : ∀ j, 0 ≤ α_vec j) {β : ℝ} (hβ : 0 < β) {t : ℤ} (ht : i₀ + (J : ℤ) ≤ t) :
    HasLaw (reportedAgg J (nbRawR i₀ J) t)
      ((negativeBinomialMeasure (∑ j : Fin (J + 1), α_vec j)
        (negBinSuccessProb β)).map (Nat.cast : ℕ → ℝ)) (nbRawMeasure J α_vec β) := by
  have := isProbabilityMeasure_nbRawMeasure hα hβ
  have hcast := (hasLaw_map
    (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable).fun_comp
      (iIndepFun_hasLaw_sum_negativeBinomialMeasure
        ((iIndepFun_eval_nbRawMeasure hα hβ).precomp fun _ _ h ↦ congrArg Prod.snd h)
        (negBinSuccessProb_pos hβ) (negBinSuccessProb_lt_one hβ).le Finset.univ (fun l _ ↦ hα l)
        (fun l _ ↦ hasLaw_eval_nbRawMeasure hα hβ (t - (l : ℤ), l)))
  have hfun : (fun ω : NegBinCellSpace J ↦ ((∑ j : Fin (J + 1), ω (t - (j : ℤ), j) : ℕ) : ℝ)) =
      reportedAgg J (nbRawR i₀ J) t := by
    ext ω; rw [Nat.cast_sum, reportedAgg_apply, ← Fin.sum_univ_eq_sum_range
      (fun j ↦ nbRawR i₀ J (t - (j : ℤ)) j ω) (J + 1)]
    exact Finset.sum_congr rfl fun l _ ↦
      (nbRawR_of_le (by have := l.isLt; omega) (Nat.lt_succ_iff.mp l.isLt) ω).symm
  rwa [hfun] at hcast

/-- Event on `NegBinCellSpace J` where the cumulative net-drift random walk diverges to `-∞`. -/
def nbNullDriftEvent (i₀ : ℤ) (J : ℕ) (c : ℝ) : Set (NegBinCellSpace J) :=
  {ω | Tendsto (fun n : ℕ ↦ ∑ s ∈ Finset.range n,
    (reportedAgg J (nbRawR i₀ J) (i₀ + (J : ℤ) + (s : ℤ)) ω - c)) atTop atBot}

/-- Definitional equation for `nbNullDriftEvent`. -/
theorem nbNullDriftEvent_def (i₀ : ℤ) (J : ℕ) (c : ℝ) : nbNullDriftEvent i₀ J c =
    {ω | Tendsto (fun n : ℕ ↦ ∑ s ∈ Finset.range n,
      (reportedAgg J (nbRawR i₀ J) (i₀ + (J : ℤ) + (s : ℤ)) ω - c)) atTop atBot} := by rfl

/-- Membership characterization for `nbNullDriftEvent`. -/
theorem mem_nbNullDriftEvent_iff (i₀ : ℤ) (J : ℕ) (c : ℝ) (ω : NegBinCellSpace J) :
    ω ∈ nbNullDriftEvent i₀ J c ↔ Tendsto (fun n : ℕ ↦ ∑ s ∈ Finset.range n,
      (reportedAgg J (nbRawR i₀ J) (i₀ + (J : ℤ) + (s : ℤ)) ω - c)) atTop atBot := by rfl

/-- Measurability of `nbNullDriftEvent i₀ J c`. -/
theorem measurableSet_nbNullDriftEvent (i₀ : ℤ) (J : ℕ) (c : ℝ) :
    MeasurableSet (nbNullDriftEvent i₀ J c) :=
  measurableSet_tendsto Filter.atBot fun _ ↦ Finset.measurable_sum _ fun _ _ ↦
    (measurable_reportedAgg_nbRawR i₀ J _).sub measurable_const

/-- Under `(∑ j, α_vec j) / β < c`, `nbNullDriftEvent` holds almost surely under
`nbRawMeasure`. -/
theorem ae_mem_nbNullDriftEvent (i₀ : ℤ) (J : ℕ) {α_vec : Fin (J + 1) → ℝ}
    (hα : ∀ j, 0 < α_vec j) {β c : ℝ} (hβ : 0 < β)
    (hc : (∑ j : Fin (J + 1), α_vec j) / β < c) :
    ∀ᵐ ω ∂nbRawMeasure J α_vec β, ω ∈ nbNullDriftEvent i₀ J c := by
  let α_tot := ∑ j : Fin (J + 1), α_vec j
  have hα_tot : 0 < α_tot :=
    lt_of_lt_of_le (hα 0) (Finset.single_le_sum (fun j _ ↦ (hα j).le) (Finset.mem_univ 0))
  let μR := (negativeBinomialMeasure α_tot (negBinSuccessProb β)).map (Nat.cast : ℕ → ℝ)
  let μZ := μR.map (fun r : ℝ ↦ r - c)
  have _ := isProbabilityMeasure_nbRawMeasure (fun j ↦ (hα j).le) hβ
  have _ := isProbabilityMeasure_negativeBinomialMeasure hα_tot.le
    (negBinSuccessProb_pos hβ) (negBinSuccessProb_lt_one hβ).le
  have hm_sub : Measurable (fun r : ℝ ↦ r - c) := measurable_id.sub_const c
  have _ : IsProbabilityMeasure μR := ⟨by
    rw [Measure.map_apply measurable_from_top .univ, Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure μZ :=
    ⟨by rw [Measure.map_apply hm_sub .univ, Set.preimage_univ, measure_univ]⟩
  have hR_int : Integrable id μR := memLp_one_iff_integrable.mp
    (memLp_id_map_cast_negativeBinomialMeasure 1)
  have hZ_int : Integrable id μZ := (integrable_map_measure aestronglyMeasurable_id
    hm_sub.aemeasurable).mpr (hR_int.sub (integrable_const c))
  have hZ_mean : ∫ z, z ∂μZ < 0 := by
    rw [show ∫ z, z ∂μZ = ∫ r, (id r - c) ∂μR from integral_map hm_sub.aemeasurable
        aestronglyMeasurable_id, integral_sub hR_int (integrable_const c), integral_const,
      smul_eq_mul, probReal_univ, one_mul, show ∫ r, id r ∂μR = μR[id] from rfl,
      integral_of_hasLaw_negBinSuccessProb ⟨aemeasurable_id, Measure.map_id⟩ hα_tot.le hβ]
    linarith
  let Z_step : ℕ → NegBinCellSpace J → ℝ := fun s ω ↦
    reportedAgg J (nbRawR i₀ J) (i₀ + (J : ℤ) + (s : ℤ)) ω - c
  have hΦ : HasLaw (fun ω s ↦ Z_step s ω) (walkStepLaw μZ) (nbRawMeasure J α_vec β) := by
    rw [walkStepLaw_def]
    refine ((iIndepFun_iff_iIndep _ _ _).mpr <| iIndep_of_iIndep_of_le
      (iIndep_cellBlockSigma_of_disjoint (fun j ↦ (hα j).le) hβ
        (pairwise_disjoint_sliceCellSet (i₀ + (J : ℤ)) J)) fun s ↦ measurable_iff_comap_le.mp
          ((measurable_reportedAgg_nbRawR_slice i₀ J _).sub measurable_const)).hasLaw_infinitePi
      (fun s ↦ (hasLaw_map hm_sub.aemeasurable).fun_comp
        (hasLaw_reportedAgg_nbRawR i₀ J (fun j ↦ (hα j).le) hβ (by omega)))
      (Measurable.of_eval fun s ↦ (measurable_reportedAgg_nbRawR i₀ J _).sub
        measurable_const).aemeasurable
  filter_upwards [(ae_map_iff hΦ.aemeasurable (measurableSet_tendsto Filter.atBot
    measurable_walkPartialSum)).mp (hΦ.map_eq ▸ ae_tendsto_walkPartialSum_atBot hZ_int hZ_mean)]
    with ω hω
  rw [mem_nbNullDriftEvent_iff]
  simpa only [Set.mem_ofPred_eq, walkPartialSum_def, Z_step] using hω

/-- Runoff closure on the `nbNullDriftEvent` subtype. -/
theorem nbRaw_closed_claims_of_mem_nbNullDriftEvent {i₀ : ℤ} {J : ℕ} {c : ℝ} (hc : 0 < c)
    {ω : NegBinCellSpace J} (hω : ω ∈ nbNullDriftEvent i₀ J c) {i : ℤ} (hi : i₀ ≤ i) :
    (∑' j : ℕ, nbRawR i₀ J i j ω) = ∑' j : ℕ, nbRawP i₀ J c i j ω :=
  nbRaw_closed_claims_of_tendsto_atBot hc ((mem_nbNullDriftEvent_iff i₀ J c ω).mp hω) hi

/-- Sample space subtype of `NegBinCellSpace J` where negative-drift runoff closure holds. -/
abbrev NegBinRunoffOmega (i₀ : ℤ) (J : ℕ) (c : ℝ) : Type :=
  {ω : NegBinCellSpace J // ω ∈ nbNullDriftEvent i₀ J c}

end RawLawAndNullDrift

end Papers.arxiv_2409_09091
