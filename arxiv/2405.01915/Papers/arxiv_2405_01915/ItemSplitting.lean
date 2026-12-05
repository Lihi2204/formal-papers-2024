module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markó Horváth, Tamás Kis, Péter Györgyi, "A
   cost function approximation method for dynamic vehicle routing with docking and LIFO
   constraints", arXiv:2405.01915, https://arxiv.org/abs/2405.01915, DOI:
   https://doi.org/10.1016/j.multra.2025.100194. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01915.DockingQueue
public import Papers.arxiv_2405_01915.ProblemInstance
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Sort

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# ICAPS 2021 Benchmark Parameters and First-Fit Decreasing Item Splitting

Formalization of the ICAPS 2021 dynamic pickup-and-delivery benchmark parameters, standard item
types (`box`, `smallPallet`, `standardPallet`), the First-Fit Decreasing (FFD) oversize order
splitting procedure, and split-order completion time and tardiness from Markó Horváth, Tamás Kis,
and Péter Györgyi, *A cost function approximation method for dynamic vehicle routing with docking
and LIFO constraints* (`arXiv:2405.01915v1`, `dpdp_arxiv.tex`).

## Main declarations

- **Benchmark parameters & item types**: `Papers.arxiv_2405_01915.ItemKind`,
  `Papers.arxiv_2405_01915.icapsVehicleCapacity`,
  `Papers.arxiv_2405_01915.icapsDockingTime`, `Papers.arxiv_2405_01915.icapsPortCount`,
  `Papers.arxiv_2405_01915.icapsOrderTimeWindow`, `Papers.arxiv_2405_01915.icapsFactoryCount`.
- **First-Fit Decreasing item splitting**: `Papers.arxiv_2405_01915.firstFitInsert`,
  `Papers.arxiv_2405_01915.firstFitBins`, `Papers.arxiv_2405_01915.sortNonIncreasing`,
  `Papers.arxiv_2405_01915.ffdSplitQuantities`,
  `Papers.arxiv_2405_01915.ffdSplitQuantities_flatten_perm`,
  `Papers.arxiv_2405_01915.ffdSplitQuantities_sum`,
  `Papers.arxiv_2405_01915.ffdSplitQuantities_bin_bounds`,
  `Papers.arxiv_2405_01915.ffdSplitQuantities_length_ge_two`.
- **Split-order completion & tardiness**: `Papers.arxiv_2405_01915.splitOrderCompletionTime`,
  `Papers.arxiv_2405_01915.splitOrderTardiness`,
  `Papers.arxiv_2405_01915.splitOrderTardiness_eq_foldr_max`,
  `Papers.arxiv_2405_01915.icapsOrder_ffdSplit_spec`,
  `Papers.arxiv_2405_01915.icapsGroup12_dockingWaitingTime_eq_zero`.

## Source correspondence

Corresponds to `dpdp_arxiv.tex`:
- Section 5.2 (`\label{sec:comp:instances}`, lines 1400–1412): benchmark parameters, item types,
  First-Fit Decreasing oversize order splitting, and split-order completion/tardiness formulas.
- Section 5.3.1 (`\label{tab:eval:waiting}`, line 1456): Groups 1–2 (`5` vehicles, `6` ports)
  zero-waiting specialization (`icapsGroup12_dockingWaitingTime_eq_zero`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_01915

section BenchmarkAndFFDSplitting

/-- Item kinds in the ICAPS 2021 DPDP benchmark instances: boxes (`0.25` units, `15`s),
small pallets (`0.5` units, `30`s), and standard pallets (`1` unit, `60`s). -/
inductive ItemKind
  | box
  | smallPallet
  | standardPallet
  deriving DecidableEq, Repr

/-- Quantity (load units) of an item kind. -/
noncomputable def ItemKind.quantity : ItemKind → ℝ
  | .box => 1 / 4
  | .smallPallet => 1 / 2
  | .standardPallet => 1

/-- Definitional unfolding of `ItemKind.quantity`. -/
theorem ItemKind.quantity_def (k : ItemKind) :
    k.quantity = match k with
      | .box => 1 / 4
      | .smallPallet => 1 / 2
      | .standardPallet => 1 := by
  cases k <;> rfl

@[simp, grind =]
theorem ItemKind.quantity_box : ItemKind.box.quantity = 1 / 4 := rfl

@[simp, grind =]
theorem ItemKind.quantity_smallPallet : ItemKind.smallPallet.quantity = 1 / 2 := rfl

@[simp, grind =]
theorem ItemKind.quantity_standardPallet : ItemKind.standardPallet.quantity = 1 := rfl

/-- Loading or unloading duration (in seconds) of an item kind. -/
noncomputable def ItemKind.handlingTime : ItemKind → ℝ
  | .box => 15
  | .smallPallet => 30
  | .standardPallet => 60

/-- Definitional unfolding of `ItemKind.handlingTime`. -/
theorem ItemKind.handlingTime_def (k : ItemKind) :
    k.handlingTime = match k with
      | .box => 15
      | .smallPallet => 30
      | .standardPallet => 60 := by
  cases k <;> rfl

@[simp, grind =]
theorem ItemKind.handlingTime_box : ItemKind.box.handlingTime = 15 := rfl

@[simp, grind =]
theorem ItemKind.handlingTime_smallPallet : ItemKind.smallPallet.handlingTime = 30 := rfl

@[simp, grind =]
theorem ItemKind.handlingTime_standardPallet : ItemKind.standardPallet.handlingTime = 60 := rfl

/-- Every item kind has strictly positive quantity at most `1`. -/
theorem ItemKind.quantity_pos_and_le_one (k : ItemKind) :
    0 < k.quantity ∧ k.quantity ≤ 1 := by
  cases k <;> norm_num

/-- Handling time equals `60` seconds per unit quantity across all ICAPS item kinds. -/
theorem ItemKind.handlingTime_eq_sixty_mul_quantity (k : ItemKind) :
    k.handlingTime = 60 * k.quantity := by
  cases k <;> norm_num

/-- Uniform vehicle capacity in the ICAPS 2021 benchmark (`15` units). -/
noncomputable def icapsVehicleCapacity : ℝ := 15

/-- Definitional unfolding of `icapsVehicleCapacity`. -/
theorem icapsVehicleCapacity_def : icapsVehicleCapacity = 15 := rfl

/-- Dock approaching duration in the ICAPS 2021 benchmark (`1800` seconds). -/
noncomputable def icapsDockingTime : ℝ := 1800

/-- Definitional unfolding of `icapsDockingTime`. -/
theorem icapsDockingTime_def : icapsDockingTime = 1800 := rfl

/-- Uniform number of docking ports per factory in the ICAPS 2021 benchmark (`6` ports). -/
def icapsPortCount : ℕ := 6

/-- Definitional unfolding of `icapsPortCount`. -/
theorem icapsPortCount_def : icapsPortCount = 6 := rfl

/-- Order completion time window `t^d_i - t^p_i` in the ICAPS 2021 benchmark (`14400` seconds). -/
noncomputable def icapsOrderTimeWindow : ℝ := 14400

/-- Definitional unfolding of `icapsOrderTimeWindow`. -/
theorem icapsOrderTimeWindow_def : icapsOrderTimeWindow = 14400 := rfl

/-- Number of factories in the ICAPS 2021 benchmark network (`153` factories). -/
def icapsFactoryCount : ℕ := 153

/-- Definitional unfolding of `icapsFactoryCount`. -/
theorem icapsFactoryCount_def : icapsFactoryCount = 153 := rfl

/-- First-Fit bin insertion of an item quantity `q` into an ordered list of bins `bins` of
capacity `Q`: places `q` in the first bin whose sum plus `q` is at most `Q`, or opens a new
bin `[q]` at the end if no existing bin fits. -/
noncomputable def firstFitInsert (Q q : ℝ) : List (List ℝ) → List (List ℝ)
  | [] => [[q]]
  | b :: bs =>
      @ite (List (List ℝ)) (b.sum + q ≤ Q) (Classical.propDecidable _)
        ((b ++ [q]) :: bs) (b :: firstFitInsert Q q bs)

/-- Definitional unfolding of `firstFitInsert`. -/
theorem firstFitInsert_def (Q q : ℝ) (bins : List (List ℝ)) :
    firstFitInsert Q q bins =
      match bins with
      | [] => [[q]]
      | b :: bs =>
          @ite (List (List ℝ)) (b.sum + q ≤ Q) (Classical.propDecidable _)
            ((b ++ [q]) :: bs) (b :: firstFitInsert Q q bs) := by
  cases bins <;> rfl

@[simp, grind =]
theorem firstFitInsert_nil (Q q : ℝ) : firstFitInsert Q q [] = [[q]] := rfl

/-- First-Fit insertion into the leading bin when `b.sum + q ≤ Q`. -/
theorem firstFitInsert_cons_of_le {Q q : ℝ} {b : List ℝ} (bs : List (List ℝ))
    (h : b.sum + q ≤ Q) :
    firstFitInsert Q q (b :: bs) = (b ++ [q]) :: bs := by
  change @ite _ (b.sum + q ≤ Q) (Classical.propDecidable _) _ _ = _
  exact ite_eq_left h

/-- First-Fit insertion recurses into `bs` when `Q < b.sum + q`. -/
theorem firstFitInsert_cons_of_gt {Q q : ℝ} {b : List ℝ} (bs : List (List ℝ))
    (h : Q < b.sum + q) :
    firstFitInsert Q q (b :: bs) = b :: firstFitInsert Q q bs := by
  change @ite _ (b.sum + q ≤ Q) (Classical.propDecidable _) _ _ = _
  exact ite_eq_right (not_le.mpr h)

/-- Flattening after `firstFitInsert` is a permutation of prepending `q`. -/
theorem flatten_firstFitInsert_perm (Q q : ℝ) (bins : List (List ℝ)) :
    (firstFitInsert Q q bins).flatten.Perm (q :: bins.flatten) := by
  induction bins with
  | nil => simp
  | cons b bs ih =>
      by_cases h : b.sum + q ≤ Q
      · simp [firstFitInsert_cons_of_le bs h]
      · rw [firstFitInsert_cons_of_gt bs (not_le.mp h), List.flatten_cons, List.flatten_cons]
        exact (ih.append_left b).trans List.perm_middle

private theorem firstFitInsert_nonempty (Q q : ℝ) {bins : List (List ℝ)}
    (h : ∀ b ∈ bins, b ≠ []) : ∀ b ∈ firstFitInsert Q q bins, b ≠ [] := by
  induction bins with
  | nil =>
      intro b hb
      simp only [firstFitInsert_nil, List.mem_singleton] at hb
      subst hb
      simp
  | cons a bs ih =>
      by_cases hfit : a.sum + q ≤ Q
      · rw [firstFitInsert_cons_of_le bs hfit]
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · simp
        · exact h b (List.mem_cons_of_mem a hb)
      · rw [firstFitInsert_cons_of_gt bs (not_le.mp hfit)]
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact h b List.mem_cons_self
        · exact ih (fun x hx ↦ h x (List.mem_cons_of_mem a hx)) b hb

private theorem firstFitInsert_sum_le {Q q : ℝ} (hq : q ≤ Q) {bins : List (List ℝ)}
    (h : ∀ b ∈ bins, b.sum ≤ Q) : ∀ b ∈ firstFitInsert Q q bins, b.sum ≤ Q := by
  induction bins with
  | nil =>
      intro b hb
      simp only [firstFitInsert_nil, List.mem_singleton] at hb
      subst hb
      simpa using hq
  | cons a bs ih =>
      by_cases hfit : a.sum + q ≤ Q
      · rw [firstFitInsert_cons_of_le bs hfit]
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · simpa using hfit
        · exact h b (List.mem_cons_of_mem a hb)
      · rw [firstFitInsert_cons_of_gt bs (not_le.mp hfit)]
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact h b List.mem_cons_self
        · exact ih (fun x hx ↦ h x (List.mem_cons_of_mem a hx)) b hb

/-- Sequential First-Fit bin packing over a list of item quantities `qs` with bin capacity `Q`. -/
noncomputable def firstFitBins (Q : ℝ) (qs : List ℝ) : List (List ℝ) :=
  qs.foldl (fun bins q ↦ firstFitInsert Q q bins) []

/-- Definitional unfolding of `firstFitBins`. -/
theorem firstFitBins_def (Q : ℝ) (qs : List ℝ) :
    firstFitBins Q qs = qs.foldl (fun bins q ↦ firstFitInsert Q q bins) [] := rfl

@[simp, grind =]
theorem firstFitBins_nil (Q : ℝ) : firstFitBins Q [] = [] := rfl

private theorem foldl_firstFitInsert_flatten_perm (Q : ℝ) (qs : List ℝ)
    (bins : List (List ℝ)) :
    (qs.foldl (fun acc q ↦ firstFitInsert Q q acc) bins).flatten.Perm
      (bins.flatten ++ qs) := by
  induction qs generalizing bins with
  | nil => simp
  | cons q qs ih =>
      rw [List.foldl_cons]
      have h1 := ih (firstFitInsert Q q bins)
      have h2 : ((firstFitInsert Q q bins).flatten ++ qs).Perm (bins.flatten ++ q :: qs) :=
        ((flatten_firstFitInsert_perm Q q bins).append_right qs).trans
          (by simpa [List.cons_append] using List.perm_middle.symm)
      exact h1.trans h2

/-- Flattening the First-Fit bins recovers a permutation of the input quantity list. -/
theorem firstFitBins_flatten_perm (Q : ℝ) (qs : List ℝ) :
    (firstFitBins Q qs).flatten.Perm qs := by
  simpa [firstFitBins_def] using foldl_firstFitInsert_flatten_perm Q qs []

private theorem foldl_firstFitInsert_nonempty (Q : ℝ) (qs : List ℝ)
    {bins : List (List ℝ)} (h : ∀ b ∈ bins, b ≠ []) :
    ∀ b ∈ qs.foldl (fun acc q ↦ firstFitInsert Q q acc) bins, b ≠ [] := by
  induction qs generalizing bins with
  | nil => exact h
  | cons q qs ih =>
      rw [List.foldl_cons]
      exact ih (firstFitInsert_nonempty Q q h)

/-- Every bin produced by `firstFitBins` is nonempty. -/
theorem firstFitBins_nonempty (Q : ℝ) (qs : List ℝ) :
    ∀ b ∈ firstFitBins Q qs, b ≠ [] :=
  foldl_firstFitInsert_nonempty Q qs (by simp)

private theorem foldl_firstFitInsert_sum_le {Q : ℝ} {qs : List ℝ}
    (hqs : ∀ q ∈ qs, q ≤ Q) {bins : List (List ℝ)} (hbins : ∀ b ∈ bins, b.sum ≤ Q) :
    ∀ b ∈ qs.foldl (fun acc q ↦ firstFitInsert Q q acc) bins, b.sum ≤ Q := by
  induction qs generalizing bins with
  | nil => exact hbins
  | cons q qs ih =>
      rw [List.foldl_cons]
      exact ih (fun x hx ↦ hqs x (List.mem_cons_of_mem q hx))
        (firstFitInsert_sum_le (hqs q List.mem_cons_self) hbins)

/-- Every bin produced by `firstFitBins` has total quantity at most `Q` when each item has
quantity at most `Q`. -/
theorem firstFitBins_sum_le {Q : ℝ} {qs : List ℝ} (hqs : ∀ q ∈ qs, q ≤ Q) :
    ∀ b ∈ firstFitBins Q qs, b.sum ≤ Q :=
  foldl_firstFitInsert_sum_le hqs (by simp)

/-- Sorts a list of real item quantities in non-increasing order using insertion sort. -/
noncomputable def sortNonIncreasing (qs : List ℝ) : List ℝ :=
  List.insertionSort (fun a b : ℝ ↦ b ≤ a) qs

/-- Definitional unfolding of `sortNonIncreasing`. -/
theorem sortNonIncreasing_def (qs : List ℝ) :
    sortNonIncreasing qs = List.insertionSort (fun a b : ℝ ↦ b ≤ a) qs := rfl

@[simp, grind =]
theorem sortNonIncreasing_nil : sortNonIncreasing [] = [] := by
  simp [sortNonIncreasing_def]

/-- `sortNonIncreasing qs` is a permutation of `qs`. -/
theorem sortNonIncreasing_perm (qs : List ℝ) : (sortNonIncreasing qs).Perm qs :=
  List.perm_insertionSort _ qs

/-- `sortNonIncreasing qs` is sorted in non-increasing order. -/
theorem sortNonIncreasing_pairwise (qs : List ℝ) :
    (sortNonIncreasing qs).Pairwise (fun a b ↦ b ≤ a) := by
  have htot : Std.Total (fun a b : ℝ ↦ b ≤ a) := ⟨fun a b ↦ le_total b a⟩
  have htr : IsTrans ℝ (fun a b : ℝ ↦ b ≤ a) := ⟨fun _ _ _ h₁ h₂ ↦ le_trans h₂ h₁⟩
  exact List.pairwise_insertionSort (fun a b : ℝ ↦ b ≤ a) qs

/-- First-Fit Decreasing (FFD) item-splitting procedure: sorts `qs` in non-increasing order
and partitions it into capacity-`Q` bins via First-Fit. -/
noncomputable def ffdSplitQuantities (Q : ℝ) (qs : List ℝ) : List (List ℝ) :=
  firstFitBins Q (sortNonIncreasing qs)

/-- Definitional unfolding of `ffdSplitQuantities`. -/
theorem ffdSplitQuantities_def (Q : ℝ) (qs : List ℝ) :
    ffdSplitQuantities Q qs = firstFitBins Q (sortNonIncreasing qs) := rfl

@[simp, grind =]
theorem ffdSplitQuantities_nil (Q : ℝ) : ffdSplitQuantities Q [] = [] := by
  simp [ffdSplitQuantities_def]

/-- Flattening the sub-order bins produced by FFD is a permutation of the input list `qs`. -/
theorem ffdSplitQuantities_flatten_perm (Q : ℝ) (qs : List ℝ) :
    (ffdSplitQuantities Q qs).flatten.Perm qs :=
  (firstFitBins_flatten_perm Q (sortNonIncreasing qs)).trans (sortNonIncreasing_perm qs)

/-- The sum of the bin totals produced by FFD equals `qs.sum`. -/
theorem ffdSplitQuantities_sum (Q : ℝ) (qs : List ℝ) :
    ((ffdSplitQuantities Q qs).map List.sum).sum = qs.sum := by
  rw [← List.sum_flatten]
  exact (ffdSplitQuantities_flatten_perm Q qs).sum_eq

/-- Every sub-order bin produced by FFD is nonempty. -/
theorem ffdSplitQuantities_nonempty_bins (Q : ℝ) (qs : List ℝ) :
    ∀ b ∈ ffdSplitQuantities Q qs, b ≠ [] :=
  firstFitBins_nonempty Q (sortNonIncreasing qs)

/-- Every sub-order bin produced by FFD has nonnegative total quantity when all item
quantities are nonnegative. -/
theorem ffdSplitQuantities_bin_sum_nonneg (Q : ℝ) {qs : List ℝ} (hqs : ∀ q ∈ qs, 0 ≤ q) :
    ∀ b ∈ ffdSplitQuantities Q qs, 0 ≤ b.sum := by
  intro b hb
  refine List.sum_nonneg fun x hx ↦ hqs x ?_
  have hxflat : x ∈ (ffdSplitQuantities Q qs).flatten := List.mem_flatten.mpr ⟨b, hb, hx⟩
  exact (ffdSplitQuantities_flatten_perm Q qs).mem_iff.mp hxflat

/-- Every sub-order bin produced by FFD has total quantity at most `Q` when every item
quantity is at most `Q`. -/
theorem ffdSplitQuantities_bin_sum_le {Q : ℝ} {qs : List ℝ} (hqs : ∀ q ∈ qs, q ≤ Q) :
    ∀ b ∈ ffdSplitQuantities Q qs, b.sum ≤ Q := by
  rw [ffdSplitQuantities_def]
  refine firstFitBins_sum_le fun q hq ↦ ?_
  exact hqs q ((sortNonIncreasing_perm qs).mem_iff.mp hq)

/-- Every sub-order bin produced by FFD has total quantity in `[0, Q]` when every item
quantity lies in `[0, Q]`. -/
theorem ffdSplitQuantities_bin_bounds {Q : ℝ} {qs : List ℝ}
    (hqs : ∀ q ∈ qs, 0 ≤ q ∧ q ≤ Q) :
    ∀ b ∈ ffdSplitQuantities Q qs, 0 ≤ b.sum ∧ b.sum ≤ Q :=
  fun b hb ↦ ⟨ffdSplitQuantities_bin_sum_nonneg Q (fun q h ↦ (hqs q h).1) b hb,
    ffdSplitQuantities_bin_sum_le (fun q h ↦ (hqs q h).2) b hb⟩

/-- When `0 ≤ Q`, every item has quantity at most `Q`, and the total quantity strictly exceeds
`Q`, FFD produces at least two sub-order bins. -/
theorem ffdSplitQuantities_length_ge_two {Q : ℝ} {qs : List ℝ}
    (hQ : 0 ≤ Q) (hqs : ∀ q ∈ qs, q ≤ Q) (hgt : Q < qs.sum) :
    2 ≤ (ffdSplitQuantities Q qs).length := by
  match hlen : (ffdSplitQuantities Q qs).length with
  | 0 =>
      have hnil : ffdSplitQuantities Q qs = [] := List.eq_nil_of_length_eq_zero hlen
      have hsum : qs.sum = 0 := by rw [← ffdSplitQuantities_sum Q qs, hnil]; simp
      linarith
  | 1 =>
      obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hlen
      have hbmem : b ∈ ffdSplitQuantities Q qs := by rw [hb]; exact List.mem_cons_self
      have hsum_eq : qs.sum = b.sum := by rw [← ffdSplitQuantities_sum Q qs, hb]; simp
      have hble : b.sum ≤ Q := ffdSplitQuantities_bin_sum_le hqs b hbmem
      linarith
  | n + 2 => omega

/-- Completion time of a split order given the completion times `ts` of its sub-orders,
computed as the maximum completion time `ts.foldr max 0`. -/
noncomputable def splitOrderCompletionTime (ts : List ℝ) : ℝ :=
  ts.foldr max 0

/-- Definitional unfolding of `splitOrderCompletionTime`. -/
theorem splitOrderCompletionTime_def (ts : List ℝ) :
    splitOrderCompletionTime ts = ts.foldr max 0 := rfl

@[simp, grind =]
theorem splitOrderCompletionTime_nil : splitOrderCompletionTime [] = 0 := rfl

@[simp, grind =]
theorem splitOrderCompletionTime_cons (t : ℝ) (ts : List ℝ) :
    splitOrderCompletionTime (t :: ts) = max t (splitOrderCompletionTime ts) := rfl

/-- Split-order completion time is always nonnegative. -/
theorem splitOrderCompletionTime_nonneg (ts : List ℝ) : 0 ≤ splitOrderCompletionTime ts := by
  induction ts with
  | nil => simp
  | cons t ts ih => exact le_trans ih (le_max_right _ _)

/-- Every sub-order completion time is at most the split-order completion time. -/
theorem le_splitOrderCompletionTime {t : ℝ} {ts : List ℝ} (ht : t ∈ ts) :
    t ≤ splitOrderCompletionTime ts := by
  induction ts with
  | nil => simp at ht
  | cons a ts ih =>
      rcases List.mem_cons.mp ht with rfl | ht
      · exact le_max_left _ _
      · exact le_trans (ih ht) (le_max_right _ _)

/-- When `ts` is nonempty and nonnegative, `splitOrderCompletionTime ts` is attained by some
element of `ts`. -/
theorem splitOrderCompletionTime_mem {ts : List ℝ} (hne : ts ≠ [])
    (hnonneg : ∀ t ∈ ts, 0 ≤ t) : splitOrderCompletionTime ts ∈ ts := by
  induction ts with
  | nil => exact False.elim (hne rfl)
  | cons a tail ih =>
      cases tail with
      | nil =>
          have ha : 0 ≤ a := hnonneg a List.mem_cons_self
          simp [max_eq_left ha]
      | cons b rest =>
          have hmem := ih (List.cons_ne_nil b rest)
            fun t ht ↦ hnonneg t (List.mem_cons_of_mem a ht)
          rw [splitOrderCompletionTime_cons]
          rcases le_total a (splitOrderCompletionTime (b :: rest)) with hle | hle
          · rw [max_eq_right hle]
            exact List.mem_cons_of_mem a hmem
          · rw [max_eq_left hle]
            exact List.mem_cons_self

/-- Tardiness of a split order with sub-order completion times `ts` and due date `dueDate`. -/
noncomputable def splitOrderTardiness (ts : List ℝ) (dueDate : ℝ) : ℝ :=
  max 0 (splitOrderCompletionTime ts - dueDate)

/-- Definitional unfolding of `splitOrderTardiness`. -/
theorem splitOrderTardiness_def (ts : List ℝ) (dueDate : ℝ) :
    splitOrderTardiness ts dueDate = max 0 (splitOrderCompletionTime ts - dueDate) := rfl

@[simp, grind =]
theorem splitOrderTardiness_nil (dueDate : ℝ) :
    splitOrderTardiness [] dueDate = max 0 (-dueDate) := by
  simp [splitOrderTardiness_def]

/-- Every individual sub-order tardiness is at most the split-order tardiness. -/
theorem individual_tardiness_le_splitOrderTardiness {t : ℝ} {ts : List ℝ} (ht : t ∈ ts)
    (dueDate : ℝ) : max 0 (t - dueDate) ≤ splitOrderTardiness ts dueDate := by
  rw [splitOrderTardiness_def]
  exact max_le_max le_rfl (sub_le_sub_right (le_splitOrderCompletionTime ht) dueDate)

/-- When `ts` is nonempty and nonnegative, some sub-order realizes the split-order tardiness. -/
theorem exists_mem_eq_splitOrderTardiness {ts : List ℝ} (hne : ts ≠ [])
    (hnonneg : ∀ t ∈ ts, 0 ≤ t) (dueDate : ℝ) :
    ∃ t ∈ ts, splitOrderTardiness ts dueDate = max 0 (t - dueDate) :=
  ⟨splitOrderCompletionTime ts, splitOrderCompletionTime_mem hne hnonneg, rfl⟩

/-- Split-order tardiness equals the maximum of the individual sub-order tardinesses whenever
`ts` is nonempty and all sub-order completion times are nonnegative. -/
theorem splitOrderTardiness_eq_foldr_max {ts : List ℝ} (hne : ts ≠ [])
    (hnonneg : ∀ t ∈ ts, 0 ≤ t) (dueDate : ℝ) :
    splitOrderTardiness ts dueDate =
      (ts.map fun t ↦ max 0 (t - dueDate)).foldr max 0 := by
  induction ts with
  | nil => exact False.elim (hne rfl)
  | cons a tail ih =>
      cases tail with
      | nil =>
          have ha : 0 ≤ a := hnonneg a List.mem_cons_self
          simp [splitOrderTardiness_def, splitOrderCompletionTime_cons, max_eq_left ha]
      | cons b rest =>
          have ih' := ih (List.cons_ne_nil b rest)
            fun t ht ↦ hnonneg t (List.mem_cons_of_mem a ht)
          rw [splitOrderTardiness_def, splitOrderCompletionTime_cons]
          have hsub :
              max a (splitOrderCompletionTime (b :: rest)) - dueDate =
                max (a - dueDate) (splitOrderCompletionTime (b :: rest) - dueDate) := by
            rcases le_total a (splitOrderCompletionTime (b :: rest)) with hle | hle
            · rw [max_eq_right hle, max_eq_right (sub_le_sub_right hle dueDate)]
            · rw [max_eq_left hle, max_eq_left (sub_le_sub_right hle dueDate)]
          have hmax :
              max 0 (max (a - dueDate) (splitOrderCompletionTime (b :: rest) - dueDate)) =
                max (max 0 (a - dueDate))
                  (max 0 (splitOrderCompletionTime (b :: rest) - dueDate)) := by
            apply le_antisymm
            · exact max_le (le_max_of_le_left (le_max_left _ _))
                (max_le (le_max_of_le_left (le_max_right _ _))
                  (le_max_of_le_right (le_max_right _ _)))
            · exact max_le
                (max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
                (max_le (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
          rw [hsub, hmax, ← splitOrderTardiness_def, ih']
          rfl

/-- Applying `ffdSplitQuantities` to a list of ICAPS items whose total quantity exceeds
`icapsVehicleCapacity` yields at least two nonempty sub-order bins each of size in
`[0, icapsVehicleCapacity]` and total sum equal to the original item sum. -/
theorem icapsOrder_ffdSplit_spec (items : List ItemKind)
    (hexceed : icapsVehicleCapacity < (items.map ItemKind.quantity).sum) :
    let bins := ffdSplitQuantities icapsVehicleCapacity (items.map ItemKind.quantity)
    2 ≤ bins.length ∧
      (∀ b ∈ bins, b ≠ [] ∧ 0 ≤ b.sum ∧ b.sum ≤ icapsVehicleCapacity) ∧
      (bins.map List.sum).sum = (items.map ItemKind.quantity).sum := by
  intro bins
  have hq : ∀ q ∈ items.map ItemKind.quantity, 0 ≤ q ∧ q ≤ icapsVehicleCapacity := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨k, _, rfl⟩
    have hk := k.quantity_pos_and_le_one
    rw [icapsVehicleCapacity_def]
    exact ⟨hk.1.le, by linarith⟩
  have hQ : 0 ≤ icapsVehicleCapacity := by rw [icapsVehicleCapacity_def]; norm_num
  refine ⟨ffdSplitQuantities_length_ge_two hQ (fun q h ↦ (hq q h).2) hexceed,
    fun b hb ↦ ?_, ffdSplitQuantities_sum icapsVehicleCapacity _⟩
  exact ⟨ffdSplitQuantities_nonempty_bins icapsVehicleCapacity _ b hb,
    ffdSplitQuantities_bin_bounds hq b hb⟩

/-- Concrete non-vacuity witness showing that the ICAPS benchmark constants satisfy
`RoutingInstance.WellPosed` on a `153`-factory network. -/
theorem icapsRoutingInstance_wellPosed_witness :
    ∃ inst : RoutingInstance (Fin 153) (Fin 1) (Fin 5), inst.WellPosed := by
  refine ⟨⟨fun f₁ f₂ ↦ if f₁ = f₂ then 0 else 1,
      fun f₁ f₂ ↦ if f₁ = f₂ then 0 else 1,
      fun _ ↦ ⟨0, 1, 0, icapsOrderTimeWindow, 1, 60, 60⟩,
      icapsVehicleCapacity, icapsDockingTime, fun _ ↦ icapsPortCount, fun _ ↦ 0⟩, ?_⟩
  rw [RoutingInstance.wellPosed_iff]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [icapsVehicleCapacity_def]; norm_num
  · rw [icapsDockingTime_def]; norm_num
  · intro _; rw [icapsPortCount_def]; norm_num
  · intro f₁ f₂; split_ifs <;> norm_num
  · intro f; simp
  · intro f₁ f₂; split_ifs <;> norm_num
  · intro f; simp
  · intro _; norm_num
  · intro _; norm_num
  · intro _; norm_num

/-- In the 5-vehicle ICAPS instance groups with `icapsPortCount = 6` ports per factory, no
docking waiting occurs on any duplicate-free reservation list excluding the arriving vehicle. -/
theorem icapsGroup12_dockingWaitingTime_eq_zero
    {L : List (ReservationEntry (Fin 5))} {v : Fin 5} (t st : ℝ)
    (hnodup : (L.map ReservationEntry.vehicle).Nodup)
    (hmem : v ∉ L.map ReservationEntry.vehicle) :
    dockingWaitingTime icapsPortCount L t = 0 ∧
      dockingDepartureTime icapsPortCount L t st = t + st := by
  have hcard : Fintype.card (Fin 5) ≤ icapsPortCount := by
    rw [Fintype.card_fin, icapsPortCount_def]
    decide
  exact (dockingWaitingTime_eq_zero_of_card_le_ports t st hcard hnodup hmem).2

/-- Concrete FFD sanity check on mixed `ItemKind` quantities `[1/4, 1, 1/2]` with capacity `1`:
non-increasing sorting orders them `[1, 1/2, 1/4]` and First-Fit splits them into
`[[1], [1/2, 1/4]]`. -/
theorem ffdSplitQuantities_three_item_example :
    ffdSplitQuantities 1
        [ItemKind.box.quantity, ItemKind.standardPallet.quantity,
          ItemKind.smallPallet.quantity] =
      [[1], [1 / 2, 1 / 4]] := by
  have hsort :
      sortNonIncreasing
          [ItemKind.box.quantity, ItemKind.standardPallet.quantity,
            ItemKind.smallPallet.quantity] =
        [(1 : ℝ), 1 / 2, 1 / 4] := by
    rw [sortNonIncreasing_def, ItemKind.quantity_box, ItemKind.quantity_standardPallet,
      ItemKind.quantity_smallPallet]
    simp only [List.insertionSort_cons, List.insertionSort_nil, List.orderedInsert_nil]
    rw [List.orderedInsert_cons_of_le (r := fun a b : ℝ ↦ b ≤ a) [] (by norm_num)]
    rw [List.orderedInsert_of_not_le (r := fun a b : ℝ ↦ b ≤ a) [1 / 2] (by norm_num)]
    rw [List.orderedInsert_of_not_le (r := fun a b : ℝ ↦ b ≤ a) [] (by norm_num),
      List.orderedInsert_nil]
  rw [ffdSplitQuantities_def, hsort, firstFitBins_def]
  simp only [List.foldl_cons, List.foldl_nil, firstFitInsert_nil]
  rw [firstFitInsert_cons_of_gt [] (by norm_num : (1 : ℝ) < [1].sum + 1 / 2),
    firstFitInsert_nil]
  rw [firstFitInsert_cons_of_gt [[1 / 2]] (by norm_num : (1 : ℝ) < [1].sum + 1 / 4)]
  rw [firstFitInsert_cons_of_le [] (by norm_num : ([1 / 2] : List ℝ).sum + 1 / 4 ≤ 1)]
  rfl

end BenchmarkAndFFDSplitting

end Papers.arxiv_2405_01915
