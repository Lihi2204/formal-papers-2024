module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Calderón, E. Villar-Sepúlveda,
   "Unifying topological entropy notions for piecewise continuous maps on the interval",
   arXiv:2404.10867, https://arxiv.org/abs/2404.10867. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10867.Boundary

import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Real

/-!
# Piecewise Strictly Monotonic Refinement and Iterated Pc-Maps

Critical-point refinement of piecewise continuous interval maps to piecewise strictly monotone
pc-maps, together with continuity, critical-set finiteness, and piece structure for iterates
(`arXiv:2404.10867`, `main.tex:207-212, 980`).

## Main declarations

- `Papers.arxiv_2404_10867.IsPiecewiseStrictMono`: strict monotonicity or antitonicity on each
  continuity piece (`main.tex:980`).
- `Papers.arxiv_2404_10867.PcMap.critSet`: union of critical points over all continuity pieces.
- `Papers.arxiv_2404_10867.PcMap.leftEnd_notMem_critSet`,
  `Papers.arxiv_2404_10867.PcMap.rightEnd_notMem_critSet`: endpoints are not critical points.
- `Papers.arxiv_2404_10867.PcMap.critRefinement`: refinement along `f.boundarySet ∪ f.critSet`
  yielding a piecewise strictly monotone `PcMap` with the same underlying map (`main.tex:980`).
- `Papers.arxiv_2404_10867.PcMap.continuousOn_iterate_of_disjoint_iterBoundarySet`,
  `Papers.arxiv_2404_10867.PcMap.finite_crit_iterate`,
  `Papers.arxiv_2404_10867.PcMap.iteratePcMap`,
  `Papers.arxiv_2404_10867.PcMap.exists_strictIntervalSubdivision_iterBoundarySet`:
  continuity, finite critical sets, and subdivision / `PcMap` structure for iterates `f^[k]`
  (`Remark \ref{CRITICAL}(a)`, `main.tex:209`).

## Source correspondence

- `main.tex:207-212`:
  `PcMap.continuousOn_iterate_of_disjoint_iterBoundarySet`, `PcMap.finite_crit_iterate`,
  `PcMap.iteratePcMap`, `PcMap.exists_strictIntervalSubdivision_iterBoundarySet`.
- `main.tex:980`: `IsPiecewiseStrictMono`, `PcMap.critSet`, `PcMap.critRefinement`,
  `PcMap.isPiecewiseStrictMono_critRefinement`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2404_10867

open Filter Function Set Topology
open scoped Topology

/-- A `PcMap` is piecewise strictly monotone if its restriction to every continuity piece is
either strictly monotone or strictly antitone (`main.tex:980`). -/
def IsPiecewiseStrictMono {a b : ℝ} {hab : a < b} (f : PcMap hab) : Prop :=
  ∀ i : Fin f.numPieces, StrictMonoOn f (f.pieces i) ∨ StrictAntiOn f (f.pieces i)

/-- Definitional expansion of `IsPiecewiseStrictMono`. -/
theorem isPiecewiseStrictMono_def {a b : ℝ} {hab : a < b} (f : PcMap hab) :
    IsPiecewiseStrictMono f =
      (∀ i : Fin f.numPieces, StrictMonoOn f (f.pieces i) ∨ StrictAntiOn f (f.pieces i)) := by
  rfl

/-- Characterization of `IsPiecewiseStrictMono`. -/
@[simp, grind =]
theorem isPiecewiseStrictMono_iff {a b : ℝ} {hab : a < b} {f : PcMap hab} :
    IsPiecewiseStrictMono f ↔
      ∀ i : Fin f.numPieces, StrictMonoOn f (f.pieces i) ∨ StrictAntiOn f (f.pieces i) := by
  rfl

/-- A piecewise strictly monotone `PcMap` is injective on each continuity piece. -/
theorem IsPiecewiseStrictMono.injOn_piece {a b : ℝ} {hab : a < b} {f : PcMap hab}
    (hf : IsPiecewiseStrictMono f) (i : Fin f.numPieces) : Set.InjOn f (f.pieces i) :=
  ((isPiecewiseStrictMono_iff.mp hf) i).elim StrictMonoOn.injOn StrictAntiOn.injOn

namespace PcMap

variable {a b : ℝ} {hab : a < b} (f : PcMap hab)

/-- Union of critical points of `f` across all continuity pieces. -/
def critSet : Set (Set.Icc a b) := ⋃ i : Fin f.numPieces, {x | IsCriticalPoint f (f.pieces i) x}

/-- Definitional expansion of `PcMap.critSet`. -/
theorem critSet_def :
    f.critSet = ⋃ i : Fin f.numPieces, {x | IsCriticalPoint f (f.pieces i) x} := by rfl

/-- Membership characterization for `PcMap.critSet`. -/
@[simp, grind =]
theorem mem_critSet_iff {x : Set.Icc a b} :
    x ∈ f.critSet ↔ ∃ i : Fin f.numPieces, IsCriticalPoint f (f.pieces i) x := by
  rw [critSet_def]; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]

/-- The critical set `f.critSet` is finite. -/
theorem finite_critSet : f.critSet.Finite := Set.finite_iUnion fun i ↦ f.finite_crit i

/-- The critical set `f.critSet` is closed in `Set.Icc a b`. -/
theorem isClosed_critSet : IsClosed f.critSet := f.finite_critSet.isClosed

/-- Every critical point lies in the union of the continuity pieces of `f`. -/
theorem critSet_subset_iUnion_pieces : f.critSet ⊆ ⋃ i : Fin f.numPieces, f.pieces i :=
  fun _ hx ↦ let ⟨i, hxi⟩ := f.mem_critSet_iff.mp hx
  Set.mem_iUnion.mpr ⟨i, (isCriticalPoint_iff.mp hxi).1⟩

/-- The critical set `f.critSet` is disjoint from the boundary set `f.boundarySet`. -/
theorem disjoint_critSet_boundarySet : Disjoint f.critSet f.boundarySet :=
  Set.disjoint_left.mpr fun _ hx hbd ↦
    (f.mem_iUnion_pieces_iff.mp (f.critSet_subset_iUnion_pieces hx)) hbd

end PcMap

/-- A piecewise strictly monotone `PcMap` has empty critical set. -/
theorem IsPiecewiseStrictMono.critSet_eq_empty {a b : ℝ} {hab : a < b} {f : PcMap hab}
    (hf : IsPiecewiseStrictMono f) : f.critSet = ∅ := by
  ext x; simp only [PcMap.mem_critSet_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro i hcrit; rcases isCriticalPoint_iff.mp hcrit with ⟨hxi, hnot⟩
  exact hnot ⟨(f.continuousOn_piece i).continuousAt ((f.isOpen_piece i).mem_nhds hxi),
    Set.univ, Filter.univ_mem, (hf.injOn_piece i).mono Set.inter_subset_right⟩

private lemma eq_leftEnd_mk {a b : ℝ} {hab : a < b} :
    (⟨a, Set.left_mem_Icc.mpr hab.le⟩ : Set.Icc a b) = PcMap.leftEnd (hab := hab) :=
  Subtype.ext PcMap.coe_leftEnd.symm

private lemma eq_rightEnd_mk {a b : ℝ} {hab : a < b} :
    (⟨b, Set.right_mem_Icc.mpr hab.le⟩ : Set.Icc a b) = PcMap.rightEnd (hab := hab) :=
  Subtype.ext PcMap.coe_rightEnd.symm

private noncomputable def midIcc {a b : ℝ} (x y : Set.Icc a b) : Set.Icc a b :=
  ⟨((x : ℝ) + y) / 2, ⟨by linarith [x.2.1, y.2.1], by linarith [x.2.2, y.2.2]⟩⟩

private lemma lt_midIcc {a b : ℝ} {x y : Set.Icc a b} (hxy : x < y) : x < midIcc x y :=
  Subtype.coe_lt_coe.mp (by dsimp [midIcc]; linarith [Subtype.coe_lt_coe.mpr hxy])

private lemma midIcc_lt {a b : ℝ} {x y : Set.Icc a b} (hxy : x < y) : midIcc x y < y :=
  Subtype.coe_lt_coe.mp (by dsimp [midIcc]; linarith [Subtype.coe_lt_coe.mpr hxy])

private def negIcc {c d : ℝ} (x : Set.Icc c d) : Set.Icc (-d) (-c) :=
  ⟨-(x : ℝ), ⟨neg_le_neg x.2.2, neg_le_neg x.2.1⟩⟩

private lemma negIcc_lt_negIcc {c d : ℝ} {x y : Set.Icc c d} : negIcc x < negIcc y ↔ y < x := by
  change (-(x : ℝ) < -(y : ℝ)) ↔ _; rw [neg_lt_neg_iff, Subtype.coe_lt_coe]

private lemma strictMonoOn_subset_Icc_of_Ioo {a b c d : ℝ} {g : Set.Icc a b → Set.Icc c d}
    {u v : Set.Icc a b} {S : Set (Set.Icc a b)} (hS : S ⊆ Set.Icc u v)
    (hmono : StrictMonoOn g (Set.Ioo u v))
    (hu : u ∈ S → ContinuousAt g u) (hv : v ∈ S → ContinuousAt g v) : StrictMonoOn g S := by
  intro x hx y hy hxy
  let m := midIcc x y; let z₁ := midIcc x m; let z₂ := midIcc m y
  have hxz₁ := lt_midIcc (lt_midIcc hxy); have hz₂y := midIcc_lt (midIcc_lt hxy)
  have hz₁z₂ : z₁ < z₂ := (midIcc_lt (lt_midIcc hxy)).trans (lt_midIcc (midIcc_lt hxy))
  have hz₁ : z₁ ∈ Set.Ioo u v := ⟨(hS hx).1.trans_lt hxz₁, (hz₁z₂.trans hz₂y).trans_le (hS hy).2⟩
  have hz₂ : z₂ ∈ Set.Ioo u v := ⟨hz₁.1.trans hz₁z₂, hz₂y.trans_le (hS hy).2⟩
  have hgx : g x ≤ g z₁ := by
    rcases eq_or_lt_of_le (hS hx).1 with hux | hux
    · have := nhdsGT_neBot_of_lt hxz₁
      refine Subtype.coe_le_coe.mp (le_of_tendsto (continuous_subtype_val.continuousAt.tendsto.comp
        ((hux ▸ hu (hux ▸ hx)).continuousWithinAt (s := Set.Ioi x))) ?_)
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hxz₁), self_mem_nhdsWithin] with
        w hw1 hw2
      exact Subtype.coe_le_coe.mpr (hmono ⟨(hS hx).1.trans_lt hw2, hw1.trans hz₁.2⟩ hz₁ hw1).le
    · exact (hmono ⟨hux, hxz₁.trans hz₁.2⟩ hz₁ hxz₁).le
  have hgy : g z₂ ≤ g y := by
    rcases eq_or_lt_of_le (hS hy).2 with hyv | hyv
    · have := nhdsLT_neBot_of_lt hz₂y
      refine Subtype.coe_le_coe.mp (ge_of_tendsto (continuous_subtype_val.continuousAt.tendsto.comp
        ((hyv ▸ hv (hyv ▸ hy)).continuousWithinAt (s := Set.Iio y))) ?_)
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hz₂y), self_mem_nhdsWithin] with
        w hw1 hw2
      exact Subtype.coe_le_coe.mpr (hmono hz₂ ⟨hz₂.1.trans hw1, hw2.trans_le (hS hy).2⟩ hw1).le
    · exact (hmono hz₂ ⟨hz₂.1.trans hz₂y, hyv⟩ hz₂y).le
  exact hgx.trans_lt ((hmono hz₁ hz₂ hz₁z₂).trans_le hgy)

private lemma strictAntiOn_subset_Icc_of_Ioo {a b : ℝ} {g : Set.Icc a b → Set.Icc a b}
    {u v : Set.Icc a b} {S : Set (Set.Icc a b)} (hS : S ⊆ Set.Icc u v)
    (hanti : StrictAntiOn g (Set.Ioo u v))
    (hu : u ∈ S → ContinuousAt g u) (hv : v ∈ S → ContinuousAt g v) : StrictAntiOn g S := by
  have hcont : Continuous (negIcc (c := a) (d := b)) := continuous_subtype_val.neg.subtype_mk _
  have hS' := strictMonoOn_subset_Icc_of_Ioo hS
    (fun _ hx _ hy hxy ↦ negIcc_lt_negIcc.mpr (hanti hx hy hxy))
    (fun h ↦ hcont.continuousAt.comp (hu h)) (fun h ↦ hcont.continuousAt.comp (hv h))
  exact fun x hx y hy hxy ↦ negIcc_lt_negIcc.mp (hS' hx hy hxy)

namespace PcMap

variable {a b : ℝ} {hab : a < b} (f : PcMap hab)

/-- `f` is continuous at `leftEnd`. -/
theorem continuousAt_leftEnd : ContinuousAt f (leftEnd (hab := hab)) :=
  eq_leftEnd_mk (hab := hab) ▸ f.continuousAt_bot

/-- `f` is continuous at `rightEnd`. -/
theorem continuousAt_rightEnd : ContinuousAt f (rightEnd (hab := hab)) :=
  eq_rightEnd_mk (hab := hab) ▸ f.continuousAt_top

/-- The left endpoint of `[a, b]` is never a critical point of `f`. -/
theorem leftEnd_notMem_critSet : leftEnd (hab := hab) ∉ f.critSet := by
  rw [f.mem_critSet_iff, not_exists]; intro i hcrit
  let i0 : Fin f.numPieces := ⟨0, f.one_le_numPieces⟩
  by_cases hi : i = i0
  · subst hi
    let C : Set (Set.Icc a b) := {x | IsCriticalPoint f (f.pieces i0) x} \ {leftEnd (hab := hab)}
    have hWo : IsOpen (f.pieces i0 \ C) :=
      (f.isOpen_piece i0).sdiff ((f.finite_crit i0).subset Set.sdiff_subset).isClosed
    rcases Metric.isOpen_iff.mp hWo _ ⟨f.leftEnd_mem_piece_zero, fun h ↦ h.2 rfl⟩ with
      ⟨ε, hε, hball⟩
    let u : Set.Icc a b := ⟨min b (a + ε / 2), ⟨le_min hab.le (by linarith), min_le_left _ _⟩⟩
    have hlu : leftEnd (hab := hab) < u :=
      Subtype.coe_lt_coe.mp (by rw [coe_leftEnd]; exact lt_min hab (by linarith))
    have hmemW : ∀ x ∈ Set.Ioo (leftEnd (hab := hab)) u, x ∈ f.pieces i0 \ C := fun x hx ↦
      hball (by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, coe_leftEnd]
        have hx1 := Subtype.coe_lt_coe.mpr hx.1; rw [coe_leftEnd] at hx1
        have hx2 := (Subtype.coe_lt_coe.mpr hx.2).trans_le (min_le_right b (a + ε / 2))
        exact abs_lt.mpr ⟨by linarith, by linarith⟩)
    have hIoo : Set.Ioo (leftEnd (hab := hab)) u ⊆ f.pieces i0 := fun x hx ↦ (hmemW x hx).1
    have hmono := (strictMonoOn_or_strictAntiOn_Ioo_of_no_crit hlu hIoo
        ((f.continuousOn_piece i0).mono hIoo)
        fun x hx hc ↦ (hmemW x hx).2 ⟨hc, hx.1.ne'⟩).elim
      (fun hm ↦ Or.inl (strictMonoOn_subset_Icc_of_Ioo Set.Ico_subset_Icc_self hm
        (fun _ ↦ f.continuousAt_leftEnd) (fun hu ↦ absurd hu.2 (lt_irrefl u))))
      (fun ha ↦ Or.inr (strictAntiOn_subset_Icc_of_Ioo Set.Ico_subset_Icc_self ha
        (fun _ ↦ f.continuousAt_leftEnd) (fun hu ↦ absurd hu.2 (lt_irrefl u))))
    have hIio : Set.Iio u ⊆ Set.Ico (leftEnd (hab := hab)) u := fun x hx ↦ ⟨leftEnd_le x, hx⟩
    exact (isCriticalPoint_iff.mp hcrit).2 ⟨f.continuousAt_leftEnd, Set.Iio u, Iio_mem_nhds hlu,
      (hmono.elim StrictMonoOn.injOn StrictAntiOn.injOn).mono (Set.inter_subset_left.trans hIio)⟩
  · exact Set.disjoint_left.mp (f.pairwise_disjoint (Ne.symm hi))
      f.leftEnd_mem_piece_zero (isCriticalPoint_iff.mp hcrit).1

/-- The right endpoint of `[a, b]` is never a critical point of `f`. -/
theorem rightEnd_notMem_critSet : rightEnd (hab := hab) ∉ f.critSet := by
  rw [f.mem_critSet_iff, not_exists]; intro i hcrit
  let iLast : Fin f.numPieces := ⟨f.numPieces - 1, Nat.sub_lt f.one_le_numPieces zero_lt_one⟩
  by_cases hi : i = iLast
  · subst hi
    let C : Set (Set.Icc a b) :=
      {x | IsCriticalPoint f (f.pieces iLast) x} \ {rightEnd (hab := hab)}
    have hWo : IsOpen (f.pieces iLast \ C) :=
      (f.isOpen_piece iLast).sdiff ((f.finite_crit iLast).subset Set.sdiff_subset).isClosed
    rcases Metric.isOpen_iff.mp hWo _ ⟨f.rightEnd_mem_piece_last, fun h ↦ h.2 rfl⟩ with
      ⟨ε, hε, hball⟩
    let u : Set.Icc a b := ⟨max a (b - ε / 2), ⟨le_max_left _ _, max_le hab.le (by linarith)⟩⟩
    have hur : u < rightEnd (hab := hab) :=
      Subtype.coe_lt_coe.mp (by rw [coe_rightEnd]; exact max_lt hab (by linarith))
    have hmemW : ∀ x ∈ Set.Ioo u (rightEnd (hab := hab)), x ∈ f.pieces iLast \ C := fun x hx ↦
      hball (by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, coe_rightEnd]
        have hx1 := Subtype.coe_lt_coe.mpr hx.2; rw [coe_rightEnd] at hx1
        have hx2 := (le_max_right a (b - ε / 2)).trans_lt (Subtype.coe_lt_coe.mpr hx.1)
        exact abs_lt.mpr ⟨by linarith, by linarith⟩)
    have hIoo : Set.Ioo u (rightEnd (hab := hab)) ⊆ f.pieces iLast := fun x hx ↦ (hmemW x hx).1
    have hmono := (strictMonoOn_or_strictAntiOn_Ioo_of_no_crit hur hIoo
        ((f.continuousOn_piece iLast).mono hIoo)
        fun x hx hc ↦ (hmemW x hx).2 ⟨hc, hx.2.ne⟩).elim
      (fun hm ↦ Or.inl (strictMonoOn_subset_Icc_of_Ioo Set.Ioc_subset_Icc_self hm
        (fun hu ↦ absurd hu.1 (lt_irrefl u)) (fun _ ↦ f.continuousAt_rightEnd)))
      (fun ha ↦ Or.inr (strictAntiOn_subset_Icc_of_Ioo Set.Ioc_subset_Icc_self ha
        (fun hu ↦ absurd hu.1 (lt_irrefl u)) (fun _ ↦ f.continuousAt_rightEnd)))
    have hIoi : Set.Ioi u ⊆ Set.Ioc u (rightEnd (hab := hab)) := fun x hx ↦ ⟨hx, le_rightEnd x⟩
    exact (isCriticalPoint_iff.mp hcrit).2 ⟨f.continuousAt_rightEnd, Set.Ioi u, Ioi_mem_nhds hur,
      (hmono.elim StrictMonoOn.injOn StrictAntiOn.injOn).mono (Set.inter_subset_left.trans hIoi)⟩
  · exact Set.disjoint_left.mp (f.pairwise_disjoint (Ne.symm hi))
      f.rightEnd_mem_piece_last (isCriticalPoint_iff.mp hcrit).1

end PcMap

private lemma exists_exact_strictIntervalSubdivision_of_finite {a b : ℝ} {hab : a < b}
    {P : Set (Set.Icc a b)} (hP : P.Finite) :
    ∃ (M : ℕ) (s : Fin (M + 1) → Set.Icc a b), 1 ≤ M ∧
      Order.IsStrictIntervalSubdivision s (PcMap.leftEnd (hab := hab))
        (PcMap.rightEnd (hab := hab)) ∧
      Set.range s = insert (PcMap.leftEnd (hab := hab))
        (insert (PcMap.rightEnd (hab := hab)) P) ∧
      ∀ i : Fin M, Disjoint P (Set.Ioo (s i.castSucc) (s i.succ)) := by
  classical
  let Q : Finset (Set.Icc a b) :=
    insert (PcMap.leftEnd (hab := hab)) (insert (PcMap.rightEnd (hab := hab)) hP.toFinset)
  have haQ : PcMap.leftEnd (hab := hab) ∈ Q := Finset.mem_insert_self _ _
  have hbQ : PcMap.rightEnd (hab := hab) ∈ Q :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hcard : 1 < Q.card :=
    Finset.one_lt_card.mpr ⟨_, haQ, _, hbQ, (PcMap.leftEnd_lt_rightEnd (hab := hab)).ne⟩
  let M := Q.card - 1; have hM : 1 ≤ M := Nat.le_sub_one_of_lt hcard
  have hQM : Q.card = M + 1 := (Nat.sub_add_cancel hcard.le).symm
  let s : Fin (M + 1) → Set.Icc a b := Q.orderEmbOfFin hQM
  have hs0 : s 0 = PcMap.leftEnd (hab := hab) := (Finset.orderEmbOfFin_zero hQM
    (Nat.succ_pos M)).trans (le_antisymm (Q.min'_le _ haQ) (Q.le_min' ⟨_, haQ⟩ _ fun q _ ↦
    PcMap.leftEnd_le q))
  have hslast : s (Fin.last M) = PcMap.rightEnd (hab := hab) :=
    (Finset.orderEmbOfFin_last hQM (Nat.succ_pos M)).trans (le_antisymm
      (Q.max'_le ⟨_, hbQ⟩ _ fun q _ ↦ PcMap.le_rightEnd q) (Q.le_max' _ hbQ))
  have hrange : Set.range s = insert (PcMap.leftEnd (hab := hab))
      (insert (PcMap.rightEnd (hab := hab)) P) := by
    rw [Finset.range_orderEmbOfFin Q hQM]; ext; simp [Q]
  refine ⟨M, s, hM, Order.isStrictIntervalSubdivision_iff.mpr
    ⟨(Q.orderEmbOfFin hQM).strictMono, hs0, hslast⟩, hrange, fun i ↦
    Set.disjoint_left.mpr fun p hpP hpIoo ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hrange ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hpP)
  have hik := (Q.orderEmbOfFin hQM).strictMono.lt_iff_lt.mp hpIoo.1
  have hki := (Q.orderEmbOfFin hQM).strictMono.lt_iff_lt.mp hpIoo.2
  rw [Fin.lt_def, Fin.val_castSucc] at hik; rw [Fin.lt_def, Fin.val_succ] at hki; omega

private noncomputable def subdivOfFinite {a b : ℝ} (hab : a < b)
    {P : Set (Set.Icc a b)} (hP : P.Finite) :
    { M : ℕ // ∃ s : Fin (M + 1) → Set.Icc a b, 1 ≤ M ∧
      Order.IsStrictIntervalSubdivision s (PcMap.leftEnd (hab := hab))
        (PcMap.rightEnd (hab := hab)) ∧
      Set.range s = insert (PcMap.leftEnd (hab := hab))
        (insert (PcMap.rightEnd (hab := hab)) P) ∧
      ∀ i : Fin M, Disjoint P (Set.Ioo (s i.castSucc) (s i.succ)) } :=
  let h := exists_exact_strictIntervalSubdivision_of_finite hP
  ⟨Classical.choose h, Classical.choose_spec h⟩

private def subdivPiece {a b : ℝ} {M : ℕ} (s : Fin (M + 1) → Set.Icc a b) (i : Fin M) :
    Set (Set.Icc a b) :=
  {x | (i.1 = 0 ∨ s i.castSucc < x) ∧ (i.1 + 1 = M ∨ x < s i.succ)}

private lemma isOpen_subdivPiece {a b : ℝ} {M : ℕ} (s : Fin (M + 1) → Set.Icc a b) (i : Fin M) :
    IsOpen (subdivPiece s i) := by
  have h1 : IsOpen {x : Set.Icc a b | i.1 = 0 ∨ s i.castSucc < x} := by
    by_cases h : i.1 = 0 <;> [simp [h]; (simp only [h, false_or]; exact isOpen_Ioi)]
  have h2 : IsOpen {x : Set.Icc a b | i.1 + 1 = M ∨ x < s i.succ} := by
    by_cases h : i.1 + 1 = M <;> [simp [h]; (simp only [h, false_or]; exact isOpen_Iio)]
  exact h1.inter h2

private lemma Ioo_subset_subdivPiece {a b : ℝ} {M : ℕ} (s : Fin (M + 1) → Set.Icc a b) (i : Fin M) :
    Set.Ioo (s i.castSucc) (s i.succ) ⊆ subdivPiece s i := fun _ hx ↦ ⟨Or.inr hx.1, Or.inr hx.2⟩

private lemma mem_Ioo_of_mem_subdivPiece {a b : ℝ} {hab : a < b} {M : ℕ}
    {s : Fin (M + 1) → Set.Icc a b} (hs : Order.IsStrictIntervalSubdivision s
      (PcMap.leftEnd (hab := hab)) (PcMap.rightEnd (hab := hab))) {i : Fin M} {x : Set.Icc a b}
    (hx : x ∈ subdivPiece s i) (hax : PcMap.leftEnd (hab := hab) < x)
    (hxb : x < PcMap.rightEnd (hab := hab)) : x ∈ Set.Ioo (s i.castSucc) (s i.succ) :=
  ⟨hx.1.elim (fun h0 ↦ (Fin.ext h0 : i.castSucc = 0) ▸
      hs.isIntervalSubdivision.apply_zero.symm ▸ hax) (fun h ↦ h),
   hx.2.elim (fun hM ↦ (Fin.ext hM : i.succ = Fin.last M) ▸
      hs.isIntervalSubdivision.apply_last.symm ▸ hxb) (fun h ↦ h)⟩

private lemma subdivPiece_subset_Icc {a b : ℝ} {hab : a < b} {M : ℕ}
    {s : Fin (M + 1) → Set.Icc a b} (hs : Order.IsStrictIntervalSubdivision s
      (PcMap.leftEnd (hab := hab)) (PcMap.rightEnd (hab := hab))) (i : Fin M) :
    subdivPiece s i ⊆ Set.Icc (s i.castSucc) (s i.succ) := fun x hx ↦
  ⟨hx.1.elim (fun h0 ↦ (Fin.ext h0 : i.castSucc = 0) ▸
      hs.isIntervalSubdivision.apply_zero.symm ▸ PcMap.leftEnd_le x) le_of_lt,
   hx.2.elim (fun hM ↦ (Fin.ext hM : i.succ = Fin.last M) ▸
      hs.isIntervalSubdivision.apply_last.symm ▸ PcMap.le_rightEnd x) le_of_lt⟩

private lemma lt_of_mem_subdivPiece_of_lt {a b : ℝ} {hab : a < b} {M : ℕ}
    {s : Fin (M + 1) → Set.Icc a b} (hs : Order.IsStrictIntervalSubdivision s
      (PcMap.leftEnd (hab := hab)) (PcMap.rightEnd (hab := hab))) {i j : Fin M} (hij : i < j)
    {x y : Set.Icc a b} (hx : x ∈ subdivPiece s i) (hy : y ∈ subdivPiece s j) : x < y := by
  rw [Fin.lt_def] at hij
  have hiM : i.1 + 1 ≠ M := by have := j.isLt; omega
  have hj0 : j.1 ≠ 0 := by omega
  exact ((hx.2.resolve_left hiM).trans_le (hs.isIntervalSubdivision.monotone
    (Fin.le_iff_val_le_val.mpr (by simpa using hij)))).trans (hy.1.resolve_left hj0)

private lemma closure_subdivPiece {a b : ℝ} {hab : a < b} {M : ℕ}
    {s : Fin (M + 1) → Set.Icc a b} (hs : Order.IsStrictIntervalSubdivision s
      (PcMap.leftEnd (hab := hab)) (PcMap.rightEnd (hab := hab))) (i : Fin M) :
    closure (subdivPiece s i) = Set.Icc (s i.castSucc) (s i.succ) := by
  refine Set.Subset.antisymm (isClosed_Icc.closure_subset_iff.mpr (subdivPiece_subset_Icc hs i)) ?_
  intro x hx; rw [Metric.mem_closure_iff]; intro ε hε
  have hlt := Subtype.coe_lt_coe.mpr (hs.apply_castSucc_lt_succ i)
  have hx1 : (s i.castSucc : ℝ) ≤ x := hx.1; have hx2 : (x : ℝ) ≤ s i.succ := hx.2
  let lo := max (s i.castSucc : ℝ) ((x : ℝ) - ε / 2)
  let hi := min (s i.succ : ℝ) ((x : ℝ) + ε / 2)
  have hlohi : lo < hi := lt_min (max_lt hlt (by linarith)) (max_lt (by linarith) (by linarith))
  let mVal := (lo + hi) / 2
  have hm_lo : lo < mVal := by dsimp [mVal]; linarith
  have hm_hi : mVal < hi := by dsimp [mVal]; linarith
  let y : Set.Icc a b := ⟨mVal, ⟨(s i.castSucc).2.1.trans ((le_max_left _ _).trans hm_lo.le),
    (hm_hi.le.trans (min_le_left _ _)).trans (s i.succ).2.2⟩⟩
  refine ⟨y, Ioo_subset_subdivPiece s i ⟨Subtype.coe_lt_coe.mp ((le_max_left _ _).trans_lt hm_lo),
    Subtype.coe_lt_coe.mp (hm_hi.trans_le (min_le_left _ _))⟩, ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq]
  have hy1 : (x : ℝ) - ε / 2 < (y : ℝ) := (le_max_right _ _).trans_lt hm_lo
  have hy2 : (y : ℝ) < (x : ℝ) + ε / 2 := hm_hi.trans_le (min_le_right _ _)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma iUnion_frontier_subdivPiece_eq {a b : ℝ} {hab : a < b} {M : ℕ}
    {s : Fin (M + 1) → Set.Icc a b} (hs : Order.IsStrictIntervalSubdivision s
      (PcMap.leftEnd (hab := hab)) (PcMap.rightEnd (hab := hab))) {P : Set (Set.Icc a b)}
    (hrange : Set.range s = insert (PcMap.leftEnd (hab := hab))
      (insert (PcMap.rightEnd (hab := hab)) P))
    (hPbot : PcMap.leftEnd (hab := hab) ∉ P) (hPtop : PcMap.rightEnd (hab := hab) ∉ P) :
    (⋃ i : Fin M, frontier (subdivPiece s i)) = P := by
  have hfr : ∀ i : Fin M, frontier (subdivPiece s i) =
      (if 0 < i.1 then {s i.castSucc} else ∅) ∪
        (if i.1 + 1 < M then {s i.succ} else ∅) := fun i ↦ by
    rw [frontier, closure_subdivPiece hs i, (isOpen_subdivPiece s i).interior_eq]
    have hlt := hs.apply_castSucc_lt_succ i; ext x
    simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_union]; constructor
    · rintro ⟨⟨hx1, hx2⟩, hxnot⟩
      rcases eq_or_lt_of_le hx1 with rfl | h1
      · left; simp [Nat.pos_of_ne_zero fun h0 ↦ hxnot ⟨Or.inl h0, Or.inr hlt⟩]
      · rcases eq_or_lt_of_le hx2 with rfl | h2
        · right; simp [lt_of_le_of_ne i.isLt fun hM ↦ hxnot ⟨Or.inr hlt, Or.inl hM⟩]
        · exact absurd (Ioo_subset_subdivPiece s i ⟨h1, h2⟩) hxnot
    · rintro (h | h) <;> split_ifs at h with hi <;> [skip; cases h; skip; cases h]
      · rcases h with rfl
        exact ⟨⟨le_rfl, hlt.le⟩, fun m ↦ lt_irrefl _ (m.1.resolve_left (by omega))⟩
      · rcases h with rfl
        exact ⟨⟨hlt.le, le_rfl⟩, fun m ↦ lt_irrefl _ (m.2.resolve_left (by omega))⟩
  have hnode : ∀ k : Fin (M + 1), 0 < k.1 → k.1 < M → s k ∈ P := fun k hk0 hkM ↦ by
    have h0 : PcMap.leftEnd (hab := hab) < s k := hs.isIntervalSubdivision.apply_zero ▸
      hs.strictMono (Fin.lt_def.mpr (by simpa using hk0))
    have h1 : s k < PcMap.rightEnd (hab := hab) := hs.isIntervalSubdivision.apply_last ▸
      hs.strictMono (Fin.lt_def.mpr (by simpa using hkM))
    have hmem : s k ∈ Set.range s := ⟨k, rfl⟩
    rw [hrange] at hmem; rcases hmem with h | h | h
    exacts [absurd h h0.ne', absurd h h1.ne, h]
  ext x; simp only [Set.mem_iUnion, hfr, Set.mem_union]; constructor
  · rintro ⟨i, h | h⟩ <;> split_ifs at h with hi <;> [skip; cases h; skip; cases h]
    · exact h ▸ hnode i.castSucc hi i.isLt
    · exact h ▸ hnode i.succ (Nat.succ_pos _) hi
  · intro hxP
    obtain ⟨k, rfl⟩ : x ∈ Set.range s :=
      hrange ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hxP)
    have hk0 : 0 < k.1 := Nat.pos_of_ne_zero fun h ↦
      hPbot (((Fin.ext h : k = 0) ▸ hs.isIntervalSubdivision.apply_zero) ▸ hxP)
    have hkM : k.1 < M := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) fun h ↦
      hPtop (((Fin.ext h : k = Fin.last M) ▸ hs.isIntervalSubdivision.apply_last) ▸ hxP)
    exact ⟨⟨k.1, hkM⟩, Or.inl (by simp [hk0])⟩

private noncomputable def mkSubdivPcMap {a b : ℝ} {hab : a < b}
    (g : Set.Icc a b → Set.Icc a b) {M : ℕ} (hM : 1 ≤ M) (s : Fin (M + 1) → Set.Icc a b)
    (hs : Order.IsStrictIntervalSubdivision s (PcMap.leftEnd (hab := hab))
      (PcMap.rightEnd (hab := hab)))
    (hcont : ∀ i : Fin M, ContinuousOn g (subdivPiece s i))
    (hcrit : ∀ i : Fin M, {x : Set.Icc a b | IsCriticalPoint g (subdivPiece s i) x}.Finite)
    (hbot : ContinuousAt g (PcMap.leftEnd (hab := hab)))
    (htop : ContinuousAt g (PcMap.rightEnd (hab := hab))) : PcMap hab where
  toFun := g; numPieces := M; one_le_numPieces := hM; pieces := subdivPiece s
  isOpen_piece := isOpen_subdivPiece s
  nonempty_piece := fun i ↦ ⟨midIcc (s i.castSucc) (s i.succ), Ioo_subset_subdivPiece s i
    ⟨lt_midIcc (hs.apply_castSucc_lt_succ i), midIcc_lt (hs.apply_castSucc_lt_succ i)⟩⟩
  ordConnected_piece := fun i ↦ ⟨fun _ hx _ hy _ hz ↦
    ⟨hx.1.elim Or.inl fun h ↦ Or.inr (h.trans_le hz.1),
     hy.2.elim Or.inl fun h ↦ Or.inr (hz.2.trans_lt h)⟩⟩
  pairwise_disjoint := fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hxi hxj ↦
    (lt_or_gt_of_ne hij).elim (fun h ↦ (lt_of_mem_subdivPiece_of_lt hs h hxi hxj).false)
      fun h ↦ (lt_of_mem_subdivPiece_of_lt hs h hxj hxi).false
  iUnion_closure_eq_univ := by
    rw [Set.iUnion_congr (closure_subdivPiece hs),
      hs.isIntervalSubdivision.iUnion_Icc_castSucc_succ hM]
    ext x; exact ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ ⟨PcMap.leftEnd_le x, PcMap.le_rightEnd x⟩⟩
  continuousOn_piece := hcont; finite_crit := hcrit
  sorted := fun hij _ hx _ hy ↦ lt_of_mem_subdivPiece_of_lt hs hij hx hy
  continuousAt_bot := eq_leftEnd_mk (hab := hab) ▸ hbot
  continuousAt_top := eq_rightEnd_mk (hab := hab) ▸ htop
  bot_mem_piece_zero := eq_leftEnd_mk (hab := hab).symm ▸ ⟨Or.inl rfl, Or.inr
    (hs.isIntervalSubdivision.apply_zero ▸ (show (⟨0, hM⟩ : Fin M).castSucc = 0 from rfl) ▸
      hs.apply_castSucc_lt_succ ⟨0, hM⟩)⟩
  top_mem_piece_last := eq_rightEnd_mk (hab := hab).symm ▸ ⟨Or.inr
    (hs.isIntervalSubdivision.apply_last ▸ (Fin.ext (by simp; omega) :
      (⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ : Fin M).succ = Fin.last M) ▸
      hs.apply_castSucc_lt_succ _), Or.inl (by dsimp; omega)⟩

namespace PcMap

variable {a b : ℝ} {hab : a < b} (f : PcMap hab)

private lemma Ioo_subset_piece_of_disjoint {u v : Set.Icc a b} (huv : u < v)
    (hdisj : Disjoint f.boundarySet (Set.Ioo u v)) :
    ∃ j : Fin f.numPieces, Set.Ioo u v ⊆ f.pieces j := by
  let m := midIcc u v; have hm : m ∈ Set.Ioo u v := ⟨lt_midIcc huv, midIcc_lt huv⟩
  obtain ⟨j, hmj⟩ := Set.mem_iUnion.mp
    (f.mem_iUnion_pieces_iff.mpr (Set.disjoint_right.mp hdisj hm))
  refine ⟨j, fun x hx ↦ ?_⟩
  obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp
    (f.mem_iUnion_pieces_iff.mpr (Set.disjoint_right.mp hdisj hx))
  obtain ⟨sf, hsf, hpieces, hbd⟩ := f.exists_strictIntervalSubdivision_pieces
  by_contra hxnot
  rcases lt_or_gt_of_ne (fun h ↦ hxnot (h ▸ hxk) : k ≠ j) with hlt | hgt
  · have hj0 : 0 < j.1 := by have := Fin.lt_def.mp hlt; omega
    have hkj : k.succ ≤ j.castSucc := Fin.le_iff_val_le_val.mpr (Fin.lt_def.mp hlt)
    have hx_le : x ≤ sf j.castSucc := ((hpieces k).2.1 hxk).2.trans
      (hsf.isIntervalSubdivision.monotone hkj)
    have hlt_m := lt_of_le_of_ne ((hpieces j).2.1 hmj).1 fun h ↦ (hpieces j).2.2.2.1 hj0 (h ▸ hmj)
    exact Set.disjoint_left.mp hdisj (hbd ▸ ⟨j.castSucc, ⟨hj0, j.isLt⟩, rfl⟩)
      ⟨hx.1.trans_le hx_le, hlt_m.trans hm.2⟩
  · have hk0 : 0 < k.1 := by have := Fin.lt_def.mp hgt; omega
    have hjk : j.succ ≤ k.castSucc := Fin.le_iff_val_le_val.mpr (Fin.lt_def.mp hgt)
    have hm_le : m ≤ sf k.castSucc := ((hpieces j).2.1 hmj).2.trans
      (hsf.isIntervalSubdivision.monotone hjk)
    have hlt_x := lt_of_le_of_ne ((hpieces k).2.1 hxk).1 fun h ↦ (hpieces k).2.2.2.1 hk0 (h ▸ hxk)
    exact Set.disjoint_left.mp hdisj (hbd ▸ ⟨k.castSucc, ⟨hk0, k.isLt⟩, rfl⟩)
      ⟨hm.1.trans_le hm_le, hlt_x.trans hx.2⟩

private lemma critRefinement_piece_props (M : ℕ) (s : Fin (M + 1) → Set.Icc a b)
    (hs : Order.IsStrictIntervalSubdivision s (leftEnd (hab := hab)) (rightEnd (hab := hab)))
    (hdisj : ∀ i : Fin M, Disjoint (f.boundarySet ∪ f.critSet) (Set.Ioo (s i.castSucc) (s i.succ)))
    (i : Fin M) :
    (StrictMonoOn f (subdivPiece s i) ∨ StrictAntiOn f (subdivPiece s i)) ∧
      ContinuousOn f (subdivPiece s i) := by
  have huv := hs.apply_castSucc_lt_succ i
  obtain ⟨j, hj⟩ := f.Ioo_subset_piece_of_disjoint huv ((hdisj i).mono_left Set.subset_union_left)
  have hIoo := strictMonoOn_or_strictAntiOn_Ioo_of_no_crit huv hj
    ((f.continuousOn_piece j).mono hj) fun x hx hcx ↦ Set.disjoint_left.mp
      ((hdisj i).mono_left Set.subset_union_right) (f.mem_critSet_iff.mpr ⟨j, hcx⟩) hx
  have hsub := subdivPiece_subset_Icc hs i
  have hcu : s i.castSucc ∈ subdivPiece s i → ContinuousAt f (s i.castSucc) := fun hm ↦ by
    rw [show i.castSucc = 0 from Fin.ext (by by_contra h; exact lt_irrefl _ (hm.1.resolve_left h)),
      hs.isIntervalSubdivision.apply_zero]; exact f.continuousAt_leftEnd
  have hcv : s i.succ ∈ subdivPiece s i → ContinuousAt f (s i.succ) := fun hm ↦ by
    rw [show i.succ = Fin.last M from
        Fin.ext (by by_contra h; exact lt_irrefl _ (hm.2.resolve_left h)),
      hs.isIntervalSubdivision.apply_last]; exact f.continuousAt_rightEnd
  refine ⟨hIoo.elim (fun hm ↦ Or.inl (strictMonoOn_subset_Icc_of_Ioo hsub hm hcu hcv))
      fun ha ↦ Or.inr (strictAntiOn_subset_Icc_of_Ioo hsub ha hcu hcv), fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le (leftEnd_le x) with hax | hax
  · rw [← hax]; exact f.continuousAt_leftEnd.continuousWithinAt
  · rcases eq_or_lt_of_le (le_rightEnd x) with hxb | hxb
    · rw [hxb]; exact f.continuousAt_rightEnd.continuousWithinAt
    · exact ((f.continuousOn_piece j).continuousAt ((f.isOpen_piece j).mem_nhds
        (hj (mem_Ioo_of_mem_subdivPiece hs hx hax hxb)))).continuousWithinAt

/-- Refinement of `f : PcMap hab` along `f.boundarySet ∪ f.critSet`, yielding a piecewise
strictly monotone `PcMap` with the same underlying self-map (`main.tex:980`). -/
noncomputable def critRefinement : PcMap hab :=
  let sp := subdivOfFinite hab (f.finite_boundarySet.union f.finite_critSet)
  let s := Classical.choose sp.2; let hspec := Classical.choose_spec sp.2
  mkSubdivPcMap f.toFun hspec.1 s hspec.2.1
    (fun i ↦ (f.critRefinement_piece_props sp.1 s hspec.2.1 hspec.2.2.2 i).2)
    (fun i ↦ Set.Finite.subset Set.finite_empty fun _ hx ↦ by
      rcases isCriticalPoint_iff.mp hx with ⟨hxi, hnot⟩
      have hprop := f.critRefinement_piece_props sp.1 s hspec.2.1 hspec.2.2.2 i
      exact hnot ⟨hprop.2.continuousAt ((isOpen_subdivPiece s i).mem_nhds hxi), Set.univ,
        Filter.univ_mem, (hprop.1.elim StrictMonoOn.injOn StrictAntiOn.injOn).mono
          Set.inter_subset_right⟩)
    f.continuousAt_leftEnd f.continuousAt_rightEnd

/-- Underlying function of `f.critRefinement` coincides with `f.toFun`. -/
theorem critRefinement_toFun : f.critRefinement.toFun = f.toFun := by rfl

/-- Evaluation of `f.critRefinement` at any point `x` equals `f x`. -/
@[simp]
theorem critRefinement_apply (x : Set.Icc a b) : f.critRefinement x = f x := by rfl

/-- `f.critRefinement` is piecewise strictly monotone (`main.tex:980`). -/
theorem isPiecewiseStrictMono_critRefinement : IsPiecewiseStrictMono f.critRefinement := by
  intro i; rw [funext f.critRefinement_apply]
  let sp := subdivOfFinite hab (f.finite_boundarySet.union f.finite_critSet)
  exact (f.critRefinement_piece_props sp.1 _ (Classical.choose_spec sp.2).2.1
    (Classical.choose_spec sp.2).2.2.2 i).1

/-- The critical set of `f.critRefinement` is empty. -/
@[simp]
theorem critSet_critRefinement : f.critRefinement.critSet = ∅ :=
  f.isPiecewiseStrictMono_critRefinement.critSet_eq_empty

/-- The boundary set of `f.critRefinement` equals `f.boundarySet ∪ f.critSet`. -/
theorem boundarySet_critRefinement : f.critRefinement.boundarySet = f.boundarySet ∪ f.critSet := by
  rw [boundarySet_def]
  let sp := subdivOfFinite hab (f.finite_boundarySet.union f.finite_critSet)
  exact iUnion_frontier_subdivPiece_eq (Classical.choose_spec sp.2).2.1
    (Classical.choose_spec sp.2).2.2.1
    (fun h ↦ h.elim f.leftEnd_notMem_boundarySet f.leftEnd_notMem_critSet)
    (fun h ↦ h.elim f.rightEnd_notMem_boundarySet f.rightEnd_notMem_critSet)

/-- Regular points of `f.critRefinement` are regular points of `f`. -/
theorem regularPoints_critRefinement_subset : f.critRefinement.regularPoints ⊆ f.regularPoints := by
  intro x hx; rw [mem_regularPoints_iff] at hx ⊢; intro n; have hnot := hx n
  rw [funext f.critRefinement_apply, f.boundarySet_critRefinement, Set.mem_union, not_or] at hnot
  exact hnot.1

/-- Every point outside `f.iterBoundarySet k` is a continuity point of `f^[k]`. -/
theorem continuousAt_iterate_of_notMem_iterBoundarySet {k : ℕ} {x : Set.Icc a b}
    (hx : x ∉ f.iterBoundarySet k) : ContinuousAt (f^[k]) x := by
  induction k with
  | zero => exact continuousAt_id
  | succ k ih =>
    rw [f.iterBoundarySet_succ, Set.mem_union, Set.mem_preimage, not_or] at hx
    rw [Function.iterate_succ']; exact (f.continuousAt_of_notMem_boundarySet hx.2).comp (ih hx.1)

/-- If `V` is disjoint from `f.iterBoundarySet k`, then `f^[k]` is continuous on `V`
(`main.tex:209`). -/
theorem continuousOn_iterate_of_disjoint_iterBoundarySet {k : ℕ} {V : Set (Set.Icc a b)}
    (hdisj : Disjoint V (f.iterBoundarySet k)) : ContinuousOn (f^[k]) V := fun _ hx ↦
  (f.continuousAt_iterate_of_notMem_iterBoundarySet
    (Set.disjoint_left.mp hdisj hx)).continuousWithinAt

/-- Critical points of `f^[k]` within `U ⊆ (f.iterBoundarySet k)ᶜ` are contained in
`f.critRefinement.iterBoundarySet k` (`main.tex:209`). -/
theorem critSet_iterate_subset {k : ℕ} {U : Set (Set.Icc a b)} (hsub : U ⊆ (f.iterBoundarySet k)ᶜ) :
    {x | IsCriticalPoint (f^[k]) U x} ⊆ f.critRefinement.iterBoundarySet k := by
  intro x hx; rcases isCriticalPoint_iff.mp hx with ⟨hxU, hnot⟩; by_contra hnot_mem
  have hx_not_bd : x ∉ f.iterBoundarySet k := hsub hxU
  have hpiece : ∀ j : Fin k, ∃ i : Fin f.critRefinement.numPieces,
      f^[j.1] x ∈ f.critRefinement.pieces i := fun j ↦ by
    have hj_not : (f.critRefinement : Set.Icc a b → Set.Icc a b)^[j.1] x ∉
        f.critRefinement.boundarySet :=
      fun hmem ↦ hnot_mem (f.critRefinement.mem_iterBoundarySet_iff.mpr ⟨j.1, j.isLt, hmem⟩)
    rwa [funext f.critRefinement_apply, ← f.critRefinement.mem_iUnion_pieces_iff,
      Set.mem_iUnion] at hj_not
  choose p hp using hpiece
  let V : Set (Set.Icc a b) := ⋂ j : Fin k, (f^[j.1]) ⁻¹' (f.critRefinement.pieces (p j))
  have hVnhds : V ∈ 𝓝 x := Filter.iInter_mem.mpr fun j ↦
    (f.continuousAt_iterate_of_notMem_iterBoundarySet fun hmem ↦ hx_not_bd
      (f.iterBoundarySet_mono j.isLt.le hmem)).preimage_mem_nhds
      ((f.critRefinement.isOpen_piece _).mem_nhds (hp j))
  have hinj : Set.InjOn (f^[k]) (V ∩ U) := fun y hy z hz hyz ↦ by
    have hback : ∀ m ≤ k, f^[k - m] y = f^[k - m] z := fun m hm ↦ by
      induction m with
      | zero => simpa using hyz
      | succ m ih =>
        have hkm : k - (m + 1) < k := by omega
        have hstep := ih (Nat.le_of_lt hm)
        rw [show k - m = k - (m + 1) + 1 by omega, Function.iterate_succ_apply',
          Function.iterate_succ_apply'] at hstep
        exact f.isPiecewiseStrictMono_critRefinement.injOn_piece (p ⟨k - (m + 1), hkm⟩)
          (Set.mem_iInter.mp hy.1 ⟨k - (m + 1), hkm⟩) (Set.mem_iInter.mp hz.1 ⟨k - (m + 1), hkm⟩)
          (by rw [f.critRefinement_apply, f.critRefinement_apply, hstep])
    simpa using hback k le_rfl
  exact hnot ⟨f.continuousAt_iterate_of_notMem_iterBoundarySet hx_not_bd, V, hVnhds, hinj⟩

/-- On any `U ⊆ (f.iterBoundarySet k)ᶜ`, `f^[k]` has only finitely many critical points
(`main.tex:209`). -/
theorem finite_crit_iterate {k : ℕ} {U : Set (Set.Icc a b)}
    (hsub : U ⊆ (f.iterBoundarySet k)ᶜ) : {x | IsCriticalPoint (f^[k]) U x}.Finite :=
  (f.critRefinement.finite_iterBoundarySet k).subset (f.critSet_iterate_subset hsub)

/-- When neither endpoint of `[a, b]` lies in `f.iterBoundarySet k`, the `k`-th iterate `f^[k]`
carries a `PcMap` structure with boundary set `f.iterBoundarySet k` (`main.tex:209`). -/
noncomputable def iteratePcMap (k : ℕ) (hbot : leftEnd (hab := hab) ∉ f.iterBoundarySet k)
    (htop : rightEnd (hab := hab) ∉ f.iterBoundarySet k) : PcMap hab :=
  let sp := subdivOfFinite hab (f.finite_iterBoundarySet k)
  let s := Classical.choose sp.2; let hspec := Classical.choose_spec sp.2
  have hpiece_sub : ∀ i : Fin sp.1, subdivPiece s i ⊆ (f.iterBoundarySet k)ᶜ := fun i x hx hbd ↦
    (eq_or_lt_of_le (leftEnd_le x)).elim (fun h ↦ hbot (h ▸ hbd)) fun hax ↦
      (eq_or_lt_of_le (le_rightEnd x)).elim (fun h ↦ htop (h ▸ hbd)) fun hxb ↦
        Set.disjoint_left.mp (hspec.2.2.2 i) hbd (mem_Ioo_of_mem_subdivPiece hspec.2.1 hx hax hxb)
  mkSubdivPcMap (f^[k]) hspec.1 s hspec.2.1
    (fun i ↦ f.continuousOn_iterate_of_disjoint_iterBoundarySet
      (Set.subset_compl_iff_disjoint_right.mp (hpiece_sub i)))
    (fun i ↦ f.finite_crit_iterate (hpiece_sub i))
    (f.continuousAt_iterate_of_notMem_iterBoundarySet hbot)
    (f.continuousAt_iterate_of_notMem_iterBoundarySet htop)

/-- Underlying function of `f.iteratePcMap` coincides with `f^[k]`. -/
theorem iteratePcMap_toFun (k : ℕ) (hbot : leftEnd (hab := hab) ∉ f.iterBoundarySet k)
    (htop : rightEnd (hab := hab) ∉ f.iterBoundarySet k) :
    (f.iteratePcMap k hbot htop).toFun = f^[k] := by rfl

/-- Evaluation of `f.iteratePcMap` at `x` equals `f^[k] x`. -/
@[simp]
theorem iteratePcMap_apply (k : ℕ) (hbot : leftEnd (hab := hab) ∉ f.iterBoundarySet k)
    (htop : rightEnd (hab := hab) ∉ f.iterBoundarySet k) (x : Set.Icc a b) :
    f.iteratePcMap k hbot htop x = f^[k] x := by rfl

/-- The boundary set of `f.iteratePcMap k` equals `f.iterBoundarySet k`. -/
@[simp]
theorem boundarySet_iteratePcMap (k : ℕ) (hbot : leftEnd (hab := hab) ∉ f.iterBoundarySet k)
    (htop : rightEnd (hab := hab) ∉ f.iterBoundarySet k) :
    (f.iteratePcMap k hbot htop).boundarySet = f.iterBoundarySet k := by
  rw [boundarySet_def]
  let sp := subdivOfFinite hab (f.finite_iterBoundarySet k)
  exact iUnion_frontier_subdivPiece_eq (Classical.choose_spec sp.2).2.1
    (Classical.choose_spec sp.2).2.2.1 hbot htop

/-- For `k ≥ 1`, the regular points of `f.iteratePcMap` coincide with `f.regularPoints`. -/
theorem regularPoints_iteratePcMap {k : ℕ} (hk : 1 ≤ k)
    (hbot : leftEnd (hab := hab) ∉ f.iterBoundarySet k)
    (htop : rightEnd (hab := hab) ∉ f.iterBoundarySet k) :
    (f.iteratePcMap k hbot htop).regularPoints = f.regularPoints := by
  rw [PcMap.regularPoints_eq, ← f.regularPoints_iterate hk, regularPointsOf_def,
    regularPointsOf_def, funext (f.iteratePcMap_apply k hbot htop), boundarySet_iteratePcMap]

/-- For every `k : ℕ`, `f.iterBoundarySet k` induces a strict interval subdivision of `[a, b]`
whose open cells avoid `f.iterBoundarySet k`, carry continuous restrictions of `f^[k]`, and
contain only finitely many critical points of `f^[k]` (`main.tex:209`). -/
theorem exists_strictIntervalSubdivision_iterBoundarySet (k : ℕ) :
    ∃ (M : ℕ) (s : Fin (M + 1) → Set.Icc a b), 1 ≤ M ∧
      Order.IsStrictIntervalSubdivision s (leftEnd (hab := hab)) (rightEnd (hab := hab)) ∧
      Set.range s = insert (leftEnd (hab := hab))
        (insert (rightEnd (hab := hab)) (f.iterBoundarySet k)) ∧
      (∀ i : Fin M, Disjoint (f.iterBoundarySet k) (Set.Ioo (s i.castSucc) (s i.succ))) ∧
      (∀ i : Fin M, ContinuousOn (f^[k]) (Set.Ioo (s i.castSucc) (s i.succ))) ∧
      (∀ i : Fin M,
        {x | IsCriticalPoint (f^[k]) (Set.Ioo (s i.castSucc) (s i.succ)) x}.Finite) := by
  obtain ⟨M, s, hM, hs, hrange, hdisj⟩ :=
    exists_exact_strictIntervalSubdivision_of_finite (f.finite_iterBoundarySet k)
  exact ⟨M, s, hM, hs, hrange, hdisj,
    fun i ↦ f.continuousOn_iterate_of_disjoint_iterBoundarySet (hdisj i).symm,
    fun i ↦ f.finite_crit_iterate (Set.subset_compl_iff_disjoint_right.mpr (hdisj i).symm)⟩

end PcMap

end Papers.arxiv_2404_10867
