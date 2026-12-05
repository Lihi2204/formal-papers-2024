module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Schreier-Aigner, "Growth diagram
   proofs for the Littlewood identities", arXiv:2404.04014, https://arxiv.org/abs/2404.04014,
   DOI: https://doi.org/10.5070/c66165695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04014.RibbonPredicates

/-!
# Dual Compatibility, Set Encodings, and Dual Growth Rules `F^{row*}` and `F^{col*}`

Dual strip compatibility `DualCompatible`, active dual removable/addable corner row positions,
subset bijections `downDualSetEquiv`, `downDualSetPairEquiv`, and `upDualSetEquiv`, and local dual
growth rules `dualRowGrowthRules` (`F^{row*}`) and `dualColGrowthRules` (`F^{col*}`) for Florian
Schreier-Aigner, *Growth diagram proofs for the Littlewood identities*, `arXiv:2404.04014v1`
(`Littlewood_revisited.tex`, Section 2.2). All declarations in this
module rely only on standard Lean axioms.

## Main declarations

- Compatibility and empty/nonempty characterizations: `DualCompatible`,
  `downDualSet_eq_empty_of_not_dualCompatible`, `downDualSetPair_eq_empty_of_not_dualCompatible`,
  `upDualSet_eq_empty_of_not_dualCompatible`, `inf_mem_downDualSet_zero`, `sup_mem_upDualSet_zero`,
  `downDualSet_zero_nonempty_iff`.
- Dual active rows and subset encodings: `dualRemRows`, `dualAddRows`, `card_dualAddRows`,
  `dualRemRowAt`, `dualAddRowAt`, `downDualSetEquiv`, `downDualSetPairEquiv`, `upDualSetEquiv`.
- Dual growth rule bijections: `dualRowInsertBij`, `dualColInsertBij`, `dualRowGrowthRules`,
  `dualColGrowthRules`.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2404_04014

/-! ### Dual Compatibility, Set Encodings, and `F^{row*}`, `F^{col*}` -/

/-- Dual strip compatibility for `(lam, rho)`: `μ ≺ lam` and `μ ≺' rho` admits a solution iff
`lam_{i+1} ≤ rho_i ≤ lam_i + 1` for all `i`. -/
def DualCompatible (lam rho : YoungDiagram) : Prop :=
  ∀ i : ℕ, lam.rowLen (i + 1) ≤ rho.rowLen i ∧ rho.rowLen i ≤ lam.rowLen i + 1
theorem dualCompatible_def (lam rho : YoungDiagram) : DualCompatible lam rho =
    ∀ i : ℕ, lam.rowLen (i + 1) ≤ rho.rowLen i ∧ rho.rowLen i ≤ lam.rowLen i + 1 := by rfl
@[simp, grind =] theorem dualCompatible_iff {lam rho : YoungDiagram} : DualCompatible lam rho ↔
    ∀ i : ℕ, lam.rowLen (i + 1) ≤ rho.rowLen i ∧ rho.rowLen i ≤ lam.rowLen i + 1 := Iff.rfl

private theorem dualCompatible_iff_lt {lam rho : YoungDiagram} :
    DualCompatible lam rho ↔ ∀ i < max (lam.colLen 0) (rho.colLen 0),
      lam.rowLen (i + 1) ≤ rho.rowLen i ∧ rho.rowLen i ≤ lam.rowLen i + 1 := by
  rw [dualCompatible_iff]; refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
  by_cases hi : i < max (lam.colLen 0) (rho.colLen 0); · exact h i hi
  rw [not_lt, max_le_iff] at hi
  rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega : lam.colLen 0 ≤ i + 1),
    YoungDiagram.rowLen_eq_zero_of_colLen_le hi.2,
    YoungDiagram.rowLen_eq_zero_of_colLen_le hi.1]; omega

/-- Scoped decidable instance for `DualCompatible`. -/
scoped instance instDecidableDualCompatible (lam rho : YoungDiagram) :
    Decidable (DualCompatible lam rho) :=
  decidable_of_iff (∀ i ∈ Finset.range (max (lam.colLen 0) (rho.colLen 0)),
    lam.rowLen (i + 1) ≤ rho.rowLen i ∧ rho.rowLen i ≤ lam.rowLen i + 1)
    (by simp only [Finset.mem_range, ← dualCompatible_iff_lt])

private theorem interlaced_and_vstrip_down_iff {lam rho μ : YoungDiagram} :
    lam.InterlacedBy μ ∧ rho.IsVerticalStrip μ ↔
      ∀ i, max (lam.rowLen (i + 1)) (rho.rowLen i - 1) ≤ μ.rowLen i ∧
        μ.rowLen i ≤ min (lam.rowLen i) (rho.rowLen i) := by
  rw [YoungDiagram.interlacedBy_iff, YoungDiagram.isVerticalStrip_iff]
  refine ⟨fun ⟨h1, h2⟩ i ↦ ⟨max_le (h1 i).1 (by have := (h2 i).2; omega),
      le_min (h1 i).2 (h2 i).1⟩,
    fun h ↦ ⟨fun i ↦ ⟨le_trans (le_max_left _ _) (h i).1, le_trans (h i).2 (min_le_left _ _)⟩,
      fun i ↦ ⟨le_trans (h i).2 (min_le_right _ _), by
        have := le_trans (le_max_right _ _) (h i).1; omega⟩⟩⟩

private theorem vstrip_and_interlaced_up_iff {lam rho ν : YoungDiagram} :
    ν.IsVerticalStrip lam ∧ ν.InterlacedBy rho ↔
      ∀ i, max (lam.rowLen i) (rho.rowLen i) ≤ ν.rowLen i ∧ ν.rowLen i ≤ lam.rowLen i + 1 ∧
        ∀ r', i = r' + 1 → ν.rowLen i ≤ rho.rowLen r' := by
  rw [YoungDiagram.isVerticalStrip_iff, YoungDiagram.interlacedBy_iff]
  refine ⟨fun ⟨h1, h2⟩ i ↦ ⟨max_le (h1 i).1 (h2 i).2, (h1 i).2, fun r' hr' ↦ hr' ▸ (h2 r').1⟩,
    fun h ↦ ⟨fun i ↦ ⟨le_trans (le_max_left _ _) (h i).1, (h i).2.1⟩,
      fun i ↦ ⟨(h (i + 1)).2.2 i rfl, le_trans (le_max_right _ _) (h i).1⟩⟩⟩

theorem downDualSet_eq_empty_of_not_dualCompatible {lam rho : YoungDiagram}
    (h : ¬ DualCompatible lam rho) (k : ℕ) : downDualSet lam rho k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro μ hμ
  rw [mem_downDualSet, ← and_assoc, interlaced_and_vstrip_down_iff] at hμ
  exact h (dualCompatible_iff.mpr fun i ↦ by
    have := hμ.1 i; have h1 := le_trans (le_max_left _ _) this.1
    have h2 := le_trans this.2 (min_le_left _ _); have h3 := le_trans (le_max_right _ _) this.1
    have h4 := le_trans this.2 (min_le_right _ _); omega)

theorem downDualSetPair_eq_empty_of_not_dualCompatible {lam rho : YoungDiagram}
    (h : ¬ DualCompatible lam rho) (k : ℕ) : downDualSetPair lam rho k = ∅ := by
  cases k with
  | zero => simp [downDualSet_eq_empty_of_not_dualCompatible h]
  | succ k => simp [downDualSet_eq_empty_of_not_dualCompatible h]

theorem upDualSet_eq_empty_of_not_dualCompatible {lam rho : YoungDiagram}
    (h : ¬ DualCompatible lam rho) (k : ℕ) : upDualSet lam rho k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro ν hν
  rw [mem_upDualSet, ← and_assoc, vstrip_and_interlaced_up_iff] at hν
  exact h (dualCompatible_iff.mpr fun i ↦ by
    have hi := hν.1 i; have hi1 := hν.1 (i + 1)
    have ha := le_trans (le_max_left _ _) hi1.1; have hb := hi1.2.2 i rfl
    have hc := le_trans (le_max_right _ _) hi.1; have hd := hi.2.1; omega)

theorem inf_mem_downDualSet_zero {lam rho : YoungDiagram} (h : DualCompatible lam rho) :
    lam ⊓ rho ∈ downDualSet lam rho 0 := by
  rw [mem_downDualSet, ← and_assoc, interlaced_and_vstrip_down_iff]
  refine ⟨fun i ↦ ?_, by omega⟩
  rw [rowLen_inf]; have := h i
  exact ⟨max_le (le_min (lam.rowLen_anti i (i + 1) (by omega)) this.1) (by omega), le_rfl⟩

theorem sup_mem_upDualSet_zero {lam rho : YoungDiagram} (h : DualCompatible lam rho) :
    lam ⊔ rho ∈ upDualSet lam rho 0 := by
  rw [mem_upDualSet, ← and_assoc, vstrip_and_interlaced_up_iff]
  refine ⟨fun i ↦ ?_, by omega⟩
  rw [rowLen_sup]; refine ⟨le_rfl, ?_, fun r' hr' ↦ ?_⟩
  · have := h i; omega
  · rw [hr']; have := h r'; have := rho.rowLen_anti r' (r' + 1) (by omega); omega

@[simp, grind =] theorem downDualSet_zero_nonempty_iff {lam rho : YoungDiagram} :
    (downDualSet lam rho 0).Nonempty ↔ DualCompatible lam rho := by
  refine ⟨fun ⟨μ, hμ⟩ ↦ ?_, fun h ↦ ⟨lam ⊓ rho, inf_mem_downDualSet_zero h⟩⟩
  by_contra hnc; simp [downDualSet_eq_empty_of_not_dualCompatible hnc 0] at hμ

/-- Active row indices of dual removable corners for `(lam, rho)`. -/
def dualRemRows (lam rho : YoungDiagram) : Finset ℕ :=
  (Finset.range ((lam ⊓ rho).colLen 0)).filter fun i ↦
    rho.rowLen i ≤ lam.rowLen i ∧ lam.rowLen (i + 1) < rho.rowLen i
theorem dualRemRows_def (lam rho : YoungDiagram) : dualRemRows lam rho =
    (Finset.range ((lam ⊓ rho).colLen 0)).filter fun i ↦
      rho.rowLen i ≤ lam.rowLen i ∧ lam.rowLen (i + 1) < rho.rowLen i := by rfl

@[simp, grind =] theorem mem_dualRemRows {lam rho : YoungDiagram} {i : ℕ} :
    i ∈ dualRemRows lam rho ↔
      rho.rowLen i ≤ lam.rowLen i ∧ lam.rowLen (i + 1) < rho.rowLen i := by
  rw [dualRemRows_def, Finset.mem_filter, Finset.mem_range]; refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  by_contra hge; have := YoungDiagram.rowLen_eq_zero_of_colLen_le (not_lt.mp hge)
  rw [rowLen_inf] at this; omega

/-- Active row indices of dual addable corners for `(lam, rho)`. -/
def dualAddRows (lam rho : YoungDiagram) : Finset ℕ :=
  (Finset.range (max (lam.colLen 0) (rho.colLen 0) + 1)).filter fun i ↦
    rho.rowLen i ≤ lam.rowLen i ∧
      (match i with | 0 => True | r' + 1 => lam.rowLen i < rho.rowLen r' : Bool)
theorem dualAddRows_def (lam rho : YoungDiagram) : dualAddRows lam rho =
    (Finset.range (max (lam.colLen 0) (rho.colLen 0) + 1)).filter fun i ↦ rho.rowLen i ≤
      lam.rowLen i ∧ (match i with | 0 => True | r' + 1 => lam.rowLen i < rho.rowLen r' : Bool) :=
  by rfl

@[simp, grind =] theorem mem_dualAddRows {lam rho : YoungDiagram} {i : ℕ} :
    i ∈ dualAddRows lam rho ↔
      rho.rowLen i ≤ lam.rowLen i ∧ ∀ r', i = r' + 1 → lam.rowLen i < rho.rowLen r' := by
  rw [dualAddRows_def, Finset.mem_filter, Finset.mem_range]; rcases i with _ | r'
  · simp
  · simp only [Nat.succ_inj, decide_eq_true_eq]
    refine ⟨fun h ↦ ⟨h.2.1, fun r'' hr'' ↦ hr'' ▸ h.2.2⟩, fun ⟨hle, hlt⟩ ↦ ⟨?_, hle, hlt r' rfl⟩⟩
    by_contra hge
    have h1 := YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega : rho.colLen 0 ≤ r')
    have := hlt r' rfl; omega

private theorem notMem_dualAddRows_succ {lam rho : YoungDiagram}
    {r' : ℕ} (hr : r' + 1 ∉ dualAddRows lam rho) (hle : rho.rowLen (r' + 1) ≤ lam.rowLen (r' + 1)) :
    rho.rowLen r' ≤ lam.rowLen (r' + 1) := by
  by_contra hlt; rw [not_le] at hlt
  exact hr (mem_dualAddRows.mpr ⟨hle, fun r'' heq ↦ by rw [show r'' = r' by omega]; exact hlt⟩)

private theorem sum_ind_dualAdd_telescoping {lam rho : YoungDiagram}
    (h : DualCompatible lam rho) (N : ℕ) :
    (∑ i ∈ Finset.range N,
      if rho.rowLen (i + 1) ≤ lam.rowLen (i + 1) ∧ lam.rowLen (i + 1) < rho.rowLen i
      then 1 else 0) + (if rho.rowLen 0 ≤ lam.rowLen 0 then 1 else 0) =
    (∑ i ∈ Finset.range N,
      if rho.rowLen i ≤ lam.rowLen i ∧ lam.rowLen (i + 1) < rho.rowLen i
      then 1 else 0) + (if rho.rowLen N ≤ lam.rowLen N then 1 else 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hN := h N; have hN1 := h (N + 1)
    have hlam := lam.rowLen_anti N (N + 1) (by omega)
    have hrho := rho.rowLen_anti N (N + 1) (by omega)
    by_cases h1 : rho.rowLen N ≤ lam.rowLen N <;>
      by_cases h2 : lam.rowLen (N + 1) < rho.rowLen N <;>
      by_cases h3 : rho.rowLen (N + 1) ≤ lam.rowLen (N + 1) <;> simp [h1, h2, h3] at ih ⊢ <;> omega

/-- Under `DualCompatible lam rho`, `dualAddRows` has cardinality `d* + 1`. -/
theorem card_dualAddRows {lam rho : YoungDiagram} (h : DualCompatible lam rho) :
    (dualAddRows lam rho).card = (dualRemRows lam rho).card + 1 := by
  set N := max (lam.colLen 0) (rho.colLen 0)
  have htel := sum_ind_dualAdd_telescoping h N
  have hPN : rho.rowLen N ≤ lam.rowLen N := by
    rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (le_max_right _ _)]; exact Nat.zero_le _
  have hrem : (dualRemRows lam rho).card = ∑ i ∈ Finset.range N,
      if rho.rowLen i ≤ lam.rowLen i ∧ lam.rowLen (i + 1) < rho.rowLen i then 1 else 0 := by
    rw [dualRemRows_def, Finset.card_filter]
    refine Finset.sum_subset (fun r hr ↦ Finset.mem_range.mpr ?_) fun r _ hnot ↦ ?_
    · rw [Finset.mem_range] at hr
      have hc1 := YoungDiagram.colLen_le_of_le (inf_le_left (a := lam) (b := rho)) 0
      exact lt_of_lt_of_le hr (le_trans hc1 (le_max_left _ _))
    · rw [Finset.mem_range, not_lt] at hnot
      have hz := YoungDiagram.rowLen_eq_zero_of_colLen_le hnot
      rw [rowLen_inf] at hz; simp only [ite_eq_right_iff]; omega
  have hadd : (dualAddRows lam rho).card = (if rho.rowLen 0 ≤ lam.rowLen 0 then 1 else 0) +
      ∑ i ∈ Finset.range N, if rho.rowLen (i + 1) ≤ lam.rowLen (i + 1) ∧
        lam.rowLen (i + 1) < rho.rowLen i then 1 else 0 := by
    rw [dualAddRows_def, Finset.card_filter, Finset.sum_range_succ']
    simp only [decide_eq_true_eq, and_true, add_comm]; rfl
  have hPN1 : (if rho.rowLen N ≤ lam.rowLen N then 1 else 0) = 1 :=
    ite_eq_left_iff.mpr fun hn ↦ (hn hPN).elim
  rw [hrem, hadd]; omega

/-- Order-preserving row index of the `t`-th dual removable corner position. -/
def dualRemRowAt (lam rho : YoungDiagram) : Fin (dualRemRows lam rho).card ↪o ℕ :=
  (dualRemRows lam rho).orderEmbOfFin rfl
theorem dualRemRowAt_def (lam rho : YoungDiagram) :
    dualRemRowAt lam rho = (dualRemRows lam rho).orderEmbOfFin rfl := by rfl

/-- Order-preserving row index of the `s`-th dual addable corner position. -/
def dualAddRowAt (lam rho : YoungDiagram) : Fin (dualAddRows lam rho).card ↪o ℕ :=
  (dualAddRows lam rho).orderEmbOfFin rfl
theorem dualAddRowAt_def (lam rho : YoungDiagram) :
    dualAddRowAt lam rho = (dualAddRows lam rho).orderEmbOfFin rfl := by rfl

private theorem exists_dualRemRowAt {lam rho : YoungDiagram} {r : ℕ}
    (hr : r ∈ dualRemRows lam rho) : ∃ t, dualRemRowAt lam rho t = r :=
  let ⟨t, ht⟩ := ((dualRemRows lam rho).orderIsoOfFin rfl).surjective ⟨r, hr⟩
  ⟨t, congrArg Subtype.val ht⟩

private theorem exists_dualAddRowAt {lam rho : YoungDiagram} {r : ℕ}
    (hr : r ∈ dualAddRows lam rho) : ∃ s, dualAddRowAt lam rho s = r :=
  let ⟨s, hs⟩ := ((dualAddRows lam rho).orderIsoOfFin rfl).surjective ⟨r, hr⟩
  ⟨s, congrArg Subtype.val hs⟩

private def finsetDelta {d : ℕ} (rowAt : Fin d ↪o ℕ) (R : Finset (Fin d)) (r : ℕ) : ℕ :=
  ∑ t : Fin d, if rowAt t = r then if t ∈ R then 1 else 0 else 0

private theorem finsetDelta_rowAt {d : ℕ} (rowAt : Fin d ↪o ℕ) (R : Finset (Fin d))
    (t : Fin d) : finsetDelta rowAt R (rowAt t) = if t ∈ R then 1 else 0 := by
  rw [finsetDelta, Finset.sum_eq_single t (fun b _ hb ↦ ite_eq_right_iff.mpr fun h ↦
    (hb (rowAt.injective h)).elim) (fun ht ↦ (ht (Finset.mem_univ t)).elim)]; simp

private theorem finsetDelta_of_notMem {S : Finset ℕ} (R : Finset (Fin S.card)) {r : ℕ}
    (hr : r ∉ S) : finsetDelta (S.orderEmbOfFin rfl) R r = 0 :=
  Finset.sum_eq_zero fun t _ ↦ ite_eq_right_iff.mpr fun h ↦
    (hr (h ▸ Finset.orderEmbOfFin_mem S rfl t)).elim

private theorem finsetDelta_le_one {d : ℕ} (rowAt : Fin d ↪o ℕ) (R : Finset (Fin d)) (r : ℕ) :
    finsetDelta rowAt R r ≤ 1 := by
  by_cases hx : ∃ t, rowAt t = r
  · obtain ⟨t, rfl⟩ := hx; rw [finsetDelta_rowAt]; split_ifs <;> omega
  · rw [finsetDelta, Finset.sum_eq_zero fun t _ ↦ ite_eq_right_iff.mpr fun h ↦
      (hx ⟨t, h⟩).elim]; omega

private theorem sum_finsetDelta {S : Finset ℕ} (R : Finset (Fin S.card))
    {N : ℕ} (hS : ∀ r ∈ S, r < N) :
    ∑ r ∈ Finset.range N, finsetDelta (S.orderEmbOfFin rfl) R r = R.card := by
  simp only [finsetDelta]; rw [Finset.sum_comm]
  have heq : ∀ t : Fin S.card, (∑ r ∈ Finset.range N,
      if S.orderEmbOfFin rfl t = r then if t ∈ R then 1 else 0 else 0) =
      if t ∈ R then 1 else 0 := fun t ↦ by
    have hm := Finset.mem_range.mpr (hS _ (Finset.orderEmbOfFin_mem S rfl t))
    rw [Finset.sum_eq_single (S.orderEmbOfFin rfl t) (fun r _ hr ↦ ite_eq_right_iff.mpr fun h ↦
      (hr h.symm).elim) (fun hn ↦ (hn hm).elim)]; simp
  simp_rw [heq, Finset.sum_ite_mem, Finset.univ_inter, Finset.card_eq_sum_ones]

private theorem card_sdiff_dualDown {lam rho μ : YoungDiagram}
    (h1 : lam.InterlacedBy μ) (h2 : rho.IsVerticalStrip μ) (h : DualCompatible lam rho) :
    ((lam ⊓ rho).card - μ.card) =
      (Finset.univ.filter fun t : Fin (dualRemRows lam rho).card ↦
        μ.rowLen (dualRemRowAt lam rho t) < (lam ⊓ rho).rowLen (dualRemRowAt lam rho t)).card := by
  have hb := interlaced_and_vstrip_down_iff.mp ⟨h1, h2⟩
  have hcol := YoungDiagram.colLen_le_of_le (le_inf h1.le h2.le) 0
  have hsub_sum : ∑ r ∈ Finset.range ((lam ⊓ rho).colLen 0), ((lam ⊓ rho).rowLen r - μ.rowLen r) =
      (lam ⊓ rho).card - μ.card := by
    rw [YoungDiagram.card_eq_sum_range_rowLen (lam ⊓ rho) le_rfl,
      YoungDiagram.card_eq_sum_range_rowLen μ hcol,
      ← sum_sub_of_le _ fun r _ ↦ (hb r).2.trans (by rw [rowLen_inf])]
  rw [← hsub_sum, Finset.card_eq_sum_ones, Finset.sum_filter]
  trans ∑ r ∈ dualRemRows lam rho, ((lam ⊓ rho).rowLen r - μ.rowLen r)
  · symm; rw [dualRemRows_def]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnot ↦ ?_
    rw [Finset.mem_filter] at hnot; have := not_and.mp hnot hr
    have := hb r; have := h r; rw [rowLen_inf] at *; omega
  · refine Finset.sum_bij (fun r hr ↦ Classical.choose (exists_dualRemRowAt hr))
      (fun _ _ ↦ Finset.mem_univ _) (fun r₁ hr₁ r₂ hr₂ heq ↦ by
        rw [← Classical.choose_spec (exists_dualRemRowAt hr₁),
          ← Classical.choose_spec (exists_dualRemRowAt hr₂), heq]) (fun t _ ↦ by
        have hm := Finset.orderEmbOfFin_mem (dualRemRows lam rho) rfl t
        rw [← dualRemRowAt_def] at hm
        exact ⟨dualRemRowAt lam rho t, hm,
          (dualRemRowAt lam rho).injective (Classical.choose_spec (exists_dualRemRowAt hm))⟩)
      fun r hr ↦ by
        have hrt := Classical.choose_spec (exists_dualRemRowAt hr)
        rw [dualRemRows_def, Finset.mem_filter] at hr
        have hbr := hb r; rw [hrt, rowLen_inf] at *; split_ifs <;> omega

private def dualDownOfSet (lam rho : YoungDiagram)
    (R : Finset (Fin (dualRemRows lam rho).card)) : YoungDiagram :=
  ofRowLensNat ((lam ⊓ rho).colLen 0)
    (fun r ↦ (lam ⊓ rho).rowLen r - finsetDelta (dualRemRowAt lam rho) R r)
    (fun r hr ↦ by simp [YoungDiagram.rowLen_eq_zero_of_colLen_le hr])
    (antitone_nat_of_succ_le fun r ↦ by
      have hanti := (lam ⊓ rho).rowLen_anti r (r + 1) (by omega)
      by_cases hr : r ∈ dualRemRows lam rho
      · have hd0 := finsetDelta_le_one (dualRemRowAt lam rho) R r; rw [mem_dualRemRows] at hr
        have hlt : (lam ⊓ rho).rowLen (r + 1) < (lam ⊓ rho).rowLen r := by
          have := lam.rowLen_anti r (r + 1) (by omega); rw [rowLen_inf, rowLen_inf]; omega
        omega
      · rw [dualRemRowAt_def, finsetDelta_of_notMem R hr, Nat.sub_zero]; omega)

private theorem dualDownOfSet_mem_and_card {lam rho : YoungDiagram} (h : DualCompatible lam rho)
    (R : Finset (Fin (dualRemRows lam rho).card)) :
    lam.InterlacedBy (dualDownOfSet lam rho R) ∧ rho.IsVerticalStrip (dualDownOfSet lam rho R) ∧
      (dualDownOfSet lam rho R).card + R.card = (lam ⊓ rho).card := by
  have hrow : ∀ r, (dualDownOfSet lam rho R).rowLen r =
      (lam ⊓ rho).rowLen r - finsetDelta (dualRemRowAt lam rho) R r := rowLen_ofRowLensNat _ _ _ _
  have hb : lam.InterlacedBy (dualDownOfSet lam rho R) ∧
      rho.IsVerticalStrip (dualDownOfSet lam rho R) := by
    rw [interlaced_and_vstrip_down_iff]; intro r; rw [hrow r]
    have := h r; have := lam.rowLen_anti r (r + 1) (by omega)
    by_cases hr : r ∈ dualRemRows lam rho
    · obtain ⟨t, rfl⟩ := exists_dualRemRowAt hr
      rw [mem_dualRemRows] at hr; rw [rowLen_inf, finsetDelta_rowAt]; split_ifs <;> omega
    · rw [dualRemRowAt_def, finsetDelta_of_notMem R hr, Nat.sub_zero, rowLen_inf]
      rw [mem_dualRemRows] at hr; omega
  have hsub := le_inf hb.1.le hb.2.le
  have hle : (dualDownOfSet lam rho R).card ≤ (lam ⊓ rho).card :=
    Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hsub)
  have hd : (lam ⊓ rho).card - (dualDownOfSet lam rho R).card = R.card := by
    rw [YoungDiagram.card_eq_sum_range_rowLen (lam ⊓ rho) le_rfl,
      YoungDiagram.card_eq_sum_range_rowLen _ (YoungDiagram.colLen_le_of_le hsub 0),
      ← sum_sub_of_le _ fun r _ ↦ by rw [hrow r]; exact Nat.sub_le _ _]
    have heq : ∑ r ∈ Finset.range ((lam ⊓ rho).colLen 0),
        ((lam ⊓ rho).rowLen r - (dualDownOfSet lam rho R).rowLen r) =
        ∑ r ∈ Finset.range ((lam ⊓ rho).colLen 0), finsetDelta (dualRemRowAt lam rho) R r := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [hrow r]
      have hd := finsetDelta_le_one (dualRemRowAt lam rho) R r
      by_cases hr : r ∈ dualRemRows lam rho
      · rw [mem_dualRemRows] at hr; rw [rowLen_inf]; omega
      · rw [dualRemRowAt_def, finsetDelta_of_notMem R hr]; omega
    rw [heq, dualRemRowAt_def]; exact sum_finsetDelta R fun r hr ↦ by
      rw [dualRemRows_def, Finset.mem_filter, Finset.mem_range] at hr; exact hr.1
  exact ⟨hb.1, hb.2, by omega⟩

private def dualDownToSet (lam rho μ : YoungDiagram) :
    Finset (Fin (dualRemRows lam rho).card) :=
  Finset.univ.filter fun t ↦
    μ.rowLen (dualRemRowAt lam rho t) < (lam ⊓ rho).rowLen (dualRemRowAt lam rho t)

/-- Canonical bijection between `downDualSet lam rho j` and `j`-subsets of `Fin d*`. -/
noncomputable def downDualSetEquiv {lam rho : YoungDiagram} (h : DualCompatible lam rho) (j : ℕ) :
    {μ // μ ∈ downDualSet lam rho j} ≃
      {R : Finset (Fin (dualRemRows lam rho).card) // R.card = j} where
  toFun := fun μ ↦ ⟨dualDownToSet lam rho μ.1, by
    obtain ⟨h1, h2, hc⟩ := mem_downDualSet.mp μ.2
    have hle : μ.1.card ≤ (lam ⊓ rho).card :=
      Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr (le_inf h1.le h2.le))
    rw [dualDownToSet, ← card_sdiff_dualDown h1 h2 h]; omega⟩
  invFun := fun R ↦ ⟨dualDownOfSet lam rho R.1, by
    have hm := dualDownOfSet_mem_and_card h R.1; have hR := R.2
    exact mem_downDualSet.mpr ⟨hm.1, hm.2.1, by omega⟩⟩
  left_inv := fun μ ↦ Subtype.ext <| YoungDiagram.rowLen_injective <| funext fun r ↦ by
    obtain ⟨h1, h2, _⟩ := mem_downDualSet.mp μ.2
    have hb := interlaced_and_vstrip_down_iff.mp ⟨h1, h2⟩ r
    simp only [dualDownOfSet, rowLen_ofRowLensNat]
    by_cases hr : r ∈ dualRemRows lam rho
    · obtain ⟨t, rfl⟩ := exists_dualRemRowAt hr; rw [finsetDelta_rowAt, mem_dualRemRows] at *
      simp only [dualDownToSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [rowLen_inf] at *; split_ifs <;> omega
    · rw [dualRemRowAt_def, finsetDelta_of_notMem _ hr, Nat.sub_zero]
      rw [mem_dualRemRows] at hr; rw [rowLen_inf] at *; have := h r; omega
  right_inv := fun R ↦ Subtype.ext <| by
    ext t; simp only [dualDownToSet, Finset.mem_filter, Finset.mem_univ, true_and, dualDownOfSet,
      rowLen_ofRowLensNat, finsetDelta_rowAt]
    have hm := Finset.orderEmbOfFin_mem (dualRemRows lam rho) rfl t
    rw [← dualRemRowAt_def, mem_dualRemRows] at hm
    rw [rowLen_inf, min_eq_right hm.1]; by_cases ht : t ∈ R.1 <;> simp [ht]; omega

/-- Canonical bijection between `downDualSetPair lam rho k` and
`{R // R.card = k ∨ R.card + 1 = k}`. -/
noncomputable def downDualSetPairEquiv {lam rho : YoungDiagram} (h : DualCompatible lam rho)
    (k : ℕ) :
    {μ // μ ∈ downDualSetPair lam rho k} ≃
      {R : Finset (Fin (dualRemRows lam rho).card) // R.card = k ∨ R.card + 1 = k} where
  toFun := fun μ ↦ ⟨dualDownToSet lam rho μ.1, by
    rcases mem_downDualSetPair.mp μ.2 with hm | ⟨hk, hm⟩
    · exact Or.inl (downDualSetEquiv h k ⟨μ.1, hm⟩).2
    · have hcard := (downDualSetEquiv h (k - 1) ⟨μ.1, hm⟩).2
      change (dualDownToSet lam rho μ.1).card = k - 1 at hcard
      exact Or.inr (by rw [hcard]; omega)⟩
  invFun := fun R ↦ ⟨dualDownOfSet lam rho R.1, by
    have hm := dualDownOfSet_mem_and_card h R.1
    exact mem_downDualSetPair_iff_card.mpr ⟨hm.1, hm.2.1, by rcases R.2 with h1 | h2 <;> omega⟩⟩
  left_inv := fun μ ↦ Subtype.ext <| by
    have hl := fun j (hm : μ.1 ∈ downDualSet lam rho j) ↦
      congrArg Subtype.val ((downDualSetEquiv h j).left_inv ⟨μ.1, hm⟩)
    dsimp only [downDualSetEquiv] at hl
    rcases mem_downDualSetPair.mp μ.2 with hm | ⟨_, hm⟩; exacts [hl k hm, hl (k - 1) hm]
  right_inv := fun R ↦ Subtype.ext <| by
    have hr := fun j (hR : R.1.card = j) ↦
      congrArg Subtype.val ((downDualSetEquiv h j).right_inv ⟨R.1, hR⟩)
    dsimp only [downDualSetEquiv] at hr
    rcases R.2 with h1 | h2; exacts [hr k h1, hr (k - 1) (by omega)]

private theorem card_sdiff_dualUp {lam rho ν : YoungDiagram}
    (h1 : ν.IsVerticalStrip lam) (h2 : ν.InterlacedBy rho) (h : DualCompatible lam rho) :
    (ν.card - (lam ⊔ rho).card) =
      (Finset.univ.filter fun s : Fin (dualAddRows lam rho).card ↦
        (lam ⊔ rho).rowLen (dualAddRowAt lam rho s) < ν.rowLen (dualAddRowAt lam rho s)).card := by
  have hb := vstrip_and_interlaced_up_iff.mp ⟨h1, h2⟩
  let N := max (ν.colLen 0) (max (lam.colLen 0) (rho.colLen 0) + 1)
  have hcol_sup : (lam ⊔ rho).colLen 0 ≤ N := by
    have := YoungDiagram.colLen_le_of_le (sup_le h1.le h2.le) 0; omega
  have hsub_sum : ∑ r ∈ Finset.range N, (ν.rowLen r - (lam ⊔ rho).rowLen r) =
      ν.card - (lam ⊔ rho).card := by
    rw [YoungDiagram.card_eq_sum_range_rowLen ν (by omega : ν.colLen 0 ≤ N),
      YoungDiagram.card_eq_sum_range_rowLen (lam ⊔ rho) hcol_sup,
      ← sum_sub_of_le _ fun r _ ↦ by rw [rowLen_sup]; exact (hb r).1]
  rw [← hsub_sum, Finset.card_eq_sum_ones, Finset.sum_filter]
  trans ∑ r ∈ dualAddRows lam rho, (ν.rowLen r - (lam ⊔ rho).rowLen r)
  · symm; refine Finset.sum_subset (fun r hr ↦ Finset.mem_range.mpr ?_) (fun r _ hnot ↦ ?_)
    · rw [dualAddRows_def, Finset.mem_filter, Finset.mem_range] at hr; omega
    · rcases r with _ | r'
      · have hbr := hb 0; rw [mem_dualAddRows] at hnot; rw [rowLen_sup] at *; simp at hnot; omega
      · have hbr := hb (r' + 1); have := h r'
        have := lam.rowLen_anti r' (r' + 1) (by omega)
        have := rho.rowLen_anti r' (r' + 1) (by omega); rw [rowLen_sup] at *
        by_cases hle : rho.rowLen (r' + 1) ≤ lam.rowLen (r' + 1)
        · have := notMem_dualAddRows_succ hnot hle; have := hbr.2.2 r' rfl; omega
        · omega
  · refine Finset.sum_bij (fun r hr ↦ Classical.choose (exists_dualAddRowAt hr))
      (fun _ _ ↦ Finset.mem_univ _) (fun r₁ hr₁ r₂ hr₂ heq ↦ by
        rw [← Classical.choose_spec (exists_dualAddRowAt hr₁),
          ← Classical.choose_spec (exists_dualAddRowAt hr₂), heq]) (fun s _ ↦ by
        have hm := Finset.orderEmbOfFin_mem (dualAddRows lam rho) rfl s
        rw [← dualAddRowAt_def] at hm
        exact ⟨dualAddRowAt lam rho s, hm,
          (dualAddRowAt lam rho).injective (Classical.choose_spec (exists_dualAddRowAt hm))⟩)
      fun r hr ↦ by
        have hrt := Classical.choose_spec (exists_dualAddRowAt hr)
        rw [mem_dualAddRows] at hr; have hbr := hb r; rw [hrt, rowLen_sup] at *; split_ifs <;> omega

private def dualUpOfSet (lam rho : YoungDiagram)
    (S : Finset (Fin (dualAddRows lam rho).card)) : YoungDiagram :=
  ofRowLensNat (max (lam.colLen 0) (rho.colLen 0) + 1)
    (fun r ↦ (lam ⊔ rho).rowLen r + finsetDelta (dualAddRowAt lam rho) S r)
    (fun r hr ↦ by
      rcases r with _ | r'; · omega
      have hs0 : (lam ⊔ rho).rowLen (r' + 1) = 0 := by
        rw [rowLen_sup, YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega),
          YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)]; simp
      have hnot : r' + 1 ∉ dualAddRows lam rho := fun hmem ↦ by
        rw [dualAddRows_def, Finset.mem_filter, Finset.mem_range] at hmem; omega
      rw [hs0, dualAddRowAt_def, finsetDelta_of_notMem S hnot])
    (antitone_nat_of_succ_le fun r ↦ by
      have hlam := lam.rowLen_anti r (r + 1) (by omega)
      have hrho := rho.rowLen_anti r (r + 1) (by omega)
      have hd0 := finsetDelta_le_one (dualAddRowAt lam rho) S r
      by_cases hr1 : r + 1 ∈ dualAddRows lam rho
      · obtain ⟨s, hs⟩ := exists_dualAddRowAt hr1
        have hfd : finsetDelta (dualAddRowAt lam rho) S (r + 1) = if s ∈ S then 1 else 0 :=
          hs ▸ finsetDelta_rowAt _ _ _
        rw [mem_dualAddRows] at hr1; rw [rowLen_sup, rowLen_sup, hfd]
        have := hr1.2 r rfl; split_ifs <;> omega
      · rw [dualAddRowAt_def, finsetDelta_of_notMem S hr1, add_zero, rowLen_sup, rowLen_sup]
        by_cases hrl : rho.rowLen (r + 1) ≤ lam.rowLen (r + 1)
        · have := notMem_dualAddRows_succ hr1 hrl; omega
        · omega)

/-- Canonical bijection between `upDualSet lam rho k` and `k`-subsets of `Fin (d* + 1)`. -/
noncomputable def upDualSetEquiv {lam rho : YoungDiagram} (h : DualCompatible lam rho) (k : ℕ) :
    {ν // ν ∈ upDualSet lam rho k} ≃
      {S : Finset (Fin ((dualRemRows lam rho).card + 1)) // S.card = k} :=
  let eFin := finCongr (card_dualAddRows h)
  let toSet (ν : YoungDiagram) : Finset (Fin (dualAddRows lam rho).card) :=
    Finset.univ.filter fun s ↦
      (lam ⊔ rho).rowLen (dualAddRowAt lam rho s) < ν.rowLen (dualAddRowAt lam rho s)
  let eBase : {ν // ν ∈ upDualSet lam rho k} ≃
      {S : Finset (Fin (dualAddRows lam rho).card) // S.card = k} :=
    { toFun := fun ν ↦ ⟨toSet ν.1, by
        obtain ⟨h1, h2, hc⟩ := mem_upDualSet.mp ν.2; rw [← card_sdiff_dualUp h1 h2 h, hc]; omega⟩
      invFun := fun S ↦ ⟨dualUpOfSet lam rho S.1, by
        have hrow : ∀ r, (dualUpOfSet lam rho S.1).rowLen r =
            (lam ⊔ rho).rowLen r + finsetDelta (dualAddRowAt lam rho) S.1 r :=
          rowLen_ofRowLensNat _ _ _ _
        have hb : (dualUpOfSet lam rho S.1).IsVerticalStrip lam ∧
            (dualUpOfSet lam rho S.1).InterlacedBy rho := by
          rw [vstrip_and_interlaced_up_iff]; intro r; rw [hrow r]
          have hd := finsetDelta_le_one (dualAddRowAt lam rho) S.1 r
          refine ⟨by rw [rowLen_sup]; omega, ?_, fun r' hr' ↦ ?_⟩
          · by_cases hr : r ∈ dualAddRows lam rho
            · obtain ⟨s, rfl⟩ := exists_dualAddRowAt hr
              rw [mem_dualAddRows] at hr; rw [rowLen_sup, finsetDelta_rowAt]; split_ifs <;> omega
            · rw [dualAddRowAt_def, finsetDelta_of_notMem S.1 hr, add_zero, rowLen_sup]
              have := h r; omega
          · subst hr'; by_cases hr : r' + 1 ∈ dualAddRows lam rho
            · obtain ⟨s, hs⟩ := exists_dualAddRowAt hr
              have hfd : finsetDelta (dualAddRowAt lam rho) S.1 (r' + 1) =
                  if s ∈ S.1 then 1 else 0 := hs ▸ finsetDelta_rowAt _ _ _
              rw [mem_dualAddRows] at hr; rw [rowLen_sup, hfd]
              have := hr.2 r' rfl; have := h r'; split_ifs <;> omega
            · rw [dualAddRowAt_def, finsetDelta_of_notMem S.1 hr, add_zero, rowLen_sup]
              have := h r'; have := lam.rowLen_anti r' (r' + 1) (by omega)
              have := rho.rowLen_anti r' (r' + 1) (by omega)
              by_cases hle : rho.rowLen (r' + 1) ≤ lam.rowLen (r' + 1)
              · have := notMem_dualAddRows_succ hr hle; omega
              · omega
        have hle : (lam ⊔ rho).card ≤ (dualUpOfSet lam rho S.1).card :=
          Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr (sup_le hb.1.le hb.2.le))
        have hcol0 : (dualUpOfSet lam rho S.1).colLen 0 ≤ max (lam.colLen 0) (rho.colLen 0) + 1 :=
          by dsimp only [dualUpOfSet]; exact colLen_zero_ofRowLensNat_le _ _ _ _
        have hcol1 : (lam ⊔ rho).colLen 0 ≤ max (lam.colLen 0) (rho.colLen 0) + 1 := by
          rw [colLen_sup]; omega
        have hs : (dualUpOfSet lam rho S.1).card - (lam ⊔ rho).card = S.1.card := by
          rw [YoungDiagram.card_eq_sum_range_rowLen _ hcol0,
            YoungDiagram.card_eq_sum_range_rowLen (lam ⊔ rho) hcol1,
            ← sum_sub_of_le _ fun r _ ↦ by rw [hrow r]; exact Nat.le_add_right _ _]
          simp_rw [hrow, Nat.add_sub_cancel_left]; rw [dualAddRowAt_def]
          exact sum_finsetDelta S.1 fun r hr ↦ by
            rw [dualAddRows_def, Finset.mem_filter, Finset.mem_range] at hr; exact hr.1
        have hS := S.2; exact mem_upDualSet.mpr ⟨hb.1, hb.2, by omega⟩⟩
      left_inv := fun ν ↦ Subtype.ext <| YoungDiagram.rowLen_injective <| funext fun r ↦ by
        obtain ⟨h1, h2, _⟩ := mem_upDualSet.mp ν.2
        have hb := vstrip_and_interlaced_up_iff.mp ⟨h1, h2⟩ r
        simp only [dualUpOfSet, rowLen_ofRowLensNat]
        by_cases hr : r ∈ dualAddRows lam rho
        · obtain ⟨s, rfl⟩ := exists_dualAddRowAt hr
          rw [finsetDelta_rowAt]; simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [mem_dualAddRows] at hr; rw [rowLen_sup] at *; split_ifs <;> omega
        · rw [dualAddRowAt_def, finsetDelta_of_notMem _ hr, add_zero]
          rcases r with _ | r'
          · have h0 : ¬ rho.rowLen 0 ≤ lam.rowLen 0 :=
              fun hle ↦ hr (mem_dualAddRows.mpr ⟨hle, fun _ he ↦ by omega⟩)
            rw [rowLen_sup] at *; omega
          · have := h r'; have := hb.2.2 r' rfl; rw [rowLen_sup] at *
            by_cases hle : rho.rowLen (r' + 1) ≤ lam.rowLen (r' + 1)
            · have := notMem_dualAddRows_succ hr hle; have := h (r' + 1); omega
            · omega
      right_inv := fun S ↦ Subtype.ext <| by
        ext s; simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and, dualUpOfSet,
          rowLen_ofRowLensNat, finsetDelta_rowAt]
        by_cases hs : s ∈ S.1 <;> simp [hs] }
  eBase.trans (Equiv.subtypeEquiv (Equiv.finsetCongr eFin) fun S ↦ by
    simp [Equiv.finsetCongr_apply])

private theorem card_filter_succ_eq_erase_zero {d : ℕ} (S : Finset (Fin (d + 1))) :
    (Finset.univ.filter fun t : Fin d ↦ t.succ ∈ S).card = (S.erase 0).card := by
  rw [← Finset.card_map (Fin.succEmb d)]; congr 1; ext x; refine Fin.cases (by simp) (by simp) x

private theorem card_filter_castSucc_eq_erase_last {d : ℕ} (S : Finset (Fin (d + 1))) :
    (Finset.univ.filter fun t : Fin d ↦ t.castSucc ∈ S).card = (S.erase (Fin.last d)).card := by
  rw [← Finset.card_map Fin.castSuccEmb]; congr 1; ext x
  refine Fin.lastCases (by simp [(Fin.castSucc_lt_last _).ne]) (fun _ ↦ by simp) x

/-- Dual row insertion bijection `F^{row*}` on `Finset (Fin d*) → Finset (Fin (d* + 1))`. -/
def dualRowInsertBij (d k : ℕ) :
    {R : Finset (Fin d) // R.card = k ∨ R.card + 1 = k} ≃
      {S : Finset (Fin (d + 1)) // S.card = k} where
  toFun R := ⟨if R.1.card = k then R.1.map (Fin.succEmb d)
      else insert 0 (R.1.map (Fin.succEmb d)), by
    split_ifs with h <;> [rw [Finset.card_map, h];
      (rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]; exact R.2.resolve_left h)]⟩
  invFun S := ⟨Finset.univ.filter fun t : Fin d ↦ t.succ ∈ S.1, by
    have hc := card_filter_succ_eq_erase_zero S.1
    by_cases h0 : (0 : Fin (d + 1)) ∈ S.1
    · have := Finset.card_pos.mpr ⟨0, h0⟩
      rw [hc, Finset.card_erase_of_mem h0]; have := S.2; exact Or.inr (by omega)
    · rw [hc, Finset.erase_eq_of_notMem h0, S.2]; exact Or.inl rfl⟩
  left_inv R := Subtype.ext <| by dsimp only; split_ifs <;> · ext t; simp
  right_inv S := Subtype.ext <| by
    have hc := card_filter_succ_eq_erase_zero S.1; dsimp only; split_ifs with h
    · have h0 : (0 : Fin (d + 1)) ∉ S.1 := fun hm ↦ by
        have := Finset.card_pos.mpr ⟨0, hm⟩; rw [hc, Finset.card_erase_of_mem hm, S.2] at h; omega
      ext x; refine Fin.cases (by simp [h0]) (fun _ ↦ by simp) x
    · have h0 : (0 : Fin (d + 1)) ∈ S.1 := by
        by_contra hn; rw [hc, Finset.erase_eq_of_notMem hn, S.2] at h; exact h rfl
      ext x; refine Fin.cases (by simp [h0]) (fun _ ↦ by simp) x

/-- Dual column insertion bijection `F^{col*}` on `Finset (Fin d*) → Finset (Fin (d* + 1))`. -/
def dualColInsertBij (d k : ℕ) :
    {R : Finset (Fin d) // R.card = k ∨ R.card + 1 = k} ≃
      {S : Finset (Fin (d + 1)) // S.card = k} where
  toFun R := ⟨if R.1.card = k then R.1.map Fin.castSuccEmb
      else insert (Fin.last d) (R.1.map Fin.castSuccEmb), by
    split_ifs with h <;> [rw [Finset.card_map, h];
      (rw [Finset.card_insert_of_notMem (by simp [(Fin.castSucc_lt_last _).ne]), Finset.card_map];
        exact R.2.resolve_left h)]⟩
  invFun S := ⟨Finset.univ.filter fun t : Fin d ↦ t.castSucc ∈ S.1, by
    have hc := card_filter_castSucc_eq_erase_last S.1
    by_cases hl : Fin.last d ∈ S.1
    · have := Finset.card_pos.mpr ⟨Fin.last d, hl⟩
      rw [hc, Finset.card_erase_of_mem hl]; have := S.2; exact Or.inr (by omega)
    · rw [hc, Finset.erase_eq_of_notMem hl, S.2]; exact Or.inl rfl⟩
  left_inv R := Subtype.ext <| by
    dsimp only; split_ifs <;> · ext t; simp [(Fin.castSucc_lt_last _).ne]
  right_inv S := Subtype.ext <| by
    have hc := card_filter_castSucc_eq_erase_last S.1; dsimp only; split_ifs with h
    · have hl : Fin.last d ∉ S.1 := fun hm ↦ by
        have := Finset.card_pos.mpr ⟨Fin.last d, hm⟩; rw [hc, Finset.card_erase_of_mem hm, S.2] at h
        omega
      ext x; refine Fin.lastCases (by simp [(Fin.castSucc_lt_last _).ne, hl]) (fun _ ↦ by simp) x
    · have hl : Fin.last d ∈ S.1 := by
        by_contra hn; rw [hc, Finset.erase_eq_of_notMem hn, S.2] at h; exact h rfl
      ext x; refine Fin.lastCases (by simp [hl]) (fun _ ↦ by simp [(Fin.castSucc_lt_last _).ne]) x

private def emptyDualRuleEquiv {lam rho : YoungDiagram} (h : ¬ DualCompatible lam rho) (k : ℕ) :
    {μ // μ ∈ downDualSetPair lam rho k} ≃ {ν // ν ∈ upDualSet lam rho k} :=
  let hd := downDualSetPair_eq_empty_of_not_dualCompatible h k
  let hu := upDualSet_eq_empty_of_not_dualCompatible h k
  { toFun := fun x ↦ False.elim (Finset.notMem_empty x.1 (hd ▸ x.2))
    invFun := fun y ↦ False.elim (Finset.notMem_empty y.1 (hu ▸ y.2))
    left_inv := fun x ↦ False.elim (Finset.notMem_empty x.1 (hd ▸ x.2))
    right_inv := fun y ↦ False.elim (Finset.notMem_empty y.1 (hu ▸ y.2)) }

/-- Local dual growth rules `F^{row*}` induced by dual row insertion. -/
noncomputable def dualRowGrowthRules : LocalDualGrowthRules where
  rule lam rho k :=
    if h : DualCompatible lam rho then
      ((downDualSetPairEquiv h k).trans (dualRowInsertBij (dualRemRows lam rho).card k)).trans
        (upDualSetEquiv h k).symm
    else emptyDualRuleEquiv h k

theorem dualRowGrowthRules_rule_apply {lam rho : YoungDiagram} (h : DualCompatible lam rho)
    (k : ℕ) (μ : {μ // μ ∈ downDualSetPair lam rho k}) :
    dualRowGrowthRules.rule lam rho k μ =
      (upDualSetEquiv h k).symm
        (dualRowInsertBij (dualRemRows lam rho).card k (downDualSetPairEquiv h k μ)) := by
  change (if h' : DualCompatible lam rho then
      ((downDualSetPairEquiv h' k).trans (dualRowInsertBij (dualRemRows lam rho).card k)).trans
        (upDualSetEquiv h' k).symm
    else emptyDualRuleEquiv h' k) μ = _
  split_ifs; rfl

private theorem upDualSetEquiv_symm_lt_iff {lam rho : YoungDiagram} (h : DualCompatible lam rho)
    (k : ℕ) (S : {S : Finset (Fin ((dualRemRows lam rho).card + 1)) // S.card = k})
    (s : Fin (dualAddRows lam rho).card) :
    (lam ⊔ rho).rowLen (dualAddRowAt lam rho s) <
        ((upDualSetEquiv h k).symm S).1.rowLen (dualAddRowAt lam rho s) ↔
      finCongr (card_dualAddRows h) s ∈ S.1 := by
  have hmem := (((upDualSetEquiv h k).apply_symm_apply S))
  have hs := Finset.ext_iff.mp (congrArg Subtype.val hmem) (finCongr (card_dualAddRows h) s)
  simpa [upDualSetEquiv] using hs

theorem lt_rowLen_dualRowGrowthRules_iff {lam rho : YoungDiagram} (h : DualCompatible lam rho)
    (k : ℕ) (μ : {μ // μ ∈ downDualSetPair lam rho k}) (s : Fin (dualAddRows lam rho).card) :
    (lam ⊔ rho).rowLen (dualAddRowAt lam rho s) <
        (dualRowGrowthRules.rule lam rho k μ).1.rowLen (dualAddRowAt lam rho s) ↔
      finCongr (card_dualAddRows h) s ∈
        (dualRowInsertBij (dualRemRows lam rho).card k (downDualSetPairEquiv h k μ)).1 := by
  rw [dualRowGrowthRules_rule_apply h]
  exact upDualSetEquiv_symm_lt_iff h k _ s

/-- Local dual growth rules `F^{col*}` induced by dual column insertion. -/
noncomputable def dualColGrowthRules : LocalDualGrowthRules where
  rule lam rho k :=
    if h : DualCompatible lam rho then
      ((downDualSetPairEquiv h k).trans (dualColInsertBij (dualRemRows lam rho).card k)).trans
        (upDualSetEquiv h k).symm
    else emptyDualRuleEquiv h k

theorem dualColGrowthRules_rule_apply {lam rho : YoungDiagram} (h : DualCompatible lam rho)
    (k : ℕ) (μ : {μ // μ ∈ downDualSetPair lam rho k}) :
    dualColGrowthRules.rule lam rho k μ =
      (upDualSetEquiv h k).symm
        (dualColInsertBij (dualRemRows lam rho).card k (downDualSetPairEquiv h k μ)) := by
  change (if h' : DualCompatible lam rho then
      ((downDualSetPairEquiv h' k).trans (dualColInsertBij (dualRemRows lam rho).card k)).trans
        (upDualSetEquiv h' k).symm
    else emptyDualRuleEquiv h' k) μ = _
  split_ifs; rfl

theorem lt_rowLen_dualColGrowthRules_iff {lam rho : YoungDiagram} (h : DualCompatible lam rho)
    (k : ℕ) (μ : {μ // μ ∈ downDualSetPair lam rho k}) (s : Fin (dualAddRows lam rho).card) :
    (lam ⊔ rho).rowLen (dualAddRowAt lam rho s) <
        (dualColGrowthRules.rule lam rho k μ).1.rowLen (dualAddRowAt lam rho s) ↔
      finCongr (card_dualAddRows h) s ∈
        (dualColInsertBij (dualRemRows lam rho).card k (downDualSetPairEquiv h k μ)).1 := by
  rw [dualColGrowthRules_rule_apply h]
  exact upDualSetEquiv_symm_lt_iff h k _ s

/-- Membership characterization for `downDualSetPairEquiv`. -/
theorem mem_downDualSetPairEquiv_iff {lam rho : YoungDiagram} (h : DualCompatible lam rho)
    (k : ℕ) (μ : {μ // μ ∈ downDualSetPair lam rho k})
    (t : Fin (dualRemRows lam rho).card) :
    t ∈ (downDualSetPairEquiv h k μ).1 ↔
      μ.1.rowLen (dualRemRowAt lam rho t) < (lam ⊓ rho).rowLen (dualRemRowAt lam rho t) := by
  simp [downDualSetPairEquiv, dualDownToSet]

/-- Membership characterization for `upDualSetEquiv`. -/
theorem mem_upDualSetEquiv_iff {lam rho : YoungDiagram} (h : DualCompatible lam rho)
    (k : ℕ) (ν : {ν // ν ∈ upDualSet lam rho k})
    (s : Fin (dualAddRows lam rho).card) :
    finCongr (card_dualAddRows h) s ∈ (upDualSetEquiv h k ν).1 ↔
      (lam ⊔ rho).rowLen (dualAddRowAt lam rho s) < ν.1.rowLen (dualAddRowAt lam rho s) := by
  simp [upDualSetEquiv]

/-- Explicit value of `dualRowInsertBij`. -/
theorem dualRowInsertBij_apply (d k : ℕ)
    (R : {R : Finset (Fin d) // R.card = k ∨ R.card + 1 = k}) :
    (dualRowInsertBij d k R).1 =
      if R.1.card = k then R.1.map (Fin.succEmb d)
      else insert 0 (R.1.map (Fin.succEmb d)) := by rfl

/-- Explicit value of `dualColInsertBij`. -/
theorem dualColInsertBij_apply (d k : ℕ)
    (R : {R : Finset (Fin d) // R.card = k ∨ R.card + 1 = k}) :
    (dualColInsertBij d k R).1 =
      if R.1.card = k then R.1.map Fin.castSuccEmb
      else insert (Fin.last d) (R.1.map Fin.castSuccEmb) := by rfl

end Papers.arxiv_2404_04014
