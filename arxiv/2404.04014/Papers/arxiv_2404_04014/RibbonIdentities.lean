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

public import Papers.arxiv_2404_04014.ColRibbons
public import Papers.arxiv_2404_04014.DualRibbons

/-!
# Identities `(5)`–`(6)`, Example 2.5, and Erratum 1 Counterexample

Bijective cardinality identities `(5)` and `(6)` for primal and dual commutation sets, concrete
verification of Example 2.5 (`F^row` and `F^col` on `lam = rho = (3, 2)`, `k = 2`), and the
Erratum 1 counterexample (`i = 1..k` instead of `i = 0..k`) for Florian Schreier-Aigner, *Growth
diagram proofs for the Littlewood identities*, `arXiv:2404.04014v1`
(`Littlewood_revisited.tex`, Section 2.2 and Example 2.5). All
declarations in this module rely only on standard Lean axioms.

## Main declarations

- Commutation identities: `card_upSet_eq_sum_card_downSet` (Equation `(5)`),
  `card_upDualSet_zero`, `card_upDualSet_succ`, `card_upDualSet_eq_card_downDualSetPair`
  (Equation `(6)`).
- Worked example and erratum witness: `example_2_5_summary`, `erratum_1_counterexample`.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2404_04014

/-! ### Identities (5)–(6), Example 2.5, and Erratum 1 Counterexample -/

/-- Equation `(5)`: `|𝒰(lam, rho, k)| = ∑_{i=0}^k |𝒟(lam, rho, i)|` via `rowGrowthRules`. -/
theorem card_upSet_eq_sum_card_downSet (lam rho : YoungDiagram) (k : ℕ) :
    (upSet lam rho k).card = ∑ i ∈ Finset.range (k + 1), (downSet lam rho i).card := by
  rw [← card_downSetUpTo, ← Fintype.card_coe, ← Fintype.card_coe]
  exact (Fintype.card_congr (rowGrowthRules.rule lam rho k)).symm

/-- Equation `(6)` base case `k = 0`: `|𝒰^*(lam, rho, 0)| = |𝒟^*(lam, rho, 0)|`. -/
theorem card_upDualSet_zero (lam rho : YoungDiagram) :
    (upDualSet lam rho 0).card = (downDualSet lam rho 0).card := by
  rw [← card_downDualSetPair_zero, ← Fintype.card_coe, ← Fintype.card_coe]
  exact (Fintype.card_congr (dualRowGrowthRules.rule lam rho 0)).symm

/-- Equation `(6)` step `k + 1`:
`|𝒰^*(lam, rho, k+1)| = |𝒟^*(lam, rho, k+1)| + |𝒟^*(lam, rho, k)|`. -/
theorem card_upDualSet_succ (lam rho : YoungDiagram) (k : ℕ) :
    (upDualSet lam rho (k + 1)).card =
      (downDualSet lam rho (k + 1)).card + (downDualSet lam rho k).card := by
  rw [← card_downDualSetPair_succ, ← Fintype.card_coe, ← Fintype.card_coe]
  exact (Fintype.card_congr (dualRowGrowthRules.rule lam rho (k + 1))).symm

/-- Equation `(6)` in unified `downDualSetPair` form. -/
theorem card_upDualSet_eq_card_downDualSetPair (lam rho : YoungDiagram) (k : ℕ) :
    (upDualSet lam rho k).card = (downDualSetPair lam rho k).card := by
  cases k with
  | zero => rw [downDualSetPair_zero]; exact card_upDualSet_zero lam rho
  | succ k => rw [card_upDualSet_succ, card_downDualSetPair_succ]

private def diag2 (a b : ℕ) (hab : b ≤ a) : YoungDiagram :=
  ofRowLensNat 2 (fun i ↦ match i with | 0 => a | 1 => b | _ + 2 => 0)
    (fun i hi ↦ by rcases i with _ | _ | i <;> [omega; omega; rfl])
    (antitone_nat_of_succ_le fun i ↦ by rcases i with _ | _ | i <;> [exact hab; simp; simp])

@[simp] private theorem rowLen_diag2 {a b : ℕ} (hab : b ≤ a) (r : ℕ) :
    (diag2 a b hab).rowLen r = match r with | 0 => a | 1 => b | _ + 2 => 0 :=
  rowLen_ofRowLensNat _ _ _ _ r

@[simp] private theorem card_diag2 {a b : ℕ} (hab : b ≤ a) : (diag2 a b hab).card = a + b := by
  have hcol : (diag2 a b hab).colLen 0 ≤ 2 := by
    rw [← not_lt, ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, rowLen_diag2]
    simp
  rw [YoungDiagram.card_eq_sum_range_rowLen _ hcol, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, rowLen_diag2, rowLen_diag2]

private theorem multiset_coe_sort_eq {α : Type*} [LinearOrder α] {l : List α}
    (hpw : l.Pairwise (· ≤ ·)) : ((↑l : Multiset α).sort (· ≤ ·)) = l :=
  (Multiset.coe_eq_coe.mp (Multiset.sort_eq (↑l : Multiset α) (· ≤ ·))).eq_of_pairwise'
    (Multiset.pairwise_sort _ _) hpw

private theorem colStepPick_eq_of {d : ℕ} {B : Multiset (Fin (d + 1))}
    {x : WithTop (Fin (d + 1))} {y : Fin (d + 1)} (hy : y ∈ B) (hl : WithTop.some y < x)
    (hm : ∀ z ∈ B, WithTop.some z < x → z ≤ y) : colStepPick B x = y := by
  rw [colStepPick_def]; refine le_antisymm ?_ ?_
  · exact Finset.sup_le fun z hz ↦ by
      have hz' := Finset.mem_filter.mp hz
      exact hm z (Multiset.mem_toFinset.mp hz'.1) hz'.2
  · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hy, hl⟩)

/-- Example 2.5 (`lam = rho = (3, 2)`, `k = 2`): `downSetUpTo` has 5 elements and `F^row`/`F^col`
values match the paper's table. -/
theorem example_2_5_summary :
    ∃ (lam μ0 μ1 μ2 μ3 μ4 : YoungDiagram),
      lam.rowLen 0 = 3 ∧ lam.rowLen 1 = 2 ∧ (∀ i ≥ 2, lam.rowLen i = 0) ∧
      μ0 = lam ∧ μ1.rowLen 0 = 2 ∧ μ1.rowLen 1 = 2 ∧ (∀ i ≥ 2, μ1.rowLen i = 0) ∧
      μ2.rowLen 0 = 3 ∧ μ2.rowLen 1 = 1 ∧ (∀ i ≥ 2, μ2.rowLen i = 0) ∧
      μ3.rowLen 0 = 2 ∧ μ3.rowLen 1 = 1 ∧ (∀ i ≥ 2, μ3.rowLen i = 0) ∧
      μ4.rowLen 0 = 3 ∧ (∀ i ≥ 1, μ4.rowLen i = 0) ∧
      PrimalCompatible lam lam ∧ (downSetUpTo lam lam 2).card = 5 ∧ (upSet lam lam 2).card = 5 ∧
      (∀ (h0 : μ0 ∈ downSetUpTo lam lam 2) (h1 : μ1 ∈ downSetUpTo lam lam 2)
         (h2 : μ2 ∈ downSetUpTo lam lam 2) (h3 : μ3 ∈ downSetUpTo lam lam 2)
         (h4 : μ4 ∈ downSetUpTo lam lam 2),
        (rowGrowthRules.rule lam lam 2 ⟨μ0, h0⟩).1.rowLen 0 = 5 ∧
        (rowGrowthRules.rule lam lam 2 ⟨μ1, h1⟩).1.rowLen 0 = 4 ∧
        (rowGrowthRules.rule lam lam 2 ⟨μ1, h1⟩).1.rowLen 1 = 3 ∧
        (rowGrowthRules.rule lam lam 2 ⟨μ2, h2⟩).1.rowLen 0 = 4 ∧
        (rowGrowthRules.rule lam lam 2 ⟨μ2, h2⟩).1.rowLen 2 = 1 ∧
        (rowGrowthRules.rule lam lam 2 ⟨μ3, h3⟩).1.rowLen 1 = 3 ∧
        (rowGrowthRules.rule lam lam 2 ⟨μ3, h3⟩).1.rowLen 2 = 1 ∧
        (rowGrowthRules.rule lam lam 2 ⟨μ4, h4⟩).1.rowLen 2 = 2 ∧
        (colGrowthRules.rule lam lam 2 ⟨μ0, h0⟩).1.rowLen 0 = 3 ∧
        (colGrowthRules.rule lam lam 2 ⟨μ0, h0⟩).1.rowLen 1 = 2 ∧
        (colGrowthRules.rule lam lam 2 ⟨μ0, h0⟩).1.rowLen 2 = 2 ∧
        (colGrowthRules.rule lam lam 2 ⟨μ1, h1⟩).1.rowLen 0 = 4 ∧
        (colGrowthRules.rule lam lam 2 ⟨μ1, h1⟩).1.rowLen 1 = 2 ∧
        (colGrowthRules.rule lam lam 2 ⟨μ1, h1⟩).1.rowLen 2 = 1 ∧
        (colGrowthRules.rule lam lam 2 ⟨μ2, h2⟩).1.rowLen 0 = 3 ∧
        (colGrowthRules.rule lam lam 2 ⟨μ2, h2⟩).1.rowLen 1 = 3 ∧
        (colGrowthRules.rule lam lam 2 ⟨μ2, h2⟩).1.rowLen 2 = 1 ∧
        (colGrowthRules.rule lam lam 2 ⟨μ3, h3⟩).1.rowLen 0 = 5 ∧
        (colGrowthRules.rule lam lam 2 ⟨μ3, h3⟩).1.rowLen 1 = 2 ∧
        (colGrowthRules.rule lam lam 2 ⟨μ3, h3⟩).1.rowLen 2 = 0 ∧
        (colGrowthRules.rule lam lam 2 ⟨μ4, h4⟩).1.rowLen 0 = 4 ∧
        (colGrowthRules.rule lam lam 2 ⟨μ4, h4⟩).1.rowLen 1 = 3 ∧
        (colGrowthRules.rule lam lam 2 ⟨μ4, h4⟩).1.rowLen 2 = 0) := by
  let lam := diag2 3 2 (by omega)
  let μ0 := diag2 3 2 (by omega)
  let μ1 := diag2 2 2 (by omega)
  let μ2 := diag2 3 1 (by omega)
  let μ3 := diag2 2 1 (by omega)
  let μ4 := diag2 3 0 (by omega)
  have hcomp : PrimalCompatible lam lam := primalCompatible_iff.mpr fun i ↦ by
    rcases i with _ | _ | i <;> simp [lam]
  have hmem : ∀ a b (hab : b ≤ a),
      diag2 a b hab ∈ downSetUpTo lam lam 2 ↔ 2 ≤ a ∧ a ≤ 3 ∧ b ≤ 2 ∧ 3 ≤ a + b := by
    intro a b hab; rw [mem_downSetUpTo_iff_card, inf_idem]
    refine ⟨fun ⟨h1, _, hc⟩ ↦ ?_, fun ⟨h1, h2, h3, h4⟩ ↦ ?_⟩
    · have ha1 := h1.rowLen_succ_le 1; have ha0 := h1.rowLen_le 0; have ha1' := h1.rowLen_le 1
      simp only [lam, rowLen_diag2] at ha1 ha0 ha1'
      have hlc : lam.card = 5 := card_diag2 (by omega : 2 ≤ 3)
      have hdc : (diag2 a b hab).card = a + b := card_diag2 hab
      change lam.card ≤ (diag2 a b hab).card + 2 at hc; omega
    · have hι : lam.InterlacedBy (diag2 a b hab) := YoungDiagram.interlacedBy_iff.mpr fun i ↦ by
        rcases i with _ | _ | i <;> simp [lam] <;> omega
      have hlc : lam.card = 5 := card_diag2 (by omega : 2 ≤ 3)
      have hdc : (diag2 a b hab).card = a + b := card_diag2 hab
      exact ⟨hι, hι, by omega⟩
  have hμ0 : μ0 ∈ downSetUpTo lam lam 2 := (hmem 3 2 _).mpr ⟨by omega, by omega, by omega, by omega⟩
  have hμ1 : μ1 ∈ downSetUpTo lam lam 2 := (hmem 2 2 _).mpr ⟨by omega, by omega, by omega, by omega⟩
  have hμ2 : μ2 ∈ downSetUpTo lam lam 2 := (hmem 3 1 _).mpr ⟨by omega, by omega, by omega, by omega⟩
  have hμ3 : μ3 ∈ downSetUpTo lam lam 2 := (hmem 2 1 _).mpr ⟨by omega, by omega, by omega, by omega⟩
  have hμ4 : μ4 ∈ downSetUpTo lam lam 2 := (hmem 3 0 _).mpr ⟨by omega, by omega, by omega, by omega⟩
  have hset : downSetUpTo lam lam 2 = {μ0, μ1, μ2, μ3, μ4} := by
    ext ν; simp only [mem_downSetUpTo_iff_card, inf_idem, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hb, _, hc⟩ ↦ ?_, fun h ↦ by
      rcases h with rfl | rfl | rfl | rfl | rfl <;>
        [have h := mem_downSetUpTo_iff_card.mp hμ0;
         have h := mem_downSetUpTo_iff_card.mp hμ1;
         have h := mem_downSetUpTo_iff_card.mp hμ2;
         have h := mem_downSetUpTo_iff_card.mp hμ3;
         have h := mem_downSetUpTo_iff_card.mp hμ4] <;>
        (simp only [inf_idem] at h; exact h)⟩
    have h0 := hb.rowLen_le 0; have h1 := hb.rowLen_le 1
    have hs0 := hb.rowLen_succ_le 0; have hanti := ν.rowLen_anti 0 1 (by omega)
    have h2 : ν.rowLen 2 = 0 := by
      have hle2 := hb.rowLen_le 2; simp only [lam, rowLen_diag2, Nat.le_zero] at hle2; exact hle2
    have hcol : ν.colLen 0 ≤ 2 := by
      rw [← not_lt, ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]; omega
    have hν_eq : ν = diag2 (ν.rowLen 0) (ν.rowLen 1) (ν.rowLen_anti 0 1 (by omega)) := by
      apply YoungDiagram.rowLen_injective; ext r
      rcases r with _ | _ | r <;> simp only [rowLen_diag2]
      exact YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
    have hcard : ν.card = ν.rowLen 0 + ν.rowLen 1 :=
      (congrArg YoungDiagram.card hν_eq).trans (card_diag2 _)
    simp [lam] at h0 h1 hs0
    have hlc : lam.card = 5 := card_diag2 (by omega : 2 ≤ 3)
    change lam.card ≤ ν.card + 2 at hc; rw [hν_eq]
    rcases (by omega : (ν.rowLen 0 = 3 ∧ ν.rowLen 1 = 2) ∨ (ν.rowLen 0 = 2 ∧ ν.rowLen 1 = 2) ∨
      (ν.rowLen 0 = 3 ∧ ν.rowLen 1 = 1) ∨ (ν.rowLen 0 = 2 ∧ ν.rowLen 1 = 1) ∨
      (ν.rowLen 0 = 3 ∧ ν.rowLen 1 = 0)) with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
      [left; (right; left); (right; right; left);
        (right; right; right; left); (right; right; right; right)] <;>
      exact YoungDiagram.rowLen_injective (funext fun r ↦ by
        rcases r with _ | _ | r <;> simp [μ0, μ1, μ2, μ3, μ4, a, b])
  have hcard5 : (downSetUpTo lam lam 2).card = 5 := by
    rw [hset]
    have hne : ∀ a₁ b₁ a₂ b₂ (ha : b₁ ≤ a₁) (hb : b₂ ≤ a₂),
        (a₁ ≠ a₂ ∨ b₁ ≠ b₂) → diag2 a₁ b₁ ha ≠ diag2 a₂ b₂ hb := fun a₁ b₁ a₂ b₂ _ _ hneq h ↦ by
      have h0 := congrArg (fun d ↦ d.rowLen 0) h; have h1 := congrArg (fun d ↦ d.rowLen 1) h
      simp at h0 h1; omega
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact hne 2 1 3 0 _ _ (Or.inl (by omega))
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne 3 1 2 1 _ _ (Or.inl (by omega)), hne 3 1 3 0 _ _ (Or.inr (by omega))⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne 2 2 3 1 _ _ (Or.inl (by omega)), hne 2 2 2 1 _ _ (Or.inr (by omega)),
        hne 2 2 3 0 _ _ (Or.inl (by omega))⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne 3 2 2 2 _ _ (Or.inl (by omega)), hne 3 2 3 1 _ _ (Or.inr (by omega)),
        hne 3 2 2 1 _ _ (Or.inl (by omega)), hne 3 2 3 0 _ _ (Or.inr (by omega))⟩
  have hup5 : (upSet lam lam 2).card = 5 := by
    rw [card_upSet_eq_sum_card_downSet, ← card_downSetUpTo, hcard5]
  have hrem : removableRows lam lam = {0, 1} := by
    ext r; rw [mem_removableRows]; rcases r with _ | _ | r <;> simp [lam]
  have hcard_rem : (removableRows lam lam).card = 2 := by rw [hrem]; decide
  have h0_mem : remRowAt lam lam ((0 : Fin 2).cast hcard_rem.symm) ∈ ({0, 1} : Finset ℕ) := by
    rw [← hrem, remRowAt_def]; exact Finset.orderEmbOfFin_mem (removableRows lam lam) rfl _
  have h1_mem : remRowAt lam lam ((1 : Fin 2).cast hcard_rem.symm) ∈ ({0, 1} : Finset ℕ) := by
    rw [← hrem, remRowAt_def]; exact Finset.orderEmbOfFin_mem (removableRows lam lam) rfl _
  have h01_lt : remRowAt lam lam ((0 : Fin 2).cast hcard_rem.symm) <
      remRowAt lam lam ((1 : Fin 2).cast hcard_rem.symm) :=
    (remRowAt lam lam).strictMono (by simp [Fin.lt_def])
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0_mem h1_mem
  have h0at : remRowAt lam lam ((0 : Fin 2).cast hcard_rem.symm) = 0 := by omega
  have h1at : remRowAt lam lam ((1 : Fin 2).cast hcard_rem.symm) = 1 := by omega
  let cap2 : Fin 2 → ℕ := fun i ↦ if i = 0 then 1 else 2
  have hcap2 : ∀ s : Fin 2, cap2 s = remRowCap lam lam (s.cast hcard_rem.symm) := fun s ↦ by
    fin_cases s <;> simp [cap2, remRowCap_apply, h0at, h1at, lam]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hpool2 : colBumpingPool cap2 2 = {(0 : Fin 3), 0, 1, 2, 2} := by
    refine Multiset.ext.mpr (Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun j ↦ Fin.cases ?_
      (fun k ↦ k.elim0) j) i))
    · rw [count_colBumpingPool_zero]; simp [Multiset.insert_eq_cons, h01, h02]
    · rw [count_colBumpingPool_succ]
      change cap2 0 = ({(0 : Fin 3), 0, 1, 2, 2} : Multiset (Fin 3)).count 1
      simp [cap2, Multiset.insert_eq_cons, h01.symm, h12]
    · change (colBumpingPool cap2 2).count (1 : Fin 2).succ =
        ({(0 : Fin 3), 0, 1, 2, 2} : Multiset (Fin 3)).count 2
      rw [count_colBumpingPool_succ]
      have hc : cap2 1 = 2 := by decide
      rw [hc]; simp [Multiset.insert_eq_cons, h02.symm, h12.symm]
  have hbump2 : ∀ (R2 B0 : Multiset (Fin 3)) (x1 x2 : WithTop (Fin 3)) (y1 y2 : Fin 3),
      colBumpingPool cap2 2 - R2 = B0 →
      R2.map WithTop.some + Multiset.replicate (2 - R2.card) (⊤ : WithTop (Fin 3)) = ↑[x1, x2] →
      [x1, x2].Pairwise (· ≤ ·) →
      y1 ∈ B0 → WithTop.some y1 < x1 → (∀ z ∈ B0, WithTop.some z < x1 → z ≤ y1) →
      y2 ∈ B0.erase y1 → WithTop.some y2 < x2 →
      (∀ z ∈ B0.erase y1, WithTop.some z < x2 → z ≤ y2) →
      colInsertMultiset cap2 2 R2 = {y1, y2} := by
    intro R2 B0 x1 x2 y1 y2 hB hxs hpw hy1 hl1 hm1 hy2 hl2 hm2
    rw [colInsertMultiset_def, hB, hxs, multiset_coe_sort_eq hpw, colBumpList_cons,
      colStepPick_eq_of hy1 hl1 hm1]; dsimp only
    rw [colBumpList_cons, colStepPick_eq_of hy2 hl2 hm2]; dsimp only
    rw [colBumpList_nil]; rfl
  have hS0 : colInsertMultiset cap2 2 0 = {(2 : Fin 3), 2} :=
    hbump2 0 {(0 : Fin 3), 0, 1, 2, 2} ⊤ ⊤ 2 2
      (by rw [hpool2]; simp) (by simp; rfl) (by decide)
      (by simp) (WithTop.coe_lt_top _) (fun z _ _ ↦ Fin.le_last z)
      (by rw [← Multiset.count_pos, Multiset.count_erase_self]
          simp [Multiset.insert_eq_cons, h02.symm, h12.symm])
      (WithTop.coe_lt_top _) (fun z _ _ ↦ Fin.le_last z)
  have hS1 : colInsertMultiset cap2 2 {(1 : Fin 3)} = {(0 : Fin 3), 2} :=
    hbump2 {(1 : Fin 3)} {(0 : Fin 3), 0, 2, 2} (WithTop.some 1) ⊤ 0 2
      (by rw [hpool2]; ext x; fin_cases x <;>
        simp [Multiset.insert_eq_cons, h01, h01.symm, h02, h02.symm, h12])
      (by simp; rfl) (by simp)
      (by simp) (WithTop.coe_lt_coe.mpr (by decide))
      (fun z hz hlt ↦ by
        fin_cases z <;> first | exact (by decide) | (exfalso; revert hz hlt; decide))
      (by rw [← Multiset.count_pos, Multiset.count_erase_of_ne h02.symm]
          simp [Multiset.insert_eq_cons, h02.symm])
      (WithTop.coe_lt_top _) (fun z _ _ ↦ Fin.le_last z)
  have hS2 : colInsertMultiset cap2 2 {(2 : Fin 3)} = {(1 : Fin 3), 2} :=
    hbump2 {(2 : Fin 3)} {(0 : Fin 3), 0, 1, 2} (WithTop.some 2) ⊤ 1 2
      (by rw [hpool2]; ext x; fin_cases x <;>
        simp [Multiset.insert_eq_cons, h01, h01.symm, h02, h02.symm, h12, h12.symm])
      (by simp; rfl) (by simp)
      (by simp) (WithTop.coe_lt_coe.mpr (by decide))
      (fun z hz hlt ↦ by
        fin_cases z <;> first | exact (by decide) |
          (exfalso; simp [Multiset.insert_eq_cons, h02.symm, h12.symm] at hz; revert hlt; decide))
      (by rw [← Multiset.count_pos, Multiset.count_erase_of_ne h12.symm]
          simp [Multiset.insert_eq_cons, h02.symm, h12.symm])
      (WithTop.coe_lt_top _) (fun z _ _ ↦ Fin.le_last z)
  have hS3 : colInsertMultiset cap2 2 {(1 : Fin 3), 2} = {(0 : Fin 3), 0} :=
    hbump2 {(1 : Fin 3), 2} {(0 : Fin 3), 0, 2} (WithTop.some 1) (WithTop.some 2) 0 0
      (by rw [hpool2]; ext x; fin_cases x <;>
        simp [Multiset.insert_eq_cons, h01, h01.symm, h02, h02.symm, h12])
      (by simp; rfl) (by decide)
      (by simp) (WithTop.coe_lt_coe.mpr (by decide))
      (fun z hz hlt ↦ by
        fin_cases z
        · exact (by decide)
        · exfalso; simp [Multiset.insert_eq_cons] at hz
        · exfalso; revert hlt; decide)
      (by rw [← Multiset.count_pos, Multiset.count_erase_self]
          simp [Multiset.insert_eq_cons, h02])
      (WithTop.coe_lt_coe.mpr (by decide))
      (fun z hz hlt ↦ by
        fin_cases z
        · exact (by decide)
        · exfalso; change (1 : Fin 3) ∈ _ at hz
          rw [Multiset.mem_erase_of_ne h01.symm] at hz
          simp [Multiset.insert_eq_cons, h01.symm, h12] at hz
        · exfalso; revert hlt; decide)
  have hS4 : colInsertMultiset cap2 2 {(2 : Fin 3), 2} = {(1 : Fin 3), 0} :=
    hbump2 {(2 : Fin 3), 2} {(0 : Fin 3), 0, 1} (WithTop.some 2) (WithTop.some 2) 1 0
      (by rw [hpool2]; ext x; fin_cases x <;>
        simp [Multiset.insert_eq_cons, h01, h01.symm, h02, h02.symm, h12, h12.symm])
      (by simp; rfl) (by decide)
      (by simp) (WithTop.coe_lt_coe.mpr (by decide))
      (fun z hz hlt ↦ by
        fin_cases z
        · exact (by decide)
        · exact (by decide)
        · exfalso; simp [Multiset.insert_eq_cons, h02.symm, h12.symm] at hz)
      (by rw [← Multiset.count_pos, Multiset.count_erase_of_ne h01]
          simp [Multiset.insert_eq_cons, h01])
      (WithTop.coe_lt_coe.mpr (by decide))
      (fun z hz hlt ↦ by
        fin_cases z
        · exact (by decide)
        · exfalso; change (1 : Fin 3) ∈ _ at hz
          rw [← Multiset.count_pos, Multiset.count_erase_self] at hz
          simp [Multiset.insert_eq_cons, h01] at hz
        · exfalso; revert hlt; decide)
  have hcol_eval : ∀ (μ : YoungDiagram) (hμ : μ ∈ downSetUpTo lam lam 2) (R2 : Multiset (Fin 3)),
      R2.count 0 = 0 → R2.count 1 = lam.rowLen 0 - μ.rowLen 0 →
      R2.count 2 = lam.rowLen 1 - μ.rowLen 1 →
      (colGrowthRules.rule lam lam 2 ⟨μ, hμ⟩).1.rowLen 0 =
        3 + (colInsertMultiset cap2 2 R2).count 0 ∧
      (colGrowthRules.rule lam lam 2 ⟨μ, hμ⟩).1.rowLen 1 =
        2 + (colInsertMultiset cap2 2 R2).count (0 : Fin 2).succ ∧
      (colGrowthRules.rule lam lam 2 ⟨μ, hμ⟩).1.rowLen 2 =
        (colInsertMultiset cap2 2 R2).count (1 : Fin 2).succ := by
    intro μ hμ R2 hR0 hR1 hR2
    have hRmap : remMultiset lam lam μ = R2.map (Fin.cast (congrArg (· + 1) hcard_rem.symm)) := by
      have hsum : remMultiset lam lam μ =
          (Multiset.replicate (R2.count 1) (1 : Fin 3) +
            Multiset.replicate (R2.count 2) (2 : Fin 3)).map
              (Fin.cast (congrArg (· + 1) hcard_rem.symm)) := by
        rw [remMultiset_def, inf_idem]
        have heq := Fintype.sum_equiv (finCongr hcard_rem.symm)
          (fun s : Fin 2 ↦ Multiset.replicate
            (lam.rowLen (remRowAt lam lam (s.cast hcard_rem.symm)) -
              μ.rowLen (remRowAt lam lam (s.cast hcard_rem.symm)))
            (s.cast hcard_rem.symm).succ)
          (fun t : Fin (removableRows lam lam).card ↦ Multiset.replicate
            (lam.rowLen (remRowAt lam lam t) - μ.rowLen (remRowAt lam lam t)) t.succ)
          (fun _ ↦ rfl)
        rw [← heq, Fin.sum_univ_two, h0at, h1at, ← hR1, ← hR2]
        simp only [Multiset.map_add, Multiset.map_replicate]
        rw [show (Fin.cast hcard_rem.symm (0 : Fin 2)).succ =
              Fin.cast (congrArg (· + 1) hcard_rem.symm) 1 from Fin.ext rfl,
          show (Fin.cast hcard_rem.symm (1 : Fin 2)).succ =
              Fin.cast (congrArg (· + 1) hcard_rem.symm) 2 from Fin.ext rfl]
      have hs1 : (0 : Fin 2).succ = (1 : Fin 3) := rfl
      have hs2 : (Fin.succ (0 : Fin 1)).succ = (2 : Fin 3) := rfl
      rw [hsum]; congr 1
      refine Multiset.ext.mpr (Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun j ↦ Fin.cases ?_
        (fun k ↦ k.elim0) j) i))
      · simp only [Multiset.count_add, Multiset.count_replicate, hR0, h01.symm, h02.symm,
          ite_false, add_zero]
      · rw [hs1]
        simp only [Multiset.count_add, Multiset.count_replicate, ite_true, h12.symm, ite_false,
          add_zero]
      · rw [hs2]
        simp only [Multiset.count_add, Multiset.count_replicate, h12, ite_false, ite_true,
          zero_add]
    have hcc := count_colInsertMultiset_congr hcard_rem.symm hcap2 hRmap 2
    have hd0 : rowPosDelta lam lam
        (colInsertMultiset (remRowCap lam lam) 2 (remMultiset lam lam μ)) 0 =
        (colInsertMultiset (remRowCap lam lam) 2 (remMultiset lam lam μ)).count
          ((0 : Fin 2).cast hcard_rem.symm).succ := by
      have h := rowPosDelta_remRowAt lam lam
        (colInsertMultiset (remRowCap lam lam) 2 (remMultiset lam lam μ))
        ((0 : Fin 2).cast hcard_rem.symm)
      rwa [h0at] at h
    have hd1 : rowPosDelta lam lam
        (colInsertMultiset (remRowCap lam lam) 2 (remMultiset lam lam μ)) 1 =
        (colInsertMultiset (remRowCap lam lam) 2 (remMultiset lam lam μ)).count
          ((1 : Fin 2).cast hcard_rem.symm).succ := by
      have h := rowPosDelta_remRowAt lam lam
        (colInsertMultiset (remRowCap lam lam) 2 (remMultiset lam lam μ))
        ((1 : Fin 2).cast hcard_rem.symm)
      rwa [h1at] at h
    refine ⟨?_, ?_, ?_⟩
    · rw [rowLen_colGrowthRules_zero hμ, ← hcc.1]; simp [lam]
    · rw [rowLen_colGrowthRules_succ hμ 0, hd0, ← hcc.2 0]; simp [lam]
    · rw [rowLen_colGrowthRules_succ hμ 1, hd1, ← hcc.2 1]; simp [lam]
  refine ⟨lam, μ0, μ1, μ2, μ3, μ4, by simp [lam], by simp [lam],
    fun i hi ↦ by rcases i with _ | _ | i <;> [omega; omega; simp [lam]],
    rfl, by simp [μ1], by simp [μ1],
    fun i hi ↦ by rcases i with _ | _ | i <;> [omega; omega; simp [μ1]],
    by simp [μ2], by simp [μ2],
    fun i hi ↦ by rcases i with _ | _ | i <;> [omega; omega; simp [μ2]],
    by simp [μ3], by simp [μ3],
    fun i hi ↦ by rcases i with _ | _ | i <;> [omega; omega; simp [μ3]],
    by simp [μ4], fun i hi ↦ by rcases i with _ | _ | i <;> [omega; simp [μ4]; simp [μ4]],
    hcomp, hcard5, hup5, fun h0 h1 h2 h3 h4 ↦ ?_⟩
  have hcol0 := hcol_eval μ0 h0 0 rfl (by simp [lam, μ0]) (by simp [lam, μ0])
  have hcol1 := hcol_eval μ1 h1 {(1 : Fin 3)} (by decide) (by simp [lam, μ1]) (by simp [lam, μ1])
  have hcol2 := hcol_eval μ2 h2 {(2 : Fin 3)} (by decide) (by simp [lam, μ2]) (by simp [lam, μ2])
  have hcol3 := hcol_eval μ3 h3 {(1 : Fin 3), (2 : Fin 3)} (by decide)
    (by simp [lam, μ3]) (by simp [lam, μ3])
  have hcol4 := hcol_eval μ4 h4 {(2 : Fin 3), (2 : Fin 3)} (by decide)
    (by simp [lam, μ4]) (by simp [lam, μ4])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · have hr := rowLen_rowGrowthRules_zero h0
    have hl : (lam ⊓ lam).card = 5 := by rw [inf_idem]; exact card_diag2 _
    have hm : μ0.card = 5 := card_diag2 _
    simp only [lam, μ0, rowLen_diag2, max_self, hl, hm, Nat.sub_self] at hr; exact hr
  · have hr := rowLen_rowGrowthRules_zero h1
    have hl : (lam ⊓ lam).card = 5 := by rw [inf_idem]; exact card_diag2 _
    have hm : μ1.card = 4 := card_diag2 _
    simp only [lam, μ1, rowLen_diag2, max_self, hl, hm] at hr; exact hr
  · have hr := rowLen_rowGrowthRules_succ h1 0
    simp only [lam, μ1, rowLen_diag2, max_self, min_self] at hr; exact hr
  · have hr := rowLen_rowGrowthRules_zero h2
    have hl : (lam ⊓ lam).card = 5 := by rw [inf_idem]; exact card_diag2 _
    have hm : μ2.card = 4 := card_diag2 _
    simp only [lam, μ2, rowLen_diag2, max_self, hl, hm] at hr; exact hr
  · have hr := rowLen_rowGrowthRules_succ h2 1
    simp only [lam, μ2, rowLen_diag2, max_self, min_self] at hr; exact hr
  · have hr := rowLen_rowGrowthRules_succ h3 0
    simp only [lam, μ3, rowLen_diag2, max_self, min_self] at hr; exact hr
  · have hr := rowLen_rowGrowthRules_succ h3 1
    simp only [lam, μ3, rowLen_diag2, max_self, min_self] at hr; exact hr
  · have hr := rowLen_rowGrowthRules_succ h4 1
    simp only [lam, μ4, rowLen_diag2, max_self, min_self] at hr; exact hr
  · rw [hcol0.1, hS0]; simp [Multiset.insert_eq_cons]
  · rw [hcol0.2.1, hS0]; simp [Multiset.insert_eq_cons, h12]
  · rw [hcol0.2.2, hS0]; simp [Multiset.insert_eq_cons]
  · rw [hcol1.1, hS1]; simp [Multiset.insert_eq_cons]
  · rw [hcol1.2.1, hS1]; simp [Multiset.insert_eq_cons, h01.symm, h12]
  · rw [hcol1.2.2, hS1]; simp [Multiset.insert_eq_cons]
  · rw [hcol2.1, hS2]; simp [Multiset.insert_eq_cons]
  · rw [hcol2.2.1, hS2]; simp [Multiset.insert_eq_cons, h12]
  · rw [hcol2.2.2, hS2]; simp [Multiset.insert_eq_cons, h12.symm]
  · rw [hcol3.1, hS3]; simp [Multiset.insert_eq_cons]
  · rw [hcol3.2.1, hS3]; simp [Multiset.insert_eq_cons]
  · rw [hcol3.2.2, hS3]; simp [Multiset.insert_eq_cons]
  · rw [hcol4.1, hS4]; simp [Multiset.insert_eq_cons]
  · rw [hcol4.2.1, hS4]; simp [Multiset.insert_eq_cons]
  · rw [hcol4.2.2, hS4]; simp [Multiset.insert_eq_cons]

/-- Erratum 1 counterexample (`lam = (2, 1)`, `rho = (1, 1)`, `k = 1`): using `i = 1..k` instead of
`i = 0..k` yields `|(Icc 1 1).biUnion (downSet lam rho)| = 1` whereas `|upSet lam rho 1| = 2`,
so no bijection can exist. -/
theorem erratum_1_counterexample :
    ∃ (lam rho : YoungDiagram),
      lam.rowLen 0 = 2 ∧ lam.rowLen 1 = 1 ∧ (∀ i ≥ 2, lam.rowLen i = 0) ∧
      rho.rowLen 0 = 1 ∧ rho.rowLen 1 = 1 ∧ (∀ i ≥ 2, rho.rowLen i = 0) ∧
      ((Finset.Icc 1 1).biUnion (downSet lam rho)).card = 1 ∧ (upSet lam rho 1).card = 2 ∧
      IsEmpty ({μ // μ ∈ (Finset.Icc 1 1).biUnion (downSet lam rho)} ≃
        {ν // ν ∈ upSet lam rho 1}) := by
  let lam := diag2 2 1 (by omega)
  let rho := diag2 1 1 (by omega)
  have hcomp : PrimalCompatible lam rho := primalCompatible_iff.mpr fun i ↦ by
    rcases i with _ | _ | i <;> simp [lam, rho]
  have hrem : removableRows lam rho = {1} := by
    ext r; rw [mem_removableRows]; rcases r with _ | _ | r <;> simp [lam, rho]
  have hdown1 : (downSet lam rho 1).card = 1 := by rw [card_downSet_one hcomp, hrem]; simp
  have hup1 : (upSet lam rho 1).card = 2 := by rw [card_upSet_one hcomp, hrem]; simp
  have hbi : ((Finset.Icc 1 1).biUnion (downSet lam rho)).card = 1 := by
    simpa [Finset.Icc_self] using hdown1
  refine ⟨lam, rho, by simp [lam], by simp [lam],
    fun i hi ↦ by rcases i with _ | _ | i <;> [omega; omega; simp [lam]],
    by simp [rho], by simp [rho],
    fun i hi ↦ by rcases i with _ | _ | i <;> [omega; omega; simp [rho]],
    hbi, hup1, ⟨fun e ↦ ?_⟩⟩
  have hc := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_coe, hbi, hup1] at hc; omega

end Papers.arxiv_2404_04014
