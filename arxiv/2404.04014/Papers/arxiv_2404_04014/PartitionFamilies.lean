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

public import Papers.arxiv_2404_04014.FrobeniusStripHelpers

/-!
# Example 2.1, Boundary Index Sets, and Families `ℙ`, `ℙ_e`, and `ℙ_e'`

Formalization of Example 2.1 (§2.1), the boundary index sets (`allPartIndexSet`,
`evenRowIndexSet`, `evenRowPaperIndexSet`, `zeroDiagIndexSet`, `negOneAsymIndexSet`), and the
boundary projection bijections and triangular growth rules for all partitions (`ℙ`), even-row
partitions (`ℙ_e`), and even-column partitions (`ℙ_e'`) (§3.1.1–§3.1.3, §3.2) in Florian
Schreier-Aigner, *Growth diagram proofs for the Littlewood identities*, `arXiv:2404.04014v1`
(`Littlewood_revisited.tex`). All declarations in this module rely
only on standard Lean axioms.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2404_04014
/-! ### Example 2.1 and Boundary Index Sets -/

/-- Verification of Example 2.1: `lam = (6, 5, 3, 3, 1)` has `durfee = 3`, Frobenius symbol
`(5, 3, 0 | 4, 2, 1)`, and conjugate `(5, 4, 4, 2, 2, 1)`. -/
theorem example_2_1 :
    let lam := YoungDiagram.ofRowLensFin ![6, 5, 3, 3, 1]
      (Fin.antitone_iff_succ_le.mpr (by decide))
    lam.durfee = 3 ∧ (∀ i : Fin 3, lam.frobeniusArm i = ![5, 3, 0] i) ∧
      (∀ i : Fin 3, lam.frobeniusLeg i = ![4, 2, 1] i) ∧
      lam.transpose = YoungDiagram.ofRowLensFin ![5, 4, 4, 2, 2, 1]
        (Fin.antitone_iff_succ_le.mpr (by decide)) := by
  let lam := YoungDiagram.ofRowLensFin ![6, 5, 3, 3, 1]
    (Fin.antitone_iff_succ_le.mpr (by decide))
  refine ⟨durfee_ofRowLensFin _ _ (by omega)
      (fun _ ↦ by change 3 ≤ (![6, 5, 3, 3, 1] : Fin 5 → ℕ) 2; decide)
      (fun _ ↦ by change (![6, 5, 3, 3, 1] : Fin 5 → ℕ) 3 ≤ 3; decide),
    fun i ↦ ?_, fun i ↦ ?_, YoungDiagram.rowLen_injective (funext fun j ↦ ?_)⟩
  · fin_cases i <;>
    · dsimp [lam]; rw [YoungDiagram.frobeniusArm_eq_rowLen_sub,
        YoungDiagram.rowLen_ofRowLensFin _ _ ⟨_, by decide⟩]; decide
  · fin_cases i <;>
    · dsimp [lam]; rw [YoungDiagram.frobeniusLeg_eq_colLen_sub,
        YoungDiagram.colLen_ofRowLensFin]; decide
  · rw [YoungDiagram.rowLen_transpose, YoungDiagram.colLen_ofRowLensFin]
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 => rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨_, by decide⟩]; decide
    | n + 6 =>
      rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega), Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro i _; have : (![6, 5, 3, 3, 1] : Fin 5 → ℕ) i ≤ 6 := by fin_cases i <;> decide
      omega

/-- Boundary index set `I_ℙ(lam, k) = [0, k]` for all partitions. -/
def allPartIndexSet (_lam : YoungDiagram) (k : ℕ) : Finset ℕ := Finset.range (k + 1)
theorem allPartIndexSet_def (lam : YoungDiagram) (k : ℕ) :
    allPartIndexSet lam k = Finset.range (k + 1) := by rfl
@[simp, grind =] theorem mem_allPartIndexSet {lam : YoungDiagram} {k j : ℕ} :
    j ∈ allPartIndexSet lam k ↔ j ≤ k := by
  rw [allPartIndexSet_def, Finset.mem_range, Nat.lt_succ_iff]
theorem allPartIndexSet_subset_range (lam : YoungDiagram) (k : ℕ) :
    allPartIndexSet lam k ⊆ Finset.range (k + 1) := by rw [allPartIndexSet_def]

/-- Uniform-difference boundary index set `{j ≤ k | Even (k - j)}` for even-row partitions. -/
def evenRowIndexSet (_lam : YoungDiagram) (k : ℕ) : Finset ℕ :=
  (Finset.range (k + 1)).filter fun j ↦ Even (k - j)
theorem evenRowIndexSet_def (lam : YoungDiagram) (k : ℕ) :
    evenRowIndexSet lam k = (Finset.range (k + 1)).filter fun j ↦ Even (k - j) := by rfl
@[simp, grind =] theorem mem_evenRowIndexSet {lam : YoungDiagram} {k j : ℕ} :
    j ∈ evenRowIndexSet lam k ↔ j ≤ k ∧ Even (k - j) := by
  rw [evenRowIndexSet_def, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
theorem evenRowIndexSet_subset_range (lam : YoungDiagram) (k : ℕ) :
    evenRowIndexSet lam k ⊆ Finset.range (k + 1) := Finset.filter_subset _ _

/-- Paper-stated boundary index set `I_{ℙ_e}(lam, k)` equal to
`{odd(lam), odd(lam) + 2, ..., odd(lam) + 2m}` when `k = 2m + odd(lam)` and `∅` otherwise. -/
def evenRowPaperIndexSet (lam : YoungDiagram) (k : ℕ) : Finset ℕ :=
  if oddRowCount lam ≤ k ∧ Even (k - oddRowCount lam) then
    (Finset.range ((k - oddRowCount lam) / 2 + 1)).image fun i ↦ oddRowCount lam + 2 * i
  else ∅
theorem evenRowPaperIndexSet_def (lam : YoungDiagram) (k : ℕ) :
    evenRowPaperIndexSet lam k = if oddRowCount lam ≤ k ∧ Even (k - oddRowCount lam) then
      (Finset.range ((k - oddRowCount lam) / 2 + 1)).image fun i ↦ oddRowCount lam + 2 * i
    else ∅ := by rfl
@[simp, grind =] theorem mem_evenRowPaperIndexSet {lam : YoungDiagram} {k j : ℕ} :
    j ∈ evenRowPaperIndexSet lam k ↔
      oddRowCount lam ≤ j ∧ j ≤ k ∧ Even (j - oddRowCount lam) ∧ Even (k - j) := by
  rw [evenRowPaperIndexSet_def]; split_ifs with h
  · obtain ⟨_, m, hm⟩ := h; rw [Finset.mem_image]
    refine ⟨?_, fun ⟨_, _, ⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨a, Finset.mem_range.mpr (by omega), by omega⟩⟩
    rintro ⟨i, hi, rfl⟩; rw [Finset.mem_range] at hi
    exact ⟨by omega, by omega, ⟨i, by omega⟩, ⟨m - i, by omega⟩⟩
  · simp only [Finset.notMem_empty, false_iff]
    rintro ⟨_, _, ⟨a, ha⟩, ⟨b, hb⟩⟩; exact h ⟨by omega, ⟨a + b, by omega⟩⟩
theorem evenRowPaperIndexSet_subset_range (lam : YoungDiagram) (k : ℕ) :
    evenRowPaperIndexSet lam k ⊆ Finset.range (k + 1) := fun _ hj ↦
  Finset.mem_range.mpr (by have := (mem_evenRowPaperIndexSet.mp hj).2.1; omega)

/-- Singleton zero-diagonal boundary index set `{k}` for `ℙ_e'` and `ℙ_asym^1`. -/
def zeroDiagIndexSet (_lam : YoungDiagram) (k : ℕ) : Finset ℕ := {k}
theorem zeroDiagIndexSet_def (lam : YoungDiagram) (k : ℕ) :
    zeroDiagIndexSet lam k = {k} := by rfl
@[simp, grind =] theorem mem_zeroDiagIndexSet {lam : YoungDiagram} {k j : ℕ} :
    j ∈ zeroDiagIndexSet lam k ↔ j = k := Finset.mem_singleton
theorem zeroDiagIndexSet_subset_range (lam : YoungDiagram) (k : ℕ) :
    zeroDiagIndexSet lam k ⊆ Finset.range (k + 1) := fun _ hj ↦
  Finset.mem_range.mpr (by rw [mem_zeroDiagIndexSet] at hj; omega)

/-- Two-point boundary index set `{j ≤ k | k - j = 0 ∨ k - j = 2}` for `ℙ_asym^{-1}`. -/
def negOneAsymIndexSet (_lam : YoungDiagram) (k : ℕ) : Finset ℕ :=
  (Finset.range (k + 1)).filter fun j ↦ k - j = 0 ∨ k - j = 2
theorem negOneAsymIndexSet_def (lam : YoungDiagram) (k : ℕ) : negOneAsymIndexSet lam k =
    (Finset.range (k + 1)).filter fun j ↦ k - j = 0 ∨ k - j = 2 := by rfl
@[simp, grind =] theorem mem_negOneAsymIndexSet {lam : YoungDiagram} {k j : ℕ} :
    j ∈ negOneAsymIndexSet lam k ↔ j = k ∨ (2 ≤ k ∧ j = k - 2) := by
  rw [negOneAsymIndexSet_def, Finset.mem_filter, Finset.mem_range]; omega
theorem negOneAsymIndexSet_subset_range (lam : YoungDiagram) (k : ℕ) :
    negOneAsymIndexSet lam k ⊆ Finset.range (k + 1) := Finset.filter_subset _ _

/-! ### Family 1 (`ℙ`) and Family 2 (`ℙ_e`) -/

/-- For `ℙ`, the cumulative boundary projection union equals `downSetUpTo lam lam k`. -/
@[simp] theorem projDownUnion_allPartitions (lam : YoungDiagram) (k : ℕ) :
    projDownUnion allPartitions allPartIndexSet lam k = downSetUpTo lam lam k := by
  ext μ; simp only [mem_projDownUnion, mem_downSetUpTo, mem_allPartIndexSet,
    projDownSet_allPartitions]

/-- Natural local triangular growth rules `F_{ℙ, lam, k} = F_{lam, lam, k}` on `ℙ`. -/
noncomputable def allPartTriangularRules (F : LocalGrowthRules) :
    LocalTriangularGrowthRules allPartitions allPartIndexSet where
  toLocalGrowthRules := F
  index_subset := allPartIndexSet_subset_range
  projRule lam k := (Equiv.subtypeEquivRight fun _ ↦ by simp).trans
    ((F.rule lam lam k).trans (Equiv.subtypeEquivRight fun _ ↦ by simp))

@[simp] theorem allPartTriangularRules_projRule_apply (F : LocalGrowthRules)
    (lam : YoungDiagram) (k : ℕ)
    (μ : {μ // μ ∈ projDownUnion allPartitions allPartIndexSet lam k}) :
    ((allPartTriangularRules F).projRule lam k μ).1 =
      (F.rule lam lam k ⟨μ.1, by simpa using μ.2⟩).1 := by rfl

@[simp] theorem allPartTriangularRules_toLocalGrowthRules (F : LocalGrowthRules) :
    (allPartTriangularRules F).toLocalGrowthRules = F := by rfl

@[simp] theorem lamMinus_sup_lamPlus (lam : YoungDiagram) :
    lamMinus lam ⊔ lamPlus lam = lamPlus lam := sup_eq_right.mpr (lamMinus_le_lamPlus lam)
@[simp] theorem lamMinus_inf_lamPlus (lam : YoungDiagram) :
    lamMinus lam ⊓ lamPlus lam = lamMinus lam := inf_eq_left.mpr (lamMinus_le_lamPlus lam)

private theorem colLen_zero_lamPlus_le (lam : YoungDiagram) :
    (lamPlus lam).colLen 0 ≤ lam.colLen 0 := by
  by_contra! hlt
  have hmem := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)
  rw [rowLen_lamPlus, YoungDiagram.rowLen_eq_zero_of_colLen_le le_rfl] at hmem; omega

/-- Sum of sizes of `lam⁺` and `lam⁻` equals `|lam|`. -/
theorem card_lamPlus_add_card_lamMinus (lam : YoungDiagram) :
    (lamPlus lam).card + (lamMinus lam).card = lam.card := by
  have hml := (YoungDiagram.colLen_le_of_le (lamMinus_le_lamPlus lam) 0).trans
    (colLen_zero_lamPlus_le lam)
  rw [YoungDiagram.card_eq_sum_range_rowLen (lamPlus lam) (colLen_zero_lamPlus_le lam),
    YoungDiagram.card_eq_sum_range_rowLen (lamMinus lam) hml,
    YoungDiagram.card_eq_sum_range_rowLen lam le_rfl, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [rowLen_lamPlus, rowLen_lamMinus]; omega

/-- Size of `lam⁺` equals size of `lam⁻` plus `oddRowCount lam`. -/
theorem card_lamPlus_eq_card_lamMinus_add_oddRowCount (lam : YoungDiagram) :
    (lamPlus lam).card = (lamMinus lam).card + oddRowCount lam := by
  have hml := (YoungDiagram.colLen_le_of_le (lamMinus_le_lamPlus lam) 0).trans
    (colLen_zero_lamPlus_le lam)
  rw [YoungDiagram.card_eq_sum_range_rowLen (lamPlus lam) (colLen_zero_lamPlus_le lam),
    YoungDiagram.card_eq_sum_range_rowLen (lamMinus lam) hml,
    oddRowCount_def, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rowLen_lamPlus, rowLen_lamMinus]; split_ifs with h
  · obtain ⟨_, _⟩ := h; omega
  · rw [Nat.not_odd_iff_even] at h; obtain ⟨_, _⟩ := h; omega

@[simp] theorem card_lamPlus_sub_card_lamMinus (lam : YoungDiagram) :
    (lamPlus lam).card - (lamMinus lam).card = oddRowCount lam := by
  have := card_lamPlus_eq_card_lamMinus_add_oddRowCount lam; omega

private theorem evenRow_eq_doubleRows {μ : YoungDiagram} (hμ : μ ∈ evenRowPartitions) :
    doubleRows (lamMinus μ) = μ := YoungDiagram.rowLen_injective (funext fun i ↦ by
  rw [rowLen_doubleRows, rowLen_lamMinus]; obtain ⟨_, _⟩ := mem_evenRowPartitions.mp hμ i; omega)

private theorem interlacedBy_doubleRows_left_iff {lam ν : YoungDiagram} :
    (doubleRows ν).InterlacedBy lam ↔
      ν.InterlacedBy (lamMinus lam) ∧ ν.InterlacedBy (lamPlus lam) := by
  simp only [YoungDiagram.interlacedBy_iff, rowLen_doubleRows, rowLen_lamMinus, rowLen_lamPlus]
  exact ⟨fun h ↦ ⟨fun i ↦ by have := h i; omega, fun i ↦ by have := h i; omega⟩,
    fun ⟨h1, h2⟩ i ↦ by have := h1 i; have := h2 i; omega⟩

private theorem interlacedBy_doubleRows_right_iff {lam μ : YoungDiagram} :
    lam.InterlacedBy (doubleRows μ) ↔
      (lamMinus lam).InterlacedBy μ ∧ (lamPlus lam).InterlacedBy μ := by
  simp only [YoungDiagram.interlacedBy_iff, rowLen_doubleRows, rowLen_lamMinus, rowLen_lamPlus]
  exact ⟨fun h ↦ ⟨fun i ↦ by have := h i; omega, fun i ↦ by have := h i; omega⟩,
    fun ⟨h1, h2⟩ i ↦ by have := h1 i; have := h2 i; omega⟩

private theorem doubleRows_mem_projUpSet_iff {lam ν : YoungDiagram} {k : ℕ} :
    doubleRows ν ∈ projUpSet evenRowPartitions lam (2 * k + oddRowCount lam) ↔
      ν ∈ upSet (lamMinus lam) (lamPlus lam) k := by
  rw [mem_projUpSet, mem_upSet, interlacedBy_doubleRows_left_iff, card_doubleRows,
    lamMinus_sup_lamPlus]
  have := card_lamPlus_add_card_lamMinus lam
  have := card_lamPlus_eq_card_lamMinus_add_oddRowCount lam
  exact ⟨fun ⟨_, h1, _⟩ ↦ ⟨h1.1, h1.2, by omega⟩,
    fun ⟨h1, h2, _⟩ ↦ ⟨doubleRows_mem_evenRowPartitions ν, ⟨h1, h2⟩, by omega⟩⟩

private theorem doubleRows_mem_projDownSet_iff {lam μ : YoungDiagram} {k : ℕ} :
    doubleRows μ ∈ projDownSet evenRowPartitions lam (2 * k + oddRowCount lam) ↔
      μ ∈ downSet (lamMinus lam) (lamPlus lam) k := by
  rw [mem_projDownSet, mem_downSet, interlacedBy_doubleRows_right_iff, card_doubleRows,
    lamMinus_inf_lamPlus]
  have := card_lamPlus_add_card_lamMinus lam
  have := card_lamPlus_eq_card_lamMinus_add_oddRowCount lam
  exact ⟨fun ⟨_, h1, _⟩ ↦ ⟨h1.1, h1.2, by omega⟩,
    fun ⟨h1, h2, _⟩ ↦ ⟨doubleRows_mem_evenRowPartitions μ, ⟨h1, h2⟩, by omega⟩⟩

/-- `projUpSet evenRowPartitions lam m` is empty unless `odd(lam) ≤ m` and `Even (m - odd(lam))`. -/
theorem projUpSet_evenRow_eq_empty_of_not {lam : YoungDiagram} {m : ℕ}
    (h : ¬ (oddRowCount lam ≤ m ∧ Even (m - oddRowCount lam))) :
    projUpSet evenRowPartitions lam m = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ν hν ↦ by
  obtain ⟨heven, hinter, hcard⟩ := mem_projUpSet.mp hν; have heq := evenRow_eq_doubleRows heven
  rw [← heq, card_doubleRows] at hcard; rw [← heq, interlacedBy_doubleRows_left_iff] at hinter
  have hle : (lamPlus lam).card ≤ (lamMinus ν).card :=
    Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hinter.2.le)
  have := card_lamPlus_add_card_lamMinus lam
  have := card_lamPlus_eq_card_lamMinus_add_oddRowCount lam
  exact h ⟨by omega, ⟨(lamMinus ν).card - (lamPlus lam).card, by omega⟩⟩

/-- `projDownSet evenRowPartitions lam m` is empty unless `odd(lam) ≤ m` and
`Even (m - odd(lam))`. -/
theorem projDownSet_evenRow_eq_empty_of_not {lam : YoungDiagram} {m : ℕ}
    (h : ¬ (oddRowCount lam ≤ m ∧ Even (m - oddRowCount lam))) :
    projDownSet evenRowPartitions lam m = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦ by
  obtain ⟨heven, hinter, hcard⟩ := mem_projDownSet.mp hμ; have heq := evenRow_eq_doubleRows heven
  rw [← heq, card_doubleRows] at hcard; rw [← heq, interlacedBy_doubleRows_right_iff] at hinter
  have hle : (lamMinus μ).card ≤ (lamMinus lam).card :=
    Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hinter.1.le)
  have := card_lamPlus_add_card_lamMinus lam
  have := card_lamPlus_eq_card_lamMinus_add_oddRowCount lam
  exact h ⟨by omega, ⟨(lamMinus lam).card - (lamMinus μ).card, by omega⟩⟩

/-- `evenRowPaperIndexSet` and `evenRowIndexSet` give identical cumulative unions on `ℙ_e`. -/
theorem projDownUnion_evenRowPaperIndexSet_eq (lam : YoungDiagram) (k : ℕ) :
    projDownUnion evenRowPartitions evenRowPaperIndexSet lam k =
      projDownUnion evenRowPartitions evenRowIndexSet lam k := by
  ext μ; simp only [mem_projDownUnion]
  refine ⟨fun ⟨j, hj, hμ⟩ ↦ ⟨j, ?_, hμ⟩, fun ⟨j, hj, hμ⟩ ↦ ⟨j, ?_, hμ⟩⟩
  · rw [mem_evenRowPaperIndexSet] at hj; exact mem_evenRowIndexSet.mpr ⟨hj.2.1, hj.2.2.2⟩
  · rw [mem_evenRowIndexSet] at hj; rw [mem_evenRowPaperIndexSet]
    have hj_odd : oddRowCount lam ≤ j ∧ Even (j - oddRowCount lam) := by
      by_contra hnot; rw [projDownSet_evenRow_eq_empty_of_not hnot] at hμ; simp at hμ
    exact ⟨hj_odd.1, hj.1, hj_odd.2, hj.2⟩

/-- Row-doubling bijection `φ : 𝒟(lam⁻, lam⁺, k) ≃ 𝒟_{ℙ_e}(lam, 2k + odd(lam))`. -/
def evenRowDownEquiv (lam : YoungDiagram) (k : ℕ) :
    {μ // μ ∈ downSet (lamMinus lam) (lamPlus lam) k} ≃
      {μ' // μ' ∈ projDownSet evenRowPartitions lam (2 * k + oddRowCount lam)} where
  toFun μ := ⟨doubleRows μ.1, doubleRows_mem_projDownSet_iff.mpr μ.2⟩
  invFun μ' := ⟨lamMinus μ'.1, doubleRows_mem_projDownSet_iff.mp
    ((evenRow_eq_doubleRows (mem_projDownSet.mp μ'.2).1).symm ▸ μ'.2)⟩
  left_inv μ := Subtype.ext (lamMinus_doubleRows μ.1)
  right_inv μ' := Subtype.ext (evenRow_eq_doubleRows (mem_projDownSet.mp μ'.2).1)

@[simp] theorem evenRowDownEquiv_apply (lam : YoungDiagram) (k : ℕ)
    (μ : {μ // μ ∈ downSet (lamMinus lam) (lamPlus lam) k}) :
    (evenRowDownEquiv lam k μ).1 = doubleRows μ.1 := by rfl
@[simp] theorem evenRowDownEquiv_symm_apply (lam : YoungDiagram) (k : ℕ)
    (μ' : {μ' // μ' ∈ projDownSet evenRowPartitions lam (2 * k + oddRowCount lam)}) :
    ((evenRowDownEquiv lam k).symm μ').1 = lamMinus μ'.1 := by rfl

/-- Row-doubling bijection `φ : 𝒰(lam⁻, lam⁺, k) ≃ 𝒰_{ℙ_e}(lam, 2k + odd(lam))`. -/
def evenRowUpEquiv (lam : YoungDiagram) (k : ℕ) :
    {ν // ν ∈ upSet (lamMinus lam) (lamPlus lam) k} ≃
      {ν' // ν' ∈ projUpSet evenRowPartitions lam (2 * k + oddRowCount lam)} where
  toFun ν := ⟨doubleRows ν.1, doubleRows_mem_projUpSet_iff.mpr ν.2⟩
  invFun ν' := ⟨lamMinus ν'.1, doubleRows_mem_projUpSet_iff.mp
    ((evenRow_eq_doubleRows (mem_projUpSet.mp ν'.2).1).symm ▸ ν'.2)⟩
  left_inv ν := Subtype.ext (lamMinus_doubleRows ν.1)
  right_inv ν' := Subtype.ext (evenRow_eq_doubleRows (mem_projUpSet.mp ν'.2).1)

@[simp] theorem evenRowUpEquiv_apply (lam : YoungDiagram) (k : ℕ)
    (ν : {ν // ν ∈ upSet (lamMinus lam) (lamPlus lam) k}) :
    (evenRowUpEquiv lam k ν).1 = doubleRows ν.1 := by rfl
@[simp] theorem evenRowUpEquiv_symm_apply (lam : YoungDiagram) (k : ℕ)
    (ν' : {ν' // ν' ∈ projUpSet evenRowPartitions lam (2 * k + oddRowCount lam)}) :
    ((evenRowUpEquiv lam k).symm ν').1 = lamMinus ν'.1 := by rfl

/-- Cumulative row-doubling bijection on `downSetUpTo (lamMinus lam) (lamPlus lam) k`. -/
def evenRowDownUnionEquiv (lam : YoungDiagram) (k : ℕ) :
    {μ // μ ∈ downSetUpTo (lamMinus lam) (lamPlus lam) k} ≃
      {μ' // μ' ∈ projDownUnion evenRowPartitions evenRowIndexSet lam (2 * k + oddRowCount lam)}
    where
  toFun μ := ⟨doubleRows μ.1, by
    obtain ⟨i, hik, hi⟩ := mem_downSetUpTo.mp μ.2
    exact mem_projDownUnion.mpr ⟨2 * i + oddRowCount lam,
      mem_evenRowIndexSet.mpr ⟨by omega, ⟨k - i, by omega⟩⟩, (evenRowDownEquiv lam i ⟨μ.1, hi⟩).2⟩⟩
  invFun μ' := ⟨lamMinus μ'.1, by
    obtain ⟨j, hj, hμ⟩ := mem_projDownUnion.mp μ'.2; rw [mem_evenRowIndexSet] at hj
    have hj_odd : oddRowCount lam ≤ j ∧ Even (j - oddRowCount lam) := by
      by_contra hnot; rw [projDownSet_evenRow_eq_empty_of_not hnot] at hμ; simp at hμ
    obtain ⟨i, _⟩ := hj_odd.2; have hjeq : j = 2 * i + oddRowCount lam := by omega
    subst hjeq
    exact mem_downSetUpTo.mpr ⟨i, by omega, ((evenRowDownEquiv lam i).symm ⟨μ'.1, hμ⟩).2⟩⟩
  left_inv μ := Subtype.ext (lamMinus_doubleRows μ.1)
  right_inv μ' := Subtype.ext (evenRow_eq_doubleRows (mem_projDownUnion_iff_card.mp μ'.2).1)

@[simp] theorem evenRowDownUnionEquiv_apply (lam : YoungDiagram) (k : ℕ)
    (μ : {μ // μ ∈ downSetUpTo (lamMinus lam) (lamPlus lam) k}) :
    (evenRowDownUnionEquiv lam k μ).1 = doubleRows μ.1 := by rfl
@[simp] theorem evenRowDownUnionEquiv_symm_apply (lam : YoungDiagram) (k : ℕ)
    (μ' : {μ' //
      μ' ∈ projDownUnion evenRowPartitions evenRowIndexSet lam (2 * k + oddRowCount lam)}) :
    ((evenRowDownUnionEquiv lam k).symm μ').1 = lamMinus μ'.1 := by rfl

private theorem projDownUnion_evenRow_eq_empty_of_not {lam : YoungDiagram} {K : ℕ}
    (h : ¬ (oddRowCount lam ≤ K ∧ Even (K - oddRowCount lam))) :
    projDownUnion evenRowPartitions evenRowIndexSet lam K = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hμ ↦ by
    obtain ⟨j, hj, hμj⟩ := mem_projDownUnion.mp hμ; rw [mem_evenRowIndexSet] at hj
    have hj_odd : oddRowCount lam ≤ j ∧ Even (j - oddRowCount lam) := by
      by_contra hnot; rw [projDownSet_evenRow_eq_empty_of_not hnot] at hμj; simp at hμj
    obtain ⟨a, _⟩ := hj_odd.2; obtain ⟨b, _⟩ := hj.2; exact h ⟨by omega, ⟨a + b, by omega⟩⟩

/-- Local triangular growth rules `F_{ℙ_e, lam, K} = φ ∘ F_{lam⁻, lam⁺, k} ∘ φ⁻¹` on `ℙ_e`. -/
noncomputable def evenRowTriangularRules (F : LocalGrowthRules) :
    LocalTriangularGrowthRules evenRowPartitions evenRowIndexSet where
  toLocalGrowthRules := F
  index_subset := evenRowIndexSet_subset_range
  projRule lam K := by
    classical
    by_cases h : oddRowCount lam ≤ K ∧ Even (K - oddRowCount lam)
    · let k := (K - oddRowCount lam) / 2
      have hK : K = 2 * k + oddRowCount lam := by obtain ⟨_, m, _⟩ := h; dsimp [k]; omega
      exact (Equiv.subtypeEquivRight fun _ ↦ by rw [hK]).trans
        ((evenRowDownUnionEquiv lam k).symm.trans ((F.rule (lamMinus lam) (lamPlus lam) k).trans
          ((evenRowUpEquiv lam k).trans (Equiv.subtypeEquivRight fun _ ↦ by rw [← hK]))))
    · exact emptyFinsetEquiv (projDownUnion_evenRow_eq_empty_of_not h)
        (projUpSet_evenRow_eq_empty_of_not h)

@[simp] theorem evenRowTriangularRules_toLocalGrowthRules (F : LocalGrowthRules) :
    (evenRowTriangularRules F).toLocalGrowthRules = F := by rfl

theorem evenRowTriangularRules_projRule_apply (F : LocalGrowthRules) (lam : YoungDiagram) (k : ℕ)
    (μ : {μ // μ ∈ projDownUnion evenRowPartitions evenRowIndexSet lam (2 * k + oddRowCount lam)}) :
    ((evenRowTriangularRules F).projRule lam (2 * k + oddRowCount lam) μ).1 =
      doubleRows (F.rule (lamMinus lam) (lamPlus lam) k
        ((evenRowDownUnionEquiv lam k).symm μ)).1 := by
  dsimp [evenRowTriangularRules]; split_ifs with h
  · dsimp only [Equiv.trans_apply, Equiv.subtypeEquivRight_apply, evenRowUpEquiv_apply]
    have hprf : ∀ (k' : ℕ) (_ : k' = k) (hmem : μ.1 ∈ projDownUnion evenRowPartitions
          evenRowIndexSet lam (2 * k' + oddRowCount lam)),
        doubleRows (F.rule (lamMinus lam) (lamPlus lam) k'
          ((evenRowDownUnionEquiv lam k').symm ⟨μ.1, hmem⟩)).1 =
        doubleRows (F.rule (lamMinus lam) (lamPlus lam) k
          ((evenRowDownUnionEquiv lam k).symm μ)).1 := by rintro _ rfl _; rfl
    exact hprf _ (by omega) _
  · exact absurd ⟨by omega, ⟨k, by omega⟩⟩ h

/-- Cardinality projection identity for `ℙ_e` (`|𝒰_{ℙ_e}(lam, k)| = |projDownUnion ...|`). -/
theorem card_projUpSet_evenRow_eq_union (F : LocalGrowthRules) (lam : YoungDiagram) (k : ℕ) :
    (projUpSet evenRowPartitions lam k).card =
      (projDownUnion evenRowPartitions evenRowIndexSet lam k).card := by
  classical
  simpa [Fintype.card_coe] using Fintype.card_congr ((evenRowTriangularRules F).projRule lam k).symm

/-- Explicit sum-of-fibers cardinality identity for `ℙ_e` (`L1394` middle). -/
theorem card_projUpSet_evenRow_eq_sum (F : LocalGrowthRules) (lam : YoungDiagram) (k : ℕ) :
    (projUpSet evenRowPartitions lam k).card =
      ∑ i ∈ Finset.range (k / 2 + 1), (projDownSet evenRowPartitions lam (k - 2 * i)).card := by
  rw [card_projUpSet_evenRow_eq_union F, card_projDownUnion]; symm
  refine Finset.sum_bij (fun i _ ↦ k - 2 * i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi; rw [Finset.mem_range] at hi; exact mem_evenRowIndexSet.mpr ⟨by omega, ⟨i, by omega⟩⟩
  · intro _ hi₁ _ hi₂ _; rw [Finset.mem_range] at hi₁ hi₂; omega
  · intro j hj; obtain ⟨_, i, _⟩ := mem_evenRowIndexSet.mp hj
    exact ⟨i, Finset.mem_range.mpr (by omega), by omega⟩

/-! ### Family 3: Even-Column Partitions (`ℙ_e'`) -/

private theorem eq_transpose_doubleRows_of_colLen {μ g : YoungDiagram}
    (h : ∀ j, μ.colLen j = 2 * g.rowLen j) : μ = (doubleRows g).transpose := by
  rw [← YoungDiagram.transpose_eq_iff_eq_transpose]
  exact YoungDiagram.rowLen_injective (funext fun j ↦ by
    rw [YoungDiagram.rowLen_transpose, rowLen_doubleRows, h j])

private theorem evenCol_up_unique {lam ν : YoungDiagram} (hev : ν ∈ evenColPartitions)
    (hint : ν.InterlacedBy lam) : ν = (doubleRows (lamPlus lam.transpose)).transpose :=
  eq_transpose_doubleRows_of_colLen fun j ↦ by
    have h1 := (YoungDiagram.isVerticalStrip_iff.mp
      (interlacedBy_iff_isVerticalStrip_transpose.mp hint)) j
    obtain ⟨_, _⟩ := mem_evenColPartitions.mp hev j
    simp only [YoungDiagram.rowLen_transpose, rowLen_lamPlus] at h1 ⊢; omega

private theorem evenCol_down_unique {lam μ : YoungDiagram} (hev : μ ∈ evenColPartitions)
    (hint : lam.InterlacedBy μ) : μ = (doubleRows (lamMinus lam.transpose)).transpose :=
  eq_transpose_doubleRows_of_colLen fun j ↦ by
    have h1 := (YoungDiagram.isVerticalStrip_iff.mp
      (interlacedBy_iff_isVerticalStrip_transpose.mp hint)) j
    obtain ⟨_, _⟩ := mem_evenColPartitions.mp hev j
    simp only [YoungDiagram.rowLen_transpose, rowLen_lamMinus] at h1 ⊢; omega

/-- Characterization of `𝒰_{ℙ_e'}(lam, k)` as singleton or empty. -/
theorem projUpSet_evenCol_eq (lam : YoungDiagram) (k : ℕ) :
    projUpSet evenColPartitions lam k =
      if k = oddRowCount lam.transpose then {(doubleRows (lamPlus lam.transpose)).transpose}
      else ∅ := by
  have hsum := card_lamPlus_add_card_lamMinus lam.transpose
  have hdiff := card_lamPlus_eq_card_lamMinus_add_oddRowCount lam.transpose
  rw [YoungDiagram.card_transpose] at hsum
  ext ν; split_ifs with hk
  · subst hk; rw [mem_projUpSet, Finset.mem_singleton]
    refine ⟨fun ⟨hev, hint, _⟩ ↦ evenCol_up_unique hev hint, ?_⟩
    rintro rfl; refine ⟨?_, ?_, ?_⟩
    · rw [← transpose_mem_evenRowPartitions_iff, YoungDiagram.transpose_transpose]
      exact doubleRows_mem_evenRowPartitions _
    · rw [interlacedBy_iff_isVerticalStrip_transpose, YoungDiagram.transpose_transpose,
        YoungDiagram.isVerticalStrip_iff]
      intro j; rw [rowLen_doubleRows, rowLen_lamPlus]; omega
    · rw [YoungDiagram.card_transpose, card_doubleRows]; omega
  · simp only [Finset.notMem_empty, iff_false, mem_projUpSet]; rintro ⟨hev, hint, hcard⟩
    rw [evenCol_up_unique hev hint, YoungDiagram.card_transpose, card_doubleRows] at hcard; omega

/-- Characterization of `𝒟_{ℙ_e'}(lam, k)` as singleton or empty. -/
theorem projDownSet_evenCol_eq (lam : YoungDiagram) (k : ℕ) :
    projDownSet evenColPartitions lam k =
      if k = oddRowCount lam.transpose then {(doubleRows (lamMinus lam.transpose)).transpose}
      else ∅ := by
  have hsum := card_lamPlus_add_card_lamMinus lam.transpose
  have hdiff := card_lamPlus_eq_card_lamMinus_add_oddRowCount lam.transpose
  rw [YoungDiagram.card_transpose] at hsum
  ext μ; split_ifs with hk
  · subst hk; rw [mem_projDownSet, Finset.mem_singleton]
    refine ⟨fun ⟨hev, hint, _⟩ ↦ evenCol_down_unique hev hint, ?_⟩
    rintro rfl; refine ⟨?_, ?_, ?_⟩
    · rw [← transpose_mem_evenRowPartitions_iff, YoungDiagram.transpose_transpose]
      exact doubleRows_mem_evenRowPartitions _
    · rw [interlacedBy_iff_isVerticalStrip_transpose, YoungDiagram.transpose_transpose,
        YoungDiagram.isVerticalStrip_iff]
      intro j; rw [rowLen_doubleRows, rowLen_lamMinus]; omega
    · rw [YoungDiagram.card_transpose, card_doubleRows]; omega
  · simp only [Finset.notMem_empty, iff_false, mem_projDownSet]; rintro ⟨hev, hint, hcard⟩
    rw [evenCol_down_unique hev hint, YoungDiagram.card_transpose, card_doubleRows] at hcard; omega

/-- Canonical singleton-or-empty projection bijection `𝒟_{ℙ_e'}(lam, k) ≃ 𝒰_{ℙ_e'}(lam, k)`. -/
noncomputable def evenColProjBij (lam : YoungDiagram) (k : ℕ) :
    {μ // μ ∈ projDownSet evenColPartitions lam k} ≃
      {ν // ν ∈ projUpSet evenColPartitions lam k} := by
  by_cases hk : k = oddRowCount lam.transpose
  · exact
      { toFun := fun _ ↦ ⟨(doubleRows (lamPlus lam.transpose)).transpose, by
          simp [projUpSet_evenCol_eq, hk]⟩
        invFun := fun _ ↦ ⟨(doubleRows (lamMinus lam.transpose)).transpose, by
          simp [projDownSet_evenCol_eq, hk]⟩
        left_inv := fun ⟨_, h⟩ ↦
          Subtype.ext (by simp [projDownSet_evenCol_eq, hk] at h; exact h.symm)
        right_inv := fun ⟨_, h⟩ ↦
          Subtype.ext (by simp [projUpSet_evenCol_eq, hk] at h; exact h.symm) }
  · exact emptyFinsetEquiv (by simp [projDownSet_evenCol_eq, hk])
      (by simp [projUpSet_evenCol_eq, hk])

/-- Cardinality projection identity for `ℙ_e'` (`L1395`). -/
theorem card_projUpSet_evenCol_eq (lam : YoungDiagram) (k : ℕ) :
    (projUpSet evenColPartitions lam k).card = (projDownSet evenColPartitions lam k).card := by
  rw [projUpSet_evenCol_eq, projDownSet_evenCol_eq]; split_ifs <;> simp

@[simp] theorem projDownUnion_zeroDiagIndexSet (X : Set YoungDiagram) (lam : YoungDiagram)
    (k : ℕ) : projDownUnion X zeroDiagIndexSet lam k = projDownSet X lam k := by ext μ; simp
@[simp] theorem projDualDownUnion_zeroDiagIndexSet (X : Set YoungDiagram) (lam : YoungDiagram)
    (k : ℕ) : projDualDownUnion X zeroDiagIndexSet lam k = projDualDownSet X lam k := by ext μ; simp

/-- Local triangular growth rules for `ℙ_e'` with boundary index set `{k}`. -/
noncomputable def evenColTriangularRules (F : LocalGrowthRules) :
    LocalTriangularGrowthRules evenColPartitions zeroDiagIndexSet where
  toLocalGrowthRules := F
  index_subset := zeroDiagIndexSet_subset_range
  projRule lam k := (Equiv.subtypeEquivRight fun _ ↦ by simp).trans (evenColProjBij lam k)

@[simp] theorem evenColTriangularRules_toLocalGrowthRules (F : LocalGrowthRules) :
    (evenColTriangularRules F).toLocalGrowthRules = F := by rfl
end Papers.arxiv_2404_04014
