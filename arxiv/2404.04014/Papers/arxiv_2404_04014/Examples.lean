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

public import Papers.arxiv_2404_04014.GrowthInsertion
public import Papers.arxiv_2404_04014.TriangularBurge
public import Papers.arxiv_2404_04014.RibbonIdentities

/-!
# Worked Examples from Section 2 of `arXiv:2404.04014v1`

Verification of all worked examples in Section 2 of Florian Schreier-Aigner, *Growth diagram proofs
for the Littlewood identities*, `arXiv:2404.04014v1`
(`Littlewood_revisited.tex`; see `TriangularExamples.lean` for
Section 3 worked Examples 3.2 and 3.7):
- Example 2.1 (`L229–240`) and Example 2.2 (`L256–262`): Frobenius coordinates, marked cell,
  and same-weight ordinary vs. dual SSYT of shape `(5, 4, 2, 1)`.
- Example 2.5 (`L569–580`) and Example 2.11 (`L1103–1127`): re-confirmed from `RibbonIdentities`
  and `GrowthInsertion`.
- Example 2.7 (`L628–894`): all four rectangular growths (with `P`/`Q` for the third growth),
  both dual growths, and full classifications.
- Example 2.9 (`L960–1028`) and Example 2.14 (`L1210–1297`): rectangular and skew `F^row`-growth
  diagrams and `(P, Q)` pairs under `rskEquiv` / `skewRSKEquiv`.

All declarations in this module rely only on standard Lean axioms.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2404_04014

/-! ### Shared Young-Diagram and Grid Verification Helpers -/

private theorem rowLen_ofRowLensFin_nat {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f) (r : ℕ) :
    (YoungDiagram.ofRowLensFin f hf).rowLen r = if h : r < n then f ⟨r, h⟩ else 0 := by
  split_ifs with h
  · exact YoungDiagram.rowLen_ofRowLensFin f hf ⟨r, h⟩
  · exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le f hf (not_lt.mp h)

private theorem mem_ofRowLensFin_nat {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f) (r c : ℕ) :
    (r, c) ∈ YoungDiagram.ofRowLensFin f hf ↔ ∃ h : r < n, c < f ⟨r, h⟩ :=
  YoungDiagram.mem_ofRowLensFin_iff f hf

private theorem eq_bot_of_card_zero_ex {μ : YoungDiagram} (h : μ.card = 0) : μ = ⊥ :=
  YoungDiagram.ext (Finset.card_eq_zero.mp h)

private theorem ex_nat_eq_of_forall_lt_iff {a b : ℕ} (h : ∀ k, k < a ↔ k < b) : a = b :=
  le_antisymm (not_lt.mp fun hlt ↦ lt_irrefl b ((h b).mp hlt))
    (not_lt.mp fun hlt ↦ lt_irrefl a ((h a).mpr hlt))

private theorem yd_eq_of_lt {N : ℕ} {μ ν : YoungDiagram}
    (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N)
    (h : ∀ r : Fin N, μ.rowLen r.1 = ν.rowLen r.1) : μ = ν := by
  refine YoungDiagram.rowLen_injective (funext fun r ↦ ?_)
  by_cases hr : r < N
  · exact h ⟨r, hr⟩
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hμ.trans (not_lt.mp hr)),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (hν.trans (not_lt.mp hr))]

private theorem interlacedBy_of_lt {N : ℕ} {μ ν : YoungDiagram}
    (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N)
    (h : ∀ i : Fin N, μ.rowLen (i.1 + 1) ≤ ν.rowLen i.1 ∧ ν.rowLen i.1 ≤ μ.rowLen i.1) :
    μ.InterlacedBy ν := by
  rw [YoungDiagram.interlacedBy_iff]; intro i
  by_cases hi : i < N
  · exact h ⟨i, hi⟩
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hμ.trans (by omega)),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (hν.trans (not_lt.mp hi)),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (hμ.trans (not_lt.mp hi))]
    exact ⟨le_rfl, le_rfl⟩

private theorem isVerticalStrip_of_lt {N : ℕ} {μ ν : YoungDiagram}
    (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N)
    (h : ∀ i : Fin N, ν.rowLen i.1 ≤ μ.rowLen i.1 ∧ μ.rowLen i.1 ≤ ν.rowLen i.1 + 1) :
    μ.IsVerticalStrip ν := by
  rw [YoungDiagram.isVerticalStrip_iff]; intro i
  by_cases hi : i < N
  · exact h ⟨i, hi⟩
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hν.trans (not_lt.mp hi)),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (hμ.trans (not_lt.mp hi))]
    exact ⟨le_rfl, Nat.zero_le 1⟩

private theorem isLocalGrowthSquare_row_of {μ rho lam ν : YoungDiagram} {a : ℕ}
    (h1 : lam.InterlacedBy μ) (h2 : rho.InterlacedBy μ)
    (hcol : ν.colLen 0 ≤ 5) (hlam : lam.colLen 0 ≤ 5) (hrho : rho.colLen 0 ≤ 5)
    (h0 : ν.rowLen 0 = max (lam.rowLen 0) (rho.rowLen 0) + a)
    (hsucc : ∀ r : Fin 5, ν.rowLen (r.1 + 1) =
      max (lam.rowLen (r.1 + 1)) (rho.rowLen (r.1 + 1)) +
        (min (lam.rowLen r.1) (rho.rowLen r.1) - μ.rowLen r.1)) :
    IsLocalGrowthSquare rowGrowthRules μ rho lam ν a := by
  rw [isLocalGrowthSquare_def]
  have hinf := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr (le_inf h1.le h2.le))
  have hmem : μ ∈ downSetUpTo lam rho ((lam ⊓ rho).card - μ.card + a) :=
    mem_downSetUpTo_iff_card.mpr ⟨h1, h2, by omega⟩
  refine ⟨hmem, YoungDiagram.rowLen_injective (funext fun r ↦ ?_)⟩
  rcases r with _ | r
  · rw [rowLen_rowGrowthRules_zero hmem, h0]; omega
  · rw [rowLen_rowGrowthRules_succ hmem]
    by_cases hr : r < 5
    · exact hsucc ⟨r, hr⟩
    · have hm : μ.colLen 0 ≤ 5 := (YoungDiagram.colLen_le_of_le h1.le 0).trans hlam
      simp [YoungDiagram.rowLen_eq_zero_of_colLen_le (hcol.trans (by omega : 5 ≤ r + 1)),
        YoungDiagram.rowLen_eq_zero_of_colLen_le (hlam.trans (by omega : 5 ≤ r + 1)),
        YoungDiagram.rowLen_eq_zero_of_colLen_le (hrho.trans (by omega : 5 ≤ r + 1)),
        YoungDiagram.rowLen_eq_zero_of_colLen_le (hlam.trans (by omega : 5 ≤ r)),
        YoungDiagram.rowLen_eq_zero_of_colLen_le (hrho.trans (by omega : 5 ≤ r)),
        YoungDiagram.rowLen_eq_zero_of_colLen_le (hm.trans (by omega : 5 ≤ r))]

private theorem sum_lt_succ_ex {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    (∑ a : Fin n, if a.1 < i.1 + 1 then f a else 0) =
      (∑ a : Fin n, if a.1 < i.1 then f a else 0) + f i := by
  have h : ∀ a : Fin n, (if a.1 < i.1 + 1 then f a else 0) =
      (if a.1 < i.1 then f a else 0) + (if a = i then f a else 0) := fun a ↦ by
    by_cases ha : a = i <;> [subst ha; have : a.1 ≠ i.1 := fun h1 ↦ ha (Fin.ext h1)] <;>
      split_ifs <;> omega
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem sum_prefix_row_succ_ex {n m : ℕ} (A : Fin n → Fin m → ℕ) (i : Fin n) (y : ℕ) :
    (∑ a : Fin n, ∑ b : Fin m, if a.1 < i.1 + 1 ∧ b.1 < y then A a b else 0) =
      (∑ a : Fin n, ∑ b : Fin m, if a.1 < i.1 ∧ b.1 < y then A a b else 0) +
        ∑ b : Fin m, if b.1 < y then A i b else 0 := by
  have hite : ∀ x, (∑ a : Fin n, ∑ b : Fin m, if a.1 < x ∧ b.1 < y then A a b else 0) =
      ∑ a : Fin n, if a.1 < x then (∑ b : Fin m, if b.1 < y then A a b else 0) else 0 :=
    fun x ↦ Finset.sum_congr rfl fun a _ ↦ by by_cases h : a.1 < x <;> simp [h]
  rw [hite, hite, sum_lt_succ_ex]

private theorem isGrowthDiagram_of_squares {n m : ℕ} (F : LocalGrowthRules)
    (A : Fin n → Fin m → ℕ) (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram)
    (hL : ∀ i : Fin n, (Λ i.succ 0).InterlacedBy (Λ i.castSucc 0))
    (hT : ∀ j : Fin m, (Λ 0 j.succ).InterlacedBy (Λ 0 j.castSucc))
    (hsq : ∀ (i : Fin n) (j : Fin m), IsLocalGrowthSquare F
      (Λ i.castSucc j.castSucc) (Λ i.castSucc j.succ)
      (Λ i.succ j.castSucc) (Λ i.succ j.succ) (A i j)) :
    IsGrowthDiagram F A Λ := by
  have hV : ∀ (i : Fin n) (j : Fin (m + 1)), (Λ i.succ j).InterlacedBy (Λ i.castSucc j) := by
    intro i j; refine Fin.cases (hL i) (fun j' ↦ ?_) j
    obtain ⟨hμ, hν⟩ := (isLocalGrowthSquare_def _ _ _ _ _ _).mp (hsq i j')
    have hu := mem_upSet.mp (F.rule (Λ i.succ j'.castSucc) (Λ i.castSucc j'.succ) _
      ⟨Λ i.castSucc j'.castSucc, hμ⟩).2
    rw [hν]; exact hu.2.1
  have hH : ∀ (i : Fin (n + 1)) (j : Fin m), (Λ i j.succ).InterlacedBy (Λ i j.castSucc) := by
    intro i j; refine Fin.cases (hT j) (fun i' ↦ ?_) i
    obtain ⟨hμ, hν⟩ := (isLocalGrowthSquare_def _ _ _ _ _ _).mp (hsq i' j)
    have hu := mem_upSet.mp (F.rule (Λ i'.succ j.castSucc) (Λ i'.castSucc j.succ) _
      ⟨Λ i'.castSucc j.castSucc, hμ⟩).2
    rw [hν]; exact hu.1
  have hsqc : ∀ (i : Fin n) (j : Fin m), (Λ i.succ j.succ).card +
      (Λ i.castSucc j.castSucc).card = (Λ i.succ j.castSucc).card +
      (Λ i.castSucc j.succ).card + A i j := fun i j ↦ by
    obtain ⟨hμ, hν⟩ := (isLocalGrowthSquare_def _ _ _ _ _ _).mp (hsq i j)
    have hd := mem_downSetUpTo_iff_card.mp hμ
    have hu := mem_upSet.mp (F.rule (Λ i.succ j.castSucc) (Λ i.castSucc j.succ) _
      ⟨Λ i.castSucc j.castSucc, hμ⟩).2
    rw [hν]
    have hinf : (Λ i.castSucc j.castSucc).card ≤
        (Λ i.succ j.castSucc ⊓ Λ i.castSucc j.succ).card :=
      Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr (le_inf hd.1.le hd.2.1.le))
    have hu_card : (Λ i.succ j.castSucc ⊔ Λ i.castSucc j.succ).card +
        (Λ i.succ j.castSucc ⊓ Λ i.castSucc j.succ).card =
        (Λ i.succ j.castSucc).card + (Λ i.castSucc j.succ).card :=
      Finset.card_union_add_card_inter (Λ i.succ j.castSucc).cells (Λ i.castSucc j.succ).cells
    omega
  rw [isGrowthDiagram_def, isSkewGrowth_def]
  refine ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl, hV, hH, fun i j ↦ ?_⟩, hsq⟩
  induction i using Fin.induction generalizing j with
  | zero => simp [add_comm]
  | succ i ihi =>
    induction j using Fin.induction with
    | zero => simp
    | succ j ihj =>
      have h1 := ihi j.castSucc; have h2 := ihi j.succ; have h3 := ihj; have hs := hsqc i j
      have hp : (∑ a : Fin n, ∑ b : Fin m, if a.1 < i.1 + 1 ∧ b.1 < j.1 + 1 then A a b else 0) +
          (∑ a : Fin n, ∑ b : Fin m, if a.1 < i.1 ∧ b.1 < j.1 then A a b else 0) =
        (∑ a : Fin n, ∑ b : Fin m, if a.1 < i.1 + 1 ∧ b.1 < j.1 then A a b else 0) +
          (∑ a : Fin n, ∑ b : Fin m, if a.1 < i.1 ∧ b.1 < j.1 + 1 then A a b else 0) +
          A i j := by
        rw [sum_prefix_row_succ_ex A i (j.1 + 1), sum_prefix_row_succ_ex A i j.1]
        have hlt := sum_lt_succ_ex (A i) j; omega
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2 h3 hp ⊢; omega

/-! ### Examples 2.1, 2.2, and 2.5 (`L229–262`, `L569–580`) -/

/-- **Example 2.1 marked cell (`L229–240`)**: in 1-indexed Cartesian coordinates `(x=4, y=2)`,
the marked blue cell is 0-indexed `(1, 3)` in both `lam = (6, 5, 3, 3, 1)` and its conjugate
`lamᵀ = (5, 4, 4, 2, 2, 1)`, and its reflection `(3, 1)` also lies in `lamᵀ` (confirming
`example_2_1`). -/
theorem example_2_1_marked_cell :
    let lam := YoungDiagram.ofRowLensFin ![6, 5, 3, 3, 1] (by decide)
    lam.durfee = 3 ∧ (1, 3) ∈ lam ∧ (1, 3) ∈ lam.transpose ∧ (3, 1) ∈ lam.transpose ∧
      lam.transpose = YoungDiagram.ofRowLensFin ![5, 4, 4, 2, 2, 1] (by decide) := by
  intro lam
  obtain ⟨hd, _, _, htr⟩ := example_2_1
  have hlam : lam = YoungDiagram.ofRowLensFin ![6, 5, 3, 3, 1]
      (Fin.antitone_iff_succ_le.mpr (by decide)) := rfl
  rw [hlam, htr]
  refine ⟨hd, (mem_ofRowLensFin_nat _ _ 1 3).mpr ⟨by omega, by decide⟩,
    (mem_ofRowLensFin_nat _ _ 1 3).mpr ⟨by omega, by decide⟩,
    (mem_ofRowLensFin_nat _ _ 3 1).mpr ⟨by omega, by decide⟩, rfl⟩

/-- Re-confirmation of **Example 2.2 (`L256–262`)** from
`PaperLib.Combinatorics.Young.DualTableau`: shape `(5, 4, 2, 1)` admits ordinary and dual
SSYTs on `{0, 1, 2, 3, 4}` of weight `![1, 3, 2, 2, 4]`, while `BoundedDualSSYT 4` is empty. -/
theorem example_2_2_shape_5421 :
    let μ := YoungDiagram.ofRowLensFin ![5, 4, 2, 1] (by decide)
    (∃ (P : TauCeti.BoundedSSYT 5 μ) (Q : YoungDiagram.BoundedDualSSYT 5 μ),
      (∀ k : Fin 5, P.weight k = ![1, 3, 2, 2, 4] k) ∧
      (∀ k : Fin 5, Q.weight k = ![1, 3, 2, 2, 4] k)) ∧
      IsEmpty (YoungDiagram.BoundedDualSSYT 4 μ) :=
  YoungDiagram.exists_boundedSSYT_and_boundedDualSSYT_same_weight_5421 (by decide)

/-- Literal tableaux of **Example 2.2 (`L259–260`)** (0-indexed):
`P` has rows `[0,1,1,3,4], [1,2,2,4], [3,4], [4]` and `Q` has rows
`[0,1,2,3,4], [1,2,3,4], [1,4], [4]`, both of shape `(5, 4, 2, 1)` and weight `![1, 3, 2, 2, 4]`. -/
theorem example_2_2_literal :
    let μ := YoungDiagram.ofRowLensFin ![5, 4, 2, 1] (by decide)
    let pEntry : ℕ → ℕ → ℕ := fun i j ↦
      if i = 0 then (if j = 0 then 0 else if j < 3 then 1 else if j = 3 then 3
        else if j = 4 then 4 else 0)
      else if i = 1 then (if j = 0 then 1 else if j < 3 then 2 else if j = 3 then 4 else 0)
      else if i = 2 then (if j = 0 then 3 else if j = 1 then 4 else 0)
      else if i = 3 ∧ j = 0 then 4 else 0
    let qEntry : ℕ → ℕ → ℕ := fun i j ↦
      if i = 0 then (if j < 5 then j else 0)
      else if i = 1 then (if j < 4 then j + 1 else 0)
      else if i = 2 then (if j = 0 then 1 else if j = 1 then 4 else 0)
      else if i = 3 ∧ j = 0 then 4 else 0
    ∃ (P : TauCeti.BoundedSSYT 5 μ) (Q : YoungDiagram.BoundedDualSSYT 5 μ),
      (∀ i j, P.1 i j = pEntry i j) ∧ (∀ i j, Q.1 i j = qEntry i j) ∧
      (∀ k : Fin 5, P.weight k = ![1, 3, 2, 2, 4] k) ∧
      (∀ k : Fin 5, Q.weight k = ![1, 3, 2, 2, 4] k) := by
  intro μ pEntry qEntry
  have hmem : ∀ i j, (i, j) ∈ μ ↔
      (i = 0 ∧ j < 5) ∨ (i = 1 ∧ j < 4) ∨ (i = 2 ∧ j < 2) ∨ (i = 3 ∧ j < 1) := by
    intro i j; rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_ofRowLensFin_nat]
    match i with | 0 | 1 | 2 | 3 => simp | k + 4 => simp
  let P : TauCeti.BoundedSSYT 5 μ :=
    ⟨{ entry := pEntry
       row_weak' := fun _ hc ↦ by rw [hmem] at hc; dsimp [pEntry]; split_ifs <;> omega
       col_strict' := fun _ hc ↦ by rw [hmem] at hc; dsimp [pEntry]; split_ifs <;> omega
       zeros' := fun hc ↦ by rw [hmem] at hc; dsimp [pEntry]; split_ifs <;> omega },
     fun i j hc ↦ by
       change pEntry i j < 5
       rw [hmem] at hc
       rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
         dsimp [pEntry] <;> split_ifs <;> omega⟩
  let Q : YoungDiagram.BoundedDualSSYT 5 μ :=
    ⟨{ entry := qEntry
       row_strict' := fun _ hc ↦ by rw [hmem] at hc; dsimp [qEntry]; split_ifs <;> omega
       col_weak' := fun _ hc ↦ by rw [hmem] at hc; dsimp [qEntry]; split_ifs <;> omega
       zeros' := fun hc ↦ by rw [hmem] at hc; dsimp [qEntry]; split_ifs <;> omega },
     fun i j hc ↦ by
       change qEntry i j < 5
       rw [hmem] at hc
       rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
         dsimp [qEntry] <;> split_ifs <;> omega⟩
  have hr0 : μ.rowLen 0 = 5 := by rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨0, by decide⟩]; decide
  have hr1 : μ.rowLen 1 = 4 := by rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨1, by decide⟩]; decide
  have hr2 : μ.rowLen 2 = 2 := by rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨2, by decide⟩]; decide
  have hr3 : μ.rowLen 3 = 1 := by rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨3, by decide⟩]; decide
  have hcard : ∀ (f : ℕ → ℕ → ℕ) (k : ℕ), (μ.cells.filter fun c ↦ f c.1 c.2 = k).card =
      ((Finset.range 5).filter fun j ↦ f 0 j = k).card +
      ((Finset.range 4).filter fun j ↦ f 1 j = k).card +
      ((Finset.range 2).filter fun j ↦ f 2 j = k).card +
      ((Finset.range 1).filter fun j ↦ f 3 j = k).card := fun f k ↦ by
    rw [μ.card_filter_cells _ (YoungDiagram.colLen_zero_ofRowLensFin_le ![5, 4, 2, 1] _)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hr0, hr1, hr2, hr3]
  refine ⟨P, Q, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [TauCeti.BoundedSSYT.weight_apply, SemistandardYoungTableau.content_apply]
    change (μ.cells.filter fun c ↦ pEntry c.1 c.2 = k.1).card = _
    rw [hcard]; fin_cases k <;> decide
  · rw [YoungDiagram.BoundedDualSSYT.weight_apply, YoungDiagram.DualSSYT.content_apply]
    change (μ.cells.filter fun c ↦ qEntry c.1 c.2 = k.1).card = _
    rw [hcard]; fin_cases k <;> decide

/-- Re-confirmation of **Example 2.5 (`L569–580`)**: `F^row` and `F^col` values on
`lam = rho = (3, 2)` and `k = 2`. -/
theorem example_2_5 :
    ∃ (lam μ0 μ1 μ2 μ3 μ4 : YoungDiagram),
      lam.rowLen 0 = 3 ∧ lam.rowLen 1 = 2 ∧ (∀ i ≥ 2, lam.rowLen i = 0) ∧
      (downSetUpTo lam lam 2).card = 5 ∧ (upSet lam lam 2).card = 5 ∧
      μ0 = lam ∧ μ1.rowLen 0 = 2 ∧ μ1.rowLen 1 = 2 ∧
      μ2.rowLen 0 = 3 ∧ μ2.rowLen 1 = 1 ∧
      μ3.rowLen 0 = 2 ∧ μ3.rowLen 1 = 1 ∧
      μ4.rowLen 0 = 3 ∧ (∀ i ≥ 1, μ4.rowLen i = 0) := by
  obtain ⟨lam, μ0, μ1, μ2, μ3, μ4, h0, h1, h2, hm0, hm10, hm11, _, hm20, hm21, _, hm30, hm31, _,
    hm40, hm41, _, hc1, hc2, _⟩ := example_2_5_summary
  exact ⟨lam, μ0, μ1, μ2, μ3, μ4, h0, h1, h2, hc1, hc2, hm0, hm10, hm11, hm20, hm21, hm30, hm31,
    hm40, hm41⟩

/-! ### Example 2.7 (`\label{ex:growths}`, `L628–894`) -/

/-- `3 × 2` matrix `A = [[0, 1], [1, 0], [1, 1]]` of Example 2.7 (`L630–632`). -/
def ex27Matrix : Fin 3 → Fin 2 → ℕ := ![![0, 1], ![1, 0], ![1, 1]]

@[simp] theorem ex27Matrix_apply (i : Fin 3) (j : Fin 2) :
    ex27Matrix i j = ![![0, 1], ![1, 0], ![1, 1]] i j := by rfl

/-- Shared template for the `4 × 3` grids of Example 2.7 parameterized by `(2,2)`, `(3,1)`,
and `(3,2)`. -/
def ex27Grid (a22 a31 a32 : YoungDiagram) (i : Fin 4) (j : Fin 3) : YoungDiagram :=
  match i.1, j.1 with
  | 0, _ => ⊥
  | _, 0 => ⊥
  | 1, 1 => ⊥
  | 1, 2 => YoungDiagram.ofRowLensFin ![1] (by decide)
  | 2, 1 => YoungDiagram.ofRowLensFin ![1] (by decide)
  | 2, 2 => a22
  | 3, 1 => a31
  | 3, 2 => a32
  | _, _ => ⊥

theorem ex27Grid_def (a22 a31 a32 : YoungDiagram) (i : Fin 4) (j : Fin 3) :
    ex27Grid a22 a31 a32 i j = match i.1, j.1 with
      | 0, _ => ⊥ | _, 0 => ⊥ | 1, 1 => ⊥
      | 1, 2 => YoungDiagram.ofRowLensFin ![1] (by decide)
      | 2, 1 => YoungDiagram.ofRowLensFin ![1] (by decide)
      | 2, 2 => a22 | 3, 1 => a31 | 3, 2 => a32 | _, _ => ⊥ := by rfl

/-- First rectangular growth of Example 2.7 (`L642–654`), with bottom-right shape `(3, 1)`. -/
def ex27Growth1 : Fin 4 → Fin 3 → YoungDiagram :=
  ex27Grid (YoungDiagram.ofRowLensFin ![1, 1] (by decide))
    (YoungDiagram.ofRowLensFin ![2] (by decide))
    (YoungDiagram.ofRowLensFin ![3, 1] (by decide))

/-- Second rectangular growth of Example 2.7 (`L682–694`), with bottom-right shape `(2, 2)`. -/
def ex27Growth2 : Fin 4 → Fin 3 → YoungDiagram :=
  ex27Grid (YoungDiagram.ofRowLensFin ![2] (by decide))
    (YoungDiagram.ofRowLensFin ![2] (by decide))
    (YoungDiagram.ofRowLensFin ![2, 2] (by decide))

/-- Third rectangular growth of Example 2.7 (`L723–735`), with bottom-right shape `(3, 1)`. -/
def ex27Growth3 : Fin 4 → Fin 3 → YoungDiagram :=
  ex27Grid (YoungDiagram.ofRowLensFin ![2] (by decide))
    (YoungDiagram.ofRowLensFin ![2] (by decide))
    (YoungDiagram.ofRowLensFin ![3, 1] (by decide))

/-- Fourth rectangular growth of Example 2.7 (`L764–776`), with bottom-right shape `(4)`. -/
def ex27Growth4 : Fin 4 → Fin 3 → YoungDiagram :=
  ex27Grid (YoungDiagram.ofRowLensFin ![2] (by decide))
    (YoungDiagram.ofRowLensFin ![2] (by decide))
    (YoungDiagram.ofRowLensFin ![4] (by decide))

/-- First dual growth of Example 2.7 (`L812–824`), with bottom-right shape `(2, 1, 1)`. -/
def ex27Dual1 : Fin 4 → Fin 3 → YoungDiagram :=
  ex27Grid (YoungDiagram.ofRowLensFin ![1, 1] (by decide))
    (YoungDiagram.ofRowLensFin ![1, 1] (by decide))
    (YoungDiagram.ofRowLensFin ![2, 1, 1] (by decide))

/-- Second dual growth of Example 2.7 (`L853–865`), with bottom-right shape `(2, 2)`. -/
def ex27Dual2 : Fin 4 → Fin 3 → YoungDiagram :=
  ex27Grid (YoungDiagram.ofRowLensFin ![2] (by decide))
    (YoungDiagram.ofRowLensFin ![1, 1] (by decide))
    (YoungDiagram.ofRowLensFin ![2, 2] (by decide))

theorem ex27Growth1_def : ex27Growth1 = ex27Grid (YoungDiagram.ofRowLensFin ![1, 1] (by decide))
    (YoungDiagram.ofRowLensFin ![2] (by decide))
    (YoungDiagram.ofRowLensFin ![3, 1] (by decide)) := by rfl
theorem ex27Growth2_def : ex27Growth2 = ex27Grid (YoungDiagram.ofRowLensFin ![2] (by decide))
    (YoungDiagram.ofRowLensFin ![2] (by decide))
    (YoungDiagram.ofRowLensFin ![2, 2] (by decide)) := by rfl
theorem ex27Growth3_def : ex27Growth3 = ex27Grid (YoungDiagram.ofRowLensFin ![2] (by decide))
    (YoungDiagram.ofRowLensFin ![2] (by decide))
    (YoungDiagram.ofRowLensFin ![3, 1] (by decide)) := by rfl
theorem ex27Growth4_def : ex27Growth4 = ex27Grid (YoungDiagram.ofRowLensFin ![2] (by decide))
    (YoungDiagram.ofRowLensFin ![2] (by decide))
    (YoungDiagram.ofRowLensFin ![4] (by decide)) := by rfl
theorem ex27Dual1_def : ex27Dual1 = ex27Grid (YoungDiagram.ofRowLensFin ![1, 1] (by decide))
    (YoungDiagram.ofRowLensFin ![1, 1] (by decide))
    (YoungDiagram.ofRowLensFin ![2, 1, 1] (by decide)) := by rfl
theorem ex27Dual2_def : ex27Dual2 = ex27Grid (YoungDiagram.ofRowLensFin ![2] (by decide))
    (YoungDiagram.ofRowLensFin ![1, 1] (by decide))
    (YoungDiagram.ofRowLensFin ![2, 2] (by decide)) := by rfl

private theorem ex27Grid_colLen_le {a22 a31 a32 : YoungDiagram}
    (h22 : a22.colLen 0 ≤ 3) (h31 : a31.colLen 0 ≤ 3) (h32 : a32.colLen 0 ≤ 3)
    (i : Fin 4) (j : Fin 3) : (ex27Grid a22 a31 a32 i j).colLen 0 ≤ 3 := by
  fin_cases i <;> fin_cases j <;> simp only [ex27Grid_def] <;>
    first | exact h22 | exact h31 | exact h32 | (rw [YoungDiagram.colLen_bot]; omega) |
      exact (YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by omega)

private theorem ex27Grid_isGrowth {a22 a31 a32 : YoungDiagram}
    (hcol22 : a22.colLen 0 ≤ 3) (hcol31 : a31.colLen 0 ≤ 3) (hcol32 : a32.colLen 0 ≤ 3)
    (hc22 : a22.card = 2) (hc31 : a31.card = 2) (hc32 : a32.card = 4)
    (hv12 : a22.InterlacedBy (YoungDiagram.ofRowLensFin ![1] (by decide)))
    (hv22 : a32.InterlacedBy a22)
    (hv21 : a31.InterlacedBy (YoungDiagram.ofRowLensFin ![1] (by decide)))
    (hh21 : a22.InterlacedBy (YoungDiagram.ofRowLensFin ![1] (by decide)))
    (hh30 : a31.InterlacedBy ⊥) (hh31 : a32.InterlacedBy a31) :
    IsGrowth ex27Matrix (ex27Grid a22 a31 a32) := by
  rw [isGrowth_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first | exact hv12 | exact hv22 | exact hv21 |
        (apply interlacedBy_of_lt (N := 3)
          (ex27Grid_colLen_le hcol22 hcol31 hcol32 _ _)
          (ex27Grid_colLen_le hcol22 hcol31 hcol32 _ _);
         intro r; fin_cases r <;> simp [ex27Grid_def, rowLen_ofRowLensFin_nat])
  · fin_cases i <;> fin_cases j <;>
      first | exact hh21 | exact hh30 | exact hh31 |
        (apply interlacedBy_of_lt (N := 3)
          (ex27Grid_colLen_le hcol22 hcol31 hcol32 _ _)
          (ex27Grid_colLen_le hcol22 hcol31 hcol32 _ _);
         intro r; fin_cases r <;> simp [ex27Grid_def, rowLen_ofRowLensFin_nat])
  · fin_cases i <;> fin_cases j <;>
      simp [ex27Grid_def, YoungDiagram.card_ofRowLensFin, hc22, hc31, hc32, Fin.sum_univ_three,
        Fin.sum_univ_two]

private theorem ex27Grid_isDualGrowth {a22 a31 a32 : YoungDiagram}
    (hcol22 : a22.colLen 0 ≤ 3) (hcol31 : a31.colLen 0 ≤ 3) (hcol32 : a32.colLen 0 ≤ 3)
    (hc22 : a22.card = 2) (hc31 : a31.card = 2) (hc32 : a32.card = 4)
    (hv12 : a22.InterlacedBy (YoungDiagram.ofRowLensFin ![1] (by decide)))
    (hv22 : a32.InterlacedBy a22)
    (hv21 : a31.InterlacedBy (YoungDiagram.ofRowLensFin ![1] (by decide)))
    (hs21 : a22.IsVerticalStrip (YoungDiagram.ofRowLensFin ![1] (by decide)))
    (hs30 : a31.IsVerticalStrip ⊥) (hs31 : a32.IsVerticalStrip a31) :
    IsDualGrowth ex27Matrix (ex27Grid a22 a31 a32) := by
  rw [isDualGrowth_iff]
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> decide, fun i j ↦ ?_, fun i j ↦ ?_,
    fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first | exact hv12 | exact hv22 | exact hv21 |
        (apply interlacedBy_of_lt (N := 3)
          (ex27Grid_colLen_le hcol22 hcol31 hcol32 _ _)
          (ex27Grid_colLen_le hcol22 hcol31 hcol32 _ _);
         intro r; fin_cases r <;> simp [ex27Grid_def, rowLen_ofRowLensFin_nat])
  · fin_cases i <;> fin_cases j <;>
      first | exact hs21 | exact hs30 | exact hs31 |
        (apply isVerticalStrip_of_lt (N := 3)
          (ex27Grid_colLen_le hcol22 hcol31 hcol32 _ _)
          (ex27Grid_colLen_le hcol22 hcol31 hcol32 _ _);
         intro r; fin_cases r <;> simp [ex27Grid_def, rowLen_ofRowLensFin_nat])
  · fin_cases i <;> fin_cases j <;>
      simp [ex27Grid_def, YoungDiagram.card_ofRowLensFin, hc22, hc31, hc32, Fin.sum_univ_three,
        Fin.sum_univ_two]

/-- **Example 2.7 rectangular growths (`L628–796`, `L892–894`)**: `ex27Growth1..4` are pairwise
distinct growths associated to `ex27Matrix` with bottom-right shapes `(3,1)`, `(2,2)`, `(3,1)`,
`(4)`, and `ex27Growth3` reads out `P = [[0,1,2],[2]]` and `Q = [[0,0,1],[1]]`. -/
theorem example_2_7_growths :
    IsGrowth ex27Matrix ex27Growth1 ∧ IsGrowth ex27Matrix ex27Growth2 ∧
    IsGrowth ex27Matrix ex27Growth3 ∧ IsGrowth ex27Matrix ex27Growth4 ∧
    ex27Growth1 ≠ ex27Growth2 ∧ ex27Growth1 ≠ ex27Growth3 ∧ ex27Growth1 ≠ ex27Growth4 ∧
    ex27Growth2 ≠ ex27Growth3 ∧ ex27Growth2 ≠ ex27Growth4 ∧ ex27Growth3 ≠ ex27Growth4 ∧
    ex27Growth1 3 2 = YoungDiagram.ofRowLensFin ![3, 1] (by decide) ∧
    ex27Growth2 3 2 = YoungDiagram.ofRowLensFin ![2, 2] (by decide) ∧
    ex27Growth3 3 2 = YoungDiagram.ofRowLensFin ![3, 1] (by decide) ∧
    ex27Growth4 3 2 = YoungDiagram.ofRowLensFin ![4] (by decide) ∧
    (∀ (h0 : ex27Growth3 0 2 = ⊥)
       (h : ∀ i : Fin 3, (ex27Growth3 i.succ 2).InterlacedBy (ex27Growth3 i.castSucc 2))
       (r c : ℕ), (readStraightP ex27Growth3 h0 h).1 r c =
         if r = 0 ∧ c = 0 then 0 else if r = 0 ∧ c = 1 then 1
         else if r = 0 ∧ c = 2 then 2 else if r = 1 ∧ c = 0 then 2 else 0) ∧
    (∀ (h0 : ex27Growth3 3 0 = ⊥)
       (h : ∀ j : Fin 2, (ex27Growth3 3 j.succ).InterlacedBy (ex27Growth3 3 j.castSucc))
       (r c : ℕ), (readStraightQ ex27Growth3 h0 h).1 r c =
         if r = 0 ∧ c = 0 then 0 else if r = 0 ∧ c = 1 then 0
         else if r = 0 ∧ c = 2 then 1 else if r = 1 ∧ c = 0 then 1 else 0) := by
  have hi_check : ∀ {n m : ℕ} (f : Fin n → ℕ) (g : Fin m → ℕ) (hf : Antitone f) (hg : Antitone g)
      (hn : n ≤ 3) (hm : m ≤ 3)
      (h : ∀ r : Fin 3, (YoungDiagram.ofRowLensFin f hf).rowLen (r.1 + 1) ≤
          (YoungDiagram.ofRowLensFin g hg).rowLen r.1 ∧
        (YoungDiagram.ofRowLensFin g hg).rowLen r.1 ≤
          (YoungDiagram.ofRowLensFin f hf).rowLen r.1),
      (YoungDiagram.ofRowLensFin f hf).InterlacedBy (YoungDiagram.ofRowLensFin g hg) :=
    fun f g hf hg hn hm h ↦ interlacedBy_of_lt (N := 3)
      ((YoungDiagram.colLen_zero_ofRowLensFin_le f hf).trans hn)
      ((YoungDiagram.colLen_zero_ofRowLensFin_le g hg).trans hm) h
  have hg1 : IsGrowth ex27Matrix ex27Growth1 := by
    rw [ex27Growth1_def]
    refine ex27Grid_isGrowth ((YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by omega))
      ((YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by omega))
      ((YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by omega))
      (by rw [YoungDiagram.card_ofRowLensFin ![1, 1]]; decide)
      (by rw [YoungDiagram.card_ofRowLensFin ![2]]; decide)
      (by rw [YoungDiagram.card_ofRowLensFin ![3, 1]]; decide)
      (hi_check _ _ _ _ (by omega) (by omega) fun r ↦ by
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
      (hi_check _ _ _ _ (by omega) (by omega) fun r ↦ by
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
      (hi_check _ _ _ _ (by omega) (by omega) fun r ↦ by
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
      (hi_check _ _ _ _ (by omega) (by omega) fun r ↦ by
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
      (interlacedBy_of_lt (N := 3) ((YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by omega))
        (by simp) fun r ↦ by fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
      (hi_check _ _ _ _ (by omega) (by omega) fun r ↦ by
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
  have hg2 : IsGrowth ex27Matrix ex27Growth2 := by
    rw [ex27Growth2_def]
    refine ex27Grid_isGrowth ((YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by omega))
      ((YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by omega))
      ((YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by omega))
      (by rw [YoungDiagram.card_ofRowLensFin ![2]]; decide)
      (by rw [YoungDiagram.card_ofRowLensFin ![2]]; decide)
      (by rw [YoungDiagram.card_ofRowLensFin ![2, 2]]; decide)
      (hi_check _ _ _ _ (by omega) (by omega) fun r ↦ by
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
      (hi_check _ _ _ _ (by omega) (by omega) fun r ↦ by
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
      (hi_check _ _ _ _ (by omega) (by omega) fun r ↦ by
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
      (hi_check _ _ _ _ (by omega) (by omega) fun r ↦ by
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
      (interlacedBy_of_lt (N := 3) ((YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by omega))
        (by simp) fun r ↦ by fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
      (hi_check _ _ _ _ (by omega) (by omega) fun r ↦ by
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
  have hg3 : IsGrowth ex27Matrix ex27Growth3 := by
    rw [ex27Growth3_def]
    refine ex27Grid_isGrowth ((YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by omega))
      ((YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by omega))
      ((YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by omega))
      (by rw [YoungDiagram.card_ofRowLensFin ![2]]; decide)
      (by rw [YoungDiagram.card_ofRowLensFin ![2]]; decide)
      (by rw [YoungDiagram.card_ofRowLensFin ![3, 1]]; decide)
      (hi_check _ _ _ _ (by omega) (by omega) fun r ↦ by
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
      (hi_check _ _ _ _ (by omega) (by omega) fun r ↦ by
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
      (hi_check _ _ _ _ (by omega) (by omega) fun r ↦ by
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
      (hi_check _ _ _ _ (by omega) (by omega) fun r ↦ by
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
      (interlacedBy_of_lt (N := 3) ((YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by omega))
        (by simp) fun r ↦ by fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
      (hi_check _ _ _ _ (by omega) (by omega) fun r ↦ by
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
  have hg4 : IsGrowth ex27Matrix ex27Growth4 := by
    rw [ex27Growth4_def]
    refine ex27Grid_isGrowth ((YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by omega))
      ((YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by omega))
      ((YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by omega))
      (by rw [YoungDiagram.card_ofRowLensFin ![2]]; decide)
      (by rw [YoungDiagram.card_ofRowLensFin ![2]]; decide)
      (by rw [YoungDiagram.card_ofRowLensFin ![4]]; decide)
      (hi_check _ _ _ _ (by omega) (by omega) fun r ↦ by
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
      (hi_check _ _ _ _ (by omega) (by omega) fun r ↦ by
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
      (hi_check _ _ _ _ (by omega) (by omega) fun r ↦ by
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
      (hi_check _ _ _ _ (by omega) (by omega) fun r ↦ by
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
      (interlacedBy_of_lt (N := 3) ((YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by omega))
        (by simp) fun r ↦ by fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
      (hi_check _ _ _ _ (by omega) (by omega) fun r ↦ by
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
  have hne12 : ex27Growth1 ≠ ex27Growth2 := fun h ↦ by
    have hr := congrArg (fun g ↦ (g 2 2).rowLen 0) h
    simp [ex27Growth1_def, ex27Growth2_def, ex27Grid_def, rowLen_ofRowLensFin_nat] at hr
  have hne13 : ex27Growth1 ≠ ex27Growth3 := fun h ↦ by
    have hr := congrArg (fun g ↦ (g 2 2).rowLen 0) h
    simp [ex27Growth1_def, ex27Growth3_def, ex27Grid_def, rowLen_ofRowLensFin_nat] at hr
  have hne14 : ex27Growth1 ≠ ex27Growth4 := fun h ↦ by
    have hr := congrArg (fun g ↦ (g 2 2).rowLen 0) h
    simp [ex27Growth1_def, ex27Growth4_def, ex27Grid_def, rowLen_ofRowLensFin_nat] at hr
  have hne23 : ex27Growth2 ≠ ex27Growth3 := fun h ↦ by
    have hr := congrArg (fun g ↦ (g 3 2).rowLen 0) h
    simp [ex27Growth2_def, ex27Growth3_def, ex27Grid_def, rowLen_ofRowLensFin_nat] at hr
  have hne24 : ex27Growth2 ≠ ex27Growth4 := fun h ↦ by
    have hr := congrArg (fun g ↦ (g 3 2).rowLen 0) h
    simp [ex27Growth2_def, ex27Growth4_def, ex27Grid_def, rowLen_ofRowLensFin_nat] at hr
  have hne34 : ex27Growth3 ≠ ex27Growth4 := fun h ↦ by
    have hr := congrArg (fun g ↦ (g 3 2).rowLen 0) h
    simp [ex27Growth3_def, ex27Growth4_def, ex27Grid_def, rowLen_ofRowLensFin_nat] at hr
  refine ⟨hg1, hg2, hg3, hg4, hne12, hne13, hne14, hne23, hne24, hne34, rfl, rfl, rfl, rfl,
    fun h0 h r c ↦ ?_, fun h0 h r c ↦ ?_⟩
  · rw [readStraightP_apply, Finset.card_filter, Fin.sum_univ_three]
    change (if (r, c) ∈ ex27Growth3 3 2 then _ else 0) = _
    rcases r with _ | _ | r <;> rcases c with _ | _ | _ | c <;>
      simp [ex27Growth3_def, ex27Grid_def, YoungDiagram.mem_iff_lt_rowLen,
        rowLen_ofRowLensFin_nat]
  · rw [readStraightQ_apply, Finset.card_filter, Fin.sum_univ_two]
    change (if (r, c) ∈ ex27Growth3 3 2 then _ else 0) = _
    rcases r with _ | _ | r <;> rcases c with _ | _ | _ | c <;>
      simp [ex27Growth3_def, ex27Grid_def, YoungDiagram.mem_iff_lt_rowLen,
        rowLen_ofRowLensFin_nat]

/-- Exact classification of all rectangular growths of `ex27Matrix`: `ex27Growth1..4` are all
of them. -/
theorem example_2_7_growths_classification (Λ : Fin 4 → Fin 3 → YoungDiagram) :
    IsGrowth ex27Matrix Λ ↔
      Λ = ex27Growth1 ∨ Λ = ex27Growth2 ∨ Λ = ex27Growth3 ∨ Λ = ex27Growth4 := by
  refine ⟨fun hΛ ↦ ?_, fun h ↦ ?_⟩
  · rw [isGrowth_iff] at hΛ; obtain ⟨hV, hH, hc⟩ := hΛ
    have h0j : ∀ j : Fin 3, Λ 0 j = ⊥ := fun j ↦ eq_bot_of_card_zero_ex (by simpa using hc 0 j)
    have hi0 : ∀ i : Fin 4, Λ i 0 = ⊥ := fun i ↦ eq_bot_of_card_zero_ex (by simpa using hc i 0)
    have h11 : Λ 1 1 = ⊥ := eq_bot_of_card_zero_ex (by
      simpa [Fin.sum_univ_three, Fin.sum_univ_two] using hc 1 1)
    have hcard_one : ∀ {μ : YoungDiagram}, μ.card = 1 →
        μ = YoungDiagram.ofRowLensFin ![1] (by decide) := fun {μ} hμ ↦ by
      have hm : (0, 0) ∈ μ := by
        by_contra h0
        have hbot : μ = ⊥ := YoungDiagram.ext (Finset.ext fun ⟨r, c⟩ ↦
          ⟨fun hrc ↦ False.elim (h0 (μ.up_left_mem (Nat.zero_le r) (Nat.zero_le c) hrc)),
            fun h ↦ by simp at h⟩)
        subst hbot; exact absurd hμ (by decide)
      have hcol : μ.colLen 0 ≤ 1 := by
        by_contra! hlt
        have h10 : (1, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hlt
        have := Finset.card_le_card (Finset.insert_subset hm (Finset.singleton_subset_iff.mpr h10))
        rw [Finset.card_insert_of_notMem (by simp)] at this; change 2 ≤ μ.card at this; omega
      have hrow : μ.rowLen 0 = 1 := by
        have := YoungDiagram.card_eq_sum_range_rowLen μ hcol; simpa using this.symm.trans hμ
      apply yd_eq_of_lt (N := 1) hcol (YoungDiagram.colLen_zero_ofRowLensFin_le _ _)
      intro r; fin_cases r; simp [hrow, rowLen_ofRowLensFin_nat]
    have h12 : Λ 1 2 = YoungDiagram.ofRowLensFin ![1] (by decide) :=
      hcard_one (by simpa [Fin.sum_univ_three, Fin.sum_univ_two] using hc 1 2)
    have h21 : Λ 2 1 = YoungDiagram.ofRowLensFin ![1] (by decide) :=
      hcard_one (by simpa [Fin.sum_univ_three, Fin.sum_univ_two] using hc 2 1)
    have h31 : Λ 3 1 = YoungDiagram.ofRowLensFin ![2] (by decide) := by
      have hc31 : (Λ 3 1).card = 2 := by
        simpa [Fin.sum_univ_three, Fin.sum_univ_two] using hc 3 1
      have hi : (Λ 3 1).InterlacedBy (Λ 3 0) := hH 3 0
      rw [YoungDiagram.interlacedBy_iff] at hi
      have hr0 := hi 0; dsimp at hr0
      rw [hi0 3, YoungDiagram.rowLen_bot] at hr0
      have hcol : (Λ 3 1).colLen 0 ≤ 1 := by
        by_contra! hlt
        have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)
        omega
      have hrow : (Λ 3 1).rowLen 0 = 2 := by
        have := YoungDiagram.card_eq_sum_range_rowLen (Λ 3 1) hcol; simpa using this.symm.trans hc31
      apply yd_eq_of_lt (N := 1) hcol (YoungDiagram.colLen_zero_ofRowLensFin_le _ _)
      intro r; fin_cases r; simp [hrow, rowLen_ofRowLensFin_nat]
    have hc22 : (Λ 2 2).card = 2 := by
      simpa [Fin.sum_univ_three, Fin.sum_univ_two] using hc 2 2
    have hc32 : (Λ 3 2).card = 4 := by
      simpa [Fin.sum_univ_three, Fin.sum_univ_two] using hc 3 2
    have hi22 : (Λ 2 2).InterlacedBy (Λ 1 2) := hV 1 2
    rw [YoungDiagram.interlacedBy_iff] at hi22
    have h22_0 := hi22 0; have h22_1 := hi22 1; dsimp at h22_0 h22_1
    have h12_0 : (Λ 1 2).rowLen 0 = 1 := by
      rw [h12, YoungDiagram.rowLen_ofRowLensFin _ _ ⟨0, by decide⟩]; decide
    have h12_1 : (Λ 1 2).rowLen 1 = 0 := by
      rw [h12]; exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)
    rw [h12_0] at h22_0; rw [h12_1] at h22_1
    have hcol22 : (Λ 2 2).colLen 0 ≤ 2 := by
      by_contra! hlt
      have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)
      omega
    have hsum22 : (Λ 2 2).rowLen 0 + (Λ 2 2).rowLen 1 = 2 := by
      have := YoungDiagram.card_eq_sum_range_rowLen (Λ 2 2) hcol22
      rw [Finset.sum_range_succ, Finset.sum_range_one] at this; omega
    have ha22 := (Λ 2 2).rowLen_anti 0 1 (by omega)
    have h22_cases : Λ 2 2 = YoungDiagram.ofRowLensFin ![1, 1] (by decide) ∨
        Λ 2 2 = YoungDiagram.ofRowLensFin ![2] (by decide) := by
      rcases (by omega : ((Λ 2 2).rowLen 0 = 1 ∧ (Λ 2 2).rowLen 1 = 1) ∨
          ((Λ 2 2).rowLen 0 = 2 ∧ (Λ 2 2).rowLen 1 = 0)) with ⟨hr0, hr1⟩ | ⟨hr0, hr1⟩
      · left; apply yd_eq_of_lt (N := 2) hcol22 (YoungDiagram.colLen_zero_ofRowLensFin_le _ _)
        intro r; fin_cases r <;> simp [hr0, hr1, rowLen_ofRowLensFin_nat]
      · right; apply yd_eq_of_lt (N := 2) hcol22
          ((YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by decide))
        intro r; fin_cases r <;> simp [hr0, hr1, rowLen_ofRowLensFin_nat]
    have hi32_h : (Λ 3 2).InterlacedBy (Λ 3 1) := hH 3 1
    rw [YoungDiagram.interlacedBy_iff] at hi32_h
    have hi32_v : (Λ 3 2).InterlacedBy (Λ 2 2) := hV 2 2
    rw [YoungDiagram.interlacedBy_iff] at hi32_v
    have h32_0h := hi32_h 0; have h32_1h := hi32_h 1; dsimp at h32_0h h32_1h
    have h31_0 : (Λ 3 1).rowLen 0 = 2 := by
      rw [h31, YoungDiagram.rowLen_ofRowLensFin _ _ ⟨0, by decide⟩]; decide
    have h31_1 : (Λ 3 1).rowLen 1 = 0 := by
      rw [h31]; exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)
    rw [h31_0] at h32_0h; rw [h31_1] at h32_1h
    have hcol32 : (Λ 3 2).colLen 0 ≤ 2 := by
      by_contra! hlt
      have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)
      omega
    have hsum32 : (Λ 3 2).rowLen 0 + (Λ 3 2).rowLen 1 = 4 := by
      have := YoungDiagram.card_eq_sum_range_rowLen (Λ 3 2) hcol32
      rw [Finset.sum_range_succ, Finset.sum_range_one] at this; omega
    have ha32 := (Λ 3 2).rowLen_anti 0 1 (by omega)
    have hfill : ∀ {a22 a32}, Λ 2 2 = a22 → Λ 3 2 = a32 →
        Λ = ex27Grid a22 (YoungDiagram.ofRowLensFin ![2] (by decide)) a32 := by
      intro a22 a32 h22eq h32eq; funext i j; fin_cases i <;> fin_cases j <;>
        simp [ex27Grid_def, h0j, hi0, h11, h12, h21, h31, h22eq, h32eq]
    rcases h22_cases with h22_11 | h22_2
    · have h32_0v := hi32_v 0; have h32_1v := hi32_v 1; dsimp at h32_0v h32_1v
      have h22_0' : (Λ 2 2).rowLen 0 = 1 := by
        rw [h22_11, YoungDiagram.rowLen_ofRowLensFin _ _ ⟨0, by decide⟩]; decide
      have h22_1' : (Λ 2 2).rowLen 1 = 1 := by
        rw [h22_11, YoungDiagram.rowLen_ofRowLensFin _ _ ⟨1, by decide⟩]; decide
      rw [h22_0'] at h32_0v; rw [h22_1'] at h32_1v
      have hr0 : (Λ 3 2).rowLen 0 = 3 := by omega
      have hr1 : (Λ 3 2).rowLen 1 = 1 := by omega
      have h32_eq : Λ 3 2 = YoungDiagram.ofRowLensFin ![3, 1] (by decide) := by
        apply yd_eq_of_lt (N := 2) hcol32 (YoungDiagram.colLen_zero_ofRowLensFin_le _ _)
        intro r; fin_cases r <;> simp [hr0, hr1, rowLen_ofRowLensFin_nat]
      exact Or.inl (hfill h22_11 h32_eq)
    · rcases (by omega : ((Λ 3 2).rowLen 0 = 2 ∧ (Λ 3 2).rowLen 1 = 2) ∨
          ((Λ 3 2).rowLen 0 = 3 ∧ (Λ 3 2).rowLen 1 = 1) ∨
          ((Λ 3 2).rowLen 0 = 4 ∧ (Λ 3 2).rowLen 1 = 0)) with ⟨hr0, hr1⟩ | ⟨hr0, hr1⟩ | ⟨hr0, hr1⟩
      · have h32_eq : Λ 3 2 = YoungDiagram.ofRowLensFin ![2, 2] (by decide) := by
          apply yd_eq_of_lt (N := 2) hcol32 (YoungDiagram.colLen_zero_ofRowLensFin_le _ _)
          intro r; fin_cases r <;> simp [hr0, hr1, rowLen_ofRowLensFin_nat]
        exact Or.inr (Or.inl (hfill h22_2 h32_eq))
      · have h32_eq : Λ 3 2 = YoungDiagram.ofRowLensFin ![3, 1] (by decide) := by
          apply yd_eq_of_lt (N := 2) hcol32 (YoungDiagram.colLen_zero_ofRowLensFin_le _ _)
          intro r; fin_cases r <;> simp [hr0, hr1, rowLen_ofRowLensFin_nat]
        exact Or.inr (Or.inr (Or.inl (hfill h22_2 h32_eq)))
      · have h32_eq : Λ 3 2 = YoungDiagram.ofRowLensFin ![4] (by decide) := by
          apply yd_eq_of_lt (N := 2) hcol32
            ((YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by decide))
          intro r; fin_cases r <;> simp [hr0, hr1, rowLen_ofRowLensFin_nat]
        exact Or.inr (Or.inr (Or.inr (hfill h22_2 h32_eq)))
  · rcases h with rfl | rfl | rfl | rfl
    · exact example_2_7_growths.1
    · exact example_2_7_growths.2.1
    · exact example_2_7_growths.2.2.1
    · exact example_2_7_growths.2.2.2.1

/-- **Example 2.7 dual growths (`L801–886`)**: `ex27Dual1` and `ex27Dual2` are distinct dual growths
associated to `ex27Matrix` with bottom-right shapes `(2, 1, 1)` and `(2, 2)`. -/
theorem example_2_7_dualGrowths :
    IsDualGrowth ex27Matrix ex27Dual1 ∧ IsDualGrowth ex27Matrix ex27Dual2 ∧
    ex27Dual1 ≠ ex27Dual2 ∧
    ex27Dual1 3 2 = YoungDiagram.ofRowLensFin ![2, 1, 1] (by decide) ∧
    ex27Dual2 3 2 = YoungDiagram.ofRowLensFin ![2, 2] (by decide) := by
  have hi_check : ∀ {n m : ℕ} (f : Fin n → ℕ) (g : Fin m → ℕ) (hf : Antitone f) (hg : Antitone g)
      (hn : n ≤ 3) (hm : m ≤ 3)
      (h : ∀ r : Fin 3, (YoungDiagram.ofRowLensFin f hf).rowLen (r.1 + 1) ≤
          (YoungDiagram.ofRowLensFin g hg).rowLen r.1 ∧
        (YoungDiagram.ofRowLensFin g hg).rowLen r.1 ≤
          (YoungDiagram.ofRowLensFin f hf).rowLen r.1),
      (YoungDiagram.ofRowLensFin f hf).InterlacedBy (YoungDiagram.ofRowLensFin g hg) :=
    fun f g hf hg hn hm h ↦ interlacedBy_of_lt (N := 3)
      ((YoungDiagram.colLen_zero_ofRowLensFin_le f hf).trans hn)
      ((YoungDiagram.colLen_zero_ofRowLensFin_le g hg).trans hm) h
  have hs_check : ∀ {n m : ℕ} (f : Fin n → ℕ) (g : Fin m → ℕ) (hf : Antitone f) (hg : Antitone g)
      (hn : n ≤ 3) (hm : m ≤ 3)
      (h : ∀ r : Fin 3, (YoungDiagram.ofRowLensFin g hg).rowLen r.1 ≤
          (YoungDiagram.ofRowLensFin f hf).rowLen r.1 ∧
        (YoungDiagram.ofRowLensFin f hf).rowLen r.1 ≤
          (YoungDiagram.ofRowLensFin g hg).rowLen r.1 + 1),
      (YoungDiagram.ofRowLensFin f hf).IsVerticalStrip (YoungDiagram.ofRowLensFin g hg) :=
    fun f g hf hg hn hm h ↦ isVerticalStrip_of_lt (N := 3)
      ((YoungDiagram.colLen_zero_ofRowLensFin_le f hf).trans hn)
      ((YoungDiagram.colLen_zero_ofRowLensFin_le g hg).trans hm) h
  have hd1 : IsDualGrowth ex27Matrix ex27Dual1 := by
    rw [ex27Dual1_def]
    refine ex27Grid_isDualGrowth ((YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by omega))
      ((YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by omega))
      ((YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by omega))
      (by rw [YoungDiagram.card_ofRowLensFin ![1, 1]]; decide)
      (by rw [YoungDiagram.card_ofRowLensFin ![1, 1]]; decide)
      (by rw [YoungDiagram.card_ofRowLensFin ![2, 1, 1]]; decide)
      (hi_check _ _ _ _ (by omega) (by omega) fun r ↦ by
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
      (hi_check _ _ _ _ (by omega) (by omega) fun r ↦ by
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
      (hi_check _ _ _ _ (by omega) (by omega) fun r ↦ by
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
      (hs_check _ _ _ _ (by omega) (by omega) fun r ↦ by
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
      (isVerticalStrip_of_lt (N := 3)
        ((YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by omega)) (by simp)
        fun r ↦ by fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
      (hs_check _ _ _ _ (by omega) (by omega) fun r ↦ by
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
  have hd2 : IsDualGrowth ex27Matrix ex27Dual2 := by
    rw [ex27Dual2_def]
    refine ex27Grid_isDualGrowth ((YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by omega))
      ((YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by omega))
      ((YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by omega))
      (by rw [YoungDiagram.card_ofRowLensFin ![2]]; decide)
      (by rw [YoungDiagram.card_ofRowLensFin ![1, 1]]; decide)
      (by rw [YoungDiagram.card_ofRowLensFin ![2, 2]]; decide)
      (hi_check _ _ _ _ (by omega) (by omega) fun r ↦ by
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
      (hi_check _ _ _ _ (by omega) (by omega) fun r ↦ by
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
      (hi_check _ _ _ _ (by omega) (by omega) fun r ↦ by
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
      (hs_check _ _ _ _ (by omega) (by omega) fun r ↦ by
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
      (isVerticalStrip_of_lt (N := 3)
        ((YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by omega)) (by simp)
        fun r ↦ by fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
      (hs_check _ _ _ _ (by omega) (by omega) fun r ↦ by
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat])
  have hne : ex27Dual1 ≠ ex27Dual2 := fun h ↦ by
    have hr := congrArg (fun g ↦ (g 2 2).rowLen 0) h
    simp [ex27Dual1_def, ex27Dual2_def, ex27Grid_def, rowLen_ofRowLensFin_nat] at hr
  exact ⟨hd1, hd2, hne, rfl, rfl⟩

/-- Exact classification of all dual growths of `ex27Matrix`: `ex27Dual1` and `ex27Dual2` are all
of them. -/
theorem example_2_7_dualGrowths_classification (D : Fin 4 → Fin 3 → YoungDiagram) :
    IsDualGrowth ex27Matrix D ↔ D = ex27Dual1 ∨ D = ex27Dual2 := by
  refine ⟨fun hD ↦ ?_, fun h ↦ ?_⟩
  · rw [isDualGrowth_iff] at hD; obtain ⟨_, hV, hS, hc⟩ := hD
    have h0j : ∀ j : Fin 3, D 0 j = ⊥ := fun j ↦ eq_bot_of_card_zero_ex (by simpa using hc 0 j)
    have hi0 : ∀ i : Fin 4, D i 0 = ⊥ := fun i ↦ eq_bot_of_card_zero_ex (by simpa using hc i 0)
    have h11 : D 1 1 = ⊥ := eq_bot_of_card_zero_ex (by
      simpa [Fin.sum_univ_three, Fin.sum_univ_two] using hc 1 1)
    have hcard_one : ∀ {μ : YoungDiagram}, μ.card = 1 →
        μ = YoungDiagram.ofRowLensFin ![1] (by decide) := fun {μ} hμ ↦ by
      have hm : (0, 0) ∈ μ := by
        by_contra h0
        have hbot : μ = ⊥ := YoungDiagram.ext (Finset.ext fun ⟨r, c⟩ ↦
          ⟨fun hrc ↦ False.elim (h0 (μ.up_left_mem (Nat.zero_le r) (Nat.zero_le c) hrc)),
            fun h ↦ by simp at h⟩)
        subst hbot; exact absurd hμ (by decide)
      have hcol : μ.colLen 0 ≤ 1 := by
        by_contra! hlt
        have h10 : (1, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hlt
        have := Finset.card_le_card (Finset.insert_subset hm (Finset.singleton_subset_iff.mpr h10))
        rw [Finset.card_insert_of_notMem (by simp)] at this; change 2 ≤ μ.card at this; omega
      have hrow : μ.rowLen 0 = 1 := by
        have := YoungDiagram.card_eq_sum_range_rowLen μ hcol; simpa using this.symm.trans hμ
      apply yd_eq_of_lt (N := 1) hcol (YoungDiagram.colLen_zero_ofRowLensFin_le _ _)
      intro r; fin_cases r; simp [hrow, rowLen_ofRowLensFin_nat]
    have h12 : D 1 2 = YoungDiagram.ofRowLensFin ![1] (by decide) :=
      hcard_one (by simpa [Fin.sum_univ_three, Fin.sum_univ_two] using hc 1 2)
    have h21 : D 2 1 = YoungDiagram.ofRowLensFin ![1] (by decide) :=
      hcard_one (by simpa [Fin.sum_univ_three, Fin.sum_univ_two] using hc 2 1)
    have h31 : D 3 1 = YoungDiagram.ofRowLensFin ![1, 1] (by decide) := by
      have hc31 : (D 3 1).card = 2 := by
        simpa [Fin.sum_univ_three, Fin.sum_univ_two] using hc 3 1
      have hs : (D 3 1).IsVerticalStrip (D 3 0) := hS 3 0
      rw [YoungDiagram.isVerticalStrip_iff] at hs
      have hs0 := hs 0; have hs1 := hs 1
      rw [hi0 3, YoungDiagram.rowLen_bot] at hs0 hs1
      have hm0 : 0 < (D 3 1).rowLen 0 := by
        by_contra! hle
        have hbot : D 3 1 = ⊥ := YoungDiagram.rowLen_injective (funext fun r ↦ by
          have := (D 3 1).rowLen_anti 0 r (Nat.zero_le r)
          rw [YoungDiagram.rowLen_bot]; omega)
        rw [hbot] at hc31; exact absurd hc31 (by decide)
      have hcol : (D 3 1).colLen 0 ≤ 2 := by
        by_contra! hlt
        have h20 : (2, 0) ∈ D 3 1 := YoungDiagram.mem_iff_lt_colLen.mpr hlt
        have h00 : (0, 0) ∈ D 3 1 := YoungDiagram.mem_iff_lt_rowLen.mpr hm0
        have h10 : (1, 0) ∈ D 3 1 := (D 3 1).up_left_mem (by omega) le_rfl h20
        have hsub : {(0, 0), (1, 0), (2, 0)} ⊆ (D 3 1).cells := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hc3 := Finset.card_le_card hsub
        have hcard3 : ({(0, 0), (1, 0), (2, 0)} : Finset (ℕ × ℕ)).card = 3 := by decide
        rw [hcard3] at hc3; change 3 ≤ (D 3 1).card at hc3; omega
      have hsum : (D 3 1).rowLen 0 + (D 3 1).rowLen 1 = 2 := by
        have := YoungDiagram.card_eq_sum_range_rowLen (D 3 1) hcol
        rw [Finset.sum_range_succ, Finset.sum_range_one] at this; omega
      have hr0 : (D 3 1).rowLen 0 = 1 := by omega
      have hr1 : (D 3 1).rowLen 1 = 1 := by omega
      apply yd_eq_of_lt (N := 2) hcol (YoungDiagram.colLen_zero_ofRowLensFin_le _ _)
      intro r; fin_cases r <;> simp [hr0, hr1, rowLen_ofRowLensFin_nat]
    have hc22 : (D 2 2).card = 2 := by
      simpa [Fin.sum_univ_three, Fin.sum_univ_two] using hc 2 2
    have hc32 : (D 3 2).card = 4 := by
      simpa [Fin.sum_univ_three, Fin.sum_univ_two] using hc 3 2
    have hv22 : (D 2 2).InterlacedBy (D 1 2) := hV 1 2
    rw [YoungDiagram.interlacedBy_iff] at hv22
    have h22_0 := hv22 0; have h22_1 := hv22 1; dsimp at h22_0 h22_1
    have h12_0 : (D 1 2).rowLen 0 = 1 := by
      rw [h12, YoungDiagram.rowLen_ofRowLensFin _ _ ⟨0, by decide⟩]; decide
    have h12_1 : (D 1 2).rowLen 1 = 0 := by
      rw [h12]; exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)
    rw [h12_0] at h22_0; rw [h12_1] at h22_1
    have hcol22 : (D 2 2).colLen 0 ≤ 2 := by
      by_contra! hlt
      have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)
      omega
    have hsum22 : (D 2 2).rowLen 0 + (D 2 2).rowLen 1 = 2 := by
      have := YoungDiagram.card_eq_sum_range_rowLen (D 2 2) hcol22
      rw [Finset.sum_range_succ, Finset.sum_range_one] at this; omega
    have ha22 := (D 2 2).rowLen_anti 0 1 (by omega)
    have h22_cases : D 2 2 = YoungDiagram.ofRowLensFin ![1, 1] (by decide) ∨
        D 2 2 = YoungDiagram.ofRowLensFin ![2] (by decide) := by
      rcases (by omega : ((D 2 2).rowLen 0 = 1 ∧ (D 2 2).rowLen 1 = 1) ∨
          ((D 2 2).rowLen 0 = 2 ∧ (D 2 2).rowLen 1 = 0)) with ⟨hr0, hr1⟩ | ⟨hr0, hr1⟩
      · left; apply yd_eq_of_lt (N := 2) hcol22 (YoungDiagram.colLen_zero_ofRowLensFin_le _ _)
        intro r; fin_cases r <;> simp [hr0, hr1, rowLen_ofRowLensFin_nat]
      · right; apply yd_eq_of_lt (N := 2) hcol22
          ((YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by decide))
        intro r; fin_cases r <;> simp [hr0, hr1, rowLen_ofRowLensFin_nat]
    have hs32 : (D 3 2).IsVerticalStrip (D 3 1) := hS 3 1
    rw [YoungDiagram.isVerticalStrip_iff] at hs32
    have hv32 : (D 3 2).InterlacedBy (D 2 2) := hV 2 2
    rw [YoungDiagram.interlacedBy_iff] at hv32
    have h32_0s := hs32 0; have h32_1s := hs32 1; have h32_2s := hs32 2
    have h31_0 : (D 3 1).rowLen 0 = 1 := by
      rw [h31, YoungDiagram.rowLen_ofRowLensFin _ _ ⟨0, by decide⟩]; decide
    have h31_1 : (D 3 1).rowLen 1 = 1 := by
      rw [h31, YoungDiagram.rowLen_ofRowLensFin _ _ ⟨1, by decide⟩]; decide
    have h31_2 : (D 3 1).rowLen 2 = 0 := by
      rw [h31]; exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)
    rw [h31_0] at h32_0s; rw [h31_1] at h32_1s; rw [h31_2] at h32_2s
    have h22_2zero : (D 2 2).rowLen 2 = 0 := by
      rcases h22_cases with h22_eq | h22_eq <;>
        [rw [h22_eq]; rw [h22_eq]] <;>
        exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)
    have h32_2v := hv32 2; dsimp at h32_2v; rw [h22_2zero] at h32_2v
    have hcol32 : (D 3 2).colLen 0 ≤ 3 := by
      by_contra! hlt
      have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)
      omega
    have hsum32 : (D 3 2).rowLen 0 + (D 3 2).rowLen 1 + (D 3 2).rowLen 2 = 4 := by
      have := YoungDiagram.card_eq_sum_range_rowLen (D 3 2) hcol32
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at this; omega
    have hfill : ∀ {a22 a32}, D 2 2 = a22 → D 3 2 = a32 →
        D = ex27Grid a22 (YoungDiagram.ofRowLensFin ![1, 1] (by decide)) a32 := by
      intro a22 a32 h22eq h32eq; funext i j; fin_cases i <;> fin_cases j <;>
        simp [ex27Grid_def, h0j, hi0, h11, h12, h21, h31, h22eq, h32eq]
    rcases h22_cases with h22_11 | h22_2
    · have h32_0v := hv32 0; have h32_1v := hv32 1; dsimp at h32_0v h32_1v
      have h22_0' : (D 2 2).rowLen 0 = 1 := by
        rw [h22_11, YoungDiagram.rowLen_ofRowLensFin _ _ ⟨0, by decide⟩]; decide
      have h22_1' : (D 2 2).rowLen 1 = 1 := by
        rw [h22_11, YoungDiagram.rowLen_ofRowLensFin _ _ ⟨1, by decide⟩]; decide
      rw [h22_0'] at h32_0v; rw [h22_1'] at h32_1v
      have hr0 : (D 3 2).rowLen 0 = 2 := by omega
      have hr1 : (D 3 2).rowLen 1 = 1 := by omega
      have hr2 : (D 3 2).rowLen 2 = 1 := by omega
      have h32_eq : D 3 2 = YoungDiagram.ofRowLensFin ![2, 1, 1] (by decide) := by
        apply yd_eq_of_lt (N := 3) hcol32 (YoungDiagram.colLen_zero_ofRowLensFin_le _ _)
        intro r; fin_cases r <;> simp [hr0, hr1, hr2, rowLen_ofRowLensFin_nat]
      exact Or.inl (hfill h22_11 h32_eq)
    · have h32_0v := hv32 0; have h32_1v := hv32 1; dsimp at h32_0v h32_1v
      have h22_0' : (D 2 2).rowLen 0 = 2 := by
        rw [h22_2, YoungDiagram.rowLen_ofRowLensFin _ _ ⟨0, by decide⟩]; decide
      have h22_1' : (D 2 2).rowLen 1 = 0 := by
        rw [h22_2]; exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)
      rw [h22_0'] at h32_0v; rw [h22_1'] at h32_1v
      have hr0 : (D 3 2).rowLen 0 = 2 := by omega
      have hr1 : (D 3 2).rowLen 1 = 2 := by omega
      have hr2 : (D 3 2).rowLen 2 = 0 := by omega
      have h32_eq : D 3 2 = YoungDiagram.ofRowLensFin ![2, 2] (by decide) := by
        apply yd_eq_of_lt (N := 3) hcol32
          ((YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by decide))
        intro r; fin_cases r <;> simp [hr0, hr1, hr2, rowLen_ofRowLensFin_nat]
      exact Or.inr (hfill h22_2 h32_eq)
  · rcases h with rfl | rfl
    · exact example_2_7_dualGrowths.1
    · exact example_2_7_dualGrowths.2.1

/-! ### Examples 2.8 and 2.10 (`L960–1028`, `L1103–1127`) -/

/-- `3 × 3` matrix `A = [[0, 2, 1], [1, 1, 0], [2, 0, 0]]` of Examples 2.8 and 2.10. -/
def ex28Matrix : Fin 3 → Fin 3 → ℕ := ![![0, 2, 1], ![1, 1, 0], ![2, 0, 0]]

@[simp] theorem ex28Matrix_apply (i j : Fin 3) :
    ex28Matrix i j = ![![0, 2, 1], ![1, 1, 0], ![2, 0, 0]] i j := by rfl

/-- `4 × 4` `F^row`-growth diagram of Example 2.9 (`L973–995`). -/
def ex28Diagram (i j : Fin 4) : YoungDiagram :=
  match i.1, j.1 with
  | 0, _ => ⊥ | _, 0 => ⊥ | 1, 1 => ⊥
  | 1, 2 => YoungDiagram.ofRowLensFin ![2] (by decide)
  | 1, 3 => YoungDiagram.ofRowLensFin ![3] (by decide)
  | 2, 1 => YoungDiagram.ofRowLensFin ![1] (by decide)
  | 2, 2 => YoungDiagram.ofRowLensFin ![3, 1] (by decide)
  | 2, 3 => YoungDiagram.ofRowLensFin ![3, 2] (by decide)
  | 3, 1 => YoungDiagram.ofRowLensFin ![3] (by decide)
  | 3, 2 => YoungDiagram.ofRowLensFin ![3, 3] (by decide)
  | 3, 3 => YoungDiagram.ofRowLensFin ![3, 3, 1] (by decide)
  | _, _ => ⊥

theorem ex28Diagram_def (i j : Fin 4) : ex28Diagram i j =
    match i.1, j.1 with
    | 0, _ => ⊥ | _, 0 => ⊥ | 1, 1 => ⊥
    | 1, 2 => YoungDiagram.ofRowLensFin ![2] (by decide)
    | 1, 3 => YoungDiagram.ofRowLensFin ![3] (by decide)
    | 2, 1 => YoungDiagram.ofRowLensFin ![1] (by decide)
    | 2, 2 => YoungDiagram.ofRowLensFin ![3, 1] (by decide)
    | 2, 3 => YoungDiagram.ofRowLensFin ![3, 2] (by decide)
    | 3, 1 => YoungDiagram.ofRowLensFin ![3] (by decide)
    | 3, 2 => YoungDiagram.ofRowLensFin ![3, 3] (by decide)
    | 3, 3 => YoungDiagram.ofRowLensFin ![3, 3, 1] (by decide)
    | _, _ => ⊥ := by rfl

private theorem ex28Diagram_colLen (i j : Fin 4) : (ex28Diagram i j).colLen 0 ≤ 5 := by
  fin_cases i <;> fin_cases j <;> simp only [ex28Diagram_def] <;>
    first | (rw [YoungDiagram.colLen_bot]; omega) |
      exact (YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by omega)

private theorem ex28Diagram_rowLen (i j : Fin 4) (r : ℕ) :
    (ex28Diagram i j).rowLen r =
      match i.1, j.1, r with
      | 1, 2, 0 => 2 | 1, 3, 0 => 3
      | 2, 1, 0 => 1 | 2, 2, 0 => 3 | 2, 2, 1 => 1 | 2, 3, 0 => 3 | 2, 3, 1 => 2
      | 3, 1, 0 => 3 | 3, 2, 0 => 3 | 3, 2, 1 => 3 | 3, 3, 0 => 3 | 3, 3, 1 => 3 | 3, 3, 2 => 1
      | _, _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> rcases r with _ | _ | _ | r <;>
    simp [ex28Diagram_def, rowLen_ofRowLensFin_nat]

/-- **Example 2.9 (`L960–1028`)**: `ex28Diagram` is the unique `F^row`-growth diagram for
`ex28Matrix` with `⊥` top/left boundaries, yielding `(rskEquiv rowGrowthRules 3 3 ex28Matrix)` of
shape `(3, 3, 1)` with `P = [[0,0,0],[1,1,2],[2]]` and `Q = [[0,0,0],[1,1,1],[2]]`. -/
theorem example_2_8 :
    IsGrowthDiagram rowGrowthRules ex28Matrix ex28Diagram ∧
    (∀ i : Fin 4, ex28Diagram i 0 = ⊥) ∧ (∀ j : Fin 4, ex28Diagram 0 j = ⊥) ∧
    ex28Diagram = skewRSKDiagram rowGrowthRules ex28Matrix
      (default : TauCeti.BoundedSkewSSYT 3 ⊥ ⊥) (default : TauCeti.BoundedSkewSSYT 3 ⊥ ⊥) ∧
    (rskEquiv rowGrowthRules 3 3 ex28Matrix).1 = YoungDiagram.ofRowLensFin ![3, 3, 1] (by decide) ∧
    (∀ r c : ℕ, (rskEquiv rowGrowthRules 3 3 ex28Matrix).2.1.1 r c =
      match r, c with
      | 0, 0 | 0, 1 | 0, 2 => 0
      | 1, 0 | 1, 1 => 1
      | 1, 2 | 2, 0 => 2
      | _, _ => 0) ∧
    (∀ r c : ℕ, (rskEquiv rowGrowthRules 3 3 ex28Matrix).2.2.1 r c =
      match r, c with
      | 0, 0 | 0, 1 | 0, 2 => 0
      | 1, 0 | 1, 1 | 1, 2 => 1
      | 2, 0 => 2
      | _, _ => 0) := by
  have hL : ∀ i : Fin 3, (ex28Diagram i.succ 0).InterlacedBy (ex28Diagram i.castSucc 0) := by
    intro i; fin_cases i <;> simp [ex28Diagram_def]
  have hT : ∀ j : Fin 3, (ex28Diagram 0 j.succ).InterlacedBy (ex28Diagram 0 j.castSucc) := by
    intro j; fin_cases j <;> simp [ex28Diagram_def]
  have hsq : ∀ (i j : Fin 3), IsLocalGrowthSquare rowGrowthRules
      (ex28Diagram i.castSucc j.castSucc) (ex28Diagram i.castSucc j.succ)
      (ex28Diagram i.succ j.castSucc) (ex28Diagram i.succ j.succ) (ex28Matrix i j) := by
    intro i j
    refine isLocalGrowthSquare_row_of ?_ ?_ (ex28Diagram_colLen _ _) (ex28Diagram_colLen _ _)
      (ex28Diagram_colLen _ _) ?_ (fun r ↦ ?_)
    · apply interlacedBy_of_lt (N := 5) (ex28Diagram_colLen _ _) (ex28Diagram_colLen _ _)
      intro k; simp only [ex28Diagram_rowLen]; revert i j k; decide
    · apply interlacedBy_of_lt (N := 5) (ex28Diagram_colLen _ _) (ex28Diagram_colLen _ _)
      intro k; simp only [ex28Diagram_rowLen]; revert i j k; decide
    · simp only [ex28Diagram_rowLen, ex28Matrix_apply]; revert i j; decide
    · simp only [ex28Diagram_rowLen]; revert i j r; decide
  have hG : IsGrowthDiagram rowGrowthRules ex28Matrix ex28Diagram :=
    isGrowthDiagram_of_squares rowGrowthRules ex28Matrix ex28Diagram hL hT hsq
  have h0L : ∀ i : Fin 4, ex28Diagram i 0 = ⊥ := fun i ↦ by fin_cases i <;> rfl
  have h0T : ∀ j : Fin 4, ex28Diagram 0 j = ⊥ := fun j ↦ by fin_cases j <;> rfl
  obtain ⟨hGs, hLs, hTs, hν, hP, hQ⟩ := skewRSKDiagram_spec rowGrowthRules ex28Matrix
    (default : TauCeti.BoundedSkewSSYT 3 ⊥ ⊥) (default : TauCeti.BoundedSkewSSYT 3 ⊥ ⊥)
  have hbotL : ∀ i : Fin 4,
      skewRSKDiagram rowGrowthRules ex28Matrix
        (default : TauCeti.BoundedSkewSSYT 3 ⊥ ⊥) (default : TauCeti.BoundedSkewSSYT 3 ⊥ ⊥) i 0 =
        ⊥ := fun i ↦ by
    rw [hLs i]; ext ⟨r, c⟩
    simp [YoungDiagram.mem_horizontalChainEquivBoundedSkewSSYT_symm_apply]
  have hbotT : ∀ j : Fin 4,
      skewRSKDiagram rowGrowthRules ex28Matrix
        (default : TauCeti.BoundedSkewSSYT 3 ⊥ ⊥) (default : TauCeti.BoundedSkewSSYT 3 ⊥ ⊥) 0 j =
        ⊥ := fun j ↦ by
    rw [hTs j]; ext ⟨r, c⟩
    simp [YoungDiagram.mem_horizontalChainEquivBoundedSkewSSYT_symm_apply]
  have heq : ex28Diagram = skewRSKDiagram rowGrowthRules ex28Matrix
      (default : TauCeti.BoundedSkewSSYT 3 ⊥ ⊥) (default : TauCeti.BoundedSkewSSYT 3 ⊥ ⊥) :=
    isGrowthDiagram_unique_of_top_left hG hGs (fun i ↦ (h0L i).trans (hbotL i).symm)
      (fun j ↦ (h0T j).trans (hbotT j).symm)
  have hshape : (rskEquiv rowGrowthRules 3 3 ex28Matrix).1 =
      YoungDiagram.ofRowLensFin ![3, 3, 1] (by decide) := by
    rw [rskEquiv_def]; dsimp only; rw [hν, ← heq]; rfl
  rw [isGrowthDiagram_def, isSkewGrowth_def] at hGs
  have hP' := hP fun i ↦ hGs.1.2.2.1 i (Fin.last 3)
  have hQ' := hQ fun j ↦ hGs.1.2.2.2.1 (Fin.last 3) j
  refine ⟨hG, h0L, h0T, heq, hshape, fun r c ↦ ?_, fun r c ↦ ?_⟩
  · have hrsk : (rskEquiv rowGrowthRules 3 3 ex28Matrix).2.1.1 r c =
        (TauCeti.BoundedSkewSSYT.botEquiv 3 _
          (skewRSKEquiv rowGrowthRules 3 3 ⊥ ⊥ ⟨⊥, ex28Matrix, default, default⟩).2.1).1 r c :=
      congrArg (fun x : Σ ν, TauCeti.BoundedSSYT 3 ν × TauCeti.BoundedSSYT 3 ν ↦ x.2.1.1 r c)
        (rskEquiv_def rowGrowthRules 3 3 ex28Matrix)
    rw [hrsk, TauCeti.BoundedSkewSSYT.botEquiv_apply, hP'.1 r c, readP_apply, hbotT (Fin.last 3)]
    simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, ← heq, YoungDiagram.mem_iff_lt_rowLen,
      Finset.card_filter, Fin.sum_univ_three, ex28Diagram_rowLen]
    rcases r with _ | _ | _ | r <;> rcases c with _ | _ | _ | c <;>
      first | decide | simp
  · have hrsk : (rskEquiv rowGrowthRules 3 3 ex28Matrix).2.2.1 r c =
        (TauCeti.BoundedSkewSSYT.botEquiv 3 _
          (skewRSKEquiv rowGrowthRules 3 3 ⊥ ⊥ ⟨⊥, ex28Matrix, default, default⟩).2.2).1 r c :=
      congrArg (fun x : Σ ν, TauCeti.BoundedSSYT 3 ν × TauCeti.BoundedSSYT 3 ν ↦ x.2.2.1 r c)
        (rskEquiv_def rowGrowthRules 3 3 ex28Matrix)
    rw [hrsk, TauCeti.BoundedSkewSSYT.botEquiv_apply, hQ'.1 r c, readQ_apply, hbotL (Fin.last 3)]
    simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, ← heq, YoungDiagram.mem_iff_lt_rowLen,
      Finset.card_filter, Fin.sum_univ_three, ex28Diagram_rowLen]
    rcases r with _ | _ | _ | r <;> rcases c with _ | _ | _ | c <;>
      first | decide | simp

/-- Re-confirmation of **Example 2.11 (`L1103–1127`)**: stepwise `F^row` insertion of the biword
of `ex28Matrix` yields the same shape `(3, 3, 1)` and tableau `P` as Example 2.9. -/
theorem example_2_10 :
    biwordOfMatrix ex28Matrix = [(0, 1), (0, 2), (0, 2), (1, 0), (1, 0), (1, 1), (2, 0)] ∧
    let res := insertListSeq rowGrowthRules ⟨⊥, (default : TauCeti.BoundedSSYT 3 ⊥)⟩
      (biwordOfMatrix ex28Matrix |>.map Prod.snd)
    res.1 = YoungDiagram.ofRowLensFin ![3, 3, 1] (by decide) ∧
    (∀ r c : ℕ, res.2.1 r c =
      match r, c with
      | 0, 0 | 0, 1 | 0, 2 => 0
      | 1, 0 | 1, 1 => 1
      | 1, 2 | 2, 0 => 2
      | _, _ => 0) := by
  have hmat : (fun (i j : Fin 3) ↦ match i.1, j.1 with
      | 0, 1 => 2 | 0, 2 => 1 | 1, 0 => 1 | 1, 1 => 1 | 2, 0 => 2 | _, _ => 0) = ex28Matrix := by
    funext i j; fin_cases i <;> fin_cases j <;> rfl
  have hsum : biwordOfMatrix ex28Matrix = [(0, 1), (0, 2), (0, 2), (1, 0), (1, 0), (1, 1), (2, 0)] ∧
      insertListSeq rowGrowthRules ⟨⊥, (default : TauCeti.BoundedSSYT 3 ⊥)⟩
        (biwordOfMatrix ex28Matrix |>.map Prod.snd) =
      ⟨(rskEquiv rowGrowthRules 3 3 ex28Matrix).1,
        (rskEquiv rowGrowthRules 3 3 ex28Matrix).2.1⟩ := by
    rw [← hmat]; exact example_2_10_summary
  refine ⟨hsum.1, ?_, fun r c ↦ ?_⟩
  · have h1 := congrArg Sigma.fst hsum.2
    exact h1.trans example_2_8.2.2.2.2.1
  · have h2 := hsum.2
    have heq := congrArg (fun x : Σ ν, TauCeti.BoundedSSYT 3 ν ↦ x.2.1 r c) h2
    exact heq.trans (example_2_8.2.2.2.2.2.1 r c)

/-! ### Example 2.14 (`L1210–1297`) -/

/-- `3 × 3` matrix `A = [[1, 0, 0], [0, 0, 2], [0, 1, 0]]` of Example 2.14 (`L1213–1217`). -/
def ex214Matrix : Fin 3 → Fin 3 → ℕ := ![![1, 0, 0], ![0, 0, 2], ![0, 1, 0]]

@[simp] theorem ex214Matrix_apply (i j : Fin 3) :
    ex214Matrix i j = ![![1, 0, 0], ![0, 0, 2], ![0, 1, 0]] i j := by rfl

/-- Left skew SSYT `S` of Example 2.14 (`L1218–1222`): shape `(3, 2) / (2)`, entries
`row 0: [*, *, 1]`, `row 1: [1, 2]` (0-indexed). -/
def ex214S : TauCeti.BoundedSkewSSYT 3
    (YoungDiagram.ofRowLensFin ![2] (by decide))
    (YoungDiagram.ofRowLensFin ![3, 2] (by decide)) :=
  let entry : ℕ → ℕ → ℕ := fun r c ↦
    if r = 0 ∧ c = 2 then 1 else if r = 1 ∧ c = 0 then 1 else if r = 1 ∧ c = 1 then 2 else 0
  have hin : ∀ r c, (r, c) ∈ YoungDiagram.ofRowLensFin ![2] (by decide) ↔ r = 0 ∧ c < 2 := by
    intro r c; rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_ofRowLensFin_nat]
    match r with | 0 => simp | k + 1 => simp
  have hout : ∀ r c, (r, c) ∈ YoungDiagram.ofRowLensFin ![3, 2] (by decide) ↔
      (r = 0 ∧ c < 3) ∨ (r = 1 ∧ c < 2) := by
    intro r c; rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_ofRowLensFin_nat]
    match r with | 0 | 1 => simp | k + 2 => simp
  ⟨{ entry := entry
     le := fun ⟨r, c⟩ h ↦ by rw [hin] at h; rw [hout]; exact Or.inl ⟨h.1, by omega⟩
     row_weak' := fun {r j₁ j₂} hj h1 h2 ↦ by
       rw [hin] at h1; rw [hout] at h2; dsimp [entry]; split_ifs <;> omega
     col_strict' := fun {i₁ i₂ c} hi h1 h2 ↦ by
       rw [hin] at h1; rw [hout] at h2; dsimp [entry]; split_ifs <;> omega
     zeros_inner' := fun {r c} h ↦ by
       rw [hin] at h; dsimp [entry]; split_ifs <;> omega
     zeros' := fun {r c} h ↦ by
       rw [hout] at h; dsimp [entry]; split_ifs <;> omega },
   fun r c h ↦ by change entry r c < 3; dsimp [entry]; split_ifs <;> omega⟩

@[simp] theorem ex214S_apply (r c : ℕ) : ex214S.1 r c =
    if r = 0 ∧ c = 2 then 1 else if r = 1 ∧ c = 0 then 1
    else if r = 1 ∧ c = 1 then 2 else 0 := by rfl

/-- Top skew SSYT `T` of Example 2.14 (`L1223–1227`): shape `(4, 1) / (2)`, entries
`row 0: [*, *, 0, 2]`, `row 1: [1]` (0-indexed). -/
def ex214T : TauCeti.BoundedSkewSSYT 3
    (YoungDiagram.ofRowLensFin ![2] (by decide))
    (YoungDiagram.ofRowLensFin ![4, 1] (by decide)) :=
  let entry : ℕ → ℕ → ℕ := fun r c ↦
    if r = 0 ∧ c = 2 then 0 else if r = 0 ∧ c = 3 then 2 else if r = 1 ∧ c = 0 then 1 else 0
  have hin : ∀ r c, (r, c) ∈ YoungDiagram.ofRowLensFin ![2] (by decide) ↔ r = 0 ∧ c < 2 := by
    intro r c; rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_ofRowLensFin_nat]
    match r with | 0 => simp | k + 1 => simp
  have hout : ∀ r c, (r, c) ∈ YoungDiagram.ofRowLensFin ![4, 1] (by decide) ↔
      (r = 0 ∧ c < 4) ∨ (r = 1 ∧ c < 1) := by
    intro r c; rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_ofRowLensFin_nat]
    match r with | 0 | 1 => simp | k + 2 => simp
  ⟨{ entry := entry
     le := fun ⟨r, c⟩ h ↦ by rw [hin] at h; rw [hout]; exact Or.inl ⟨h.1, by omega⟩
     row_weak' := fun {r j₁ j₂} hj h1 h2 ↦ by
       rw [hin] at h1; rw [hout] at h2; dsimp [entry]; split_ifs <;> omega
     col_strict' := fun {i₁ i₂ c} hi h1 h2 ↦ by
       rw [hin] at h1; rw [hout] at h2; dsimp [entry]; split_ifs <;> omega
     zeros_inner' := fun {r c} h ↦ by
       rw [hin] at h; dsimp [entry]; split_ifs <;> omega
     zeros' := fun {r c} h ↦ by
       rw [hout] at h; dsimp [entry]; split_ifs <;> omega },
   fun r c h ↦ by change entry r c < 3; dsimp [entry]; split_ifs <;> omega⟩

@[simp] theorem ex214T_apply (r c : ℕ) : ex214T.1 r c =
    if r = 0 ∧ c = 2 then 0 else if r = 0 ∧ c = 3 then 2
    else if r = 1 ∧ c = 0 then 1 else 0 := by rfl

/-- `4 × 4` `F^row`-growth diagram of Example 2.14 (`L1237–1255`). -/
def ex214Diagram (i j : Fin 4) : YoungDiagram :=
  match i.1, j.1 with
  | 0, 0 => YoungDiagram.ofRowLensFin ![2] (by decide)
  | 0, 1 => YoungDiagram.ofRowLensFin ![3] (by decide)
  | 0, 2 => YoungDiagram.ofRowLensFin ![3, 1] (by decide)
  | 0, 3 => YoungDiagram.ofRowLensFin ![4, 1] (by decide)
  | 1, 0 => YoungDiagram.ofRowLensFin ![2] (by decide)
  | 1, 1 => YoungDiagram.ofRowLensFin ![4] (by decide)
  | 1, 2 => YoungDiagram.ofRowLensFin ![4, 1] (by decide)
  | 1, 3 => YoungDiagram.ofRowLensFin ![4, 2] (by decide)
  | 2, 0 => YoungDiagram.ofRowLensFin ![3, 1] (by decide)
  | 2, 1 => YoungDiagram.ofRowLensFin ![4, 2] (by decide)
  | 2, 2 => YoungDiagram.ofRowLensFin ![4, 2, 1] (by decide)
  | 2, 3 => YoungDiagram.ofRowLensFin ![6, 2, 2] (by decide)
  | 3, 0 => YoungDiagram.ofRowLensFin ![3, 2] (by decide)
  | 3, 1 => YoungDiagram.ofRowLensFin ![4, 2, 1] (by decide)
  | 3, 2 => YoungDiagram.ofRowLensFin ![5, 2, 1, 1] (by decide)
  | 3, 3 => YoungDiagram.ofRowLensFin ![6, 3, 2, 1] (by decide)
  | _, _ => ⊥

theorem ex214Diagram_def (i j : Fin 4) : ex214Diagram i j =
    match i.1, j.1 with
    | 0, 0 => YoungDiagram.ofRowLensFin ![2] (by decide)
    | 0, 1 => YoungDiagram.ofRowLensFin ![3] (by decide)
    | 0, 2 => YoungDiagram.ofRowLensFin ![3, 1] (by decide)
    | 0, 3 => YoungDiagram.ofRowLensFin ![4, 1] (by decide)
    | 1, 0 => YoungDiagram.ofRowLensFin ![2] (by decide)
    | 1, 1 => YoungDiagram.ofRowLensFin ![4] (by decide)
    | 1, 2 => YoungDiagram.ofRowLensFin ![4, 1] (by decide)
    | 1, 3 => YoungDiagram.ofRowLensFin ![4, 2] (by decide)
    | 2, 0 => YoungDiagram.ofRowLensFin ![3, 1] (by decide)
    | 2, 1 => YoungDiagram.ofRowLensFin ![4, 2] (by decide)
    | 2, 2 => YoungDiagram.ofRowLensFin ![4, 2, 1] (by decide)
    | 2, 3 => YoungDiagram.ofRowLensFin ![6, 2, 2] (by decide)
    | 3, 0 => YoungDiagram.ofRowLensFin ![3, 2] (by decide)
    | 3, 1 => YoungDiagram.ofRowLensFin ![4, 2, 1] (by decide)
    | 3, 2 => YoungDiagram.ofRowLensFin ![5, 2, 1, 1] (by decide)
    | 3, 3 => YoungDiagram.ofRowLensFin ![6, 3, 2, 1] (by decide)
    | _, _ => ⊥ := by rfl

private theorem ex214Diagram_colLen (i j : Fin 4) : (ex214Diagram i j).colLen 0 ≤ 5 := by
  fin_cases i <;> fin_cases j <;> simp only [ex214Diagram_def] <;>
    exact (YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by omega)

private theorem ex214Diagram_rowLen (i j : Fin 4) (r : ℕ) :
    (ex214Diagram i j).rowLen r =
      match i.1, j.1, r with
      | 0, 0, 0 => 2
      | 0, 1, 0 => 3
      | 0, 2, 0 => 3 | 0, 2, 1 => 1
      | 0, 3, 0 => 4 | 0, 3, 1 => 1
      | 1, 0, 0 => 2
      | 1, 1, 0 => 4
      | 1, 2, 0 => 4 | 1, 2, 1 => 1
      | 1, 3, 0 => 4 | 1, 3, 1 => 2
      | 2, 0, 0 => 3 | 2, 0, 1 => 1
      | 2, 1, 0 => 4 | 2, 1, 1 => 2
      | 2, 2, 0 => 4 | 2, 2, 1 => 2 | 2, 2, 2 => 1
      | 2, 3, 0 => 6 | 2, 3, 1 => 2 | 2, 3, 2 => 2
      | 3, 0, 0 => 3 | 3, 0, 1 => 2
      | 3, 1, 0 => 4 | 3, 1, 1 => 2 | 3, 1, 2 => 1
      | 3, 2, 0 => 5 | 3, 2, 1 => 2 | 3, 2, 2 => 1 | 3, 2, 3 => 1
      | 3, 3, 0 => 6 | 3, 3, 1 => 3 | 3, 3, 2 => 2 | 3, 3, 3 => 1
      | _, _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> rcases r with _ | _ | _ | _ | r <;>
    simp [ex214Diagram_def, rowLen_ofRowLensFin_nat]

/-- **Example 2.14 (`L1210–1297`)**: `ex214Diagram` is the unique `F^row`-growth diagram for
`(ex214Matrix, ex214S, ex214T)`, yielding `skewRSKEquiv` of shape `(6, 3, 2, 1)` and exact
skew tableaux `P` (`row 0: [*,*,*,*,1,1]; row 1: [*,0,2]; row 2: [1,1]; row 3: [2]`) and `Q`
(`row 0: [*,*,*,0,1,2]; row 1: [*,*,2]; row 2: [0,2]; row 3: [1]`). -/
theorem example_2_14 :
    IsGrowthDiagram rowGrowthRules ex214Matrix ex214Diagram ∧
    (∀ i : Fin 4, ex214Diagram i 0 =
      ((YoungDiagram.horizontalChainEquivBoundedSkewSSYT 3 _ _).symm ex214S).1 i) ∧
    (∀ j : Fin 4, ex214Diagram 0 j =
      ((YoungDiagram.horizontalChainEquivBoundedSkewSSYT 3 _ _).symm ex214T).1 j) ∧
    ex214Diagram = skewRSKDiagram rowGrowthRules ex214Matrix ex214S ex214T ∧
    (let res := skewRSKEquiv rowGrowthRules 3 3 _ _ ⟨_, ex214Matrix, ex214S, ex214T⟩
     res.1 = YoungDiagram.ofRowLensFin ![6, 3, 2, 1] (by decide) ∧
     (∀ r c : ℕ, res.2.1.1 r c =
       match r, c with
       | 0, 4 | 0, 5 => 1
       | 1, 1 => 0
       | 1, 2 => 2
       | 2, 0 | 2, 1 => 1
       | 3, 0 => 2
       | _, _ => 0) ∧
     (∀ r c : ℕ, res.2.2.1 r c =
       match r, c with
       | 0, 3 => 0
       | 0, 4 => 1
       | 0, 5 => 2
       | 1, 2 => 2
       | 2, 0 => 0
       | 2, 1 => 2
       | 3, 0 => 1
       | _, _ => 0)) := by
  have hL : ∀ i : Fin 3, (ex214Diagram i.succ 0).InterlacedBy (ex214Diagram i.castSucc 0) := by
    intro i; apply interlacedBy_of_lt (N := 5) (ex214Diagram_colLen _ _) (ex214Diagram_colLen _ _)
    intro k; simp only [ex214Diagram_rowLen]; revert i k; decide
  have hT : ∀ j : Fin 3, (ex214Diagram 0 j.succ).InterlacedBy (ex214Diagram 0 j.castSucc) := by
    intro j; apply interlacedBy_of_lt (N := 5) (ex214Diagram_colLen _ _) (ex214Diagram_colLen _ _)
    intro k; simp only [ex214Diagram_rowLen]; revert j k; decide
  have hsq : ∀ (i j : Fin 3), IsLocalGrowthSquare rowGrowthRules
      (ex214Diagram i.castSucc j.castSucc) (ex214Diagram i.castSucc j.succ)
      (ex214Diagram i.succ j.castSucc) (ex214Diagram i.succ j.succ) (ex214Matrix i j) := by
    intro i j
    refine isLocalGrowthSquare_row_of ?_ ?_ (ex214Diagram_colLen _ _) (ex214Diagram_colLen _ _)
      (ex214Diagram_colLen _ _) ?_ (fun r ↦ ?_)
    · apply interlacedBy_of_lt (N := 5) (ex214Diagram_colLen _ _) (ex214Diagram_colLen _ _)
      intro k; simp only [ex214Diagram_rowLen]; revert i j k; decide
    · apply interlacedBy_of_lt (N := 5) (ex214Diagram_colLen _ _) (ex214Diagram_colLen _ _)
      intro k; simp only [ex214Diagram_rowLen]; revert i j k; decide
    · simp only [ex214Diagram_rowLen, ex214Matrix_apply]; revert i j; decide
    · simp only [ex214Diagram_rowLen]; revert i j r; decide
  have hG : IsGrowthDiagram rowGrowthRules ex214Matrix ex214Diagram :=
    isGrowthDiagram_of_squares rowGrowthRules ex214Matrix ex214Diagram hL hT hsq
  have hSL : ∀ i : Fin 4, ex214Diagram i 0 =
      ((YoungDiagram.horizontalChainEquivBoundedSkewSSYT 3 _ _).symm ex214S).1 i := by
    intro i; apply yd_eq_of_lt (N := 3) (by
        fin_cases i <;> simp only [ex214Diagram_def] <;>
          exact (YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by omega)) (by
        rw [← not_lt, ← YoungDiagram.mem_iff_lt_colLen,
          YoungDiagram.mem_horizontalChainEquivBoundedSkewSSYT_symm_apply]
        rintro ⟨ho, _⟩; rw [YoungDiagram.mem_ofRowLensFin_iff] at ho; obtain ⟨hr, _⟩ := ho; omega)
    intro r; refine ex_nat_eq_of_forall_lt_iff fun c ↦ ?_
    rw [← YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.mem_iff_lt_rowLen,
      YoungDiagram.mem_horizontalChainEquivBoundedSkewSSYT_symm_apply]
    by_cases hc : c < 3
    · obtain ⟨k, rfl⟩ : ∃ k : Fin 3, k.1 = c := ⟨⟨c, hc⟩, rfl⟩
      simp only [YoungDiagram.mem_iff_lt_rowLen, ex214Diagram_rowLen,
        rowLen_ofRowLensFin_nat, ex214S_apply]
      revert i r k; decide
    · have h1 : (r.1, c) ∉ ex214Diagram i 0 := by
        rw [YoungDiagram.mem_iff_lt_rowLen]
        fin_cases i <;> fin_cases r <;> simp [ex214Diagram_rowLen] <;> omega
      have h2 : (r.1, c) ∉ YoungDiagram.ofRowLensFin ![3, 2] (by decide) := by
        rw [YoungDiagram.mem_iff_lt_rowLen]
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat] <;> omega
      simp [h1, h2]
  have hST : ∀ j : Fin 4, ex214Diagram 0 j =
      ((YoungDiagram.horizontalChainEquivBoundedSkewSSYT 3 _ _).symm ex214T).1 j := by
    intro j; apply yd_eq_of_lt (N := 3) (by
        fin_cases j <;> simp only [ex214Diagram_def] <;>
          exact (YoungDiagram.colLen_zero_ofRowLensFin_le _ _).trans (by omega)) (by
        rw [← not_lt, ← YoungDiagram.mem_iff_lt_colLen,
          YoungDiagram.mem_horizontalChainEquivBoundedSkewSSYT_symm_apply]
        rintro ⟨ho, _⟩; rw [YoungDiagram.mem_ofRowLensFin_iff] at ho; obtain ⟨hr, _⟩ := ho; omega)
    intro r; refine ex_nat_eq_of_forall_lt_iff fun c ↦ ?_
    rw [← YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.mem_iff_lt_rowLen,
      YoungDiagram.mem_horizontalChainEquivBoundedSkewSSYT_symm_apply]
    by_cases hc : c < 4
    · obtain ⟨k, rfl⟩ : ∃ k : Fin 4, k.1 = c := ⟨⟨c, hc⟩, rfl⟩
      simp only [YoungDiagram.mem_iff_lt_rowLen, ex214Diagram_rowLen,
        rowLen_ofRowLensFin_nat, ex214T_apply]
      revert j r k; decide
    · have h1 : (r.1, c) ∉ ex214Diagram 0 j := by
        rw [YoungDiagram.mem_iff_lt_rowLen]
        fin_cases j <;> fin_cases r <;> simp [ex214Diagram_rowLen] <;> omega
      have h2 : (r.1, c) ∉ YoungDiagram.ofRowLensFin ![4, 1] (by decide) := by
        rw [YoungDiagram.mem_iff_lt_rowLen]
        fin_cases r <;> simp [rowLen_ofRowLensFin_nat] <;> omega
      simp [h1, h2]
  obtain ⟨hGs, hLs, hTs, hν, hP, hQ⟩ :=
    skewRSKDiagram_spec rowGrowthRules ex214Matrix ex214S ex214T
  have heq : ex214Diagram = skewRSKDiagram rowGrowthRules ex214Matrix ex214S ex214T :=
    isGrowthDiagram_unique_of_top_left hG hGs (fun i ↦ (hSL i).trans (hLs i).symm)
      (fun j ↦ (hST j).trans (hTs j).symm)
  have hshape : (skewRSKEquiv rowGrowthRules 3 3 _ _ ⟨_, ex214Matrix, ex214S, ex214T⟩).1 =
      YoungDiagram.ofRowLensFin ![6, 3, 2, 1] (by decide) := by
    rw [hν, ← heq]; rfl
  rw [isGrowthDiagram_def, isSkewGrowth_def] at hGs
  have hP' := hP fun i ↦ hGs.1.2.2.1 i (Fin.last 3)
  have hQ' := hQ fun j ↦ hGs.1.2.2.2.1 (Fin.last 3) j
  have h33 : skewRSKDiagram rowGrowthRules ex214Matrix ex214S ex214T (Fin.last 3) (Fin.last 3) =
      ex214Diagram 3 3 := congrFun (congrFun heq.symm 3) 3
  have h03 : skewRSKDiagram rowGrowthRules ex214Matrix ex214S ex214T 0 (Fin.last 3) =
      ex214Diagram 0 3 := congrFun (congrFun heq.symm 0) 3
  have h30 : skewRSKDiagram rowGrowthRules ex214Matrix ex214S ex214T (Fin.last 3) 0 =
      ex214Diagram 3 0 := congrFun (congrFun heq.symm 3) 0
  have hkP : ∀ k : Fin 3,
      skewRSKDiagram rowGrowthRules ex214Matrix ex214S ex214T k.succ (Fin.last 3) =
        ex214Diagram k.succ 3 :=
    fun k ↦ congrFun (congrFun heq.symm k.succ) 3
  have hkQ : ∀ k : Fin 3,
      skewRSKDiagram rowGrowthRules ex214Matrix ex214S ex214T (Fin.last 3) k.succ =
        ex214Diagram 3 k.succ :=
    fun k ↦ congrFun (congrFun heq.symm 3) k.succ
  have h33_r : ∀ k, (ex214Diagram 3 3).rowLen k =
      match k with | 0 => 6 | 1 => 3 | 2 => 2 | 3 => 1 | _ => 0 := fun k ↦ by
    rw [ex214Diagram_rowLen]; rcases k with _ | _ | _ | _ | k <;> rfl
  have h03_r : ∀ k, (ex214Diagram 0 3).rowLen k =
      match k with | 0 => 4 | 1 => 1 | _ => 0 := fun k ↦ by
    rw [ex214Diagram_rowLen]; rcases k with _ | _ | _ | _ | k <;> rfl
  have h13_r : ∀ k, (ex214Diagram (0 : Fin 3).succ 3).rowLen k =
      match k with | 0 => 4 | 1 => 2 | _ => 0 := fun k ↦ by
    rw [ex214Diagram_rowLen]; rcases k with _ | _ | _ | _ | k <;> rfl
  have h23_r : ∀ k, (ex214Diagram (1 : Fin 3).succ 3).rowLen k =
      match k with | 0 => 6 | 1 => 2 | 2 => 2 | _ => 0 := fun k ↦ by
    rw [ex214Diagram_rowLen]; rcases k with _ | _ | _ | _ | k <;> rfl
  have h30_r : ∀ k, (ex214Diagram 3 0).rowLen k =
      match k with | 0 => 3 | 1 => 2 | _ => 0 := fun k ↦ by
    rw [ex214Diagram_rowLen]; rcases k with _ | _ | _ | _ | k <;> rfl
  have h31_r : ∀ k, (ex214Diagram 3 (0 : Fin 3).succ).rowLen k =
      match k with | 0 => 4 | 1 => 2 | 2 => 1 | _ => 0 := fun k ↦ by
    rw [ex214Diagram_rowLen]; rcases k with _ | _ | _ | _ | k <;> rfl
  have h32_r : ∀ k, (ex214Diagram 3 (1 : Fin 3).succ).rowLen k =
      match k with | 0 => 5 | 1 => 2 | 2 => 1 | 3 => 1 | _ => 0 := fun k ↦ by
    rw [ex214Diagram_rowLen]; rcases k with _ | _ | _ | _ | k <;> rfl
  refine ⟨hG, hSL, hST, heq, hshape, fun r c ↦ ?_, fun r c ↦ ?_⟩
  · rw [hP'.1 r c, readP_apply, h33, h03]
    simp only [hkP, Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      Finset.card_filter, Fin.sum_univ_three]
    change (if c < (ex214Diagram 3 3).rowLen r ∧ ¬c < (ex214Diagram 0 3).rowLen r then
      (if ¬c < (ex214Diagram (0 : Fin 3).succ 3).rowLen r then 1 else 0) +
      (if ¬c < (ex214Diagram (1 : Fin 3).succ 3).rowLen r then 1 else 0) +
      (if ¬c < (ex214Diagram 3 3).rowLen r then 1 else 0) else 0) = _
    rw [h33_r, h03_r, h13_r, h23_r]
    rcases r with _ | _ | _ | _ | r <;> rcases c with _ | _ | _ | _ | _ | _ | c <;>
      first | decide | simp
  · rw [hQ'.1 r c, readQ_apply, h33, h30]
    simp only [hkQ, Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      Finset.card_filter, Fin.sum_univ_three]
    change (if c < (ex214Diagram 3 3).rowLen r ∧ ¬c < (ex214Diagram 3 0).rowLen r then
      (if ¬c < (ex214Diagram 3 (0 : Fin 3).succ).rowLen r then 1 else 0) +
      (if ¬c < (ex214Diagram 3 (1 : Fin 3).succ).rowLen r then 1 else 0) +
      (if ¬c < (ex214Diagram 3 3).rowLen r then 1 else 0) else 0) = _
    rw [h33_r, h30_r, h31_r, h32_r]
    rcases r with _ | _ | _ | _ | r <;> rcases c with _ | _ | _ | _ | _ | _ | c <;>
      first | decide | simp

end Papers.arxiv_2404_04014
