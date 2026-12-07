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

public import Papers.arxiv_2404_04014.TriangularGrid
public import Papers.arxiv_2404_04014.TriangularInsertion

/-!
# Worked Triangular Growth Examples in Section 3.2 (Examples 3.3 and 3.7)

Formalization of the two worked triangular growth examples in Section 3.2 of Florian
Schreier-Aigner, *Growth diagram proofs for the Littlewood identities*, `arXiv:2404.04014v1`
(`Littlewood_revisited.tex`, `L1763–2117`):

1. **Example 3.3 (`ex:triangular growths`, `L1763–1899`)**: the `3 × 3` upper-triangular array
   `ex32Array` (`C_{0,2} = 1, C_{1,1} = 1`), its four associated triangular growths
   `ex32Growth1`, `ex32Growth2`, `ex32Growth3`, `ex32Growth4`, verification of their bottom-right
   shapes and `readStraightP` tableau `[[1,2],[3]]` (`0`-indexed `[[0,1],[2]]`), and full upper-
   triangular classification (`example_3_2_classification`).
2. **Example 3.7 (`L2035–2117`)**: the `4 × 4` upper-triangular array `ex37Array`, the skew dual
   tableau `ex37S` of shape `(5,4,1)/(3,1)` and its transpose `ex37STranspose`, verification of
   the paper's diagram `ex37PaperDiagram` (top boundary, horizontal/vertical strip edges, all `14`
   valid vertex size equations, and `readP` tableau `P` of shape `(6,5,5,3,1)`) together with its
   vertex `(2,4)` and square `(1,3)` size discrepancy (`19 ≠ 20`, `26 ≠ 27`), and the repaired
   diagram `ex37RepairedDiagram` satisfying `IsSkewTriangularDualGrowth` and all local square
   and diagonal size laws (`example_3_7_repaired_diagram`).

All declarations in this module rely only on standard Lean axioms.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2404_04014

/-! ### Private Diagram-Construction and Verification Helpers -/

private theorem nat_eq_of_lt_iff {a b : ℕ} (h : ∀ k, k < a ↔ k < b) : a = b :=
  le_antisymm (not_lt.mp fun hlt ↦ lt_irrefl b ((h b).mp hlt))
    (not_lt.mp fun hlt ↦ lt_irrefl a ((h a).mpr hlt))

private def mkYD {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f := by decide) : YoungDiagram :=
  YoungDiagram.ofRowLensFin f hf

@[simp] private theorem rowLen_mkYD {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f) (r : ℕ) :
    (mkYD f hf).rowLen r = if h : r < n then f ⟨r, h⟩ else 0 := by
  rw [mkYD]; split_ifs with h
  · exact YoungDiagram.rowLen_ofRowLensFin f hf ⟨r, h⟩
  · exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le f hf (Nat.not_lt.mp h)

@[simp] private theorem mem_mkYD_iff {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f) (r c : ℕ) :
    (r, c) ∈ mkYD f hf ↔ ∃ h : r < n, c < f ⟨r, h⟩ := by
  rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_mkYD]; split_ifs with h <;> simp [h]

@[simp] private theorem card_mkYD {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f) :
    (mkYD f hf).card = ∑ i : Fin n, f i :=
  YoungDiagram.card_ofRowLensFin f hf

private theorem interlacedBy_of_rowLen_le6 {μ ν : YoungDiagram}
    (hμ : μ.rowLen 6 = 0) (hν : ν.rowLen 6 = 0)
    (h : ∀ i : Fin 6, ν.rowLen (i.1 + 1) ≤ μ.rowLen i.1 ∧ μ.rowLen i.1 ≤ ν.rowLen i.1) :
    ν.InterlacedBy μ := by
  rw [YoungDiagram.interlacedBy_iff]; intro i
  by_cases hi : i < 6
  · exact h ⟨i, hi⟩
  · have h1 : μ.rowLen i ≤ 0 := hμ ▸ μ.rowLen_anti 6 i (by omega)
    have h2 : ν.rowLen (i + 1) ≤ 0 := hν ▸ ν.rowLen_anti 6 (i + 1) (by omega)
    have h3 : ν.rowLen i ≤ 0 := hν ▸ ν.rowLen_anti 6 i (by omega)
    omega

private theorem isVerticalStrip_of_rowLen_le6 {μ ν : YoungDiagram}
    (hμ : μ.rowLen 6 = 0) (hν : ν.rowLen 6 = 0)
    (h : ∀ i : Fin 6, μ.rowLen i.1 ≤ ν.rowLen i.1 ∧ ν.rowLen i.1 ≤ μ.rowLen i.1 + 1) :
    ν.IsVerticalStrip μ := by
  rw [YoungDiagram.isVerticalStrip_iff]; intro i
  by_cases hi : i < 6
  · exact h ⟨i, hi⟩
  · have h1 : μ.rowLen i ≤ 0 := hμ ▸ μ.rowLen_anti 6 i (by omega)
    have h2 : ν.rowLen i ≤ 0 := hν ▸ ν.rowLen_anti 6 i (by omega)
    omega

private theorem card_filter_fin3 (p : Fin 3 → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (if p 0 then 1 else 0) + (if p 1 then 1 else 0) + (if p 2 then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_three]

private theorem card_filter_fin4 (p : Fin 4 → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (if p 0 then 1 else 0) + (if p 1 then 1 else 0) +
        (if p 2 then 1 else 0) + (if p 3 then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_four]

private theorem yd_eq_one_of_card_eq_one {μ : YoungDiagram} (hc : μ.card = 1) :
    μ = mkYD ![1] := by
  have hr1 : μ.rowLen 1 = 0 := by
    by_contra hne
    have h0 : (0, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr
      (lt_of_lt_of_le (Nat.pos_of_ne_zero hne) (μ.rowLen_anti 0 1 (by omega)))
    have h1 : (1, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
    have hsub : ({(0, 0), (1, 0)} : Finset (ℕ × ℕ)) ⊆ μ.cells := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simpa [YoungDiagram.mem_cells]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair (by decide)] at hle; change 2 ≤ μ.card at hle; omega
  have hcol : μ.colLen 0 ≤ 1 := by
    rw [← not_lt, ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]; omega
  have hsum := YoungDiagram.card_eq_sum_range_rowLen μ hcol
  rw [Finset.sum_range_one] at hsum
  exact YoungDiagram.rowLen_injective (funext fun r ↦ by
    rcases r with _ | r
    · simp only [rowLen_mkYD, Nat.lt_one_iff, ↓reduceDIte]; change μ.rowLen 0 = (![1] : Fin 1 → ℕ) 0
      have h1 : (![1] : Fin 1 → ℕ) 0 = 1 := rfl; omega
    · simp only [rowLen_mkYD, show ¬ r + 1 < 1 by omega, ↓reduceDIte]
      exact μ.rowLen_eq_zero_of_colLen_le (by omega))

private theorem yd_eq_two_of_card_eq_two {μ : YoungDiagram} (hc : μ.card = 2) :
    μ = mkYD ![2] ∨ μ = mkYD ![1, 1] := by
  have hr2 : μ.rowLen 2 = 0 := by
    by_contra hne
    have h2 : (2, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
    have h1 : (1, 0) ∈ μ := μ.up_left_mem (by omega) le_rfl h2
    have h0 : (0, 0) ∈ μ := μ.up_left_mem (by omega) le_rfl h2
    have hsub : ({(0, 0), (1, 0), (2, 0)} : Finset (ℕ × ℕ)) ⊆ μ.cells := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simpa [YoungDiagram.mem_cells]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)] at hle
    change 3 ≤ μ.card at hle; omega
  have hcol : μ.colLen 0 ≤ 2 := by
    rw [← not_lt, ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]; omega
  have hsum := YoungDiagram.card_eq_sum_range_rowLen μ hcol
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have hanti := μ.rowLen_anti 0 1 (by omega)
  have hcases : (μ.rowLen 0 = 2 ∧ μ.rowLen 1 = 0) ∨ (μ.rowLen 0 = 1 ∧ μ.rowLen 1 = 1) := by omega
  rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; exact YoungDiagram.rowLen_injective (funext fun r ↦ by
      rcases r with _ | _ | r
      · simp [rowLen_mkYD, h0]
      · simp [rowLen_mkYD, h1]
      · simp only [rowLen_mkYD, show ¬ r + 2 < 1 by omega, ↓reduceDIte]
        exact μ.rowLen_eq_zero_of_colLen_le (by omega))
  · right; exact YoungDiagram.rowLen_injective (funext fun r ↦ by
      rcases r with _ | _ | r
      · simp [rowLen_mkYD, h0]
      · simp [rowLen_mkYD, h1]
      · simp only [rowLen_mkYD, show ¬ r + 2 < 2 by omega, ↓reduceDIte]
        exact μ.rowLen_eq_zero_of_colLen_le (by omega))

private theorem yd_of_interlacedBy_two_card_three {μ : YoungDiagram}
    (hi : μ.InterlacedBy (mkYD ![2])) (hc : μ.card = 3) :
    μ = mkYD ![3] ∨ μ = mkYD ![2, 1] := by
  have hi0 := YoungDiagram.interlacedBy_iff.mp hi 0
  have hi1 := YoungDiagram.interlacedBy_iff.mp hi 1
  simp only [rowLen_mkYD] at hi0 hi1
  norm_num at hi0 hi1
  have hcol : μ.colLen 0 ≤ 2 := by
    rw [← not_lt, ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]; omega
  have hsum := YoungDiagram.card_eq_sum_range_rowLen μ hcol
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have hcases : (μ.rowLen 0 = 3 ∧ μ.rowLen 1 = 0) ∨ (μ.rowLen 0 = 2 ∧ μ.rowLen 1 = 1) := by omega
  rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; exact YoungDiagram.rowLen_injective (funext fun r ↦ by
      rcases r with _ | _ | r
      · simp [rowLen_mkYD, h0]
      · simp [rowLen_mkYD, h1]
      · simp only [rowLen_mkYD, show ¬ r + 2 < 1 by omega, ↓reduceDIte]
        exact μ.rowLen_eq_zero_of_colLen_le (by omega))
  · right; exact YoungDiagram.rowLen_injective (funext fun r ↦ by
      rcases r with _ | _ | r
      · simp [rowLen_mkYD, h0]
      · simp [rowLen_mkYD, h1]
      · simp only [rowLen_mkYD, show ¬ r + 2 < 2 by omega, ↓reduceDIte]
        exact μ.rowLen_eq_zero_of_colLen_le (by omega))

private theorem yd_of_interlacedBy_oneOne_card_three {μ : YoungDiagram}
    (hi : μ.InterlacedBy (mkYD ![1, 1])) (hc : μ.card = 3) :
    μ = mkYD ![2, 1] ∨ μ = mkYD ![1, 1, 1] := by
  have hi0 := YoungDiagram.interlacedBy_iff.mp hi 0
  have hi1 := YoungDiagram.interlacedBy_iff.mp hi 1
  have hi2 := YoungDiagram.interlacedBy_iff.mp hi 2
  simp only [rowLen_mkYD] at hi0 hi1 hi2
  norm_num at hi0 hi1 hi2
  have hcol : μ.colLen 0 ≤ 3 := by
    rw [← not_lt, ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]; omega
  have hsum := YoungDiagram.card_eq_sum_range_rowLen μ hcol
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have hcases : (μ.rowLen 0 = 2 ∧ μ.rowLen 2 = 0) ∨ (μ.rowLen 0 = 1 ∧ μ.rowLen 2 = 1) := by omega
  rcases hcases with ⟨h0, h2⟩ | ⟨h0, h2⟩
  · left; exact YoungDiagram.rowLen_injective (funext fun r ↦ by
      rcases r with _ | _ | _ | r
      · simp [rowLen_mkYD, h0]
      · simp [rowLen_mkYD, show μ.rowLen 1 = 1 by omega]
      · simp [rowLen_mkYD, h2]
      · simp only [rowLen_mkYD, show ¬ r + 3 < 2 by omega, ↓reduceDIte]
        exact μ.rowLen_eq_zero_of_colLen_le (by omega))
  · right; exact YoungDiagram.rowLen_injective (funext fun r ↦ by
      rcases r with _ | _ | _ | r
      · simp [rowLen_mkYD, h0]
      · simp [rowLen_mkYD, show μ.rowLen 1 = 1 by omega]
      · simp [rowLen_mkYD, h2]
      · simp only [rowLen_mkYD, show ¬ r + 3 < 3 by omega, ↓reduceDIte]
        exact μ.rowLen_eq_zero_of_colLen_le (by omega))

/-! ### Part 1: Example 3.3 (`L1763–1899`) -/

/-- Upper-triangular `3 × 3` array `C = [[0,0,1],[0,1,0],[0,0,0]]` of Example 3.2. -/
def ex32Array : Fin 3 → Fin 3 → ℕ :=
  fun i j ↦ if (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 1 ∧ j.1 = 1) then 1 else 0

theorem ex32Array_def (i j : Fin 3) :
    ex32Array i j = if (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 1 ∧ j.1 = 1) then 1 else 0 := by rfl

@[simp, grind =] theorem ex32Array_apply (i j : Fin 3) :
    ex32Array i j = if (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 1 ∧ j.1 = 1) then 1 else 0 := by rfl

private theorem triArraySum_ex32 (i j : Fin 4) :
    triArraySum ex32Array i j =
      (∑ k : Fin 3, ∑ l : Fin 3, if k.1 < l.1 ∧ l.1 < i.1 then ex32Array k l else 0) +
        (∑ k : Fin 3, ∑ l : Fin 3, if k.1 < i.1 ∧ k.1 ≤ l.1 ∧
          l.1 < j.1 then ex32Array k l else 0) :=
  triArraySum_def ex32Array i j

private def ex32Base (d23 d33 : YoungDiagram) (i j : Fin 4) : YoungDiagram :=
  if j.1 < i.1 then ⊥
  else match i.1, j.1 with
  | 1, 3 => mkYD ![1]
  | 2, 2 => mkYD ![1]
  | 2, 3 => d23
  | 3, 3 => d33
  | _, _ => ⊥

/-- First triangular growth of Example 3.2 (`L1773–1783`), ending at `(3)`. -/
def ex32Growth1 : Fin 4 → Fin 4 → YoungDiagram :=
  ex32Base (mkYD ![2]) (mkYD ![3])

/-- Second triangular growth of Example 3.2 (`L1803–1813`), ending at `(2, 1)`. -/
def ex32Growth2 : Fin 4 → Fin 4 → YoungDiagram :=
  ex32Base (mkYD ![2]) (mkYD ![2, 1])

/-- Third triangular growth of Example 3.2 (`L1834–1844`), ending at `(2, 1)`. -/
def ex32Growth3 : Fin 4 → Fin 4 → YoungDiagram :=
  ex32Base (mkYD ![1, 1]) (mkYD ![2, 1])

/-- Fourth triangular growth of Example 3.2 (`L1866–1876`), ending at `(1, 1, 1)`. -/
def ex32Growth4 : Fin 4 → Fin 4 → YoungDiagram :=
  ex32Base (mkYD ![1, 1]) (mkYD ![1, 1, 1])

private theorem ex32Base_isTriangularGrowth {d23 d33 : YoungDiagram}
    (h13_23 : d23.InterlacedBy (mkYD ![1])) (h22_23 : d23.InterlacedBy (mkYD ![1]))
    (h23_33 : d33.InterlacedBy d23) (hc23 : d23.card = 2) (hc33 : d33.card = 3) :
    IsTriangularGrowth ex32Array (ex32Base d23 d33) := by
  rw [isTriangularGrowth_def, isSkewTriangularGrowth_def]
  refine ⟨fun j ↦ by fin_cases j <;> rfl, fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp at hij <;>
      first
      | exact h13_23
      | exact h23_33
      | exact interlacedBy_of_rowLen_le6 (by simp [ex32Base]) (by simp [ex32Base])
          (by intro r; fin_cases r <;> simp [ex32Base])
  · fin_cases i <;> fin_cases j <;> simp at hij <;>
      first
      | exact h22_23
      | exact interlacedBy_of_rowLen_le6 (by simp [ex32Base]) (by simp [ex32Base])
          (by intro r; fin_cases r <;> simp [ex32Base])
  · fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp [ex32Base, triArraySum_ex32, Fin.sum_univ_three, hc23, hc33, YoungDiagram.card]

/-- **Example 3.3 (`L1763–1899`)**: all four diagrams `ex32Growth1..4` satisfy
`IsTriangularGrowth ex32Array`, are pairwise distinct on the upper triangle `i ≤ j`, have
bottom-right shapes `(3)`, `(2, 1)`, `(2, 1)`, `(1, 1, 1)`, and `readStraightP` on `ex32Growth2`
produces `row 0: [0, 1]`, `row 1: [2]` (`0`-indexed for `[[1, 2], [3]]`). -/
theorem example_3_2_triangular_growths :
    IsTriangularGrowth ex32Array ex32Growth1 ∧
    IsTriangularGrowth ex32Array ex32Growth2 ∧
    IsTriangularGrowth ex32Array ex32Growth3 ∧
    IsTriangularGrowth ex32Array ex32Growth4 ∧
    (∃ i j : Fin 4, i.1 ≤ j.1 ∧ ex32Growth1 i j ≠ ex32Growth2 i j) ∧
    (∃ i j : Fin 4, i.1 ≤ j.1 ∧ ex32Growth1 i j ≠ ex32Growth3 i j) ∧
    (∃ i j : Fin 4, i.1 ≤ j.1 ∧ ex32Growth1 i j ≠ ex32Growth4 i j) ∧
    (∃ i j : Fin 4, i.1 ≤ j.1 ∧ ex32Growth2 i j ≠ ex32Growth3 i j) ∧
    (∃ i j : Fin 4, i.1 ≤ j.1 ∧ ex32Growth2 i j ≠ ex32Growth4 i j) ∧
    (∃ i j : Fin 4, i.1 ≤ j.1 ∧ ex32Growth3 i j ≠ ex32Growth4 i j) ∧
    ex32Growth1 3 3 = YoungDiagram.ofRowLensFin ![3] (by decide) ∧
    ex32Growth2 3 3 = YoungDiagram.ofRowLensFin ![2, 1] (by decide) ∧
    ex32Growth3 3 3 = YoungDiagram.ofRowLensFin ![2, 1] (by decide) ∧
    ex32Growth4 3 3 = YoungDiagram.ofRowLensFin ![1, 1, 1] (by decide) ∧
    ∀ (h0 : ex32Growth2 0 (Fin.last 3) = ⊥)
      (hV : ∀ i : Fin 3, (ex32Growth2 i.succ (Fin.last 3)).InterlacedBy
        (ex32Growth2 i.castSucc (Fin.last 3))),
      (readStraightP ex32Growth2 h0 hV).1 0 0 = 0 ∧
      (readStraightP ex32Growth2 h0 hV).1 0 1 = 1 ∧
      (readStraightP ex32Growth2 h0 hV).1 1 0 = 2 := by
  have h1_2 : (mkYD ![2]).InterlacedBy (mkYD ![1]) :=
    interlacedBy_of_rowLen_le6 (by simp [rowLen_mkYD]) (by simp [rowLen_mkYD])
      (by intro r; fin_cases r <;> simp [rowLen_mkYD])
  have h1_11 : (mkYD ![1, 1]).InterlacedBy (mkYD ![1]) :=
    interlacedBy_of_rowLen_le6 (by simp [rowLen_mkYD]) (by simp [rowLen_mkYD])
      (by intro r; fin_cases r <;> simp [rowLen_mkYD])
  have h2_3 : (mkYD ![3]).InterlacedBy (mkYD ![2]) :=
    interlacedBy_of_rowLen_le6 (by simp [rowLen_mkYD]) (by simp [rowLen_mkYD])
      (by intro r; fin_cases r <;> simp [rowLen_mkYD])
  have h2_21 : (mkYD ![2, 1]).InterlacedBy (mkYD ![2]) :=
    interlacedBy_of_rowLen_le6 (by simp [rowLen_mkYD]) (by simp [rowLen_mkYD])
      (by intro r; fin_cases r <;> simp [rowLen_mkYD])
  have h11_21 : (mkYD ![2, 1]).InterlacedBy (mkYD ![1, 1]) :=
    interlacedBy_of_rowLen_le6 (by simp [rowLen_mkYD]) (by simp [rowLen_mkYD])
      (by intro r; fin_cases r <;> simp [rowLen_mkYD])
  have h11_111 : (mkYD ![1, 1, 1]).InterlacedBy (mkYD ![1, 1]) :=
    interlacedBy_of_rowLen_le6 (by simp [rowLen_mkYD]) (by simp [rowLen_mkYD])
      (by intro r; fin_cases r <;> simp [rowLen_mkYD])
  refine ⟨ex32Base_isTriangularGrowth h1_2 h1_2 h2_3 (by simp [card_mkYD]) (by simp [card_mkYD]),
    ex32Base_isTriangularGrowth h1_2 h1_2 h2_21 (by simp [card_mkYD])
      (by simp [card_mkYD, Fin.sum_univ_two]),
    ex32Base_isTriangularGrowth h1_11 h1_11 h11_21
      (by simp [card_mkYD, Fin.sum_univ_two]) (by simp [card_mkYD, Fin.sum_univ_two]),
    ex32Base_isTriangularGrowth h1_11 h1_11 h11_111
      (by simp [card_mkYD, Fin.sum_univ_two]) (by simp [card_mkYD, Fin.sum_univ_three]),
    ⟨3, 3, le_rfl, fun h ↦ by
      have := congrArg (fun d ↦ d.rowLen 0) h
      simp [ex32Growth1, ex32Growth2, ex32Base, rowLen_mkYD] at this⟩,
    ⟨2, 3, by decide, fun h ↦ by
      have := congrArg (fun d ↦ d.rowLen 0) h
      simp [ex32Growth1, ex32Growth3, ex32Base, rowLen_mkYD] at this⟩,
    ⟨2, 3, by decide, fun h ↦ by
      have := congrArg (fun d ↦ d.rowLen 0) h
      simp [ex32Growth1, ex32Growth4, ex32Base, rowLen_mkYD] at this⟩,
    ⟨2, 3, by decide, fun h ↦ by
      have := congrArg (fun d ↦ d.rowLen 0) h
      simp [ex32Growth2, ex32Growth3, ex32Base, rowLen_mkYD] at this⟩,
    ⟨2, 3, by decide, fun h ↦ by
      have := congrArg (fun d ↦ d.rowLen 0) h
      simp [ex32Growth2, ex32Growth4, ex32Base, rowLen_mkYD] at this⟩,
    ⟨3, 3, le_rfl, fun h ↦ by
      have := congrArg (fun d ↦ d.rowLen 0) h
      simp [ex32Growth3, ex32Growth4, ex32Base, rowLen_mkYD] at this⟩,
    rfl, rfl, rfl, rfl, fun h0 hV ↦ ?_⟩
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [readStraightP_apply, card_filter_fin3]
     simp [YoungDiagram.mem_iff_lt_rowLen, ex32Growth2, ex32Base])

/-- Upper-triangular classification for Example 3.3: every `Λ : Fin 4 → Fin 4 → YoungDiagram`
satisfying `IsTriangularGrowth ex32Array Λ` coincides on `i ≤ j` with one of `ex32Growth1..4`. -/
theorem example_3_2_classification (Λ : Fin 4 → Fin 4 → YoungDiagram)
    (hΛ : IsTriangularGrowth ex32Array Λ) :
    (∀ i j : Fin 4, i.1 ≤ j.1 → Λ i j = ex32Growth1 i j) ∨
    (∀ i j : Fin 4, i.1 ≤ j.1 → Λ i j = ex32Growth2 i j) ∨
    (∀ i j : Fin 4, i.1 ≤ j.1 → Λ i j = ex32Growth3 i j) ∨
    (∀ i j : Fin 4, i.1 ≤ j.1 → Λ i j = ex32Growth4 i j) := by
  obtain ⟨h0, hV, _, hcard⟩ := (isSkewTriangularGrowth_def _ _ _).mp
    ((isTriangularGrowth_def _ _).mp hΛ)
  have hbot : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
  have hc11 : (Λ 1 1).card = 0 := by
    have h := hcard 1 1 le_rfl
    have ht : triArraySum ex32Array 1 1 = 0 := by
      simp only [triArraySum_ex32, ex32Array_def, Fin.sum_univ_three]; decide
    omega
  have hc12 : (Λ 1 2).card = 0 := by
    have h := hcard 1 2 (by decide)
    have ht : triArraySum ex32Array 1 2 = 0 := by
      simp only [triArraySum_ex32, ex32Array_def, Fin.sum_univ_three]; decide
    omega
  have hc13 : (Λ 1 3).card = 1 := by
    have h := hcard 1 3 (by decide)
    have ht : triArraySum ex32Array 1 3 = 1 := by
      simp only [triArraySum_ex32, ex32Array_def, Fin.sum_univ_three]; decide
    omega
  have hc22 : (Λ 2 2).card = 1 := by
    have h := hcard 2 2 le_rfl
    have ht : triArraySum ex32Array 2 2 = 1 := by
      simp only [triArraySum_ex32, ex32Array_def, Fin.sum_univ_three]; decide
    omega
  have hc23 : (Λ 2 3).card = 2 := by
    have h := hcard 2 3 (by decide)
    have ht : triArraySum ex32Array 2 3 = 2 := by
      simp only [triArraySum_ex32, ex32Array_def, Fin.sum_univ_three]; decide
    omega
  have hc33 : (Λ 3 3).card = 3 := by
    have h := hcard 3 3 le_rfl
    have ht : triArraySum ex32Array 3 3 = 3 := by
      simp only [triArraySum_ex32, ex32Array_def, Fin.sum_univ_three]; decide
    omega
  have h11 : Λ 1 1 = ⊥ := YoungDiagram.ext (Finset.card_eq_zero.mp hc11)
  have h12 : Λ 1 2 = ⊥ := YoungDiagram.ext (Finset.card_eq_zero.mp hc12)
  have h13 : Λ 1 3 = mkYD ![1] := yd_eq_one_of_card_eq_one hc13
  have h22 : Λ 2 2 = mkYD ![1] := yd_eq_one_of_card_eq_one hc22
  have hv23 : (Λ 3 3).InterlacedBy (Λ 2 3) := hV 2 3 (by decide)
  rcases yd_eq_two_of_card_eq_two hc23 with h23 | h23
  · rw [h23] at hv23
    rcases yd_of_interlacedBy_two_card_three hv23 hc33 with h33 | h33
    · left; intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij <;>
        first | exact h0 _ | exact h11 | exact h12 | exact h13 | exact h22 | exact h23 | exact h33
    · right; left; intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij <;>
        first | exact h0 _ | exact h11 | exact h12 | exact h13 | exact h22 | exact h23 | exact h33
  · rw [h23] at hv23
    rcases yd_of_interlacedBy_oneOne_card_three hv23 hc33 with h33 | h33
    · right; right; left; intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij <;>
        first | exact h0 _ | exact h11 | exact h12 | exact h13 | exact h22 | exact h23 | exact h33
    · right; right; right; intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij <;>
        first | exact h0 _ | exact h11 | exact h12 | exact h13 | exact h22 | exact h23 | exact h33

/-! ### Part 2: Example 3.7 (`L2035–2117`) -/

/-- Upper-triangular `4 × 4` array `C = [[0,1,0,0],[0,0,0,1],[0,0,2,0],[0,0,0,0]]` of
Example 3.7 (`L2038–2043`). -/
def ex37Array : Fin 4 → Fin 4 → ℕ := fun i j ↦
  if i.1 = 0 ∧ j.1 = 1 then 1
  else if i.1 = 1 ∧ j.1 = 3 then 1
  else if i.1 = 2 ∧ j.1 = 2 then 2
  else 0

theorem ex37Array_def (i j : Fin 4) : ex37Array i j =
    if i.1 = 0 ∧ j.1 = 1 then 1
    else if i.1 = 1 ∧ j.1 = 3 then 1
    else if i.1 = 2 ∧ j.1 = 2 then 2
    else 0 := by rfl

@[simp, grind =] theorem ex37Array_apply (i j : Fin 4) : ex37Array i j =
    if i.1 = 0 ∧ j.1 = 1 then 1
    else if i.1 = 1 ∧ j.1 = 3 then 1
    else if i.1 = 2 ∧ j.1 = 2 then 2
    else 0 := by rfl

private theorem triArraySum_ex37 (i j : Fin 5) :
    triArraySum ex37Array i j =
      (∑ k : Fin 4, ∑ l : Fin 4, if k.1 < l.1 ∧ l.1 < i.1 then ex37Array k l else 0) +
        (∑ k : Fin 4, ∑ l : Fin 4, if k.1 < i.1 ∧ k.1 ≤ l.1 ∧
          l.1 < j.1 then ex37Array k l else 0) :=
  triArraySum_def ex37Array i j

private def ex37SEntry (r c : ℕ) : ℕ :=
  match r, c with
  | 0, 3 => 2
  | 0, 4 => 3
  | 1, 1 => 0
  | 1, 2 => 1
  | 1, 3 => 2
  | 2, 0 => 1
  | _, _ => 0

private theorem rowLen_31 (r : ℕ) :
    (YoungDiagram.ofRowLensFin ![3, 1] (by decide)).rowLen r =
      match r with | 0 => 3 | 1 => 1 | _ + 2 => 0 := by
  change (mkYD ![3, 1]).rowLen r = _; rw [rowLen_mkYD]; rcases r with _ | _ | r <;> rfl

private theorem rowLen_541 (r : ℕ) :
    (YoungDiagram.ofRowLensFin ![5, 4, 1] (by decide)).rowLen r =
      match r with | 0 => 5 | 1 => 4 | 2 => 1 | _ + 3 => 0 := by
  change (mkYD ![5, 4, 1]).rowLen r = _; rw [rowLen_mkYD]; rcases r with _ | _ | _ | r <;> rfl

private theorem rowLen_211 (r : ℕ) :
    (YoungDiagram.ofRowLensFin ![2, 1, 1] (by decide)).rowLen r =
      match r with | 0 => 2 | 1 => 1 | 2 => 1 | _ + 3 => 0 := by
  change (mkYD ![2, 1, 1]).rowLen r = _; rw [rowLen_mkYD]; rcases r with _ | _ | _ | r <;> rfl

private theorem rowLen_32221 (r : ℕ) :
    (YoungDiagram.ofRowLensFin ![3, 2, 2, 2, 1] (by decide)).rowLen r =
      match r with | 0 => 3 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 1 | _ + 5 => 0 := by
  change (mkYD ![3, 2, 2, 2, 1]).rowLen r = _
  rw [rowLen_mkYD]; rcases r with _ | _ | _ | _ | _ | r <;> rfl

/-- Top skew dual semistandard Young tableau `S` of shape `(5, 4, 1) / (3, 1)` on alphabet `Fin 4`
(`0`-indexed entries from `L2045`: row `0` cols `3, 4` = `2, 3`; row `1` cols `1, 2, 3` = `0, 1, 2`;
row `2` col `0` = `1`). -/
def ex37S : YoungDiagram.BoundedSkewDualSSYT 4
    (YoungDiagram.ofRowLensFin ![3, 1] (by decide))
    (YoungDiagram.ofRowLensFin ![5, 4, 1] (by decide)) :=
  ⟨{ entry := ex37SEntry
     le := by
       rintro ⟨r, c⟩ hc
       rcases r with _ | _ | r <;>
         simp only [YoungDiagram.mem_iff_lt_rowLen, rowLen_31, rowLen_541] at hc ⊢ <;> omega
     row_strict' := by
       intro r c₁ c₂ hc h₁ h₂
       simp only [YoungDiagram.mem_iff_lt_rowLen, rowLen_31, rowLen_541] at h₁ h₂
       rcases r with _ | _ | _ | r <;> dsimp at h₁ h₂
       · have h : ∀ c₁ c₂ : Fin 5, c₁.1 < c₂.1 → ¬ c₁.1 < 3 → c₂.1 < 5 →
             ex37SEntry 0 c₁.1 < ex37SEntry 0 c₂.1 := by decide
         exact h ⟨c₁, by omega⟩ ⟨c₂, h₂⟩ hc h₁ h₂
       · have h : ∀ c₁ c₂ : Fin 4, c₁.1 < c₂.1 → ¬ c₁.1 < 1 → c₂.1 < 4 →
             ex37SEntry 1 c₁.1 < ex37SEntry 1 c₂.1 := by decide
         exact h ⟨c₁, by omega⟩ ⟨c₂, h₂⟩ hc h₁ h₂
       · have h : ∀ c₁ c₂ : Fin 1, c₁.1 < c₂.1 → ¬ c₁.1 < 0 → c₂.1 < 1 →
             ex37SEntry 2 c₁.1 < ex37SEntry 2 c₂.1 := by decide
         exact h ⟨c₁, by omega⟩ ⟨c₂, h₂⟩ hc h₁ h₂
       · omega
     col_weak' := by
       intro r₁ r₂ c hr h₁ h₂
       simp only [YoungDiagram.mem_iff_lt_rowLen, rowLen_31, rowLen_541] at h₁ h₂
       have hr₂ : r₂ < 3 := by rcases r₂ with _ | _ | _ | r <;> simp at h₂ <;> omega
       have hc5 : c < 5 := by rcases r₂ with _ | _ | _ | r <;> simp at h₂ <;> omega
       have h : ∀ (r₁ r₂ : Fin 3) (c : Fin 5), r₁.1 < r₂.1 →
           ¬ c.1 < (match r₁.1 with | 0 => 3 | 1 => 1 | _ + 2 => 0) →
           c.1 < (match r₂.1 with | 0 => 5 | 1 => 4 | 2 => 1 | _ + 3 => 0) →
           ex37SEntry r₁.1 c.1 ≤ ex37SEntry r₂.1 c.1 := by decide
       exact h ⟨r₁, by omega⟩ ⟨r₂, hr₂⟩ ⟨c, hc5⟩ hr h₁ h₂
     zeros_of_mem_inner' := by
       intro r c hc
       simp only [YoungDiagram.mem_iff_lt_rowLen, rowLen_31] at hc
       have hr2 : r < 2 := by rcases r with _ | _ | r <;> simp at hc <;> omega
       have hc3 : c < 3 := by rcases r with _ | _ | r <;> simp at hc <;> omega
       have h : ∀ (r : Fin 2) (c : Fin 3),
           c.1 < (match r.1 with | 0 => 3 | 1 => 1 | _ + 2 => 0) →
           ex37SEntry r.1 c.1 = 0 := by decide
       exact h ⟨r, hr2⟩ ⟨c, hc3⟩ hc
     zeros' := by
       intro r c hc
       simp only [YoungDiagram.mem_iff_lt_rowLen, rowLen_541, not_lt] at hc
       rcases r with _ | _ | _ | r <;>
         [skip; skip; skip; simp [ex37SEntry]] <;>
         (rcases c with _ | _ | _ | _ | _ | c <;> simp [ex37SEntry] at hc ⊢) },
   by
     intro r c hc
     simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
       rowLen_31, rowLen_541] at hc
     have hr3 : r < 3 := by rcases r with _ | _ | _ | r <;> simp at hc <;> omega
     have hc5 : c < 5 := by rcases r with _ | _ | _ | r <;> simp at hc <;> omega
     have h : ∀ (r : Fin 3) (c : Fin 5),
         c.1 < (match r.1 with | 0 => 5 | 1 => 4 | 2 => 1 | _ + 3 => 0) →
         ¬ c.1 < (match r.1 with | 0 => 3 | 1 => 1 | _ + 2 => 0) →
         ex37SEntry r.1 c.1 < 4 := by decide
     exact h ⟨r, hr3⟩ ⟨c, hc5⟩ hc.1 hc.2⟩

/-- Transpose skew semistandard tableau of `ex37S` on shape `(3, 2, 2, 2, 1) / (2, 1, 1)`. -/
def ex37STranspose : TauCeti.BoundedSkewSSYT 4
    (YoungDiagram.ofRowLensFin ![2, 1, 1] (by decide))
    (YoungDiagram.ofRowLensFin ![3, 2, 2, 2, 1] (by decide)) :=
  ⟨{ entry := fun r c ↦ ex37SEntry c r
     le := by
       rintro ⟨r, c⟩ hc
       rcases r with _ | _ | _ | r <;>
         simp only [YoungDiagram.mem_iff_lt_rowLen, rowLen_211, rowLen_32221] at hc ⊢ <;> omega
     row_weak' := by
       intro r c₁ c₂ hc h₁ h₂
       simp only [YoungDiagram.mem_iff_lt_rowLen, rowLen_211, rowLen_32221] at h₁ h₂
       have hr5 : r < 5 := by rcases r with _ | _ | _ | _ | _ | r <;> simp at h₂ <;> omega
       have hc3 : c₂ < 3 := by rcases r with _ | _ | _ | _ | _ | r <;> simp at h₂ <;> omega
       have h : ∀ (r : Fin 5) (c₁ c₂ : Fin 3), c₁.1 < c₂.1 →
           ¬ c₁.1 < (match r.1 with | 0 => 2 | 1 => 1 | 2 => 1 | _ + 3 => 0) →
           c₂.1 < (match r.1 with | 0 => 3 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 1 | _ + 5 => 0) →
           ex37SEntry c₁.1 r.1 ≤ ex37SEntry c₂.1 r.1 := by decide
       exact h ⟨r, hr5⟩ ⟨c₁, by omega⟩ ⟨c₂, hc3⟩ hc h₁ h₂
     col_strict' := by
       intro r₁ r₂ c hr h₁ h₂
       simp only [YoungDiagram.mem_iff_lt_rowLen, rowLen_211, rowLen_32221] at h₁ h₂
       have hr₂ : r₂ < 5 := by rcases r₂ with _ | _ | _ | _ | _ | r <;> simp at h₂ <;> omega
       have hc3 : c < 3 := by rcases r₂ with _ | _ | _ | _ | _ | r <;> simp at h₂ <;> omega
       have h : ∀ (r₁ r₂ : Fin 5) (c : Fin 3), r₁.1 < r₂.1 →
           ¬ c.1 < (match r₁.1 with | 0 => 2 | 1 => 1 | 2 => 1 | _ + 3 => 0) →
           c.1 < (match r₂.1 with | 0 => 3 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 1 | _ + 5 => 0) →
           ex37SEntry c.1 r₁.1 < ex37SEntry c.1 r₂.1 := by decide
       exact h ⟨r₁, by omega⟩ ⟨r₂, hr₂⟩ ⟨c, hc3⟩ hr h₁ h₂
     zeros_inner' := by
       intro r c hc
       simp only [YoungDiagram.mem_iff_lt_rowLen, rowLen_211] at hc
       have hr3 : r < 3 := by rcases r with _ | _ | _ | r <;> simp at hc <;> omega
       have hc2 : c < 2 := by rcases r with _ | _ | _ | r <;> simp at hc <;> omega
       have h : ∀ (r : Fin 3) (c : Fin 2),
           c.1 < (match r.1 with | 0 => 2 | 1 => 1 | 2 => 1 | _ + 3 => 0) →
           ex37SEntry c.1 r.1 = 0 := by decide
       exact h ⟨r, hr3⟩ ⟨c, hc2⟩ hc
     zeros' := by
       intro r c hc
       simp only [YoungDiagram.mem_iff_lt_rowLen, rowLen_32221, not_lt] at hc
       rcases r with _ | _ | _ | _ | _ | r <;>
         [skip; skip; skip; skip; skip; simp [ex37SEntry]] <;>
         (rcases c with _ | _ | _ | c <;> simp [ex37SEntry] at hc ⊢) },
   by
     intro r c hc
     simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
       rowLen_211, rowLen_32221] at hc
     have hr5 : r < 5 := by rcases r with _ | _ | _ | _ | _ | r <;> simp at hc <;> omega
     have hc3 : c < 3 := by rcases r with _ | _ | _ | _ | _ | r <;> simp at hc <;> omega
     have h : ∀ (r : Fin 5) (c : Fin 3),
         c.1 < (match r.1 with | 0 => 3 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 1 | _ + 5 => 0) →
         ¬ c.1 < (match r.1 with | 0 => 2 | 1 => 1 | 2 => 1 | _ + 3 => 0) →
         ex37SEntry c.1 r.1 < 4 := by decide
     exact h ⟨r, hr5⟩ ⟨c, hc3⟩ hc.1 hc.2⟩

/-- Pointwise agreement between `ex37STranspose` and `BoundedSkewDualSSYT.equivTranspose` on
`ex37S`. -/
theorem ex37STranspose_apply_eq_equivTranspose (r c : ℕ) :
    ex37STranspose.1 r c =
      (YoungDiagram.BoundedSkewDualSSYT.equivTranspose 4
        (YoungDiagram.ofRowLensFin ![3, 1] (by decide))
        (YoungDiagram.ofRowLensFin ![5, 4, 1] (by decide)) ex37S).1 r c := by
  rw [YoungDiagram.BoundedSkewDualSSYT.equivTranspose_apply]; rfl

private def ex37Base (d24 d34 d44 : YoungDiagram) (i j : Fin 5) : YoungDiagram :=
  if j.1 < i.1 then ⊥
  else match i.1, j.1 with
  | 0, 0 => mkYD ![3, 1]
  | 0, 1 => mkYD ![3, 2]
  | 0, 2 => mkYD ![3, 3, 1]
  | 0, 3 => mkYD ![4, 4, 1]
  | 0, 4 => mkYD ![5, 4, 1]
  | 1, 1 => mkYD ![3, 3]
  | 1, 2 => mkYD ![4, 3, 1, 1]
  | 1, 3 => mkYD ![4, 4, 2, 1]
  | 1, 4 => mkYD ![5, 4, 2, 1]
  | 2, 2 => mkYD ![5, 4, 2, 1]
  | 2, 3 => mkYD ![5, 4, 3, 2]
  | 2, 4 => d24
  | 3, 3 => mkYD ![6, 5, 4, 2, 1]
  | 3, 4 => d34
  | 4, 4 => d44
  | _, _ => ⊥

/-- The `5 × 5` diagram published in Example 3.7 (`L2058–2076`), where `(2, 4)` is `(5, 5, 3, 2)`,
`(3, 4)` is `(6, 5, 5, 2, 1)`, and `(4, 4)` is `(6, 5, 5, 3, 1)`. -/
def ex37PaperDiagram : Fin 5 → Fin 5 → YoungDiagram :=
  ex37Base (mkYD ![5, 5, 3, 2]) (mkYD ![6, 5, 5, 2, 1]) (mkYD ![6, 5, 5, 3, 1])

/-- Repaired `5 × 5` skew triangular dual growth diagram for Example 3.7, where `(2, 4)` is
`(6, 5, 3, 2)`, `(3, 4)` is `(6, 6, 5, 2, 1)`, and `(4, 4)` is `(6, 6, 5, 3, 2)`. -/
def ex37RepairedDiagram : Fin 5 → Fin 5 → YoungDiagram :=
  ex37Base (mkYD ![6, 5, 3, 2]) (mkYD ![6, 6, 5, 2, 1]) (mkYD ![6, 6, 5, 3, 2])

private theorem ex37Base_top_eq_chain (d24 d34 d44 : YoungDiagram) (j : Fin 5) :
    ex37Base d24 d34 d44 0 j =
      ((YoungDiagram.verticalChainEquivBoundedSkewDualSSYT 4
        (YoungDiagram.ofRowLensFin ![3, 1] (by decide))
        (YoungDiagram.ofRowLensFin ![5, 4, 1] (by decide))).symm ex37S).1 j := by
  have hfin : ∀ (j : Fin 5) (r : Fin 3) (c : Fin 5),
      (r.1, c.1) ∈ ex37Base d24 d34 d44 0 j ↔
        (r.1, c.1) ∈ ((YoungDiagram.verticalChainEquivBoundedSkewDualSSYT 4
          (YoungDiagram.ofRowLensFin ![3, 1] (by decide))
          (YoungDiagram.ofRowLensFin ![5, 4, 1] (by decide))).symm ex37S).1 j := by
    intro j r c
    fin_cases j <;>
      (dsimp [ex37Base]
       rw [YoungDiagram.mem_verticalChainEquivBoundedSkewDualSSYT_symm_apply,
         YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen,
         YoungDiagram.mem_iff_lt_rowLen, rowLen_31, rowLen_541]
       fin_cases r <;> fin_cases c <;>
       simp only [rowLen_mkYD, Fin.isValue] <;> decide)
  ext ⟨r, c⟩
  simp only [YoungDiagram.mem_cells]
  by_cases hr : r < 3
  · by_cases hc : c < 5
    · exact hfin j ⟨r, hr⟩ ⟨c, hc⟩
    · have hL : (r, c) ∉ ex37Base d24 d34 d44 0 j := by
        rw [YoungDiagram.mem_iff_lt_rowLen, not_lt]
        rcases r with _ | _ | _ | r <;>
          (fin_cases j <;> simp [ex37Base] <;> omega)
      have hR : (r, c) ∉ ((YoungDiagram.verticalChainEquivBoundedSkewDualSSYT 4
          (YoungDiagram.ofRowLensFin ![3, 1] (by decide))
          (YoungDiagram.ofRowLensFin ![5, 4, 1] (by decide))).symm ex37S).1 j := by
        rw [YoungDiagram.mem_verticalChainEquivBoundedSkewDualSSYT_symm_apply,
          YoungDiagram.mem_iff_lt_rowLen, rowLen_541]
        rintro ⟨ho, _⟩
        rcases r with _ | _ | _ | r <;> simp at ho <;> omega
      exact iff_of_false hL hR
  · have hL : (r, c) ∉ ex37Base d24 d34 d44 0 j := by
      rw [YoungDiagram.mem_iff_lt_rowLen, not_lt]
      fin_cases j <;> simp [ex37Base, show ¬ r < 2 by omega, hr]
    have hR : (r, c) ∉ ((YoungDiagram.verticalChainEquivBoundedSkewDualSSYT 4
        (YoungDiagram.ofRowLensFin ![3, 1] (by decide))
        (YoungDiagram.ofRowLensFin ![5, 4, 1] (by decide))).symm ex37S).1 j := by
      rw [YoungDiagram.mem_verticalChainEquivBoundedSkewDualSSYT_symm_apply,
        YoungDiagram.mem_iff_lt_rowLen, rowLen_541]
      rintro ⟨ho, _⟩
      rcases r with _ | _ | _ | r <;> simp at ho <;> omega
    exact iff_of_false hL hR

private theorem ex37Base_edges {d24 d34 d44 : YoungDiagram}
    (h14_24 : d24.InterlacedBy (mkYD ![5, 4, 2, 1]))
    (h24_34 : d34.InterlacedBy d24)
    (h34_44 : d44.InterlacedBy d34)
    (h23_24 : d24.IsVerticalStrip (mkYD ![5, 4, 3, 2]))
    (h33_34 : d34.IsVerticalStrip (mkYD ![6, 5, 4, 2, 1])) :
    (∀ (i : Fin 4) (j : Fin 5), i.1 < j.1 →
      (ex37Base d24 d34 d44 i.succ j).InterlacedBy (ex37Base d24 d34 d44 i.castSucc j)) ∧
    (∀ (i : Fin 5) (j : Fin 4), i.1 ≤ j.1 →
      (ex37Base d24 d34 d44 i j.succ).IsVerticalStrip (ex37Base d24 d34 d44 i j.castSucc)) := by
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp at hij <;>
      first
      | exact h14_24
      | exact h24_34
      | exact h34_44
      | exact interlacedBy_of_rowLen_le6 (by simp [ex37Base]) (by simp [ex37Base])
          (by intro r; fin_cases r <;> simp [ex37Base])
  · fin_cases i <;> fin_cases j <;> simp at hij <;>
      first
      | exact h23_24
      | exact h33_34
      | exact isVerticalStrip_of_rowLen_le6 (by simp [ex37Base]) (by simp [ex37Base])
          (by intro r; fin_cases r <;> simp [ex37Base])

private theorem dualCompatible_of_rowLen_le6 {lam rho : YoungDiagram}
    (hlam : lam.rowLen 6 = 0) (hrho : rho.rowLen 6 = 0)
    (h : ∀ i : Fin 6, lam.rowLen (i.1 + 1) ≤ rho.rowLen i.1 ∧
      rho.rowLen i.1 ≤ lam.rowLen i.1 + 1) : DualCompatible lam rho := by
  rw [dualCompatible_iff]; intro i
  by_cases hi : i < 6
  · exact h ⟨i, hi⟩
  · have h1 : lam.rowLen (i + 1) ≤ 0 := hlam ▸ lam.rowLen_anti 6 (i + 1) (by omega)
    have h2 : rho.rowLen i ≤ 0 := hrho ▸ rho.rowLen_anti 6 i (by omega)
    omega

private theorem dualRemRows_eq_filter6 {lam rho : YoungDiagram} (hrho : rho.rowLen 6 = 0) :
    dualRemRows lam rho = (Finset.range 6).filter fun i ↦
      rho.rowLen i ≤ lam.rowLen i ∧ lam.rowLen (i + 1) < rho.rowLen i := by
  ext i; simp only [mem_dualRemRows, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
  by_contra hge
  have hz : rho.rowLen i = 0 :=
    Nat.le_zero.mp (hrho ▸ rho.rowLen_anti 6 i (by omega))
  omega

private theorem dualAddRows_eq_filter7 {lam rho : YoungDiagram} (hrho : rho.rowLen 6 = 0) :
    dualAddRows lam rho = (Finset.range 7).filter fun i ↦
      rho.rowLen i ≤ lam.rowLen i ∧
        (match i with | 0 => True | r' + 1 => lam.rowLen (r' + 1) < rho.rowLen r' : Bool) := by
  ext i; simp only [mem_dualAddRows, Finset.mem_filter, Finset.mem_range]
  rcases i with _ | r'
  · simp
  · simp only [Nat.succ_inj, decide_eq_true_eq]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h1, h2 r' rfl⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, fun r'' hr ↦ hr ▸ h2⟩⟩
    by_contra hge
    have hz2 : rho.rowLen r' = 0 :=
      Nat.le_zero.mp (hrho ▸ rho.rowLen_anti 6 r' (by omega))
    have hlt := h2 r' rfl
    exact absurd (hz2 ▸ hlt) (Nat.not_lt_zero _)

private theorem orderEmbOfFin_eq_of {α : Type*} [LinearOrder α] {s : Finset α} {n : ℕ}
    (hn : s.card = n) (f : Fin n → α) (hf_mem : ∀ k : Fin n, f k ∈ s)
    (hf_mono : StrictMono f) : ⇑(s.orderEmbOfFin hn) = f :=
  (Finset.orderEmbOfFin_unique hn hf_mem hf_mono).symm

private theorem dualRowRule_eq_of {lam rho μ ν : YoungDiagram} {k : ℕ}
    (hcomp : DualCompatible lam rho)
    (hμ : μ ∈ downDualSetPair lam rho k)
    (hν : ν ∈ upDualSet lam rho k)
    {d : ℕ} (hcardR : (dualRemRows lam rho).card = d)
    (remFn : Fin d → ℕ) (hremFn : ⇑((dualRemRows lam rho).orderEmbOfFin hcardR) = remFn)
    (addFn : Fin (d + 1) → ℕ)
    (haddFn : ⇑((dualAddRows lam rho).orderEmbOfFin (hcardR ▸ card_dualAddRows hcomp)) = addFn)
    (R_set : Finset (Fin d))
    (hR : ∀ t : Fin d, μ.rowLen (remFn t) < (lam ⊓ rho).rowLen (remFn t) ↔ t ∈ R_set)
    (hS : ∀ s : Fin (d + 1), (lam ⊔ rho).rowLen (addFn s) < ν.rowLen (addFn s) ↔
      s ∈ (if R_set.card = k then R_set.map (Fin.succEmb d)
        else insert 0 (R_set.map (Fin.succEmb d)))) :
    ν = (dualRowGrowthRules.rule lam rho k ⟨μ, hμ⟩).1 := by
  subst hcardR
  have hR_eq : (downDualSetPairEquiv hcomp k ⟨μ, hμ⟩).1 = R_set := by
    ext t
    rw [mem_downDualSetPairEquiv_iff, dualRemRowAt_def, hremFn, hR]
  have hν_eq : ⟨ν, hν⟩ = dualRowGrowthRules.rule lam rho k ⟨μ, hμ⟩ := by
    apply (upDualSetEquiv hcomp k).injective
    rw [dualRowGrowthRules_rule_apply hcomp, Equiv.apply_symm_apply]
    apply Subtype.ext
    rw [dualRowInsertBij_apply, hR_eq]
    ext x
    obtain ⟨s, rfl⟩ := (finCongr (card_dualAddRows hcomp)).surjective x
    rw [mem_upDualSetEquiv_iff, dualAddRowAt_def]
    have hadd_eq : (dualAddRows lam rho).orderEmbOfFin rfl s =
        addFn (finCongr (card_dualAddRows hcomp) s) := by
      rw [← haddFn]; rfl
    rw [hadd_eq, hS]
  exact congrArg Subtype.val hν_eq

private theorem ex37_dualRow_sq {lam rho μ ν : YoungDiagram} {c : ℕ}
    (hcomp : DualCompatible lam rho)
    (hμ : μ ∈ downDualSetPair lam rho ((lam ⊓ rho).card - μ.card + c))
    (hν : ν ∈ upDualSet lam rho ((lam ⊓ rho).card - μ.card + c))
    {d : ℕ} (hcardR : (dualRemRows lam rho).card = d)
    (remFn : Fin d → ℕ) (hremFn : ⇑((dualRemRows lam rho).orderEmbOfFin hcardR) = remFn)
    (addFn : Fin (d + 1) → ℕ)
    (haddFn : ⇑((dualAddRows lam rho).orderEmbOfFin (hcardR ▸ card_dualAddRows hcomp)) = addFn)
    (R_set : Finset (Fin d))
    (hR : ∀ t : Fin d, μ.rowLen (remFn t) < (lam ⊓ rho).rowLen (remFn t) ↔ t ∈ R_set)
    (hS : ∀ s : Fin (d + 1), (lam ⊔ rho).rowLen (addFn s) < ν.rowLen (addFn s) ↔
      s ∈ (if R_set.card = (lam ⊓ rho).card - μ.card + c then R_set.map (Fin.succEmb d)
        else insert 0 (R_set.map (Fin.succEmb d)))) :
    ∃ h : μ ∈ downDualSetPair lam rho ((lam ⊓ rho).card - μ.card + c),
      ν = (dualRowGrowthRules.rule lam rho ((lam ⊓ rho).card - μ.card + c) ⟨μ, h⟩).1 :=
  ⟨hμ, dualRowRule_eq_of hcomp hμ hν hcardR remFn hremFn addFn haddFn R_set hR hS⟩

private theorem durfee_mkYD {m : ℕ} (f : Fin m → ℕ) {hf : Antitone f} (d : ℕ)
    (hd : d ≤ m) (hlo : ∀ i : Fin d, d ≤ f ⟨i.1, by omega⟩)
    (hhi : ∀ h : d < m, f ⟨d, h⟩ ≤ d) :
    (mkYD f (hf := hf)).durfee = d :=
  durfee_ofRowLensFin f hf hd (fun h ↦ hlo ⟨d - 1, by omega⟩) hhi

private theorem negOneAsym_mkYD {m : ℕ} (f : Fin m → ℕ) {hf : Antitone f} {d : ℕ}
    (hd : (mkYD f (hf := hf)).durfee = d)
    (h : ∀ i : Fin d, (mkYD f (hf := hf)).frobeniusArm i.1 =
      (mkYD f (hf := hf)).frobeniusLeg i.1 + 1) :
    mkYD f (hf := hf) ∈ kAsymPartitions (-1) := by
  rw [mem_kAsymPartitions_neg_one_iff, hd]
  exact fun i hi ↦ h ⟨i, hi⟩

private theorem frobArm_mkYD {m : ℕ} (f : Fin m → ℕ) {hf : Antitone f} (i : ℕ) :
    (mkYD f (hf := hf)).frobeniusArm i = (if h : i < m then f ⟨i, h⟩ else 0) - i - 1 := by
  rw [YoungDiagram.frobeniusArm_eq_rowLen_sub, rowLen_mkYD]; omega

private theorem frobLeg_mkYD {m : ℕ} (f : Fin m → ℕ) {hf : Antitone f} (i : ℕ) :
    (mkYD f (hf := hf)).frobeniusLeg i =
      (∑ r : Fin m, if i < f r then 1 else 0) - i - 1 := by
  rw [YoungDiagram.frobeniusLeg_eq_colLen_sub, mkYD, YoungDiagram.colLen_ofRowLensFin,
    Finset.card_filter]; omega

private theorem negOneAsymInterlacing_of_durfee {lam : YoungDiagram} {d : ℕ}
    (hd : lam.durfee = d)
    (h1 : ∀ i : Fin d, lam.frobeniusArm i.1 ≤ lam.frobeniusLeg i.1 + 2)
    (h2 : ∀ i : Fin d, i.1 + 1 < d → lam.frobeniusLeg (i.1 + 1) + 2 ≤ lam.frobeniusArm i.1) :
    NegOneAsymInterlacing lam := by
  rw [negOneAsymInterlacing_iff, hd]
  exact ⟨fun i hi ↦ h1 ⟨i, hi⟩, fun i hi ↦ h2 ⟨i, by omega⟩ hi⟩

private theorem ex37_diag_eq {lam μ ν : YoungDiagram} {c : ℕ}
    (h : NegOneAsymInterlacing lam)
    (hμ : μ ∈ projDualDownUnion (kAsymPartitions (-1)) negOneAsymIndexSet lam
      (lam.card - μ.card + c))
    (hν : ν ∈ projUpSet (kAsymPartitions (-1)) lam (lam.card - μ.card + c))
    (r : ℕ) (hr : (asymNegOneSetR lam).card = r)
    (eRFn : Fin r → Fin lam.durfee)
    (heR : ⇑((asymNegOneSetR lam).orderEmbOfFin hr) = eRFn)
    (eSFn : Fin (r + 1) → Fin (lam.durfee + 1))
    (heS : ⇑((asymNegOneSetS lam).orderEmbOfFin (hr ▸ card_asymNegOneSetS_eq_succ h)) = eSFn)
    (h0 : (eSFn 0 ∈ asymNegOneSetS lam ∧
        if (eSFn 0).1 < lam.durfee then ν.frobeniusArm (eSFn 0).1 = lam.frobeniusLeg (eSFn 0).1 + 2
        else ν.durfee = lam.durfee + 1) ↔
      μ.card + (lam.card - μ.card + c) ≠ lam.card)
    (hsucc : ∀ i : Fin r,
      (eSFn i.succ ∈ asymNegOneSetS lam ∧
        if (eSFn i.succ).1 < lam.durfee then
          ν.frobeniusArm (eSFn i.succ).1 = lam.frobeniusLeg (eSFn i.succ).1 + 2
        else ν.durfee = lam.durfee + 1) ↔
      (eRFn i ∈ asymNegOneSetR lam ∧
        ((eRFn i).1 < μ.durfee → μ.frobeniusLeg (eRFn i).1 = lam.frobeniusArm (eRFn i).1 - 2))) :
    ∃ h' : μ ∈ projDualDownUnion (kAsymPartitions (-1)) negOneAsymIndexSet lam
        (lam.card - μ.card + c),
      ν = (asymNegOneRowStarBij lam (lam.card - μ.card + c) ⟨μ, h'⟩).1 := by
  subst hr
  refine ⟨hμ, (asymNegOneRowStarBij_eq_of h hμ hν ?_ ?_).symm⟩
  · rw [mem_asymNegOneUpEquivPowerset_iff, heS]; exact h0
  · intro i
    rw [mem_asymNegOneUpEquivPowerset_iff, mem_asymNegOneDownEquivPowerset_iff, heS, heR]
    exact hsucc i

private theorem ex37_diag_step0 :
    ∃ h : ex37RepairedDiagram 0 0 ∈ projDualDownUnion (kAsymPartitions (-1)) negOneAsymIndexSet
        (ex37RepairedDiagram 0 1)
        ((ex37RepairedDiagram 0 1).card - (ex37RepairedDiagram 0 0).card + ex37Array 0 0),
      ex37RepairedDiagram 1 1 = (asymNegOneRowStarBij (ex37RepairedDiagram 0 1)
        ((ex37RepairedDiagram 0 1).card - (ex37RepairedDiagram 0 0).card + ex37Array 0 0)
        ⟨ex37RepairedDiagram 0 0, h⟩).1 := by
  have hd_lam : (mkYD ![3, 2]).durfee = 2 :=
    durfee_mkYD ![3, 2] 2 (by decide) (fun i ↦ by fin_cases i <;> decide) (fun h ↦ by omega)
  have hd_mu : (mkYD ![3, 1]).durfee = 1 :=
    durfee_mkYD ![3, 1] 1 (by decide) (fun i ↦ by fin_cases i; decide)
      (fun _ ↦ by change (![3, 1] : Fin 2 → ℕ) 1 ≤ 1; decide)
  have hd_nu : (mkYD ![3, 3]).durfee = 2 :=
    durfee_mkYD ![3, 3] 2 (by decide) (fun i ↦ by fin_cases i <;> decide) (fun h ↦ by omega)
  have hmu_k : mkYD ![3, 1] ∈ kAsymPartitions (-1) :=
    negOneAsym_mkYD ![3, 1] hd_mu fun i ↦ by
      fin_cases i; simp only [frobArm_mkYD, frobLeg_mkYD]; decide
  have hnu_k : mkYD ![3, 3] ∈ kAsymPartitions (-1) :=
    negOneAsym_mkYD ![3, 3] hd_nu fun i ↦ by
      fin_cases i <;> (simp only [frobArm_mkYD, frobLeg_mkYD]; decide)
  have hinter : NegOneAsymInterlacing (mkYD ![3, 2]) :=
    negOneAsymInterlacing_of_durfee hd_lam
      (fun i ↦ by fin_cases i <;> (simp only [frobArm_mkYD, frobLeg_mkYD]; decide))
      (fun i hi ↦ by
        fin_cases i
        · simp only [frobArm_mkYD, frobLeg_mkYD]; decide
        · simp at hi)
  have hvs : (mkYD ![3, 2]).IsVerticalStrip (mkYD ![3, 1]) :=
    isVerticalStrip_of_rowLen_le6 (by simp [rowLen_mkYD]) (by simp [rowLen_mkYD])
      (fun r ↦ by fin_cases r <;> simp [rowLen_mkYD])
  have hib : (mkYD ![3, 3]).InterlacedBy (mkYD ![3, 2]) :=
    interlacedBy_of_rowLen_le6 (by simp [rowLen_mkYD]) (by simp [rowLen_mkYD])
      (fun r ↦ by fin_cases r <;> simp [rowLen_mkYD])
  have hR : asymNegOneSetR (mkYD ![3, 2]) = ∅ := by
    ext ⟨i, hi⟩
    rw [mem_asymNegOneSetR]; simp only [Finset.notMem_empty, iff_false]
    have hi2 : i < 2 := hd_lam ▸ hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      (simp only [hd_lam, frobArm_mkYD, frobLeg_mkYD]; decide)
  have hS : asymNegOneSetS (mkYD ![3, 2]) = {⟨0, by omega⟩} := by
    ext ⟨i, hi⟩
    rw [mem_asymNegOneSetS, Finset.mem_singleton, Fin.ext_iff]
    have hi3 : i < 3 := by omega
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      (simp only [hd_lam, frobArm_mkYD, frobLeg_mkYD]; decide)
  have hcardR : (asymNegOneSetR (mkYD ![3, 2])).card = 0 := by rw [hR]; rfl
  refine ex37_diag_eq (lam := mkYD ![3, 2]) (μ := mkYD ![3, 1]) (ν := mkYD ![3, 3]) (c := 0)
    hinter ?_ ?_ 0 hcardR Fin.elim0 (orderEmbOfFin_eq_of _ _ (fun i ↦ i.elim0) (fun i ↦ i.elim0))
    (fun _ ↦ ⟨0, by omega⟩)
    (orderEmbOfFin_eq_of _ _ (fun _ ↦ by simp [hS])
      (fun a b hab ↦ by fin_cases a; fin_cases b; simp at hab))
    ?_ (fun i ↦ i.elim0)
  · rw [mem_projDualDownUnion_iff_card]
    exact ⟨hmu_k, hvs, 1, by simp [card_mkYD, Fin.sum_univ_two], by simp [card_mkYD,
      Fin.sum_univ_two]⟩
  · rw [mem_projUpSet]
    exact ⟨hnu_k, hib, by simp [card_mkYD, Fin.sum_univ_two]⟩
  · simp only [hS, Finset.mem_singleton, hd_lam, frobArm_mkYD, frobLeg_mkYD, card_mkYD]
    decide

private theorem ex37_diag_step1 :
    ∃ h : ex37RepairedDiagram 1 1 ∈ projDualDownUnion (kAsymPartitions (-1)) negOneAsymIndexSet
        (ex37RepairedDiagram 1 2)
        ((ex37RepairedDiagram 1 2).card - (ex37RepairedDiagram 1 1).card + ex37Array 1 1),
      ex37RepairedDiagram 2 2 = (asymNegOneRowStarBij (ex37RepairedDiagram 1 2)
        ((ex37RepairedDiagram 1 2).card - (ex37RepairedDiagram 1 1).card + ex37Array 1 1)
        ⟨ex37RepairedDiagram 1 1, h⟩).1 := by
  have hd_lam : (mkYD ![4, 3, 1, 1]).durfee = 2 :=
    durfee_mkYD ![4, 3, 1, 1] 2 (by decide) (fun i ↦ by fin_cases i <;> decide)
      (fun _ ↦ by change (![4, 3, 1, 1] : Fin 4 → ℕ) 2 ≤ 2; decide)
  have hd_mu : (mkYD ![3, 3]).durfee = 2 :=
    durfee_mkYD ![3, 3] 2 (by decide) (fun i ↦ by fin_cases i <;> decide) (fun h ↦ by omega)
  have hd_nu : (mkYD ![5, 4, 2, 1]).durfee = 2 :=
    durfee_mkYD ![5, 4, 2, 1] 2 (by decide) (fun i ↦ by fin_cases i <;> decide)
      (fun _ ↦ by change (![5, 4, 2, 1] : Fin 4 → ℕ) 2 ≤ 2; decide)
  have hmu_k : mkYD ![3, 3] ∈ kAsymPartitions (-1) :=
    negOneAsym_mkYD ![3, 3] hd_mu fun i ↦ by
      fin_cases i <;> (simp only [frobArm_mkYD, frobLeg_mkYD]; decide)
  have hnu_k : mkYD ![5, 4, 2, 1] ∈ kAsymPartitions (-1) :=
    negOneAsym_mkYD ![5, 4, 2, 1] hd_nu fun i ↦ by
      fin_cases i <;> (simp only [frobArm_mkYD, frobLeg_mkYD]; decide)
  have hinter : NegOneAsymInterlacing (mkYD ![4, 3, 1, 1]) :=
    negOneAsymInterlacing_of_durfee hd_lam
      (fun i ↦ by fin_cases i <;> (simp only [frobArm_mkYD, frobLeg_mkYD]; decide))
      (fun i hi ↦ by
        fin_cases i
        · simp only [frobArm_mkYD, frobLeg_mkYD]; decide
        · simp at hi)
  have hvs : (mkYD ![4, 3, 1, 1]).IsVerticalStrip (mkYD ![3, 3]) :=
    isVerticalStrip_of_rowLen_le6 (by simp [rowLen_mkYD]) (by simp [rowLen_mkYD])
      (fun r ↦ by fin_cases r <;> simp [rowLen_mkYD])
  have hib : (mkYD ![5, 4, 2, 1]).InterlacedBy (mkYD ![4, 3, 1, 1]) :=
    interlacedBy_of_rowLen_le6 (by simp [rowLen_mkYD]) (by simp [rowLen_mkYD])
      (fun r ↦ by fin_cases r <;> simp [rowLen_mkYD])
  have hR : asymNegOneSetR (mkYD ![4, 3, 1, 1]) = {⟨0, by omega⟩} := by
    ext ⟨i, hi⟩
    rw [mem_asymNegOneSetR, Finset.mem_singleton, Fin.ext_iff]
    have hi2 : i < 2 := hd_lam ▸ hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      (simp only [hd_lam, frobArm_mkYD, frobLeg_mkYD]; decide)
  have hS : asymNegOneSetS (mkYD ![4, 3, 1, 1]) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext ⟨i, hi⟩
    rw [mem_asymNegOneSetS, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
    have hi3 : i < 3 := by omega
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      (simp only [hd_lam, frobArm_mkYD, frobLeg_mkYD]; decide)
  have hcardR : (asymNegOneSetR (mkYD ![4, 3, 1, 1])).card = 1 := by rw [hR]; rfl
  refine ex37_diag_eq (lam := mkYD ![4, 3, 1, 1]) (μ := mkYD ![3, 3]) (ν := mkYD ![5, 4, 2, 1])
    (c := 0) hinter ?_ ?_ 1 hcardR (fun _ ↦ ⟨0, by omega⟩)
    (orderEmbOfFin_eq_of _ _ (fun _ ↦ by simp [hR])
      (fun a b hab ↦ by fin_cases a; fin_cases b; simp at hab))
    (fun k ↦ if k.1 = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩)
    (orderEmbOfFin_eq_of _ _ (fun k ↦ by fin_cases k <;> simp [hS])
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp [Fin.lt_def] at hab ⊢))
    ?_ (fun i ↦ by
      fin_cases i
      simp only [hS, hR, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_succ,
        Fin.val_mk, hd_lam, hd_mu, frobArm_mkYD, frobLeg_mkYD, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte]
      decide)
  · rw [mem_projDualDownUnion_iff_card]
    exact ⟨hmu_k, hvs, 3, by simp [card_mkYD, Fin.sum_univ_two, Fin.sum_univ_four],
      by simp [card_mkYD, Fin.sum_univ_two, Fin.sum_univ_four]⟩
  · rw [mem_projUpSet]
    exact ⟨hnu_k, hib, by simp [card_mkYD, Fin.sum_univ_four]⟩
  · simp only [hS, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, Fin.val_mk,
      hd_lam, frobArm_mkYD, frobLeg_mkYD, card_mkYD, ↓reduceIte]
    decide

private theorem ex37_diag_step2 :
    ∃ h : ex37RepairedDiagram 2 2 ∈ projDualDownUnion (kAsymPartitions (-1)) negOneAsymIndexSet
        (ex37RepairedDiagram 2 3)
        ((ex37RepairedDiagram 2 3).card - (ex37RepairedDiagram 2 2).card + ex37Array 2 2),
      ex37RepairedDiagram 3 3 = (asymNegOneRowStarBij (ex37RepairedDiagram 2 3)
        ((ex37RepairedDiagram 2 3).card - (ex37RepairedDiagram 2 2).card + ex37Array 2 2)
        ⟨ex37RepairedDiagram 2 2, h⟩).1 := by
  have hd_lam : (mkYD ![5, 4, 3, 2]).durfee = 3 :=
    durfee_mkYD ![5, 4, 3, 2] 3 (by decide) (fun i ↦ by fin_cases i <;> decide)
      (fun _ ↦ by change (![5, 4, 3, 2] : Fin 4 → ℕ) 3 ≤ 3; decide)
  have hd_mu : (mkYD ![5, 4, 2, 1]).durfee = 2 :=
    durfee_mkYD ![5, 4, 2, 1] 2 (by decide) (fun i ↦ by fin_cases i <;> decide)
      (fun _ ↦ by change (![5, 4, 2, 1] : Fin 4 → ℕ) 2 ≤ 2; decide)
  have hd_nu : (mkYD ![6, 5, 4, 2, 1]).durfee = 3 :=
    durfee_mkYD ![6, 5, 4, 2, 1] 3 (by decide) (fun i ↦ by fin_cases i <;> decide)
      (fun _ ↦ by change (![6, 5, 4, 2, 1] : Fin 5 → ℕ) 3 ≤ 3; decide)
  have hmu_k : mkYD ![5, 4, 2, 1] ∈ kAsymPartitions (-1) :=
    negOneAsym_mkYD ![5, 4, 2, 1] hd_mu fun i ↦ by
      fin_cases i <;> (simp only [frobArm_mkYD, frobLeg_mkYD]; decide)
  have hnu_k : mkYD ![6, 5, 4, 2, 1] ∈ kAsymPartitions (-1) :=
    negOneAsym_mkYD ![6, 5, 4, 2, 1] hd_nu fun i ↦ by
      fin_cases i <;> (simp only [frobArm_mkYD, frobLeg_mkYD]; decide)
  have hinter : NegOneAsymInterlacing (mkYD ![5, 4, 3, 2]) :=
    negOneAsymInterlacing_of_durfee hd_lam
      (fun i ↦ by fin_cases i <;> (simp only [frobArm_mkYD, frobLeg_mkYD]; decide))
      (fun i hi ↦ by
        fin_cases i
        · simp only [frobArm_mkYD, frobLeg_mkYD]; decide
        · simp only [frobArm_mkYD, frobLeg_mkYD]; decide
        · simp at hi)
  have hvs : (mkYD ![5, 4, 3, 2]).IsVerticalStrip (mkYD ![5, 4, 2, 1]) :=
    isVerticalStrip_of_rowLen_le6 (by simp [rowLen_mkYD]) (by simp [rowLen_mkYD])
      (fun r ↦ by fin_cases r <;> simp [rowLen_mkYD])
  have hib : (mkYD ![6, 5, 4, 2, 1]).InterlacedBy (mkYD ![5, 4, 3, 2]) :=
    interlacedBy_of_rowLen_le6 (by simp [rowLen_mkYD]) (by simp [rowLen_mkYD])
      (fun r ↦ by fin_cases r <;> simp [rowLen_mkYD])
  have hR : asymNegOneSetR (mkYD ![5, 4, 3, 2]) = ∅ := by
    ext ⟨i, hi⟩
    rw [mem_asymNegOneSetR]; simp only [Finset.notMem_empty, iff_false]
    have hi3 : i < 3 := hd_lam ▸ hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      (simp only [hd_lam, frobArm_mkYD, frobLeg_mkYD]; decide)
  have hS : asymNegOneSetS (mkYD ![5, 4, 3, 2]) = {⟨0, by omega⟩} := by
    ext ⟨i, hi⟩
    rw [mem_asymNegOneSetS, Finset.mem_singleton, Fin.ext_iff]
    have hi4 : i < 4 := by omega
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp only [hd_lam, frobArm_mkYD, frobLeg_mkYD]; decide)
  have hcardR : (asymNegOneSetR (mkYD ![5, 4, 3, 2])).card = 0 := by rw [hR]; rfl
  refine ex37_diag_eq (lam := mkYD ![5, 4, 3, 2]) (μ := mkYD ![5, 4, 2, 1])
    (ν := mkYD ![6, 5, 4, 2, 1]) (c := 2) hinter ?_ ?_ 0 hcardR Fin.elim0
    (orderEmbOfFin_eq_of _ _ (fun i ↦ i.elim0) (fun i ↦ i.elim0))
    (fun _ ↦ ⟨0, by omega⟩)
    (orderEmbOfFin_eq_of _ _ (fun _ ↦ by simp [hS])
      (fun a b hab ↦ by fin_cases a; fin_cases b; simp at hab))
    ?_ (fun i ↦ i.elim0)
  · rw [mem_projDualDownUnion_iff_card]
    exact ⟨hmu_k, hvs, 2, by simp [card_mkYD, Fin.sum_univ_four],
      by simp [card_mkYD, Fin.sum_univ_four]⟩
  · rw [mem_projUpSet]
    exact ⟨hnu_k, hib, by simp [card_mkYD, Fin.sum_univ_four, Fin.sum_univ_five]⟩
  · simp only [hS, Finset.mem_singleton, hd_lam, frobArm_mkYD, frobLeg_mkYD, card_mkYD]
    decide

private theorem ex37_diag_step3 :
    ∃ h : ex37RepairedDiagram 3 3 ∈ projDualDownUnion (kAsymPartitions (-1)) negOneAsymIndexSet
        (ex37RepairedDiagram 3 4)
        ((ex37RepairedDiagram 3 4).card - (ex37RepairedDiagram 3 3).card + ex37Array 3 3),
      ex37RepairedDiagram 4 4 = (asymNegOneRowStarBij (ex37RepairedDiagram 3 4)
        ((ex37RepairedDiagram 3 4).card - (ex37RepairedDiagram 3 3).card + ex37Array 3 3)
        ⟨ex37RepairedDiagram 3 3, h⟩).1 := by
  have hd_lam : (mkYD ![6, 6, 5, 2, 1]).durfee = 3 :=
    durfee_mkYD ![6, 6, 5, 2, 1] 3 (by decide) (fun i ↦ by fin_cases i <;> decide)
      (fun _ ↦ by change (![6, 6, 5, 2, 1] : Fin 5 → ℕ) 3 ≤ 3; decide)
  have hd_mu : (mkYD ![6, 5, 4, 2, 1]).durfee = 3 :=
    durfee_mkYD ![6, 5, 4, 2, 1] 3 (by decide) (fun i ↦ by fin_cases i <;> decide)
      (fun _ ↦ by change (![6, 5, 4, 2, 1] : Fin 5 → ℕ) 3 ≤ 3; decide)
  have hd_nu : (mkYD ![6, 6, 5, 3, 2]).durfee = 3 :=
    durfee_mkYD ![6, 6, 5, 3, 2] 3 (by decide) (fun i ↦ by fin_cases i <;> decide)
      (fun _ ↦ by change (![6, 6, 5, 3, 2] : Fin 5 → ℕ) 3 ≤ 3; decide)
  have hmu_k : mkYD ![6, 5, 4, 2, 1] ∈ kAsymPartitions (-1) :=
    negOneAsym_mkYD ![6, 5, 4, 2, 1] hd_mu fun i ↦ by
      fin_cases i <;> (simp only [frobArm_mkYD, frobLeg_mkYD]; decide)
  have hnu_k : mkYD ![6, 6, 5, 3, 2] ∈ kAsymPartitions (-1) :=
    negOneAsym_mkYD ![6, 6, 5, 3, 2] hd_nu fun i ↦ by
      fin_cases i <;> (simp only [frobArm_mkYD, frobLeg_mkYD]; decide)
  have hinter : NegOneAsymInterlacing (mkYD ![6, 6, 5, 2, 1]) :=
    negOneAsymInterlacing_of_durfee hd_lam
      (fun i ↦ by fin_cases i <;> (simp only [frobArm_mkYD, frobLeg_mkYD]; decide))
      (fun i hi ↦ by
        fin_cases i
        · simp only [frobArm_mkYD, frobLeg_mkYD]; decide
        · simp only [frobArm_mkYD, frobLeg_mkYD]; decide
        · simp at hi)
  have hvs : (mkYD ![6, 6, 5, 2, 1]).IsVerticalStrip (mkYD ![6, 5, 4, 2, 1]) :=
    isVerticalStrip_of_rowLen_le6 (by simp [rowLen_mkYD]) (by simp [rowLen_mkYD])
      (fun r ↦ by fin_cases r <;> simp [rowLen_mkYD])
  have hib : (mkYD ![6, 6, 5, 3, 2]).InterlacedBy (mkYD ![6, 6, 5, 2, 1]) :=
    interlacedBy_of_rowLen_le6 (by simp [rowLen_mkYD]) (by simp [rowLen_mkYD])
      (fun r ↦ by fin_cases r <;> simp [rowLen_mkYD])
  have hR : asymNegOneSetR (mkYD ![6, 6, 5, 2, 1]) = {⟨0, by omega⟩} := by
    ext ⟨i, hi⟩
    rw [mem_asymNegOneSetR, Finset.mem_singleton, Fin.ext_iff]
    have hi3 : i < 3 := hd_lam ▸ hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      (simp only [hd_lam, frobArm_mkYD, frobLeg_mkYD]; decide)
  have hS : asymNegOneSetS (mkYD ![6, 6, 5, 2, 1]) = {⟨0, by omega⟩, ⟨3, by omega⟩} := by
    ext ⟨i, hi⟩
    rw [mem_asymNegOneSetS, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
    have hi4 : i < 4 := by omega
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp only [hd_lam, frobArm_mkYD, frobLeg_mkYD]; decide)
  have hcardR : (asymNegOneSetR (mkYD ![6, 6, 5, 2, 1])).card = 1 := by rw [hR]; rfl
  refine ex37_diag_eq (lam := mkYD ![6, 6, 5, 2, 1]) (μ := mkYD ![6, 5, 4, 2, 1])
    (ν := mkYD ![6, 6, 5, 3, 2]) (c := 0) hinter ?_ ?_ 1 hcardR (fun _ ↦ ⟨0, by omega⟩)
    (orderEmbOfFin_eq_of _ _ (fun _ ↦ by simp [hR])
      (fun a b hab ↦ by fin_cases a; fin_cases b; simp at hab))
    (fun k ↦ if k.1 = 0 then ⟨0, by omega⟩ else ⟨3, by omega⟩)
    (orderEmbOfFin_eq_of _ _ (fun k ↦ by fin_cases k <;> simp [hS])
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp [Fin.lt_def] at hab ⊢))
    ?_ (fun i ↦ by
      fin_cases i
      simp only [hS, hR, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_succ,
        Fin.val_mk, hd_lam, hd_mu, hd_nu, frobArm_mkYD, frobLeg_mkYD, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte]
      decide)
  · rw [mem_projDualDownUnion_iff_card]
    exact ⟨hmu_k, hvs, 2, by simp [card_mkYD, Fin.sum_univ_five],
      by simp [card_mkYD, Fin.sum_univ_five]⟩
  · rw [mem_projUpSet]
    exact ⟨hnu_k, hib, by simp [card_mkYD, Fin.sum_univ_five]⟩
  · simp only [hS, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, Fin.val_mk,
      hd_lam, hd_nu, frobArm_mkYD, frobLeg_mkYD, card_mkYD, ↓reduceIte]
    decide

private theorem ex37_sq_helper {lam rho μ ν : YoungDiagram} {c d : ℕ}
    (hlam6 : lam.rowLen 6 = 0) (hrho6 : rho.rowLen 6 = 0)
    (hcomp_fin : ∀ i : Fin 6, lam.rowLen (i.1 + 1) ≤ rho.rowLen i.1 ∧
      rho.rowLen i.1 ≤ lam.rowLen i.1 + 1)
    (h1 : lam.InterlacedBy μ) (h2 : rho.IsVerticalStrip μ)
    (h3 : ν.IsVerticalStrip lam) (h4 : ν.InterlacedBy rho)
    (hcard_le : μ.card ≤ (lam ⊓ rho).card) (hc : c = 0 ∨ c = 1)
    (hcard_nu : ν.card = (lam ⊔ rho).card + ((lam ⊓ rho).card - μ.card + c))
    (remFn : Fin d → ℕ)
    (hrem_eq : (Finset.range 6).filter (fun i ↦
      rho.rowLen i ≤ lam.rowLen i ∧ lam.rowLen (i + 1) < rho.rowLen i) =
      Finset.univ.image remFn)
    (hrem_mono : StrictMono remFn)
    (addFn : Fin (d + 1) → ℕ)
    (hadd_eq : (Finset.range 7).filter (fun i ↦
      rho.rowLen i ≤ lam.rowLen i ∧
        (match i with | 0 => True | r' + 1 => lam.rowLen (r' + 1) < rho.rowLen r' : Bool)) =
      Finset.univ.image addFn)
    (hadd_mono : StrictMono addFn)
    (R_set : Finset (Fin d))
    (hR : ∀ t : Fin d, μ.rowLen (remFn t) < min (lam.rowLen (remFn t)) (rho.rowLen (remFn t)) ↔
      t ∈ R_set)
    (hS : ∀ s : Fin (d + 1),
      max (lam.rowLen (addFn s)) (rho.rowLen (addFn s)) < ν.rowLen (addFn s) ↔
      s ∈ (if R_set.card = (lam ⊓ rho).card - μ.card + c then R_set.map (Fin.succEmb d)
        else insert 0 (R_set.map (Fin.succEmb d)))) :
    ∃ h : μ ∈ downDualSetPair lam rho ((lam ⊓ rho).card - μ.card + c),
      ν = (dualRowGrowthRules.rule lam rho ((lam ⊓ rho).card - μ.card + c) ⟨μ, h⟩).1 := by
  have hcomp : DualCompatible lam rho := dualCompatible_of_rowLen_le6 hlam6 hrho6 hcomp_fin
  have hμ : μ ∈ downDualSetPair lam rho ((lam ⊓ rho).card - μ.card + c) :=
    mem_downDualSetPair_iff_card.mpr ⟨h1, h2, by rcases hc with rfl | rfl <;> omega⟩
  have hν : ν ∈ upDualSet lam rho ((lam ⊓ rho).card - μ.card + c) :=
    mem_upDualSet.mpr ⟨h3, h4, hcard_nu⟩
  have hrem_set : dualRemRows lam rho = Finset.univ.image remFn := by
    rw [dualRemRows_eq_filter6 hrho6, hrem_eq]
  have hcardR : (dualRemRows lam rho).card = d := by
    rw [hrem_set, Finset.card_image_of_injective _ hrem_mono.injective, Finset.card_univ,
      Fintype.card_fin]
  have hadd_set : dualAddRows lam rho = Finset.univ.image addFn := by
    rw [dualAddRows_eq_filter7 hrho6, hadd_eq]
  refine ex37_dualRow_sq hcomp hμ hν hcardR remFn
    (orderEmbOfFin_eq_of _ _ (fun t ↦ hrem_set ▸ Finset.mem_image_of_mem _ (Finset.mem_univ t))
      hrem_mono)
    addFn
    (orderEmbOfFin_eq_of _ _ (fun s ↦ hadd_set ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s))
      hadd_mono)
    R_set (fun t ↦ by rw [rowLen_inf]; exact hR t) (fun s ↦ by rw [rowLen_sup]; exact hS s)

private theorem filter_range_eq_image_iff {n d : ℕ} (p : ℕ → Prop) [DecidablePred p]
    (f : Fin d → ℕ)
    (h1 : ∀ r : Fin n, p r.1 ↔ ∃ a : Fin d, f a = r.1)
    (h2 : ∀ a : Fin d, f a < n) :
    (Finset.range n).filter p = Finset.univ.image f := by
  ext r
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  by_cases hr : r < n
  · simpa [hr] using h1 ⟨r, hr⟩
  · exact iff_of_false (fun h ↦ hr h.1) (by rintro ⟨a, rfl⟩; exact hr (h2 a))

private theorem ex37_repaired_isDualGrowthDiagram :
    IsTriangularDualGrowthDiagram (negOneAsymRowTriangularRules dualRowGrowthRules)
      ex37Array ex37RepairedDiagram := by
  have he := ex37Base_edges
    (d24 := mkYD ![6, 5, 3, 2]) (d34 := mkYD ![6, 6, 5, 2, 1]) (d44 := mkYD ![6, 6, 5, 3, 2])
    (interlacedBy_of_rowLen_le6 (by simp [rowLen_mkYD]) (by simp [rowLen_mkYD])
      (by intro r; fin_cases r <;> simp [rowLen_mkYD]))
    (interlacedBy_of_rowLen_le6 (by simp [rowLen_mkYD]) (by simp [rowLen_mkYD])
      (by intro r; fin_cases r <;> simp [rowLen_mkYD]))
    (interlacedBy_of_rowLen_le6 (by simp [rowLen_mkYD]) (by simp [rowLen_mkYD])
      (by intro r; fin_cases r <;> simp [rowLen_mkYD]))
    (isVerticalStrip_of_rowLen_le6 (by simp [rowLen_mkYD]) (by simp [rowLen_mkYD])
      (by intro r; fin_cases r <;> simp [rowLen_mkYD]))
    (isVerticalStrip_of_rowLen_le6 (by simp [rowLen_mkYD]) (by simp [rowLen_mkYD])
      (by intro r; fin_cases r <;> simp [rowLen_mkYD]))
  have hcard_inf6 : ∀ (lam rho : YoungDiagram), lam.colLen 0 ≤ 6 → rho.colLen 0 ≤ 6 →
      (lam ⊓ rho).card = ∑ r ∈ Finset.range 6, min (lam.rowLen r) (rho.rowLen r) :=
    fun l r hl hr ↦ by
      rw [YoungDiagram.card_eq_sum_range_rowLen (N := 6) (l ⊓ r) (by rw [colLen_inf]; omega)]
      exact Finset.sum_congr rfl fun i _ ↦ rowLen_inf l r i
  have hcard_sup6 : ∀ (lam rho : YoungDiagram), lam.colLen 0 ≤ 6 → rho.colLen 0 ≤ 6 →
      (lam ⊔ rho).card = ∑ r ∈ Finset.range 6, max (lam.rowLen r) (rho.rowLen r) :=
    fun l r hl hr ↦ by
      rw [YoungDiagram.card_eq_sum_range_rowLen (N := 6) (l ⊔ r) (by rw [colLen_sup]; omega)]
      exact Finset.sum_congr rfl fun i _ ↦ rowLen_sup l r i
  have hcol6 : ∀ {m : ℕ} (f : Fin m → ℕ) (hf : Antitone f), m ≤ 6 →
      (mkYD f (hf := hf)).colLen 0 ≤ 6 := fun {m} f hf hm ↦ by
    rw [mkYD, YoungDiagram.colLen_ofRowLensFin]
    exact le_trans (Finset.card_le_univ _) (by simpa using hm)
  rw [isTriangularDualGrowthDiagram_def]
  refine ⟨?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hd0 : (mkYD ![3, 1]).durfee = 1 :=
      durfee_mkYD ![3, 1] 1 (by decide) (fun i ↦ by fin_cases i; decide)
        (fun _ ↦ by change (![3, 1] : Fin 2 → ℕ) 1 ≤ 1; decide)
    exact negOneAsym_mkYD ![3, 1] hd0 fun i ↦ by
      fin_cases i; simp only [frobArm_mkYD, frobLeg_mkYD]; decide
  · rw [negOneAsymRowTriangularRules_toLocalDualGrowthRules]
    fin_cases i <;> fin_cases j <;> simp at hij
    · -- Square (0, 1): mu=(3,2), la=(3,3), rho=(3,3,1), nu=(4,3,1,1), c=1
      refine ex37_sq_helper (lam := mkYD ![3, 3]) (rho := mkYD ![3, 3, 1]) (μ := mkYD ![3, 2])
        (ν := mkYD ![4, 3, 1, 1]) (c := 1) (d := 1) (by simp) (by simp)
        (fun r ↦ by fin_cases r <;> simp)
        (he.1 0 1 (by decide)) (he.2 0 1 (by decide)) (he.2 1 1 (by decide)) (he.1 0 2 (by decide))
        (by rw [hcard_inf6 _ _ (hcol6 _ _ (by decide)) (hcol6 _ _ (by decide))]
            simp [card_mkYD, Finset.sum_range_succ, Fin.sum_univ_two])
        (Or.inr rfl)
        (by rw [hcard_inf6 _ _ (hcol6 _ _ (by decide)) (hcol6 _ _ (by decide)),
                hcard_sup6 _ _ (hcol6 _ _ (by decide)) (hcol6 _ _ (by decide))]
            simp [card_mkYD, Finset.sum_range_succ, Fin.sum_univ_two, Fin.sum_univ_four])
        ![1] (filter_range_eq_image_iff _ _
          (by simp only [rowLen_mkYD]; decide) (by decide))
        (fun a b hab ↦ by fin_cases a; fin_cases b; simp at hab)
        ![0, 3] (filter_range_eq_image_iff _ _
          (by simp only [rowLen_mkYD]; decide) (by decide))
        (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢)
        {0} (fun t ↦ by fin_cases t; simp)
        (fun s ↦ by
          rw [hcard_inf6 _ _ (hcol6 _ _ (by decide)) (hcol6 _ _ (by decide))]
          fin_cases s <;> simp [card_mkYD, Finset.sum_range_succ, Fin.sum_univ_two])
    · -- Square (0, 2): mu=(3,3,1), la=(4,3,1,1), rho=(4,4,1), nu=(4,4,2,1), c=0
      refine ex37_sq_helper (lam := mkYD ![4, 3, 1, 1]) (rho := mkYD ![4, 4, 1])
        (μ := mkYD ![3, 3, 1]) (ν := mkYD ![4, 4, 2, 1]) (c := 0) (d := 1) (by simp) (by simp)
        (fun r ↦ by fin_cases r <;> simp)
        (he.1 0 2 (by decide)) (he.2 0 2 (by decide)) (he.2 1 2 (by decide)) (he.1 0 3 (by decide))
        (by rw [hcard_inf6 _ _ (hcol6 _ _ (by decide)) (hcol6 _ _ (by decide))]
            simp [card_mkYD, Finset.sum_range_succ, Fin.sum_univ_three])
        (Or.inl rfl)
        (by rw [hcard_inf6 _ _ (hcol6 _ _ (by decide)) (hcol6 _ _ (by decide)),
                hcard_sup6 _ _ (hcol6 _ _ (by decide)) (hcol6 _ _ (by decide))]
            simp [card_mkYD, Finset.sum_range_succ, Fin.sum_univ_three, Fin.sum_univ_four])
        ![0] (filter_range_eq_image_iff _ _
          (by simp only [rowLen_mkYD]; decide) (by decide))
        (fun a b hab ↦ by fin_cases a; fin_cases b; simp at hab)
        ![0, 2] (filter_range_eq_image_iff _ _
          (by simp only [rowLen_mkYD]; decide) (by decide))
        (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢)
        {0} (fun t ↦ by fin_cases t; simp)
        (fun s ↦ by
          rw [hcard_inf6 _ _ (hcol6 _ _ (by decide)) (hcol6 _ _ (by decide))]
          fin_cases s <;> simp [card_mkYD, Finset.sum_range_succ, Fin.sum_univ_three])
    · -- Square (0, 3): mu=(4,4,1), la=(4,4,2,1), rho=(5,4,1), nu=(5,4,2,1), c=0
      refine ex37_sq_helper (lam := mkYD ![4, 4, 2, 1]) (rho := mkYD ![5, 4, 1])
        (μ := mkYD ![4, 4, 1]) (ν := mkYD ![5, 4, 2, 1]) (c := 0) (d := 1) (by simp) (by simp)
        (fun r ↦ by fin_cases r <;> simp)
        (he.1 0 3 (by decide)) (he.2 0 3 (by decide)) (he.2 1 3 (by decide)) (he.1 0 4 (by decide))
        (by rw [hcard_inf6 _ _ (hcol6 _ _ (by decide)) (hcol6 _ _ (by decide))]
            simp [card_mkYD, Finset.sum_range_succ, Fin.sum_univ_three])
        (Or.inl rfl)
        (by rw [hcard_inf6 _ _ (hcol6 _ _ (by decide)) (hcol6 _ _ (by decide)),
                hcard_sup6 _ _ (hcol6 _ _ (by decide)) (hcol6 _ _ (by decide))]
            simp [card_mkYD, Finset.sum_range_succ, Fin.sum_univ_three, Fin.sum_univ_four])
        ![1] (filter_range_eq_image_iff _ _
          (by simp only [rowLen_mkYD]; decide) (by decide))
        (fun a b hab ↦ by fin_cases a; fin_cases b; simp at hab)
        ![1, 2] (filter_range_eq_image_iff _ _
          (by simp only [rowLen_mkYD]; decide) (by decide))
        (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢)
        ∅ (fun t ↦ by fin_cases t; simp)
        (fun s ↦ by
          rw [hcard_inf6 _ _ (hcol6 _ _ (by decide)) (hcol6 _ _ (by decide))]
          fin_cases s <;> simp [card_mkYD, Finset.sum_range_succ, Fin.sum_univ_three])
    · -- Square (1, 2): mu=(4,3,1,1), la=(5,4,2,1), rho=(4,4,2,1), nu=(5,4,3,2), c=0
      refine ex37_sq_helper (lam := mkYD ![5, 4, 2, 1]) (rho := mkYD ![4, 4, 2, 1])
        (μ := mkYD ![4, 3, 1, 1]) (ν := mkYD ![5, 4, 3, 2]) (c := 0) (d := 3) (by simp) (by simp)
        (fun r ↦ by fin_cases r <;> simp)
        (he.1 1 2 (by decide)) (he.2 1 2 (by decide)) (he.2 2 2 (by decide)) (he.1 1 3 (by decide))
        (by rw [hcard_inf6 _ _ (hcol6 _ _ (by decide)) (hcol6 _ _ (by decide))]
            simp [card_mkYD, Finset.sum_range_succ, Fin.sum_univ_four])
        (Or.inl rfl)
        (by rw [hcard_inf6 _ _ (hcol6 _ _ (by decide)) (hcol6 _ _ (by decide)),
                hcard_sup6 _ _ (hcol6 _ _ (by decide)) (hcol6 _ _ (by decide))]
            simp [card_mkYD, Finset.sum_range_succ, Fin.sum_univ_four])
        ![1, 2, 3] (filter_range_eq_image_iff _ _
          (by simp only [rowLen_mkYD]; decide) (by decide))
        (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢)
        ![0, 2, 3, 4] (filter_range_eq_image_iff _ _
          (by simp only [rowLen_mkYD]; decide) (by decide))
        (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢)
        {0, 1} (fun t ↦ by fin_cases t <;> simp)
        (fun s ↦ by
          rw [hcard_inf6 _ _ (hcol6 _ _ (by decide)) (hcol6 _ _ (by decide))]
          fin_cases s <;> simp [card_mkYD, Finset.sum_range_succ, Fin.sum_univ_four])
    · -- Square (1, 3): mu=(4,4,2,1), la=(5,4,3,2), rho=(5,4,2,1), nu=(6,5,3,2), c=1
      refine ex37_sq_helper (lam := mkYD ![5, 4, 3, 2]) (rho := mkYD ![5, 4, 2, 1])
        (μ := mkYD ![4, 4, 2, 1]) (ν := mkYD ![6, 5, 3, 2]) (c := 1) (d := 3) (by simp) (by simp)
        (fun r ↦ by fin_cases r <;> simp)
        (he.1 1 3 (by decide)) (he.2 1 3 (by decide)) (he.2 2 3 (by decide)) (he.1 1 4 (by decide))
        (by rw [hcard_inf6 _ _ (hcol6 _ _ (by decide)) (hcol6 _ _ (by decide))]
            simp [card_mkYD, Finset.sum_range_succ, Fin.sum_univ_four])
        (Or.inr rfl)
        (by rw [hcard_inf6 _ _ (hcol6 _ _ (by decide)) (hcol6 _ _ (by decide)),
                hcard_sup6 _ _ (hcol6 _ _ (by decide)) (hcol6 _ _ (by decide))]
            simp [card_mkYD, Finset.sum_range_succ, Fin.sum_univ_four])
        ![0, 1, 3] (filter_range_eq_image_iff _ _
          (by simp only [rowLen_mkYD]; decide) (by decide))
        (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢)
        ![0, 1, 2, 4] (filter_range_eq_image_iff _ _
          (by simp only [rowLen_mkYD]; decide) (by decide))
        (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢)
        {0} (fun t ↦ by fin_cases t <;> simp)
        (fun s ↦ by
          rw [hcard_inf6 _ _ (hcol6 _ _ (by decide)) (hcol6 _ _ (by decide))]
          fin_cases s <;> simp [card_mkYD, Finset.sum_range_succ, Fin.sum_univ_four])
    · -- Square (2, 3): mu=(5,4,3,2), la=(6,5,4,2,1), rho=(6,5,3,2), nu=(6,6,5,2,1), c=0
      refine ex37_sq_helper (lam := mkYD ![6, 5, 4, 2, 1]) (rho := mkYD ![6, 5, 3, 2])
        (μ := mkYD ![5, 4, 3, 2]) (ν := mkYD ![6, 6, 5, 2, 1]) (c := 0) (d := 4)
        (by simp) (by simp) (fun r ↦ by fin_cases r <;> simp)
        (he.1 2 3 (by decide)) (he.2 2 3 (by decide)) (he.2 3 3 (by decide)) (he.1 2 4 (by decide))
        (by rw [hcard_inf6 _ _ (hcol6 _ _ (by decide)) (hcol6 _ _ (by decide))]
            simp [card_mkYD, Finset.sum_range_succ, Fin.sum_univ_four])
        (Or.inl rfl)
        (by rw [hcard_inf6 _ _ (hcol6 _ _ (by decide)) (hcol6 _ _ (by decide)),
                hcard_sup6 _ _ (hcol6 _ _ (by decide)) (hcol6 _ _ (by decide))]
            simp [card_mkYD, Finset.sum_range_succ, Fin.sum_univ_four, Fin.sum_univ_five])
        ![0, 1, 2, 3] (filter_range_eq_image_iff _ _
          (by simp only [rowLen_mkYD]; decide) (by decide))
        (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢)
        ![0, 1, 2, 3, 4] (filter_range_eq_image_iff _ _
          (by simp only [rowLen_mkYD]; decide) (by decide))
        (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢)
        {0, 1} (fun t ↦ by fin_cases t <;> simp)
        (fun s ↦ by
          rw [hcard_inf6 _ _ (hcol6 _ _ (by decide)) (hcol6 _ _ (by decide))]
          fin_cases s <;> simp [card_mkYD, Finset.sum_range_succ, Fin.sum_univ_four])
  · rw [negOneAsymRowTriangularRules_projRule]
    fin_cases i
    · exact ex37_diag_step0
    · exact ex37_diag_step1
    · exact ex37_diag_step2
    · exact ex37_diag_step3

/-- **Example 3.7 (`L2035–2117`), paper diagram**: verifies the top boundary chain `ex37S`,
all horizontal-strip and vertical-strip edge relations, the cardinality identity on all `12`
upper-triangle vertices outside `{(2, 4), (3, 4), (4, 4)}`, the `readP` insertion tableau of shape
`(6, 5, 5, 3, 1)` from `L2112`, the vertex `(2, 4)` size discrepancy (`19 ≠ 20`), the square
`(1, 3)` size discrepancy (`26 ≠
  27`), and `¬ IsSkewTriangularDualGrowth ex37Array _ ex37PaperDiagram`. -/
theorem example_3_7_paper_diagram :
    (∀ j : Fin 5, ex37PaperDiagram 0 j =
      ((YoungDiagram.verticalChainEquivBoundedSkewDualSSYT 4
        (YoungDiagram.ofRowLensFin ![3, 1] (by decide))
        (YoungDiagram.ofRowLensFin ![5, 4, 1] (by decide))).symm ex37S).1 j) ∧
    (∀ (i : Fin 4) (j : Fin 5), i.1 < j.1 →
      (ex37PaperDiagram i.succ j).InterlacedBy (ex37PaperDiagram i.castSucc j)) ∧
    (∀ (i : Fin 5) (j : Fin 4), i.1 ≤ j.1 →
      (ex37PaperDiagram i j.succ).IsVerticalStrip (ex37PaperDiagram i j.castSucc)) ∧
    (∀ i j : Fin 5, i.1 ≤ j.1 → ¬ (2 ≤ i.1 ∧ j.1 = 4) →
      (ex37PaperDiagram i j).card + (ex37PaperDiagram 0 0).card =
        (ex37PaperDiagram 0 i).card + (ex37PaperDiagram 0 j).card + triArraySum ex37Array i j) ∧
    ex37PaperDiagram 4 4 = YoungDiagram.ofRowLensFin ![6, 5, 5, 3, 1] (by decide) ∧
    (∀ hV : ∀ i : Fin 4, (ex37PaperDiagram i.succ (Fin.last 4)).InterlacedBy
        (ex37PaperDiagram i.castSucc (Fin.last 4)),
      (readP ex37PaperDiagram hV).1 0 5 = 2 ∧
      (readP ex37PaperDiagram hV).1 1 4 = 1 ∧
      (readP ex37PaperDiagram hV).1 2 1 = 0 ∧
      (readP ex37PaperDiagram hV).1 2 2 = 1 ∧
      (readP ex37PaperDiagram hV).1 2 3 = 2 ∧
      (readP ex37PaperDiagram hV).1 2 4 = 2 ∧
      (readP ex37PaperDiagram hV).1 3 0 = 0 ∧
      (readP ex37PaperDiagram hV).1 3 1 = 1 ∧
      (readP ex37PaperDiagram hV).1 3 2 = 3 ∧
      (readP ex37PaperDiagram hV).1 4 0 = 2) ∧
    ((ex37PaperDiagram 2 4).card + (ex37PaperDiagram 0 0).card = 19 ∧
      (ex37PaperDiagram 0 2).card + (ex37PaperDiagram 0 4).card + triArraySum ex37Array 2 4 = 20) ∧
    ((ex37PaperDiagram 2 4).card + (ex37PaperDiagram 1 3).card = 26 ∧
      (ex37PaperDiagram 2 3).card + (ex37PaperDiagram 1 4).card + ex37Array 1 3 = 27) ∧
    ¬ IsSkewTriangularDualGrowth ex37Array (fun j ↦ ex37PaperDiagram 0 j) ex37PaperDiagram := by
  have he := ex37Base_edges
    (d24 := mkYD ![5, 5, 3, 2]) (d34 := mkYD ![6, 5, 5, 2, 1]) (d44 := mkYD ![6, 5, 5, 3, 1])
    (interlacedBy_of_rowLen_le6 (by simp [rowLen_mkYD]) (by simp [rowLen_mkYD])
      (by intro r; fin_cases r <;> simp [rowLen_mkYD]))
    (interlacedBy_of_rowLen_le6 (by simp [rowLen_mkYD]) (by simp [rowLen_mkYD])
      (by intro r; fin_cases r <;> simp [rowLen_mkYD]))
    (interlacedBy_of_rowLen_le6 (by simp [rowLen_mkYD]) (by simp [rowLen_mkYD])
      (by intro r; fin_cases r <;> simp [rowLen_mkYD]))
    (isVerticalStrip_of_rowLen_le6 (by simp [rowLen_mkYD]) (by simp [rowLen_mkYD])
      (by intro r; fin_cases r <;> simp [rowLen_mkYD]))
    (isVerticalStrip_of_rowLen_le6 (by simp [rowLen_mkYD]) (by simp [rowLen_mkYD])
      (by intro r; fin_cases r <;> simp [rowLen_mkYD]))
  have hc24 : (ex37PaperDiagram 2 4).card + (ex37PaperDiagram 0 0).card = 19 := by
    simp [ex37PaperDiagram, ex37Base, card_mkYD, Fin.sum_univ_two, Fin.sum_univ_four]
  have hs24 : (ex37PaperDiagram 0 2).card + (ex37PaperDiagram 0 4).card +
      triArraySum ex37Array 2 4 = 20 := by
    simp [ex37PaperDiagram, ex37Base, card_mkYD, triArraySum_ex37, Fin.sum_univ_three,
      Fin.sum_univ_four]
  refine ⟨ex37Base_top_eq_chain _ _ _, he.1, he.2, ?_, rfl, ?_, ⟨hc24, hs24⟩,
    ⟨by simp [ex37PaperDiagram, ex37Base, card_mkYD, Fin.sum_univ_four],
     by simp [ex37PaperDiagram, ex37Base, card_mkYD, Fin.sum_univ_four]⟩, ?_⟩
  · intro i j hij hne
    fin_cases i <;> fin_cases j <;> simp at hij hne <;>
      simp [ex37PaperDiagram, ex37Base, card_mkYD, triArraySum_ex37, Fin.sum_univ_two,
        Fin.sum_univ_three, Fin.sum_univ_four, Fin.sum_univ_five]
  · intro hV
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [readP_apply, card_filter_fin4]
       simp [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
         ex37PaperDiagram, ex37Base])
  · intro hsk
    have hc := ((isSkewTriangularDualGrowth_def _ _ _).mp hsk).2.2.2 2 4 (by decide)
    omega

/-- **Example 3.7 (`L2035–2117`), repaired diagram**: replacing `(2, 4)`, `(3, 4)`, `(4, 4)` by
`(6, 5, 3, 2)`, `(6, 6, 5, 2, 1)`, `(6, 6, 5, 3, 2)` yields the exact
`IsTriangularDualGrowthDiagram (negOneAsymRowTriangularRules dualRowGrowthRules)` diagram for
`(ex37Array, ex37S)`, satisfying `IsSkewTriangularDualGrowth`, all `6` interior square and `4`
diagonal cardinality equations, with `readP` outer shape `(6, 6, 5, 3, 2)` and explicit skew
entries. -/
theorem example_3_7_repaired_diagram :
    IsSkewTriangularDualGrowth ex37Array
      (fun j ↦ ex37RepairedDiagram 0 j) ex37RepairedDiagram ∧
    (∀ (i j : Fin 4), i.1 < j.1 →
      (ex37RepairedDiagram i.succ j.succ).card + (ex37RepairedDiagram i.castSucc j.castSucc).card =
        (ex37RepairedDiagram i.succ j.castSucc).card +
          (ex37RepairedDiagram i.castSucc j.succ).card + ex37Array i j) ∧
    (∀ i : Fin 4,
      (ex37RepairedDiagram i.succ i.succ).card + (ex37RepairedDiagram i.castSucc i.castSucc).card =
        2 * (ex37RepairedDiagram i.castSucc i.succ).card + ex37Array i i) ∧
    IsTriangularDualGrowthDiagram (negOneAsymRowTriangularRules dualRowGrowthRules)
      ex37Array ex37RepairedDiagram ∧
    ex37RepairedDiagram 4 4 = YoungDiagram.ofRowLensFin ![6, 6, 5, 3, 2] (by decide) ∧
    ∀ hV : ∀ i : Fin 4, (ex37RepairedDiagram i.succ (Fin.last 4)).InterlacedBy
        (ex37RepairedDiagram i.castSucc (Fin.last 4)),
      (readP ex37RepairedDiagram hV).1 0 5 = 1 ∧
      (readP ex37RepairedDiagram hV).1 1 4 = 1 ∧
      (readP ex37RepairedDiagram hV).1 1 5 = 2 ∧
      (readP ex37RepairedDiagram hV).1 2 1 = 0 ∧
      (readP ex37RepairedDiagram hV).1 2 2 = 1 ∧
      (readP ex37RepairedDiagram hV).1 2 3 = 2 ∧
      (readP ex37RepairedDiagram hV).1 2 4 = 2 ∧
      (readP ex37RepairedDiagram hV).1 3 0 = 0 ∧
      (readP ex37RepairedDiagram hV).1 3 1 = 1 ∧
      (readP ex37RepairedDiagram hV).1 3 2 = 3 ∧
      (readP ex37RepairedDiagram hV).1 4 0 = 2 ∧
      (readP ex37RepairedDiagram hV).1 4 1 = 3 := by
  have hdiag := ex37_repaired_isDualGrowthDiagram
  refine ⟨hdiag.isSkewTriangularDualGrowth,
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij <;>
        simp [ex37RepairedDiagram, ex37Base, card_mkYD, Fin.sum_univ_two, Fin.sum_univ_three,
          Fin.sum_univ_four, Fin.sum_univ_five],
    fun i ↦ by
      fin_cases i <;>
        simp [ex37RepairedDiagram, ex37Base, card_mkYD, Fin.sum_univ_two,
          Fin.sum_univ_four, Fin.sum_univ_five],
    hdiag, rfl, fun hV ↦ ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [readP_apply, card_filter_fin4]
     simp [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
       ex37RepairedDiagram, ex37Base])

/-- **Definition 3.2 (`L1750, L1753, L1760`), edge-swap counterexample**: `ex37RepairedDiagram`
satisfies `IsSkewTriangularDualGrowth` (with horizontal edges `IsVerticalStrip` and vertical edges
`InterlacedBy`), whereas the literal `L1760` prose swap (`Λ_{i+1,j}/Λ_{i,j}` vertical strip,
`Λ_{i,j+1}/Λ_{i,j}` horizontal strip) fails on both `(0, 2) → (0, 3)` and `(2, 4) → (3, 4)`. -/
theorem def_3_2_triangular_dual_swap_counterexample :
    IsSkewTriangularDualGrowth ex37Array (fun j ↦ ex37RepairedDiagram 0 j) ex37RepairedDiagram ∧
      (ex37RepairedDiagram 0 3).IsVerticalStrip (ex37RepairedDiagram 0 2) ∧
      ¬ (ex37RepairedDiagram 0 3).InterlacedBy (ex37RepairedDiagram 0 2) ∧
      (ex37RepairedDiagram 3 4).InterlacedBy (ex37RepairedDiagram 2 4) ∧
      ¬ (ex37RepairedDiagram 3 4).IsVerticalStrip (ex37RepairedDiagram 2 4) := by
  have he := ex37Base_edges (d24 := mkYD ![6, 5, 3, 2]) (d34 := mkYD ![6, 6, 5, 2, 1])
    (d44 := mkYD ![6, 6, 5, 3, 2])
    (interlacedBy_of_rowLen_le6 (by simp [rowLen_mkYD]) (by simp [rowLen_mkYD])
      (fun r ↦ by fin_cases r <;> simp [rowLen_mkYD]))
    (interlacedBy_of_rowLen_le6 (by simp [rowLen_mkYD]) (by simp [rowLen_mkYD])
      (fun r ↦ by fin_cases r <;> simp [rowLen_mkYD]))
    (interlacedBy_of_rowLen_le6 (by simp [rowLen_mkYD]) (by simp [rowLen_mkYD])
      (fun r ↦ by fin_cases r <;> simp [rowLen_mkYD]))
    (isVerticalStrip_of_rowLen_le6 (by simp [rowLen_mkYD]) (by simp [rowLen_mkYD])
      (fun r ↦ by fin_cases r <;> simp [rowLen_mkYD]))
    (isVerticalStrip_of_rowLen_le6 (by simp [rowLen_mkYD]) (by simp [rowLen_mkYD])
      (fun r ↦ by fin_cases r <;> simp [rowLen_mkYD]))
  refine ⟨ex37_repaired_isDualGrowthDiagram.isSkewTriangularDualGrowth,
    he.2 0 2 (by decide), fun hib ↦ ?_, he.1 2 4 (by decide), fun hvs ↦ ?_⟩
  · have h1 := (YoungDiagram.interlacedBy_iff.mp hib 0).1
    change (ex37RepairedDiagram 0 3).rowLen 1 ≤ (ex37RepairedDiagram 0 2).rowLen 0 at h1
    simp [ex37RepairedDiagram, ex37Base, rowLen_mkYD] at h1
  · have h2 := (YoungDiagram.isVerticalStrip_iff.mp hvs 2).2
    change (ex37RepairedDiagram 3 4).rowLen 2 ≤ (ex37RepairedDiagram 2 4).rowLen 2 + 1 at h2
    simp [ex37RepairedDiagram, ex37Base, rowLen_mkYD] at h2

end Papers.arxiv_2404_04014
