module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seamus Albion, Theresia Eisenkölbl, Ilse
   Fischer, Moritz Gangl, Hans Höngesberg, Christian Krattenthaler, Martin Rubey, "A
   Generalization of Conjugation of Integer Partitions", arXiv:2407.16043,
   https://arxiv.org/abs/2407.16043, DOI: https://doi.org/10.37236/13489. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import TauCeti.Combinatorics.Young.Addable

/-!
# Extended Remainder Diagrams and Compatibility (`arXiv:2407.16043`)

Extended remainder diagrams $\nu^+$ and their compatibility conditions for generalized
$s$-conjugation (`rc.tex`).

## Main declarations

- `RemainderDiagram`: interior diagram $\nu$, green addable outer-corner cells, yellow row-end
  cells, `coloured`, `colouredRows`, `colouredRowsList`, `fullDiagram`, `rStat`, and `cStat`.
- `RemainderDiagram.IsCompatible`, `RemainderDiagram.IsRowCompatible`, and
  `RemainderDiagram.eq_of_isCompatible`: compatibility with a remainder sequence and uniqueness.

## Source correspondence

- `rc.tex:1090-1102`: `RemainderDiagram`, `RemainderDiagram.fullDiagram`.
- `rc.tex:1124-1131`: `RemainderDiagram.rStat`, `RemainderDiagram.cStat`.
- `rc.tex:1103-1105`: `RemainderDiagram.IsCompatible`, `RemainderDiagram.IsRowCompatible`,
  `RemainderDiagram.eq_of_isCompatible`.

## Formalization notes

- **Erratum E4 (`IsCompatible`, `rc.tex:1103-1105`)**: prose compatibility only inspects indices
  where a weak descent occurs; faithful formalization requires a coloured cell at index `k` to
  be yellow iff $0 < k \wedge \rho_{k-1} \ge \rho_k \wedge \gamma_{k-1} + 1 = \gamma_k$.
-/

public section

namespace Papers.arxiv_2407_16043

open YoungDiagram hiding transpose

/-! ### Extended Remainder Diagrams -/

/-- An extended remainder diagram $\nu^+$ consisting of an interior Young diagram $\nu$ together
with disjoint finite sets `green` and `yellow` of cells outside $\nu$ such that green cells are
addable (outer corners) of $\nu$ and every yellow cell sits at the end of a positive-index row
whose preceding row ends in a coloured cell. -/
@[ext]
structure RemainderDiagram where
  /-- The interior Young diagram $\nu$. -/
  interior : YoungDiagram
  /-- The green outer-corner cells of $\nu^+$. -/
  green : Finset (ℕ × ℕ)
  /-- The yellow row-end cells of $\nu^+$. -/
  yellow : Finset (ℕ × ℕ)
  /-- Every green cell is addable to `interior`. -/
  green_mem_addables : ∀ c ∈ green, interior.IsAddable c
  /-- Every yellow cell lies outside `interior`. -/
  yellow_notMem : ∀ c ∈ yellow, c ∉ interior
  /-- Every yellow cell sits immediately after the end of its row in `interior`. -/
  yellow_snd_eq_rowLen : ∀ c ∈ yellow, c.2 = interior.rowLen c.1
  /-- Every yellow cell lies in a row of strictly positive index (`0 < c.1`). -/
  yellow_fst_pos : ∀ c ∈ yellow, 0 < c.1
  /-- The cell at the end of the row preceding any yellow cell is coloured. -/
  yellow_prev_coloured : ∀ c ∈ yellow, (c.1 - 1, interior.rowLen (c.1 - 1)) ∈ green ∪ yellow
  /-- The green and yellow cell sets are disjoint. -/
  green_yellow_disjoint : Disjoint green yellow

namespace RemainderDiagram

/-- The union of green and yellow cells of a remainder diagram `D`. -/
@[expose] def coloured (D : RemainderDiagram) : Finset (ℕ × ℕ) := D.green ∪ D.yellow

/-- Explicit unfolding of `RemainderDiagram.coloured`. -/
theorem coloured_def (D : RemainderDiagram) : D.coloured = D.green ∪ D.yellow := rfl

@[simp, grind =]
theorem mem_coloured {D : RemainderDiagram} {c : ℕ × ℕ} :
    c ∈ D.coloured ↔ c ∈ D.green ∨ c ∈ D.yellow := by simp [coloured_def]

/-- Cardinality of `D.coloured` is `D.green.card + D.yellow.card`. -/
theorem coloured_card (D : RemainderDiagram) :
    D.coloured.card = D.green.card + D.yellow.card := by
  rw [coloured_def]; exact Finset.card_union_of_disjoint D.green_yellow_disjoint

/-- Every coloured cell sits at `(c.1, D.interior.rowLen c.1)`. -/
theorem snd_eq_rowLen_of_mem_coloured {D : RemainderDiagram} {c : ℕ × ℕ}
    (hc : c ∈ D.coloured) : c.2 = D.interior.rowLen c.1 :=
  (mem_coloured.mp hc).elim (fun h ↦ (D.green_mem_addables c h).snd_eq_rowLen)
    (D.yellow_snd_eq_rowLen c)

/-- No coloured cell belongs to `D.interior`. -/
theorem notMem_interior_of_mem_coloured {D : RemainderDiagram} {c : ℕ × ℕ}
    (hc : c ∈ D.coloured) : c ∉ D.interior :=
  (mem_coloured.mp hc).elim (fun h ↦ (D.green_mem_addables c h).notMem) (D.yellow_notMem c)

/-- `D.interior.cells` and `D.coloured` are disjoint. -/
theorem disjoint_interior_coloured (D : RemainderDiagram) :
    Disjoint D.interior.cells D.coloured :=
  Finset.disjoint_left.mpr fun _ hc hcol ↦ notMem_interior_of_mem_coloured hcol hc

/-- Distinct coloured cells of `D` occupy distinct rows. -/
theorem eq_of_mem_coloured_of_fst_eq {D : RemainderDiagram} {c₁ c₂ : ℕ × ℕ}
    (h₁ : c₁ ∈ D.coloured) (h₂ : c₂ ∈ D.coloured) (hfst : c₁.1 = c₂.1) : c₁ = c₂ :=
  Prod.ext hfst (by rw [snd_eq_rowLen_of_mem_coloured h₁, snd_eq_rowLen_of_mem_coloured h₂, hfst])

/-- Distinct green cells of `D` occupy distinct columns. -/
theorem eq_of_mem_green_of_snd_eq {D : RemainderDiagram} {c₁ c₂ : ℕ × ℕ}
    (h₁ : c₁ ∈ D.green) (h₂ : c₂ ∈ D.green) (hsnd : c₁.2 = c₂.2) : c₁ = c₂ :=
  Prod.ext (by rw [(D.green_mem_addables c₁ h₁).fst_eq_colLen,
    (D.green_mem_addables c₂ h₂).fst_eq_colLen, hsnd]) hsnd

/-- The set of row indices containing a coloured cell of `D`. -/
@[expose] def colouredRows (D : RemainderDiagram) : Finset ℕ := D.coloured.image Prod.fst

/-- Explicit unfolding of `RemainderDiagram.colouredRows`. -/
theorem colouredRows_def (D : RemainderDiagram) :
    D.colouredRows = D.coloured.image Prod.fst := rfl

@[simp, grind =]
theorem mem_colouredRows {D : RemainderDiagram} {r : ℕ} :
    r ∈ D.colouredRows ↔ (r, D.interior.rowLen r) ∈ D.coloured := by
  rw [colouredRows_def, Finset.mem_image]
  exact ⟨fun ⟨c, hc, hfst⟩ ↦ hfst ▸ snd_eq_rowLen_of_mem_coloured hc ▸ hc,
    fun h ↦ ⟨(r, D.interior.rowLen r), h, rfl⟩⟩

/-- `D.colouredRows` has the same cardinality as `D.coloured`. -/
@[simp, grind =]
theorem colouredRows_card (D : RemainderDiagram) :
    D.colouredRows.card = D.coloured.card := by
  rw [colouredRows_def]
  exact Finset.card_image_of_injOn fun _ h₁ _ h₂ h ↦ eq_of_mem_coloured_of_fst_eq h₁ h₂ h

/-- The strictly increasing list of row indices containing a coloured cell of `D`. -/
@[expose] def colouredRowsList (D : RemainderDiagram) : List ℕ := D.colouredRows.sort (· ≤ ·)

/-- Explicit unfolding of `RemainderDiagram.colouredRowsList`. -/
theorem colouredRowsList_def (D : RemainderDiagram) :
    D.colouredRowsList = D.colouredRows.sort (· ≤ ·) := rfl

/-- `D.colouredRowsList` is strictly increasing. -/
theorem colouredRowsList_pairwise_lt (D : RemainderDiagram) :
    D.colouredRowsList.Pairwise (· < ·) := by
  rw [colouredRowsList_def]
  have hle := Finset.pairwise_sort D.colouredRows (· ≤ ·)
  have hnd := Finset.sort_nodup D.colouredRows (· ≤ ·)
  exact (hle.and hnd).imp fun ⟨h₁, h₂⟩ ↦ lt_of_le_of_ne h₁ h₂

@[simp, grind =]
theorem mem_colouredRowsList {D : RemainderDiagram} {r : ℕ} :
    r ∈ D.colouredRowsList ↔ r ∈ D.colouredRows := by
  rw [colouredRowsList_def, Finset.mem_sort]

@[simp, grind =]
theorem length_colouredRowsList (D : RemainderDiagram) :
    D.colouredRowsList.length = D.coloured.card := by
  rw [colouredRowsList_def, Finset.length_sort, colouredRows_card]

/-- Row `0` can never hold a yellow cell. -/
theorem zero_snd_notMem_yellow (D : RemainderDiagram) :
    (0, D.interior.rowLen 0) ∉ D.yellow := fun h ↦
  (Nat.lt_irrefl 0 (D.yellow_fst_pos _ h))

/-! ### Full Young Diagram and Remainder-Diagram Statistics -/

/-- The underlying full Young diagram of `D`, whose cells are
`D.interior.cells ∪ D.green ∪ D.yellow`. -/
def fullDiagram (D : RemainderDiagram) : YoungDiagram where
  cells := D.interior.cells ∪ D.green ∪ D.yellow
  isLowerSet := by
    intro a b hba ha
    have hcol : ∀ {x : ℕ × ℕ}, x ∈ D.interior ∨ x ∈ D.coloured ↔
        x ∈ D.interior.cells ∪ D.green ∪ D.yellow := fun {x} ↦ by
      simp only [Finset.mem_union, mem_cells, mem_coloured, or_assoc]
    have habove : ∀ {x : ℕ × ℕ}, x ∈ D.coloured → 0 < x.1 →
        (x.1 - 1, x.2) ∈ D.interior ∨ (x.1 - 1, x.2) ∈ D.coloured := by
      intro x hx hx0
      rcases mem_coloured.mp hx with hg | hy
      · exact .inl ((D.green_mem_addables x hg).mem_above (i := x.1 - 1) (by omega))
      · have hprev := D.yellow_prev_coloured x hy
        rw [← coloured_def] at hprev
        rcases lt_or_eq_of_le ((D.yellow_snd_eq_rowLen x hy) ▸
            D.interior.rowLen_anti (x.1 - 1) x.1 (by omega)) with hlt | heq
        · exact .inl (mem_iff_lt_rowLen.mpr hlt)
        · exact .inr (by simpa [heq] using hprev)
    have hstep : ∀ k (x : ℕ × ℕ), x ∈ D.interior ∨ x ∈ D.coloured →
        k ≤ x.1 → (x.1 - k, x.2) ∈ D.interior ∨ (x.1 - k, x.2) ∈ D.coloured := by
      intro k; induction k with
      | zero => intro x hx _; simpa using hx
      | succ k ih =>
        intro x hx hk
        rcases ih x hx (by omega) with hi | hco
        · exact .inl (D.interior.up_left_mem (by omega) le_rfl hi)
        · exact habove hco (by dsimp; omega)
    have hba1 := hba.1; have hba2 := hba.2
    have hvert := hstep (a.1 - b.1) a (hcol.mpr ha) (by omega)
    rw [show a.1 - (a.1 - b.1) = b.1 by omega] at hvert
    rcases hvert with hi | hco
    · exact hcol.mp (.inl (D.interior.up_left_mem le_rfl hba2 hi))
    · have hsnd := snd_eq_rowLen_of_mem_coloured hco; dsimp only at hsnd
      rcases lt_or_eq_of_le hba2 with hlt | heq
      · exact hcol.mp (.inl (mem_iff_lt_rowLen.mpr (by omega)))
      · exact hcol.mp (.inr (by rwa [show b = (b.1, a.2) from Prod.ext rfl heq]))

/-- The underlying `Finset (ℕ × ℕ)` of cells of `D.fullDiagram`. -/
theorem cells_fullDiagram (D : RemainderDiagram) :
    D.fullDiagram.cells = D.interior.cells ∪ D.green ∪ D.yellow := by
  delta fullDiagram; rfl

@[simp, grind =]
theorem mem_fullDiagram {D : RemainderDiagram} {c : ℕ × ℕ} :
    c ∈ D.fullDiagram ↔ c ∈ D.interior ∨ c ∈ D.green ∨ c ∈ D.yellow := by
  rw [← mem_cells, cells_fullDiagram]; simp only [Finset.mem_union, mem_cells, or_assoc]

/-- Membership in `D.fullDiagram` splits as `D.interior` or `D.coloured`. -/
theorem mem_fullDiagram_iff_mem_interior_or_coloured {D : RemainderDiagram} {c : ℕ × ℕ} :
    c ∈ D.fullDiagram ↔ c ∈ D.interior ∨ c ∈ D.coloured := by
  simp only [mem_fullDiagram, mem_coloured]

/-- Row lengths of `D.fullDiagram` increase `D.interior.rowLen` by `1` on `D.colouredRows`. -/
theorem rowLen_fullDiagram (D : RemainderDiagram) (i : ℕ) :
    D.fullDiagram.rowLen i = D.interior.rowLen i + if i ∈ D.colouredRows then 1 else 0 := by
  refine eq_of_forall_lt_iff fun j ↦ ?_
  rw [← mem_iff_lt_rowLen, mem_fullDiagram_iff_mem_interior_or_coloured, mem_iff_lt_rowLen]
  by_cases hi : i ∈ D.colouredRows <;> simp only [hi, ↓reduceIte] <;> rw [mem_colouredRows] at hi
  · refine ⟨fun h ↦ h.elim (fun hj ↦ by omega) fun hcol ↦ ?_, fun hj ↦ ?_⟩
    · have hsnd := snd_eq_rowLen_of_mem_coloured hcol; dsimp at hsnd; omega
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
      exacts [.inl hlt, .inr (heq ▸ hi)]
  · refine ⟨fun h ↦ h.elim id fun hcol ↦ ?_, .inl⟩
    have hsnd := snd_eq_rowLen_of_mem_coloured hcol; dsimp at hsnd
    exact absurd (by rwa [← hsnd]) hi

/-- Cell count of `D.fullDiagram` equals `D.interior.card + D.green.card + D.yellow.card`. -/
theorem card_fullDiagram (D : RemainderDiagram) :
    D.fullDiagram.card = D.interior.card + D.green.card + D.yellow.card := by
  have h1 : Disjoint D.interior.cells D.green :=
    Finset.disjoint_left.mpr fun c hc hg ↦ (D.green_mem_addables c hg).notMem ((mem_cells c).mp hc)
  have h2 : Disjoint (D.interior.cells ∪ D.green) D.yellow :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_left.mpr fun c hc hy ↦ D.yellow_notMem c hy ((mem_cells c).mp hc),
        D.green_yellow_disjoint⟩
  rw [YoungDiagram.card, cells_fullDiagram, Finset.card_union_of_disjoint h2,
    Finset.card_union_of_disjoint h1]

/-- Cell count of `D.fullDiagram` in terms of `D.coloured.card`. -/
theorem card_fullDiagram_eq_add_coloured (D : RemainderDiagram) :
    D.fullDiagram.card = D.interior.card + D.coloured.card := by
  rw [card_fullDiagram, coloured_card, add_assoc]

/-- Every row index in `D.colouredRows` is strictly less than `D.fullDiagram.colLen 0`. -/
theorem lt_colLen_fullDiagram_of_mem_colouredRows {D : RemainderDiagram} {r : ℕ}
    (hr : r ∈ D.colouredRows) : r < D.fullDiagram.colLen 0 := by
  rw [← mem_iff_lt_colLen, mem_fullDiagram_iff_mem_interior_or_coloured]
  exact mem_fullDiagram_iff_mem_interior_or_coloured.mp (D.fullDiagram.up_left_mem le_rfl
    (Nat.zero_le _)
    (mem_fullDiagram_iff_mem_interior_or_coloured.mpr (.inr (mem_colouredRows.mp hr))))

/-- Green cells occupy distinct columns within `D.fullDiagram.rowLen 0`. -/
theorem green_card_le_rowLen_fullDiagram (D : RemainderDiagram) :
    D.green.card ≤ D.fullDiagram.rowLen 0 := by
  have hsub : D.green.image Prod.snd ⊆ Finset.range (D.fullDiagram.rowLen 0) := by
    rintro j hj; rcases Finset.mem_image.mp hj with ⟨c, hc, rfl⟩
    exact Finset.mem_range.mpr
      ((mem_iff_lt_rowLen.mp (mem_fullDiagram.mpr (.inr (.inl hc)))).trans_le
        (D.fullDiagram.rowLen_anti 0 c.1 c.1.zero_le))
  rw [← Finset.card_image_of_injOn (fun _ h₁ _ h₂ h ↦ eq_of_mem_green_of_snd_eq h₁ h₂ h)]
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)

/-- Coloured cells occupy distinct rows within `D.fullDiagram.colLen 0`. -/
theorem coloured_card_le_colLen_fullDiagram (D : RemainderDiagram) :
    D.coloured.card ≤ D.fullDiagram.colLen 0 := by
  have hsub : D.colouredRows ⊆ Finset.range (D.fullDiagram.colLen 0) :=
    fun _ hr ↦ Finset.mem_range.mpr (lt_colLen_fullDiagram_of_mem_colouredRows hr)
  rw [← colouredRows_card]; exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)

/-- Sum of green and yellow cell counts is bounded by `D.fullDiagram.colLen 0`. -/
theorem green_card_add_yellow_card_le_colLen_fullDiagram (D : RemainderDiagram) :
    D.green.card + D.yellow.card ≤ D.fullDiagram.colLen 0 := by
  rw [← coloured_card]; exact coloured_card_le_colLen_fullDiagram D

/-- The $r$-statistic $r(\nu^+) = \text{row count} - |\mathrm{green}| - |\mathrm{yellow}|$. -/
@[expose] def rStat (D : RemainderDiagram) : ℕ :=
  D.fullDiagram.colLen 0 - D.green.card - D.yellow.card

/-- Explicit unfolding of `RemainderDiagram.rStat`. -/
theorem rStat_def (D : RemainderDiagram) :
    D.rStat = D.fullDiagram.colLen 0 - D.green.card - D.yellow.card := rfl

/-- The $c$-statistic $c(\nu^+) = \text{\# columns of } \nu^+ - |\mathrm{green}|$. -/
@[expose] def cStat (D : RemainderDiagram) : ℕ := D.fullDiagram.rowLen 0 - D.green.card

/-- Explicit unfolding of `RemainderDiagram.cStat`. -/
theorem cStat_def (D : RemainderDiagram) : D.cStat = D.fullDiagram.rowLen 0 - D.green.card := rfl

/-- `D.rStat + D.coloured.card = D.fullDiagram.colLen 0`. -/
theorem rStat_add_coloured_card (D : RemainderDiagram) :
    D.rStat + D.coloured.card = D.fullDiagram.colLen 0 := by
  rw [rStat_def, coloured_card]; have := green_card_add_yellow_card_le_colLen_fullDiagram D; omega

/-- `D.cStat + D.green.card = D.fullDiagram.rowLen 0`. -/
theorem cStat_add_green_card (D : RemainderDiagram) :
    D.cStat + D.green.card = D.fullDiagram.rowLen 0 := by
  rw [cStat_def]
  have hle := green_card_le_rowLen_fullDiagram D
  omega

/-! ### Compatibility with a Remainder Sequence -/

/-- Compatibility of a remainder diagram `D` with a remainder sequence `rem`: `D` has
`rem.length` coloured cells, and for every index `k` of `D.colouredRowsList`, the coloured cell
in row `r = D.colouredRowsList[k]` is yellow if and only if `0 < k`, `rem[k - 1] ≥ rem[k]`, and
`D.colouredRowsList[k - 1] + 1 = r`. -/
@[expose] def IsCompatible (D : RemainderDiagram) (rem : List ℕ) : Prop :=
  D.coloured.card = rem.length ∧
    ∀ k (hk : k < D.colouredRowsList.length),
      let r := D.colouredRowsList[k]
      (r, D.interior.rowLen r) ∈ D.yellow ↔
        0 < k ∧ rem.getD (k - 1) 0 ≥ rem.getD k 0 ∧
          D.colouredRowsList.getD (k - 1) 0 + 1 = r

/-- Explicit unfolding of `RemainderDiagram.IsCompatible`. -/
theorem isCompatible_def (D : RemainderDiagram) (rem : List ℕ) :
    D.IsCompatible rem ↔
      D.coloured.card = rem.length ∧
        ∀ k (hk : k < D.colouredRowsList.length),
          let r := D.colouredRowsList[k]
          (r, D.interior.rowLen r) ∈ D.yellow ↔
            0 < k ∧ rem.getD (k - 1) 0 ≥ rem.getD k 0 ∧
              D.colouredRowsList.getD (k - 1) 0 + 1 = r :=
  Iff.rfl

/-- One-sided row-compatibility sufficient for blow-up insertion antitonicity: every yellow cell
at index `k` sits immediately below a coloured cell with weakly larger remainder. -/
@[expose] def IsRowCompatible (D : RemainderDiagram) (rem : List ℕ) : Prop :=
  ∀ k (hk : k < D.colouredRowsList.length),
    let r := D.colouredRowsList[k]
    (r, D.interior.rowLen r) ∈ D.yellow →
      0 < k ∧ rem.getD (k - 1) 0 ≥ rem.getD k 0 ∧
        D.colouredRowsList.getD (k - 1) 0 + 1 = r

/-- Explicit unfolding of `RemainderDiagram.IsRowCompatible`. -/
theorem isRowCompatible_def (D : RemainderDiagram) (rem : List ℕ) :
    D.IsRowCompatible rem ↔
      ∀ k (hk : k < D.colouredRowsList.length),
        let r := D.colouredRowsList[k]
        (r, D.interior.rowLen r) ∈ D.yellow →
          0 < k ∧ rem.getD (k - 1) 0 ≥ rem.getD k 0 ∧
            D.colouredRowsList.getD (k - 1) 0 + 1 = r :=
  Iff.rfl

/-- Any remainder diagram without yellow cells is row-compatible with every `rem`. -/
theorem isRowCompatible_of_yellow_eq_empty {D : RemainderDiagram} (hy : D.yellow = ∅)
    (rem : List ℕ) : D.IsRowCompatible rem :=
  (isRowCompatible_def D rem).mpr fun _ _ h ↦ absurd h (by simp [hy])

/-- A compatible remainder diagram has `D.coloured.card = rem.length`. -/
theorem IsCompatible.card_eq {D : RemainderDiagram} {rem : List ℕ}
    (h : D.IsCompatible rem) : D.coloured.card = rem.length :=
  ((isCompatible_def D rem).mp h).1

/-- Full compatibility implies one-sided row-compatibility. -/
theorem IsCompatible.isRowCompatible {D : RemainderDiagram} {rem : List ℕ}
    (h : D.IsCompatible rem) : D.IsRowCompatible rem :=
  (isRowCompatible_def D rem).mpr fun k hk ↦ (((isCompatible_def D rem).mp h).2 k hk).mp

/-- Compatibility uniqueness: two remainder diagrams compatible with the same remainder sequence
`rem` and having the same `interior` and `colouredRows` are equal. -/
theorem eq_of_isCompatible {D₁ D₂ : RemainderDiagram} {rem : List ℕ}
    (h₁ : D₁.IsCompatible rem) (h₂ : D₂.IsCompatible rem)
    (hint : D₁.interior = D₂.interior) (hrows : D₁.colouredRows = D₂.colouredRows) :
    D₁ = D₂ := by
  have hcol : D₁.coloured = D₂.coloured := by
    ext ⟨r, j⟩
    have hmem : ∀ (D : RemainderDiagram),
        (r, j) ∈ D.coloured ↔ r ∈ D.colouredRows ∧ j = D.interior.rowLen r := fun D ↦
      ⟨fun h ↦ ⟨mem_colouredRows.mpr (by rwa [← snd_eq_rowLen_of_mem_coloured h]),
        snd_eq_rowLen_of_mem_coloured h⟩, fun ⟨hr, hj⟩ ↦ hj ▸ mem_colouredRows.mp hr⟩
    rw [hmem D₁, hmem D₂, hrows, hint]
  have hy_sub : ∀ {A B : RemainderDiagram}, A.IsCompatible rem → B.IsCompatible rem →
      A.interior = B.interior → A.colouredRows = B.colouredRows → A.yellow ⊆ B.yellow := by
    intro A B hA hB hAB_int hAB_rows ⟨r, j⟩ hmem
    have hAB_list : A.colouredRowsList = B.colouredRowsList := by
      rw [colouredRowsList_def, colouredRowsList_def, hAB_rows]
    have hcr : r ∈ A.colouredRows := mem_colouredRows.mpr (by
      rw [← A.yellow_snd_eq_rowLen _ hmem]; exact mem_coloured.mpr (.inr hmem))
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (mem_colouredRowsList.mpr hcr)
    have hkB : k < B.colouredRowsList.length := hAB_list ▸ hk
    have hgetB : B.colouredRowsList[k] = r := by simp only [← hAB_list]; exact hget
    have hj : j = A.interior.rowLen r := A.yellow_snd_eq_rowLen _ hmem
    have hiffA := ((isCompatible_def A rem).mp hA).2 k hk
    have hiffB := ((isCompatible_def B rem).mp hB).2 k hkB
    dsimp only at hiffA hiffB; rw [hget] at hiffA; rw [hgetB] at hiffB
    have hrhs := hiffA.mp (hj ▸ hmem)
    simp only [← hAB_list] at hiffB
    rw [← hAB_int] at hiffB
    have hyB := hiffB.mpr hrhs
    rwa [hj]
  have hyel : D₁.yellow = D₂.yellow :=
    Finset.Subset.antisymm (hy_sub h₁ h₂ hint hrows) (hy_sub h₂ h₁ hint.symm hrows.symm)
  have hgr : D₁.green = D₂.green := by
    have hsub : ∀ D : RemainderDiagram, D.green = D.coloured \ D.yellow := fun D ↦ by
      rw [coloured_def, Finset.union_sdiff_cancel_right D.green_yellow_disjoint]
    rw [hsub D₁, hsub D₂, hcol, hyel]
  cases D₁; cases D₂; simp only at hint hgr hyel; subst hint hgr hyel; rfl

end RemainderDiagram

end Papers.arxiv_2407_16043
