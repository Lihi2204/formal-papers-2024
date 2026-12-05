module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Frieden, Florian Schreier-Aigner,
   "$qt$RSK${}^*$: A probabilistic dual RSK correspondence for Macdonald polynomials",
   arXiv:2403.16243, https://arxiv.org/abs/2403.16243. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16243.DualGrowthBase

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Papers.arxiv_2403_16243.SumToOne

/-!
# Global Forward and Backward Sum-to-One Identities

This module proves the global forward and backward sum-to-one identities for dual growth diagrams
with arbitrary boundaries (`FwdGrid`, `BwdGrid`) as well as for `qtRSK*` (`DualGrowth`,
`dRSKFwdProb`, `dRSKBwdProb`), together with `[0, 1]` probability bounds on `(0, 1)²` and
`(1, ∞)²`, following Section 4.4 of Frieden and Schreier-Aigner (`arXiv:2403.16243`), under
standard Lean axioms:

- `FwdGrid`, `sum_fwdGrid_eq_one`, `sum_dualGrowthFwdProb_eq_one`, `sum_dRSKFwdProb_eq_one`.
- `BwdGrid`, `sum_bwdGrid_eq_one`, `sum_dRSKBwdProb_eq_one`.
- `dRSKFwdProb_le_one`, `dRSKBwdProb_le_one`, `dRSKFwdProb_mem_Icc`, `dRSKBwdProb_mem_Icc`.
-/

public section

namespace Papers.arxiv_2403_16243

open scoped BigOperators
open Finset Set

/-- Local decidable equality on `YoungDiagram`. -/
local instance instDecidableEqYDDGP : DecidableEq YoungDiagram := decidableEqYD

/-! ### 1. Private Combinatorial Helpers -/

private theorem card_bot_yd : (⊥ : YoungDiagram).card = 0 := by
  simp [YoungDiagram.card]

private theorem colLen_zero_le_card (d : YoungDiagram) : d.colLen 0 ≤ d.card := by
  have hsub : (Finset.range (d.colLen 0)).image (fun r ↦ (r, 0)) ⊆ d.cells := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨r, hr, rfl⟩
    exact (YoungDiagram.mem_cells _).mpr
      (YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp hr))
  have hinj : Function.Injective (fun r : ℕ ↦ (r, 0)) := fun _ _ h ↦ (Prod.mk.inj h).1
  calc d.colLen 0
      = (Finset.range (d.colLen 0)).card := (Finset.card_range _).symm
    _ = ((Finset.range (d.colLen 0)).image (fun r ↦ (r, 0))).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ d.card := Finset.card_le_card hsub

private theorem rowLen_zero_le_card (d : YoungDiagram) : d.rowLen 0 ≤ d.card := by
  have hsub : (Finset.range (d.rowLen 0)).image (fun c ↦ (0, c)) ⊆ d.cells := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨c, hc, rfl⟩
    exact (YoungDiagram.mem_cells _).mpr
      (YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hc))
  have hinj : Function.Injective (fun c : ℕ ↦ (0, c)) := fun _ _ h ↦ (Prod.mk.inj h).2
  calc d.rowLen 0
      = (Finset.range (d.rowLen 0)).card := (Finset.card_range _).symm
    _ = ((Finset.range (d.rowLen 0)).image (fun c ↦ (0, c))).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ d.card := Finset.card_le_card hsub

private theorem le_rect_of_card_le {d : YoungDiagram} {B : ℕ} (h : d.card ≤ B) :
    d ≤ rectDiagram B B :=
  le_rectDiagram_iff.mpr ⟨(colLen_zero_le_card d).trans h, (rowLen_zero_le_card d).trans h⟩

private theorem chain_le_last {k : ℕ} {f : Fin (k + 1) → YoungDiagram}
    (h : ∀ i : Fin k, f i.castSucc ≤ f i.succ) (i : Fin (k + 1)) :
    f i ≤ f (Fin.last k) := by
  have aux : ∀ (a c : ℕ) (ha : a < k + 1) (hc : c < k + 1), a ≤ c →
      f ⟨a, ha⟩ ≤ f ⟨c, hc⟩ := by
    intro a c ha hc hac
    induction c with
    | zero =>
      have : a = 0 := by omega
      subst this; exact le_rfl
    | succ c' ih =>
      rcases eq_or_lt_of_le hac with rfl | hlt
      · exact le_rfl
      · exact le_trans (ih (by omega) (by omega)) (h ⟨c', by omega⟩)
  exact aux i.1 k i.isLt (Nat.lt_succ_self k) (Nat.le_of_lt_succ i.isLt)

private theorem square_card_iff_sdiff {lam rho mu nu : YoungDiagram} (b : Bool)
    (h1 : lam.InterlacedBy mu) (h2 : rho.IsVerticalStrip mu)
    (h3 : nu.IsVerticalStrip lam) (h4 : nu.InterlacedBy rho) :
    nu.card + mu.card = lam.card + rho.card + (if b then 1 else 0) ↔
      (nu.cells \ (lam ⊔ rho).cells).card =
        ((lam ⊓ rho).cells \ mu.cells).card + (if b then 1 else 0) := by
  have hsup : lam ⊔ rho ≤ nu := sup_le h3.le h4.le
  have hinf : mu ≤ lam ⊓ rho := le_inf h1.le h2.le
  have hsi : (lam ⊔ rho).card + (lam ⊓ rho).card = lam.card + rho.card :=
    Finset.card_union_add_card_inter lam.cells rho.cells
  have hs1 := Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hsup)
  have hs2 := Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hinf)
  have hl1 := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hsup)
  have hl2 := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hinf)
  change nu.cells.card + mu.cells.card = lam.cells.card + rho.cells.card + _ ↔ _
  change (lam ⊔ rho).cells.card + (lam ⊓ rho).cells.card = lam.cells.card + rho.cells.card at hsi
  omega

/-! ### 2. General Forward Grids and Forward Sum-to-One -/

/-- Valid single bottom row in a forward dual growth step with left boundary `leftVal`,
top vertical-strip chain `top`, and Boolean row `rowA`. -/
private structure FwdRow {n : ℕ} (leftVal : YoungDiagram)
    (top : Fin (n + 1) → YoungDiagram) (rowA : Fin n → Bool) where
  row : Fin (n + 1) → YoungDiagram
  row_zero : row 0 = leftVal
  vert : ∀ j : Fin n, (row j.succ).IsVerticalStrip (row j.castSucc)
  interlaced : ∀ j : Fin (n + 1), (row j).InterlacedBy (top j)
  sq : ∀ j : Fin n,
    (row j.succ).card + (top j.castSucc).card =
      (row j.castSucc).card + (top j.succ).card + if rowA j then 1 else 0

private theorem FwdRow.ext {n : ℕ} {leftVal : YoungDiagram} {top : Fin (n + 1) → YoungDiagram}
    {rowA : Fin n → Bool} {b₁ b₂ : FwdRow leftVal top rowA} (h : b₁.row = b₂.row) :
    b₁ = b₂ := by
  cases b₁; cases b₂; simp only [FwdRow.mk.injEq]; exact h

private noncomputable instance instFintypeFwdRow {n : ℕ} (leftVal : YoungDiagram)
    (top : Fin (n + 1) → YoungDiagram) (rowA : Fin n → Bool) :
    Fintype (FwdRow leftVal top rowA) := by
  classical
  let B := leftVal.card + (∑ j : Fin (n + 1), (top j).card) + n
  have hfin : Finite (FwdRow leftVal top rowA) := by
    refine Finite.of_injective
      (β := Fin (n + 1) → {d : YoungDiagram // d ∈ subDiagrams (rectDiagram B B)})
      (fun b j ↦ ⟨b.row j, mem_subDiagrams.mpr (le_rect_of_card_le (by
        have haux : ∀ k : ℕ, (hk : k < n + 1) →
            (b.row ⟨k, hk⟩).card ≤ leftVal.card + (top ⟨k, hk⟩).card + k := by
          intro k hk
          induction k with
          | zero =>
            have h0 : (⟨0, hk⟩ : Fin (n + 1)) = 0 := Fin.ext rfl
            rw [h0, b.row_zero]; omega
          | succ k' ih =>
            let kj : Fin n := ⟨k', by omega⟩
            have h1 := b.sq kj
            have h2 := ih (by omega)
            have hks : kj.succ = ⟨k' + 1, hk⟩ := Fin.ext rfl
            have hkc : kj.castSucc = ⟨k', by omega⟩ := Fin.ext rfl
            rw [hks, hkc] at h1
            split_ifs at h1 <;> omega
        have hsum : (top j).card ≤ ∑ j' : Fin (n + 1), (top j').card :=
          Finset.single_le_sum (f := fun j' : Fin (n + 1) ↦ (top j').card)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        have hj : (b.row j).card ≤ leftVal.card + (top j).card + j.1 := haux j.1 j.isLt
        have hlt := j.isLt
        dsimp only [B]; omega))⟩) ?_
    intro b₁ b₂ h
    exact FwdRow.ext (funext fun j ↦ congrArg (fun f ↦ (f j).1) h)
  exact Fintype.ofFinite _

/-- Single-row forward sum-to-one with arbitrary left boundary `leftVal` and top chain `top`. -/
private theorem sum_fwdRow_eq_one {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t) :
    ∀ (n : ℕ) (leftVal : YoungDiagram) (top : Fin (n + 1) → YoungDiagram)
      (_h0 : leftVal.InterlacedBy (top 0))
      (_htv : ∀ j : Fin n, (top j.succ).IsVerticalStrip (top j.castSucc))
      (rowA : Fin n → Bool),
      ∑ b : FwdRow leftVal top rowA,
        ∏ j : Fin n,
          fwdProb q t (b.row j.castSucc) (top j.succ) (top j.castSucc) (b.row j.succ) = 1 := by
  intro n
  induction n with
  | zero =>
    intro leftVal top h0 _ rowA
    have huniq : Unique (FwdRow leftVal top rowA) :=
      ⟨⟨⟨fun _ ↦ leftVal, rfl, fun j ↦ j.elim0, fun j ↦ by rw [Fin.eq_zero j]; exact h0,
        fun j ↦ j.elim0⟩⟩,
        fun b ↦ FwdRow.ext (funext fun j ↦ by rw [Fin.eq_zero j, b.row_zero]; rfl)⟩
    rw [Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty]
  | succ n ih =>
    intro leftVal top h0 htv rowA
    classical
    let top' : Fin (n + 1) → YoungDiagram := fun j ↦ top j.castSucc
    let rowA' : Fin n → Bool := fun j ↦ rowA j.castSucc
    let sqkOf (b : FwdRow leftVal top' rowA') : ℕ :=
      ((b.row (Fin.last n) ⊓ top (Fin.last (n + 1))).cells \
        (top (Fin.last n).castSucc).cells).card +
        if rowA (Fin.last n) then 1 else 0
    let e : FwdRow leftVal top rowA ≃
        Σ b : FwdRow leftVal top' rowA',
          {nu : YoungDiagram //
            nu ∈ USet (b.row (Fin.last n)) (top (Fin.last (n + 1))) (sqkOf b)} :=
      { toFun := fun b ↦
          let bp : FwdRow leftVal top' rowA' :=
            ⟨fun j ↦ b.row j.castSucc, b.row_zero, fun j ↦ b.vert j.castSucc,
              fun j ↦ b.interlaced j.castSucc, fun j ↦ b.sq j.castSucc⟩
          ⟨bp, ⟨b.row (Fin.last (n + 1)), by
            have h1 := b.vert (Fin.last n)
            have h2 := b.interlaced (Fin.last (n + 1))
            have hsq := (square_card_iff_sdiff (rowA (Fin.last n))
              (bp.interlaced (Fin.last n)) (htv (Fin.last n)) h1 h2).mp (b.sq (Fin.last n))
            exact mem_USet.mpr ⟨h1, h2, hsq⟩⟩⟩
        invFun := fun ⟨bp, nu⟩ ↦
          ⟨Fin.snoc bp.row nu.1, by simp [bp.row_zero],
            fun j ↦ Fin.lastCases
              (by simpa [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc] using
                (mem_USet.mp nu.2).1)
              (fun j' ↦ by
                simpa [← Fin.castSucc_succ, Fin.snoc_castSucc] using bp.vert j') j,
            fun j ↦ Fin.lastCases
              (by simpa [Fin.snoc_last] using (mem_USet.mp nu.2).2.1)
              (fun j' ↦ by simpa [Fin.snoc_castSucc] using bp.interlaced j') j,
            fun j ↦ Fin.lastCases (by
              have hnu := mem_USet.mp nu.2
              simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
              exact (square_card_iff_sdiff (rowA (Fin.last n))
                (bp.interlaced (Fin.last n)) (htv (Fin.last n)) hnu.1 hnu.2.1).mpr hnu.2.2)
              (fun j' ↦ by
                simpa [← Fin.castSucc_succ, Fin.snoc_castSucc] using bp.sq j') j⟩
        left_inv := fun b ↦ FwdRow.ext (funext fun j ↦
          Fin.lastCases (by simp [Fin.snoc_last]) (fun j' ↦ by simp [Fin.snoc_castSucc]) j)
        right_inv := fun ⟨bp, nu⟩ ↦ by
          refine Sigma.ext (FwdRow.ext (funext fun j ↦ by simp [Fin.snoc_castSucc])) ?_
          rw [Subtype.heq_iff_coe_eq (fun _ ↦ by simp [Fin.snoc_castSucc])]
          simp [Fin.snoc_last] }
    rw [Fintype.sum_equiv e _ (fun p ↦
      (∏ j : Fin n,
        fwdProb q t (p.1.row j.castSucc) (top' j.succ) (top' j.castSucc) (p.1.row j.succ)) *
      fwdProb q t (p.1.row (Fin.last n)) (top (Fin.last (n + 1))) (top (Fin.last n).castSucc)
        p.2.1)]
    · rw [Fintype.sum_sigma]
      have hinner : ∀ bp : FwdRow leftVal top' rowA',
          ∑ nu : {nu // nu ∈ USet (bp.row (Fin.last n)) (top (Fin.last (n + 1))) (sqkOf bp)},
            (∏ j : Fin n,
              fwdProb q t (bp.row j.castSucc) (top' j.succ) (top' j.castSucc) (bp.row j.succ)) *
            fwdProb q t (bp.row (Fin.last n)) (top (Fin.last (n + 1)))
              (top (Fin.last n).castSucc) nu.1 =
          ∏ j : Fin n,
            fwdProb q t (bp.row j.castSucc) (top' j.succ) (top' j.castSucc) (bp.row j.succ) := by
        intro bp
        rw [← Finset.mul_sum, Finset.sum_coe_sort]
        have hmuD : top (Fin.last n).castSucc ∈
            DSetUnion (bp.row (Fin.last n)) (top (Fin.last (n + 1))) (sqkOf bp) := by
          rw [mem_DSetUnion]
          dsimp only [sqkOf]
          split_ifs
          · right
            refine ⟨by omega,
              mem_DSet.mpr ⟨bp.interlaced (Fin.last n), htv (Fin.last n), by omega⟩⟩
          · left
            exact mem_DSet.mpr ⟨bp.interlaced (Fin.last n), htv (Fin.last n), by omega⟩
        rw [sum_fwdProb_USet_eq_one hqt hmuD, mul_one]
      simp_rw [hinner]
      exact ih leftVal top' h0 (fun j ↦ htv j.castSucc) rowA'
    · intro b
      rw [Fin.prod_univ_castSucc]
      rfl

/-- General-boundary dual growth grid with fixed left boundary `left`, top boundary `top`, and
`{0, 1}`-matrix `A`. -/
structure FwdGrid {m n : ℕ} (left : Fin (m + 1) → YoungDiagram)
    (top : Fin (n + 1) → YoungDiagram) (A : BoolMatrix m n) where
  /-- Partition at grid vertex `(i, j)`. -/
  grid : Fin (m + 1) → Fin (n + 1) → YoungDiagram
  /-- Top boundary matches `top`. -/
  grid_top : ∀ j, grid 0 j = top j
  /-- Left boundary matches `left`. -/
  grid_left : ∀ i, grid i 0 = left i
  /-- Adjacent rows interlace vertically (`grid (i+1) j ≻ grid i j`). -/
  interlaced_row : ∀ (i : Fin m) (j : Fin (n + 1)),
    (grid i.succ j).InterlacedBy (grid i.castSucc j)
  /-- Adjacent columns differ by a vertical strip (`grid i (j+1) ≻' grid i j`). -/
  vertical_col : ∀ (i : Fin (m + 1)) (j : Fin n),
    (grid i j.succ).IsVerticalStrip (grid i j.castSucc)
  /-- Local square cardinality law determined by `A i j`. -/
  sq : ∀ (i : Fin m) (j : Fin n),
    (grid i.succ j.succ).card + (grid i.castSucc j.castSucc).card =
      (grid i.succ j.castSucc).card + (grid i.castSucc j.succ).card +
        if A i j then 1 else 0

theorem FwdGrid.ext {m n : ℕ} {left : Fin (m + 1) → YoungDiagram}
    {top : Fin (n + 1) → YoungDiagram} {A : BoolMatrix m n}
    {g₁ g₂ : FwdGrid left top A} (h : g₁.grid = g₂.grid) : g₁ = g₂ := by
  cases g₁; cases g₂; simp only [FwdGrid.mk.injEq]; exact h

/-- Global cardinality identity on a general-boundary forward grid:
`|g(i, j)| + |g(0, 0)| = |left i| + |top j| + nwCount A i j`. -/
theorem FwdGrid.card_add_corner {m n : ℕ} {left : Fin (m + 1) → YoungDiagram}
    {top : Fin (n + 1) → YoungDiagram} {A : BoolMatrix m n}
    (g : FwdGrid left top A) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (g.grid i j).card + (g.grid 0 0).card = (left i).card + (top j).card + nwCount A i j := by
  have aux : ∀ a : ℕ, (ha : a < m + 1) → ∀ b : ℕ, (hb : b < n + 1) →
      (g.grid ⟨a, ha⟩ ⟨b, hb⟩).card + (g.grid 0 0).card =
        (left ⟨a, ha⟩).card + (top ⟨b, hb⟩).card + nwCount A ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a ha
    induction a with
    | zero =>
      intro b hb
      have h0 : (⟨0, ha⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
      rw [h0, g.grid_top, g.grid_left 0, nwCount_zero_left]; omega
    | succ a' iha =>
      intro b hb
      induction b with
      | zero =>
        have h0 : (⟨0, hb⟩ : Fin (n + 1)) = 0 := Fin.ext rfl
        rw [h0, g.grid_left, g.grid_top 0, nwCount_zero_right]; omega
      | succ b' ihb =>
        let ai : Fin m := ⟨a', by omega⟩
        let bj : Fin n := ⟨b', by omega⟩
        have hsq := g.sq ai bj
        have hnw := nwCount_square A ai bj
        have h1 := iha (by omega) (b' + 1) hb
        have h2 := iha (by omega) b' (by omega)
        have h3 := ihb (by omega)
        have has : ai.succ = ⟨a' + 1, ha⟩ := Fin.ext rfl
        have hac : ai.castSucc = ⟨a', by omega⟩ := Fin.ext rfl
        have hbs : bj.succ = ⟨b' + 1, hb⟩ := Fin.ext rfl
        have hbc : bj.castSucc = ⟨b', by omega⟩ := Fin.ext rfl
        rw [has, hac, hbs, hbc] at hsq hnw
        omega
  exact aux i.1 i.isLt j.1 j.isLt

/-- Every `FwdGrid` type is finite. -/
theorem finite_fwdGrid {m n : ℕ} (left : Fin (m + 1) → YoungDiagram)
    (top : Fin (n + 1) → YoungDiagram) (A : BoolMatrix m n) :
    Finite (FwdGrid left top A) := by
  classical
  let B := (∑ i : Fin (m + 1), (left i).card) + (∑ j : Fin (n + 1), (top j).card) + m * n
  refine Finite.of_injective
    (β := Fin (m + 1) → Fin (n + 1) →
      {d : YoungDiagram // d ∈ subDiagrams (rectDiagram B B)})
    (fun g i j ↦ ⟨g.grid i j, mem_subDiagrams.mpr (le_rect_of_card_le (by
      have hcard := g.card_add_corner i j
      have hL : (left i).card ≤ ∑ i' : Fin (m + 1), (left i').card :=
        Finset.single_le_sum (f := fun i' : Fin (m + 1) ↦ (left i').card)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hT : (top j).card ≤ ∑ j' : Fin (n + 1), (top j').card :=
        Finset.single_le_sum (f := fun j' : Fin (n + 1) ↦ (top j').card)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      have hnw : nwCount A i j ≤ m * n := by
        rw [nwCount_def]
        calc (Finset.univ.filter _).card
            ≤ (Finset.univ : Finset (Fin m × Fin n)).card := Finset.card_filter_le _ _
          _ = m * n := by simp
      dsimp only [B]; omega))⟩) ?_
  intro g₁ g₂ h
  exact FwdGrid.ext (funext fun i ↦ funext fun j ↦ congrArg (fun f ↦ (f i j).1) h)

noncomputable instance instFintypeFwdGrid {m n : ℕ} (left : Fin (m + 1) → YoungDiagram)
    (top : Fin (n + 1) → YoungDiagram) (A : BoolMatrix m n) :
    Fintype (FwdGrid left top A) :=
  @Fintype.ofFinite _ (finite_fwdGrid left top A)

/-- General-boundary forward sum-to-one over `FwdGrid left top A`. -/
theorem sum_fwdGrid_eq_one {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t) :
    ∀ (m n : ℕ) (left : Fin (m + 1) → YoungDiagram) (top : Fin (n + 1) → YoungDiagram)
      (_hcorner : left 0 = top 0)
      (_hlh : ∀ i : Fin m, (left i.succ).InterlacedBy (left i.castSucc))
      (_htv : ∀ j : Fin n, (top j.succ).IsVerticalStrip (top j.castSucc))
      (A : BoolMatrix m n),
      ∑ g : FwdGrid left top A,
        ∏ i : Fin m, ∏ j : Fin n,
          fwdProb q t (g.grid i.succ j.castSucc) (g.grid i.castSucc j.succ)
            (g.grid i.castSucc j.castSucc) (g.grid i.succ j.succ) = 1 := by
  intro m
  induction m with
  | zero =>
    intro n left top hcorner _ htv A
    have huniq : Unique (FwdGrid left top A) :=
      ⟨⟨⟨fun _ ↦ top, fun _ ↦ rfl, fun i ↦ by rw [Fin.eq_zero i, hcorner],
        fun i ↦ i.elim0, fun _ ↦ htv, fun i ↦ i.elim0⟩⟩,
        fun g ↦ FwdGrid.ext
          (funext fun i ↦ funext fun j ↦ by rw [Fin.eq_zero i, g.grid_top j]; rfl)⟩
    rw [Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty]
  | succ m ih =>
    intro n left top hcorner hlh htv A
    classical
    let A' : BoolMatrix m n := fun i j ↦ A i.succ j
    let e : FwdGrid left top A ≃
        Σ b : FwdRow (left (0 : Fin (m + 1)).succ) top (fun j ↦ A 0 j),
          FwdGrid (fun i ↦ left i.succ) b.row A' :=
      { toFun := fun g ↦
          let b : FwdRow (left (0 : Fin (m + 1)).succ) top (fun j ↦ A 0 j) :=
            ⟨g.grid (0 : Fin (m + 1)).succ, g.grid_left _, g.vertical_col _,
              fun j ↦ by
                have h := g.interlaced_row 0 j
                rwa [Fin.castSucc_zero, g.grid_top j] at h,
              fun j ↦ by
                have h := g.sq 0 j
                rwa [Fin.castSucc_zero, g.grid_top j.castSucc, g.grid_top j.succ] at h⟩
          ⟨b, ⟨fun i ↦ g.grid i.succ, fun _ ↦ rfl, fun i ↦ g.grid_left i.succ,
            fun i j ↦ g.interlaced_row i.succ j, fun i j ↦ g.vertical_col i.succ j,
            fun i j ↦ g.sq i.succ j⟩⟩
        invFun := fun ⟨b, tg⟩ ↦
          ⟨Fin.cons top tg.grid, fun _ ↦ rfl,
            fun i ↦ Fin.cases hcorner.symm (fun i' ↦ tg.grid_left i') i,
            fun i j ↦ Fin.cases (by
              simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
              rw [tg.grid_top j]; exact b.interlaced j)
              (fun i' ↦ tg.interlaced_row i' j) i,
            fun i j ↦ Fin.cases (htv j) (fun i' ↦ tg.vertical_col i' j) i,
            fun i j ↦ Fin.cases (by
              simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
              rw [tg.grid_top j.succ, tg.grid_top j.castSucc]; exact b.sq j)
              (fun i' ↦ tg.sq i' j) i⟩
        left_inv := fun g ↦ FwdGrid.ext (funext fun i ↦
          Fin.cases (funext fun j ↦ (g.grid_top j).symm) (fun _ ↦ rfl) i)
        right_inv := fun ⟨b, tg⟩ ↦ by
          rcases b with ⟨brow, hrz, hbv, hbi, hbsq⟩
          rcases tg with ⟨tgrid, htop, htl, hti, htv', htsq⟩
          have hbrow : tgrid 0 = brow := funext htop
          subst hbrow
          rfl }
    rw [Fintype.sum_equiv e _ (fun p ↦
      (∏ j : Fin n,
        fwdProb q t (p.1.row j.castSucc) (top j.succ) (top j.castSucc) (p.1.row j.succ)) *
      (∏ i : Fin m, ∏ j : Fin n,
        fwdProb q t (p.2.grid i.succ j.castSucc) (p.2.grid i.castSucc j.succ)
          (p.2.grid i.castSucc j.castSucc) (p.2.grid i.succ j.succ)))]
    · rw [Fintype.sum_sigma]
      have hinner : ∀ b : FwdRow (left (0 : Fin (m + 1)).succ) top (fun j ↦ A 0 j),
          ∑ tg : FwdGrid (fun i ↦ left i.succ) b.row A',
            (∏ j : Fin n,
              fwdProb q t (b.row j.castSucc) (top j.succ) (top j.castSucc) (b.row j.succ)) *
            (∏ i : Fin m, ∏ j : Fin n,
              fwdProb q t (tg.grid i.succ j.castSucc) (tg.grid i.castSucc j.succ)
                (tg.grid i.castSucc j.castSucc) (tg.grid i.succ j.succ)) =
          ∏ j : Fin n,
            fwdProb q t (b.row j.castSucc) (top j.succ) (top j.castSucc) (b.row j.succ) := by
        intro b
        rw [← Finset.mul_sum,
          ih n (fun i ↦ left i.succ) b.row b.row_zero.symm (fun i ↦ hlh i.succ) b.vert A',
          mul_one]
      simp_rw [hinner]
      have h0 : (left (0 : Fin (m + 1)).succ).InterlacedBy (top 0) := by
        rw [← hcorner]; exact hlh 0
      exact sum_fwdRow_eq_one hqt n (left (0 : Fin (m + 1)).succ) top h0 htv (fun j ↦ A 0 j)
    · intro g
      rw [Fin.prod_univ_succ]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      change fwdProb q t (g.grid (0 : Fin (m + 1)).succ j.castSucc) (g.grid 0 j.succ)
          (g.grid 0 j.castSucc) (g.grid (0 : Fin (m + 1)).succ j.succ) =
        fwdProb q t (g.grid (0 : Fin (m + 1)).succ j.castSucc) (top j.succ)
          (top j.castSucc) (g.grid (0 : Fin (m + 1)).succ j.succ)
      rw [g.grid_top j.succ, g.grid_top j.castSucc]

/-- For generic `(q, t)` and any `{0, 1}`-matrix `A`, the forward probabilities of all dual growths
associated with `A` sum to `1`. -/
theorem sum_dualGrowthFwdProb_eq_one {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    {m n : ℕ} (A : BoolMatrix m n) :
    ∑ Λ : DualGrowth A, dualGrowthFwdProb q t Λ = 1 := by
  classical
  let left : Fin (m + 1) → YoungDiagram := fun _ ↦ ⊥
  let top : Fin (n + 1) → YoungDiagram := fun _ ↦ ⊥
  have hlh : ∀ i : Fin m, (left i.succ).InterlacedBy (left i.castSucc) := fun _ ↦
    YoungDiagram.interlacedBy_iff.mpr fun _ ↦ by simp [left]
  have htv : ∀ j : Fin n, (top j.succ).IsVerticalStrip (top j.castSucc) := fun _ ↦
    YoungDiagram.isVerticalStrip_iff.mpr fun _ ↦ ⟨le_rfl, Nat.le_succ _⟩
  let e : DualGrowth A ≃ FwdGrid left top A :=
    { toFun := fun Λ ↦
        ⟨Λ.grid, Λ.grid_zero_left, Λ.grid_zero_right, Λ.interlaced_row, Λ.vertical_col,
          fun i j ↦ by
            rw [Λ.card_eq, Λ.card_eq, Λ.card_eq, Λ.card_eq]; exact nwCount_square A i j⟩
      invFun := fun g ↦
        { grid := g.grid
          interlaced_row := g.interlaced_row
          vertical_col := g.vertical_col
          card_eq := fun i j ↦ by
            have h := g.card_add_corner i j
            rw [g.grid_top 0] at h
            simp only [left, top, card_bot_yd, add_zero, zero_add] at h
            exact h }
      left_inv := fun _ ↦ by ext i j c; rfl
      right_inv := fun _ ↦ FwdGrid.ext rfl }
  rw [Fintype.sum_equiv e _ (fun g ↦
    ∏ i : Fin m, ∏ j : Fin n,
      fwdProb q t (g.grid i.succ j.castSucc) (g.grid i.castSucc j.succ)
        (g.grid i.castSucc j.castSucc) (g.grid i.succ j.succ))]
  · exact sum_fwdGrid_eq_one hqt m n left top rfl hlh htv A
  · intro _; exact dualGrowthFwdProb_def q t _

/-- Forward sum-to-one for `qtRSK*`: `∑_{(P, Q)} 𝒫(A → P, Q) = 1`. -/
theorem sum_dRSKFwdProb_eq_one {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    {m n : ℕ} (A : BoolMatrix m n) :
    ∑ PQ : BoundedSSYTPair m n, dRSKFwdProb q t A PQ = 1 := by
  classical
  simp_rw [dRSKFwdProb_def]
  rw [Finset.sum_comm]
  have h1 : ∀ Λ : DualGrowth A,
      (∑ PQ : BoundedSSYTPair m n, if Λ.toPair = PQ then dualGrowthFwdProb q t Λ else 0) =
        dualGrowthFwdProb q t Λ := fun Λ ↦ by
    simp
  simp_rw [h1]
  exact sum_dualGrowthFwdProb_eq_one hqt A

/-! ### 3. General Backward Grids and Backward Sum-to-One -/

/-- Valid top row and Boolean row in a backward dual growth step with bottom vertical-strip
chain `bot` and right-boundary partition `rhoLast`. -/
private structure BwdRow {n : ℕ} (bot : Fin (n + 1) → YoungDiagram) (rhoLast : YoungDiagram) where
  row : Fin (n + 1) → YoungDiagram
  bits : Fin n → Bool
  row_last : row (Fin.last n) = rhoLast
  vert : ∀ j : Fin n, (row j.succ).IsVerticalStrip (row j.castSucc)
  interlaced : ∀ j : Fin (n + 1), (bot j).InterlacedBy (row j)
  sq : ∀ j : Fin n,
    (bot j.succ).card + (row j.castSucc).card =
      (bot j.castSucc).card + (row j.succ).card + if bits j then 1 else 0

private theorem BwdRow.ext {n : ℕ} {bot : Fin (n + 1) → YoungDiagram} {rhoLast : YoungDiagram}
    {p₁ p₂ : BwdRow bot rhoLast} (h1 : p₁.row = p₂.row) (h2 : p₁.bits = p₂.bits) : p₁ = p₂ := by
  cases p₁; cases p₂; simp only [BwdRow.mk.injEq]; exact ⟨h1, h2⟩

private noncomputable instance instFintypeBwdRow {n : ℕ} (bot : Fin (n + 1) → YoungDiagram)
    (rhoLast : YoungDiagram) : Fintype (BwdRow bot rhoLast) := by
  classical
  let B := ∑ j : Fin (n + 1), (bot j).card
  have hfin : Finite (BwdRow bot rhoLast) := by
    refine Finite.of_injective
      (β := (Fin (n + 1) → {d : YoungDiagram // d ∈ subDiagrams (rectDiagram B B)}) ×
        (Fin n → Bool))
      (fun p ↦ (fun j ↦ ⟨p.row j, mem_subDiagrams.mpr (le_rect_of_card_le (by
        have hle : (p.row j).card ≤ (bot j).card :=
          Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr (p.interlaced j).le)
        have hsum : (bot j).card ≤ B :=
          Finset.single_le_sum (f := fun j' : Fin (n + 1) ↦ (bot j').card)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        exact hle.trans hsum))⟩, p.bits)) ?_
    intro p₁ p₂ h
    exact BwdRow.ext (funext fun j ↦ congrArg (fun f ↦ (f.1 j).1) h) (congrArg Prod.snd h)
  exact Fintype.ofFinite _

/-- Single-row backward sum-to-one with arbitrary bottom vertical-strip chain `bot` and right
boundary `rhoLast`. -/
private theorem sum_bwdRow_eq_one {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t) :
    ∀ (n : ℕ) (bot : Fin (n + 1) → YoungDiagram)
      (_hbv : ∀ j : Fin n, (bot j.succ).IsVerticalStrip (bot j.castSucc))
      (rhoLast : YoungDiagram) (_hrho : (bot (Fin.last n)).InterlacedBy rhoLast),
      ∑ p : BwdRow bot rhoLast,
        ∏ j : Fin n,
          bwdProb q t (bot j.castSucc) (p.row j.succ) (p.row j.castSucc) (bot j.succ) = 1 := by
  intro n
  induction n with
  | zero =>
    intro bot _ rhoLast hrho
    have huniq : Unique (BwdRow bot rhoLast) :=
      ⟨⟨⟨fun _ ↦ rhoLast, fun j ↦ j.elim0, rfl, fun j ↦ j.elim0,
        fun j ↦ by rw [Fin.eq_zero j]; exact hrho, fun j ↦ j.elim0⟩⟩,
        fun p ↦ BwdRow.ext (funext fun j ↦ by rw [Fin.eq_zero j]; exact p.row_last)
          (funext fun j ↦ j.elim0)⟩
    rw [Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty]
  | succ n ih =>
    intro bot hbv rhoLast hrho
    classical
    let bot' : Fin (n + 1) → YoungDiagram := fun j ↦ bot j.succ
    let sqkOf (q : BwdRow bot' rhoLast) : ℕ :=
      ((bot (0 : Fin (n + 1)).succ).cells \ (bot 0 ⊔ q.row 0).cells).card
    let hbv0 : (bot (0 : Fin (n + 1)).succ).IsVerticalStrip (bot 0) := by
      simpa only [Fin.castSucc_zero] using hbv 0
    let e : BwdRow bot rhoLast ≃
        Σ q : BwdRow bot' rhoLast,
          {mu : YoungDiagram // mu ∈ DSetUnion (bot 0) (q.row 0) (sqkOf q)} :=
      { toFun := fun p ↦
          let q : BwdRow bot' rhoLast :=
            ⟨fun j ↦ p.row j.succ, fun j ↦ p.bits j.succ, p.row_last,
              fun j ↦ p.vert j.succ, fun j ↦ p.interlaced j.succ, fun j ↦ p.sq j.succ⟩
          ⟨q, ⟨p.row 0, by
            have h1 : (bot 0).InterlacedBy (p.row 0) := p.interlaced 0
            have h2 : (q.row 0).IsVerticalStrip (p.row 0) := by
              simpa only [Fin.castSucc_zero] using p.vert 0
            have h4 : (bot (0 : Fin (n + 1)).succ).InterlacedBy (q.row 0) := q.interlaced 0
            have hsq := (square_card_iff_sdiff (p.bits 0) h1 h2 hbv0 h4).mp
              (by simpa only [Fin.castSucc_zero] using p.sq 0)
            rw [mem_DSetUnion]
            dsimp only [sqkOf]
            cases hbit : p.bits 0
            · rw [hbit] at hsq; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hsq
              left; exact mem_DSet.mpr ⟨h1, h2, hsq.symm⟩
            · rw [hbit] at hsq; simp only [↓reduceIte] at hsq
              right; exact ⟨by omega, mem_DSet.mpr ⟨h1, h2, by omega⟩⟩⟩⟩
        invFun := fun ⟨q, mu⟩ ↦
          let bit : Bool := decide (((bot 0 ⊓ q.row 0).cells \ mu.1.cells).card < sqkOf q)
          have hmu' : (bot 0).InterlacedBy mu.1 ∧ (q.row 0).IsVerticalStrip mu.1 ∧
              ((bot (0 : Fin (n + 1)).succ).card + mu.1.card =
                (bot 0).card + (q.row 0).card + if bit then 1 else 0) := by
            rcases mem_DSetUnion.mp mu.2 with h1 | ⟨hk0, h2⟩
            · have hm := mem_DSet.mp h1
              have hbit : bit = false := by
                simp only [bit, decide_eq_false_iff_not, not_lt]; rw [hm.2.2]
              refine ⟨hm.1, hm.2.1, ?_⟩
              rw [hbit]
              exact (square_card_iff_sdiff false hm.1 hm.2.1 hbv0 (q.interlaced 0)).mpr
                (by
                  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
                  exact hm.2.2.symm)
            · have hm := mem_DSet.mp h2
              have hbit : bit = true := by
                simp only [bit, decide_eq_true_eq]; rw [hm.2.2]; omega
              refine ⟨hm.1, hm.2.1, ?_⟩
              rw [hbit]
              exact (square_card_iff_sdiff true hm.1 hm.2.1 hbv0 (q.interlaced 0)).mpr
                (by simp only [↓reduceIte]; dsimp only [sqkOf] at hm hk0 ⊢; omega)
          ⟨Fin.cons mu.1 q.row, Fin.cons bit q.bits, q.row_last,
            fun j ↦ Fin.cases (by simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
              using hmu'.2.1) (fun j' ↦ q.vert j') j,
            fun j ↦ Fin.cases hmu'.1 (fun j' ↦ q.interlaced j') j,
            fun j ↦ Fin.cases (by simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
              using hmu'.2.2) (fun j' ↦ q.sq j') j⟩
        left_inv := fun p ↦ by
          refine BwdRow.ext (funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j)
            (funext fun j ↦ Fin.cases ?_ (fun _ ↦ rfl) j)
          dsimp only
          rw [Fin.cons_zero]
          have hsq := (square_card_iff_sdiff (p.bits 0) (p.interlaced 0)
            (by simpa only [Fin.castSucc_zero] using p.vert 0) hbv0
            (p.interlaced (0 : Fin (n + 1)).succ)).mp
            (by simpa only [Fin.castSucc_zero] using p.sq 0)
          dsimp only [sqkOf]
          by_cases hbit : p.bits 0 = true
          · rw [hbit] at hsq; simp only [↓reduceIte] at hsq
            refine Eq.trans ?_ hbit.symm
            simp only [decide_eq_true_eq]; omega
          · have hbit' : p.bits 0 = false := Bool.eq_false_iff.mpr hbit
            rw [hbit'] at hsq; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hsq
            refine Eq.trans ?_ hbit'.symm
            simp only [decide_eq_false_iff_not, not_lt]; omega
        right_inv := fun ⟨q, mu⟩ ↦ by
          refine Sigma.ext (BwdRow.ext rfl rfl) ?_
          apply heq_of_eqRec_eq
          · exact Subtype.ext rfl
          · rfl }
    rw [Fintype.sum_equiv e _ (fun s ↦
      bwdProb q t (bot 0) (s.1.row 0) s.2.1 (bot (0 : Fin (n + 1)).succ) *
      ∏ j : Fin n,
        bwdProb q t (bot' j.castSucc) (s.1.row j.succ) (s.1.row j.castSucc) (bot' j.succ))]
    · rw [Fintype.sum_sigma]
      have hinner : ∀ q0 : BwdRow bot' rhoLast,
          ∑ mu : {mu // mu ∈ DSetUnion (bot 0) (q0.row 0) (sqkOf q0)},
            bwdProb q t (bot 0) (q0.row 0) mu.1 (bot (0 : Fin (n + 1)).succ) *
            (∏ j : Fin n,
              bwdProb q t (bot' j.castSucc) (q0.row j.succ) (q0.row j.castSucc) (bot' j.succ)) =
          ∏ j : Fin n,
            bwdProb q t (bot' j.castSucc) (q0.row j.succ) (q0.row j.castSucc) (bot' j.succ) := by
        intro q0
        rw [← Finset.sum_mul, Finset.sum_coe_sort (DSetUnion (bot 0) (q0.row 0) (sqkOf q0))
          (fun mu ↦ bwdProb q t (bot 0) (q0.row 0) mu (bot (0 : Fin (n + 1)).succ))]
        have hnuU : bot (0 : Fin (n + 1)).succ ∈ USet (bot 0) (q0.row 0) (sqkOf q0) :=
          mem_USet.mpr ⟨hbv0, q0.interlaced 0, rfl⟩
        rw [sum_bwdProb_DSetUnion_eq_one hqt hnuU, one_mul]
      simp_rw [hinner]
      exact ih bot' (fun j ↦ hbv j.succ) rhoLast hrho
    · intro p
      rw [Fin.prod_univ_succ]
      rfl

/-- General-boundary backward dual growth grid + Boolean matrix with fixed bottom boundary `row`
and right boundary `col`. -/
structure BwdGrid {m n : ℕ} (row : Fin (n + 1) → YoungDiagram)
    (col : Fin (m + 1) → YoungDiagram) where
  /-- Partition at grid vertex `(i, j)`. -/
  grid : Fin (m + 1) → Fin (n + 1) → YoungDiagram
  /-- Underlying `{0, 1}`-matrix `A`. -/
  mat : BoolMatrix m n
  /-- Bottom boundary matches `row`. -/
  grid_bot : ∀ j, grid (Fin.last m) j = row j
  /-- Right boundary matches `col`. -/
  grid_right : ∀ i, grid i (Fin.last n) = col i
  /-- Adjacent rows interlace vertically (`grid (i+1) j ≻ grid i j`). -/
  interlaced_row : ∀ (i : Fin m) (j : Fin (n + 1)),
    (grid i.succ j).InterlacedBy (grid i.castSucc j)
  /-- Adjacent columns differ by a vertical strip (`grid i (j+1) ≻' grid i j`). -/
  vertical_col : ∀ (i : Fin (m + 1)) (j : Fin n),
    (grid i j.succ).IsVerticalStrip (grid i j.castSucc)
  /-- Local square cardinality law determined by `mat i j`. -/
  sq : ∀ (i : Fin m) (j : Fin n),
    (grid i.succ j.succ).card + (grid i.castSucc j.castSucc).card =
      (grid i.succ j.castSucc).card + (grid i.castSucc j.succ).card +
        if mat i j then 1 else 0

theorem BwdGrid.ext {m n : ℕ} {row : Fin (n + 1) → YoungDiagram}
    {col : Fin (m + 1) → YoungDiagram} {p₁ p₂ : BwdGrid row col}
    (h1 : p₁.grid = p₂.grid) (h2 : p₁.mat = p₂.mat) : p₁ = p₂ := by
  cases p₁; cases p₂; simp only [BwdGrid.mk.injEq]; exact ⟨h1, h2⟩

/-- Every `BwdGrid` type is finite. -/
theorem finite_bwdGrid {m n : ℕ} (row : Fin (n + 1) → YoungDiagram)
    (col : Fin (m + 1) → YoungDiagram) : Finite (BwdGrid row col) := by
  classical
  refine Finite.of_injective
    (β := (Fin (m + 1) → Fin (n + 1) →
        {d : YoungDiagram // d ∈ subDiagrams (row (Fin.last n))}) × BoolMatrix m n)
    (fun p ↦ (fun i j ↦ ⟨p.grid i j, mem_subDiagrams.mpr (by
      have h1 : p.grid i j ≤ p.grid (Fin.last m) j :=
        chain_le_last (f := fun i' ↦ p.grid i' j) (fun i' ↦ (p.interlaced_row i' j).le) i
      have h2 : p.grid (Fin.last m) j ≤ p.grid (Fin.last m) (Fin.last n) :=
        chain_le_last (f := fun j' ↦ p.grid (Fin.last m) j')
          (fun j' ↦ (p.vertical_col (Fin.last m) j').le) j
      rw [p.grid_bot (Fin.last n)] at h2
      exact h1.trans h2)⟩, p.mat)) ?_
  intro p₁ p₂ h
  exact BwdGrid.ext (funext fun i ↦ funext fun j ↦ congrArg (fun f ↦ (f.1 i j).1) h)
    (congrArg Prod.snd h)

noncomputable instance instFintypeBwdGrid {m n : ℕ} (row : Fin (n + 1) → YoungDiagram)
    (col : Fin (m + 1) → YoungDiagram) : Fintype (BwdGrid row col) :=
  @Fintype.ofFinite _ (finite_bwdGrid row col)

/-- General-boundary backward sum-to-one over `BwdGrid row col`. -/
theorem sum_bwdGrid_eq_one {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t) :
    ∀ (m n : ℕ) (row : Fin (n + 1) → YoungDiagram) (col : Fin (m + 1) → YoungDiagram)
      (_hmatch : col (Fin.last m) = row (Fin.last n))
      (_hrv : ∀ j : Fin n, (row j.succ).IsVerticalStrip (row j.castSucc))
      (_hci : ∀ i : Fin m, (col i.succ).InterlacedBy (col i.castSucc)),
      ∑ p : BwdGrid row col,
        ∏ i : Fin m, ∏ j : Fin n,
          bwdProb q t (p.grid i.succ j.castSucc) (p.grid i.castSucc j.succ)
            (p.grid i.castSucc j.castSucc) (p.grid i.succ j.succ) = 1 := by
  intro m
  induction m with
  | zero =>
    intro n row col hmatch hrv _
    have huniq : Unique (BwdGrid row col) :=
      ⟨⟨⟨fun _ ↦ row, fun i ↦ i.elim0, fun _ ↦ rfl,
        fun i ↦ by rw [Fin.eq_zero i]; exact hmatch.symm, fun i ↦ i.elim0,
        fun _ ↦ hrv, fun i ↦ i.elim0⟩⟩,
        fun p ↦ BwdGrid.ext
          (funext fun i ↦ funext fun j ↦ by rw [Fin.eq_zero i]; exact p.grid_bot j)
          (funext fun i ↦ i.elim0)⟩
    rw [Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty]
  | succ m ih =>
    intro n row col hmatch hrv hci
    classical
    let col' : Fin (m + 1) → YoungDiagram := fun i ↦ col i.succ
    let e : BwdGrid row col ≃ Σ q : BwdGrid row col', BwdRow (q.grid 0) (col 0) :=
      { toFun := fun p ↦
          let q : BwdGrid row col' :=
            ⟨fun i ↦ p.grid i.succ, fun i ↦ p.mat i.succ, p.grid_bot,
              fun i ↦ p.grid_right i.succ, fun i j ↦ p.interlaced_row i.succ j,
              fun i j ↦ p.vertical_col i.succ j, fun i j ↦ p.sq i.succ j⟩
          ⟨q, ⟨p.grid 0, p.mat 0, p.grid_right 0, p.vertical_col 0,
            p.interlaced_row 0, p.sq 0⟩⟩
        invFun := fun ⟨q, r⟩ ↦
          ⟨Fin.cons r.row q.grid, Fin.cons r.bits q.mat, q.grid_bot,
            fun i ↦ Fin.cases r.row_last (fun i' ↦ q.grid_right i') i,
            fun i j ↦ Fin.cases (r.interlaced j) (fun i' ↦ q.interlaced_row i' j) i,
            fun i j ↦ Fin.cases (r.vert j) (fun i' ↦ q.vertical_col i' j) i,
            fun i j ↦ Fin.cases (r.sq j) (fun i' ↦ q.sq i' j) i⟩
        left_inv := fun p ↦ BwdGrid.ext
          (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
          (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
        right_inv := fun ⟨q, r⟩ ↦ by
          refine Sigma.ext (BwdGrid.ext rfl rfl) ?_
          apply heq_of_eqRec_eq
          · exact BwdRow.ext rfl rfl
          · rfl }
    rw [Fintype.sum_equiv e _ (fun s ↦
      (∏ j : Fin n,
        bwdProb q t (s.1.grid 0 j.castSucc) (s.2.row j.succ) (s.2.row j.castSucc)
          (s.1.grid 0 j.succ)) *
      (∏ i : Fin m, ∏ j : Fin n,
        bwdProb q t (s.1.grid i.succ j.castSucc) (s.1.grid i.castSucc j.succ)
          (s.1.grid i.castSucc j.castSucc) (s.1.grid i.succ j.succ)))]
    · rw [Fintype.sum_sigma]
      have hinner : ∀ q0 : BwdGrid row col',
          ∑ r : BwdRow (q0.grid 0) (col 0),
            (∏ j : Fin n,
              bwdProb q t (q0.grid 0 j.castSucc) (r.row j.succ) (r.row j.castSucc)
                (q0.grid 0 j.succ)) *
            (∏ i : Fin m, ∏ j : Fin n,
              bwdProb q t (q0.grid i.succ j.castSucc) (q0.grid i.castSucc j.succ)
                (q0.grid i.castSucc j.castSucc) (q0.grid i.succ j.succ)) =
          ∏ i : Fin m, ∏ j : Fin n,
            bwdProb q t (q0.grid i.succ j.castSucc) (q0.grid i.castSucc j.succ)
              (q0.grid i.castSucc j.castSucc) (q0.grid i.succ j.succ) := by
        intro q0
        rw [← Finset.sum_mul]
        have hrho0 : (q0.grid 0 (Fin.last n)).InterlacedBy (col 0) := by
          rw [q0.grid_right 0]; exact hci 0
        rw [sum_bwdRow_eq_one hqt n (q0.grid 0) (q0.vertical_col 0) (col 0) hrho0, one_mul]
      simp_rw [hinner]
      exact ih n row col' hmatch hrv (fun i ↦ hci i.succ)
    · intro p
      rw [Fin.prod_univ_succ]
      rfl

/-- Backward sum-to-one for `qtRSK*`: `∑_A 𝒫̄(A ← P, Q) = 1`. -/
theorem sum_dRSKBwdProb_eq_one {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    {m n : ℕ} (PQ : BoundedSSYTPair m n) :
    ∑ A : BoolMatrix m n, dRSKBwdProb q t A PQ = 1 := by
  classical
  let col : Fin (m + 1) → YoungDiagram := fun i ↦ subShape PQ.2.1 i.1
  let row : Fin (n + 1) → YoungDiagram := fun j ↦ (subShape PQ.2.2 j.1).transpose
  have hc0 : col 0 = ⊥ := subShape_zero PQ.2.1
  have hci : ∀ i : Fin m, (col i.succ).InterlacedBy (col i.castSucc) := fun i ↦
    interlacedBy_subShape_succ PQ.2.1 i.1
  have hr0 : row 0 = ⊥ := by simp [row, transpose_bot_yd]
  have hrv : ∀ j : Fin n, (row j.succ).IsVerticalStrip (row j.castSucc) := fun j ↦
    YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mpr (by
      have h := interlacedBy_subShape_succ PQ.2.2 j.1
      simpa only [row, YoungDiagram.transpose_transpose, Fin.val_succ, Fin.val_castSucc] using h)
  have hmatch : col (Fin.last m) = row (Fin.last n) := by
    simp [col, row, YoungDiagram.transpose_transpose]
  let e : (Σ A : BoolMatrix m n, {Λ : DualGrowth A // Λ.toPair = PQ}) ≃ BwdGrid row col :=
    { toFun := fun ⟨A, Λ, hPQ⟩ ↦
        ⟨Λ.grid, A,
          fun j ↦ by
            have hq := congrArg (fun x : BoundedSSYTPair m n ↦ (subShape x.2.2 j.1).transpose) hPQ
            rw [DualGrowth.toPair_def] at hq
            simpa only [DualGrowth.subShape_toQ_transpose] using hq,
          fun i ↦ by
            have hp := congrArg (fun x : BoundedSSYTPair m n ↦ subShape x.2.1 i.1) hPQ
            rw [DualGrowth.toPair_def] at hp
            simpa only [DualGrowth.subShape_toP] using hp,
          Λ.interlaced_row, Λ.vertical_col,
          fun i j ↦ by
            rw [Λ.card_eq, Λ.card_eq, Λ.card_eq, Λ.card_eq]; exact nwCount_square A i j⟩
      invFun := fun p ↦
        have htop : ∀ j : Fin (n + 1), p.grid 0 j = ⊥ := fun j ↦ by
          have hle := chain_le_last (f := fun j' ↦ p.grid 0 j')
            (fun j' ↦ (p.vertical_col 0 j').le) j
          rw [p.grid_right 0, hc0] at hle
          exact le_bot_iff.mp hle
        have hleft : ∀ i : Fin (m + 1), p.grid i 0 = ⊥ := fun i ↦ by
          have hle := chain_le_last (f := fun i' ↦ p.grid i' 0)
            (fun i' ↦ (p.interlaced_row i' 0).le) i
          rw [p.grid_bot 0, hr0] at hle
          exact le_bot_iff.mp hle
        let fg : FwdGrid (fun _ ↦ ⊥) (fun _ ↦ ⊥) p.mat :=
          ⟨p.grid, htop, hleft, p.interlaced_row, p.vertical_col, p.sq⟩
        let Λ : DualGrowth p.mat :=
          { grid := p.grid
            interlaced_row := p.interlaced_row
            vertical_col := p.vertical_col
            card_eq := fun i j ↦ by
              have h := fg.card_add_corner i j
              rw [fg.grid_top 0] at h
              simp only [card_bot_yd, add_zero, zero_add] at h
              exact h }
        ⟨p.mat, ⟨Λ, by
          have hsh : Λ.toPair.1.1 = PQ.1.1 := by
            rw [DualGrowth.toPair_def]; dsimp only; rw [DualGrowth.toShape_def]
            change p.grid (Fin.last m) (Fin.last n) = PQ.1.1
            rw [p.grid_bot (Fin.last n)]
            simp [row, YoungDiagram.transpose_transpose]
          refine BoundedSSYTPair.sigma_pair_ext hsh ?_ ?_
          · intro r c
            have hfun : (fun i : Fin (m + 1) ↦ subShape Λ.toP i.1) =
                (fun i : Fin (m + 1) ↦ subShape PQ.2.1 i.1) := funext fun i ↦ by
              rw [DualGrowth.subShape_toP]; exact p.grid_right i
            have hcongr : ∀ (c₁ c₂ : Fin (m + 1) → YoungDiagram) (hc : c₁ = c₂)
                (h10 : c₁ 0 = ⊥) (h20 : c₂ 0 = ⊥)
                (hs1 : ∀ i : Fin m, (c₁ i.succ).InterlacedBy (c₁ i.castSucc))
                (hs2 : ∀ i : Fin m, (c₂ i.succ).InterlacedBy (c₂ i.castSucc)),
                (chainToBoundedSSYT m c₁ h10 hs1).1 r c =
                  (chainToBoundedSSYT m c₂ h20 hs2).1 r c := by
              rintro d _ rfl _ _ _ _; rfl
            have h1 := congrArg (fun T : TauCeti.BoundedSSYT m _ ↦ T.1 r c)
              (chainToBoundedSSYT_subShape Λ.toP)
            have h2 := congrArg (fun T : TauCeti.BoundedSSYT m _ ↦ T.1 r c)
              (chainToBoundedSSYT_subShape PQ.2.1)
            rw [boundedSSYT_cast_val (subShape_self Λ.toP).symm] at h1
            rw [boundedSSYT_cast_val (subShape_self PQ.2.1).symm] at h2
            rw [DualGrowth.toPair_def]; dsimp only
            rw [← h1, ← h2]
            exact hcongr _ _ hfun _ _ _ _
          · intro r c
            have hfun : (fun j : Fin (n + 1) ↦ subShape Λ.toQ j.1) =
                (fun j : Fin (n + 1) ↦ subShape PQ.2.2 j.1) := funext fun j ↦ by
              have h := Λ.subShape_toQ_transpose j
              change (subShape Λ.toQ j.1).transpose = p.grid (Fin.last m) j at h
              rw [p.grid_bot j] at h
              have ht := congrArg YoungDiagram.transpose h
              simpa only [row, YoungDiagram.transpose_transpose] using ht
            have hcongr : ∀ (c₁ c₂ : Fin (n + 1) → YoungDiagram) (hc : c₁ = c₂)
                (h10 : c₁ 0 = ⊥) (h20 : c₂ 0 = ⊥)
                (hs1 : ∀ j : Fin n, (c₁ j.succ).InterlacedBy (c₁ j.castSucc))
                (hs2 : ∀ j : Fin n, (c₂ j.succ).InterlacedBy (c₂ j.castSucc)),
                (chainToBoundedSSYT n c₁ h10 hs1).1 r c =
                  (chainToBoundedSSYT n c₂ h20 hs2).1 r c := by
              rintro d _ rfl _ _ _ _; rfl
            have h1 := congrArg (fun T : TauCeti.BoundedSSYT n _ ↦ T.1 r c)
              (chainToBoundedSSYT_subShape Λ.toQ)
            have h2 := congrArg (fun T : TauCeti.BoundedSSYT n _ ↦ T.1 r c)
              (chainToBoundedSSYT_subShape PQ.2.2)
            rw [boundedSSYT_cast_val (subShape_self Λ.toQ).symm] at h1
            rw [boundedSSYT_cast_val (subShape_self PQ.2.2).symm] at h2
            rw [DualGrowth.toPair_def]; dsimp only
            rw [← h1, ← h2]
            exact hcongr _ _ hfun _ _ _ _⟩⟩
      left_inv := fun ⟨A, Λ, _⟩ ↦ by
        refine Sigma.ext rfl ?_
        apply heq_of_eqRec_eq
        · refine Subtype.ext ?_
          ext i j c; rfl
        · rfl
      right_inv := fun _ ↦ BwdGrid.ext rfl rfl }
  have hsigma :
      (∑ s : Σ A : BoolMatrix m n, {Λ : DualGrowth A // Λ.toPair = PQ},
        dualGrowthBwdProb q t s.2.1) =
      ∑ A : BoolMatrix m n, ∑ Λ : {Λ : DualGrowth A // Λ.toPair = PQ},
        dualGrowthBwdProb q t Λ.1 :=
    Fintype.sum_sigma (fun s : Σ A : BoolMatrix m n, {Λ : DualGrowth A // Λ.toPair = PQ} ↦
      dualGrowthBwdProb q t s.2.1)
  calc ∑ A : BoolMatrix m n, dRSKBwdProb q t A PQ
      = ∑ A : BoolMatrix m n, ∑ Λ : DualGrowth A,
          if Λ.toPair = PQ then dualGrowthBwdProb q t Λ else 0 :=
        Finset.sum_congr rfl fun A _ ↦ dRSKBwdProb_def q t A PQ
    _ = ∑ A : BoolMatrix m n, ∑ Λ : {Λ : DualGrowth A // Λ.toPair = PQ},
          dualGrowthBwdProb q t Λ.1 :=
        Finset.sum_congr rfl fun A _ ↦ by
          rw [← Finset.sum_filter]
          exact Finset.sum_subtype (p := fun Λ : DualGrowth A ↦ Λ.toPair = PQ)
            (Finset.univ.filter fun Λ : DualGrowth A ↦ Λ.toPair = PQ)
            (fun _ ↦ by simp) (fun Λ ↦ dualGrowthBwdProb q t Λ)
    _ = ∑ s : Σ A : BoolMatrix m n, {Λ : DualGrowth A // Λ.toPair = PQ},
          dualGrowthBwdProb q t s.2.1 := hsigma.symm
    _ = ∑ p : BwdGrid row col, ∏ i : Fin m, ∏ j : Fin n,
          bwdProb q t (p.grid i.succ j.castSucc) (p.grid i.castSucc j.succ)
            (p.grid i.castSucc j.castSucc) (p.grid i.succ j.succ) :=
        Fintype.sum_equiv e _ _ fun s ↦ dualGrowthBwdProb_def q t s.2.1
    _ = 1 := sum_bwdGrid_eq_one hqt m n row col hmatch hrv hci

/-! ### 4. `[0, 1]` Probability Bounds on `(0, 1)²` and `(1, ∞)²` -/

/-- Upper bound `dRSKFwdProb ≤ 1` for `q, t ∈ (0, 1)` or `q, t ∈ (1, ∞)`. -/
theorem dRSKFwdProb_le_one {q t : ℝ}
    (hqt : (q ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1) ∨ (q ∈ Ioi (1 : ℝ) ∧ t ∈ Ioi (1 : ℝ)))
    {m n : ℕ} (A : BoolMatrix m n) (PQ : BoundedSSYTPair m n) :
    dRSKFwdProb q t A PQ ≤ 1 := by
  have hgen : IsGenericQT q t := hqt.elim
    (fun ⟨hq, ht⟩ ↦ isGenericQT_real_Ioo hq.1 hq.2 ht.1 ht.2)
    (fun ⟨hq, ht⟩ ↦ isGenericQT_real_Ioi hq ht)
  rw [← sum_dRSKFwdProb_eq_one hgen A]
  exact Finset.single_le_sum (fun PQ' _ ↦ dRSKFwdProb_nonneg hqt A PQ') (Finset.mem_univ PQ)

/-- Upper bound `dRSKBwdProb ≤ 1` for `q, t ∈ (0, 1)` or `q, t ∈ (1, ∞)`. -/
theorem dRSKBwdProb_le_one {q t : ℝ}
    (hqt : (q ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1) ∨ (q ∈ Ioi (1 : ℝ) ∧ t ∈ Ioi (1 : ℝ)))
    {m n : ℕ} (A : BoolMatrix m n) (PQ : BoundedSSYTPair m n) :
    dRSKBwdProb q t A PQ ≤ 1 := by
  have hgen : IsGenericQT q t := hqt.elim
    (fun ⟨hq, ht⟩ ↦ isGenericQT_real_Ioo hq.1 hq.2 ht.1 ht.2)
    (fun ⟨hq, ht⟩ ↦ isGenericQT_real_Ioi hq ht)
  rw [← sum_dRSKBwdProb_eq_one hgen PQ]
  exact Finset.single_le_sum (fun A' _ ↦ dRSKBwdProb_nonneg hqt A' PQ) (Finset.mem_univ A)

/-- Membership in `[0, 1]` of `dRSKFwdProb` for `q, t ∈ (0, 1)` or `q, t ∈ (1, ∞)`. -/
theorem dRSKFwdProb_mem_Icc {q t : ℝ}
    (hqt : (q ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1) ∨ (q ∈ Ioi (1 : ℝ) ∧ t ∈ Ioi (1 : ℝ)))
    {m n : ℕ} (A : BoolMatrix m n) (PQ : BoundedSSYTPair m n) :
    dRSKFwdProb q t A PQ ∈ Icc (0 : ℝ) 1 :=
  ⟨dRSKFwdProb_nonneg hqt A PQ, dRSKFwdProb_le_one hqt A PQ⟩

/-- Membership in `[0, 1]` of `dRSKBwdProb` for `q, t ∈ (0, 1)` or `q, t ∈ (1, ∞)`. -/
theorem dRSKBwdProb_mem_Icc {q t : ℝ}
    (hqt : (q ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1) ∨ (q ∈ Ioi (1 : ℝ) ∧ t ∈ Ioi (1 : ℝ)))
    {m n : ℕ} (A : BoolMatrix m n) (PQ : BoundedSSYTPair m n) :
    dRSKBwdProb q t A PQ ∈ Icc (0 : ℝ) 1 :=
  ⟨dRSKBwdProb_nonneg hqt A PQ, dRSKBwdProb_le_one hqt A PQ⟩

end Papers.arxiv_2403_16243
