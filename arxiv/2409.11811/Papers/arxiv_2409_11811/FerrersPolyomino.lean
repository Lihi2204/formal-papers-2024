module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas Selig and Haoyue Zhu,
"Abelian and stochastic sandpile models on complete bipartite graphs",
arXiv:2409.11811 (v1), https://arxiv.org/abs/2409.11811.
Original paper copyright (c) 2024 Thomas Selig and Haoyue Zhu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2409_11811/README.md.
-/

public import PaperLib.Combinatorics.Grid.Polyomino
public import Papers.arxiv_2409_11811.FerrersDAG

/-!
# Padded Ferrers Difference and the Parallelogram Polyomino Bridge

Canonical $\mathbb{Z}^2$ grid-polyomino connectivity of parallelogram polyominoes
(`Combinatorics.Grid.IsPolyomino` and `Combinatorics.Grid.IsNOmino`), the padded Ferrers
cell-difference map $\mathrm{Diff}(F_1, F_2) = F_2' \setminus F_1'$, the factorisation
$\Phi = \mathrm{Diff} \circ \Psi$ of the Dukes–Le Borgne bijection on deterministically recurrent
configurations, and shared-carrier counterexample witnesses for the padded row-count subscript on
$F_2'$.

## Main declarations

- `ParallelogramPolyomino.cellsZ2`, `ParallelogramPolyomino.card_cellsZ2`,
  `ParallelogramPolyomino.isPolyomino_cellsZ2`, `ParallelogramPolyomino.isNOmino_cellsZ2`:
  canonical $\mathbb{Z}^2$ cell-set embedding of `ParallelogramPolyomino M N` and proof that every
  parallelogram polyomino with `M, N ≥ 1` is a connected `P.area`-omino.
- `padFirstFerrers`, `padSecondFerrers`, `isStronglyCompatible_padFerrers`, `diffFerrersCells`,
  `diffFerrersToPolyomino`, `diffFerrersEquiv`,
  `cells_diffFerrersToPolyomino_eq_diffFerrersCells`,
  `dukesLeBorgneEquiv_eq_diffFerrers_comp`, `dukesLeBorgneEquiv_coe_eq_diffFerrers_comp`,
  `ex47_diffFerrers_properties`:
  padded Ferrers diagrams $(F_1', F_2') \in \mathrm{Ferrers}_{m + 1, n + 1}^2$, cell-set
  difference $\mathrm{Diff}(F_1, F_2) = F_2' \setminus F_1'$, and the factorisation
  $\Phi = \mathrm{Diff} \circ \Psi$.
- `cells_ne_padSecondFerrers_of_ferrers`, `padSecond_ex45_area`,
  `not_exists_ferrers_four_three_area_eq_padSecond_ex45`:
  universal cell-set witness and concrete area witness showing
  $F_2' \notin \mathrm{Ferrers}_{m + 1, n}$.

## Source correspondence

- `SSM_CompBip_ArXiv.tex` (`arXiv:2409.11811v1`):
  `\label{subsec:para_poly}`, `\label{thm:ferrer_para_poly}`.

## Formalization Notes

- In Section 4.3 (line 739 of `SSM_CompBip_ArXiv.tex`), $F_2'$ is written in
  $\mathrm{Ferrers}_{m+1, n}$ rather than $\mathrm{Ferrers}_{m+1, n+1}$: adding one cell to each
  of the $n$ rows of $F_2 \in \mathrm{Ferrers}_{m, n}$ and appending one full row of $m + 1$ cells
  at the top yields $n + 1$ rows, as confirmed on line 742 by $F_2' = F(3, 3, 4, 4) \in
  \mathrm{Ferrers}_{4, 4}$ of area $14 > 4 \times 3$ (see `cells_ne_padSecondFerrers_of_ferrers`
  and `not_exists_ferrers_four_three_area_eq_padSecond_ex45`).
-/

@[expose] public section

namespace Papers.arxiv_2409_11811

/-! ### 1. Canonical `\mathbb{Z}^2` grid-polyomino structure of `ParallelogramPolyomino` -/

section GridPolyominoBridge

/-- Membership criterion for unit grid cells `c : Fin M × Fin N` of
`P : ParallelogramPolyomino M N`. -/
theorem ParallelogramPolyomino.mem_cells {M N : ℕ} {P : ParallelogramPolyomino M N}
    {c : Fin M × Fin N} :
    c ∈ P.cells ↔ P.lower.eastHeights c.1 ≤ c.2.1 ∧ c.2.1 < P.upper.eastHeights c.1 := by
  change c ∈ Finset.univ.filter _ ↔ _
  simp

/-- In a parallelogram polyomino on `[0, M] × [0, N]` (`M, N ≥ 1`), every column slice is nonempty
(`P.lower.eastHeights x < P.upper.eastHeights x`). -/
theorem ParallelogramPolyomino.lower_eastHeights_lt_upper {M N : ℕ} [NeZero M] [NeZero N]
    (P : ParallelogramPolyomino M N) (x : Fin M) :
    P.lower.eastHeights x < P.upper.eastHeights x := by
  by_contra hge
  have hle := P.lower_eastHeights_le_upper x
  have heq : P.lower.eastHeights x = P.upper.eastHeights x := by omega
  have hs : P.lower.eastStepIndex x = P.upper.eastStepIndex x := Fin.ext (by
    rw [P.lower.eastStepIndex_val, P.upper.eastStepIndex_val, heq])
  let t₀ : Fin (M + N + 1) := (P.upper.eastStepIndex x).castSucc
  rcases Nat.eq_zero_or_pos t₀.1 with ht0 | ht0
  · have hval0 : x.1 + P.upper.eastHeights x = 0 := (P.upper.eastStepIndex_val x).symm.trans ht0
    have hx0 : x = ⟨0, NeZero.pos M⟩ := Fin.ext (by
      dsimp
      omega)
    have hu0 := ((strict_above_iff_boundary_and_sep P.upper P.lower).mp P.strict_above).1
    rw [← hx0] at hu0
    omega
  · have hlt := P.strict_above t₀ ht0 (P.upper.eastStepIndex x).2
    have hl_y : (P.lower.coords t₀).2 = P.lower.eastHeights x := by
      change (P.lower.coords (P.upper.eastStepIndex x).castSucc).2 = P.lower.eastHeights x
      rw [← hs, ← P.lower.eastHeights_def]
    have hu_y : (P.upper.coords t₀).2 = P.upper.eastHeights x := (P.upper.eastHeights_def x).symm
    omega

/-- Vertical overlap between adjacent columns `x` and `x + 1` in `P : ParallelogramPolyomino M N`:
`P.lower.eastHeights ⟨x + 1, hx⟩ < P.upper.eastHeights ⟨x, _⟩`. -/
theorem ParallelogramPolyomino.lower_eastHeights_succ_lt_upper {M N : ℕ}
    (P : ParallelogramPolyomino M N) {x : ℕ} (hx : x + 1 < M) :
    P.lower.eastHeights ⟨x + 1, hx⟩ < P.upper.eastHeights ⟨x, Nat.lt_of_succ_lt hx⟩ := by
  by_contra hge
  push Not at hge
  let x₀ : Fin M := ⟨x, Nat.lt_of_succ_lt hx⟩
  let x₁ : Fin M := ⟨x + 1, hx⟩
  let s_u : Fin (M + N) := P.upper.eastStepIndex x₀
  let t : Fin (M + N + 1) := s_u.succ
  have hs_lt : s_u < P.upper.eastStepIndex x₁ :=
    P.upper.eastStepIndex.strictMono (Fin.mk_lt_of_lt_val (Nat.lt_succ_self x))
  have ht_val : t.1 = x + P.upper.eastHeights x₀ + 1 := by
    change s_u.1 + 1 = x + P.upper.eastHeights x₀ + 1
    rw [P.upper.eastStepIndex_val x₀]
  have ht_lt : t.1 < M + N := (Nat.succ_le_of_lt hs_lt).trans_lt (P.upper.eastStepIndex x₁).2
  have hsep := P.upper_fst_lt_lower_fst (t := t) (by omega) ht_lt
  have hsub_u : Finset.univ.filter (fun i : Fin M ↦ i ≤ x₀) ⊆
      Finset.univ.filter (fun i : Fin M ↦ i.1 + P.upper.eastHeights i < t.1) := fun i hi ↦ by
    have hix : i ≤ x₀ := (Finset.mem_filter.mp hi).2
    have hhi := P.upper.eastHeights_monotone_and_le.1 hix
    have hiv : i.1 ≤ x := hix
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hu_ge : x + 1 ≤ (P.upper.coords t).1 := by
    rw [P.upper.coords_fst_eq_card_eastHeights, ← card_fin_filter_le x₀]
    exact Finset.card_le_card hsub_u
  have hsub_l : Finset.univ.filter (fun i : Fin M ↦ i.1 + P.lower.eastHeights i < t.1) ⊆
      Finset.univ.filter (fun i : Fin M ↦ i.1 < x + 1) := fun i hi ↦ by
    have hit : i.1 + P.lower.eastHeights i < t.1 := (Finset.mem_filter.mp hi).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hnot
    have hx₁i : x₁ ≤ i := Fin.mk_le_of_le_val (by omega)
    have hhi := P.lower.eastHeights_monotone_and_le.1 hx₁i
    have hiv : x + 1 ≤ i.1 := hx₁i
    change P.upper.eastHeights x₀ ≤ P.lower.eastHeights x₁ at hge
    omega
  have hl_le : (P.lower.coords t).1 ≤ x + 1 := by
    rw [P.lower.coords_fst_eq_card_eastHeights]
    exact (Finset.card_le_card hsub_l).trans_eq (card_fin_filter_lt hx.le)
  omega

/-- Canonical $\mathbb{Z}^2$ cell-set embedding of `P : ParallelogramPolyomino M N`. -/
def ParallelogramPolyomino.cellsZ2 {M N : ℕ} (P : ParallelogramPolyomino M N) : Finset (ℤ × ℤ) :=
  P.cells.map ⟨fun c : Fin M × Fin N ↦ ((c.1.1 : ℤ), (c.2.1 : ℤ)),
    fun _ _ h ↦ Prod.ext (Fin.ext (Int.ofNat.inj (Prod.mk.inj h).1))
      (Fin.ext (Int.ofNat.inj (Prod.mk.inj h).2))⟩

theorem ParallelogramPolyomino.cellsZ2_def {M N : ℕ} (P : ParallelogramPolyomino M N) :
    P.cellsZ2 = P.cells.map ⟨fun c : Fin M × Fin N ↦ ((c.1.1 : ℤ), (c.2.1 : ℤ)),
      fun _ _ h ↦ Prod.ext (Fin.ext (Int.ofNat.inj (Prod.mk.inj h).1))
        (Fin.ext (Int.ofNat.inj (Prod.mk.inj h).2))⟩ := rfl

@[simp, grind =] theorem ParallelogramPolyomino.mem_cellsZ2 {M N : ℕ}
    {P : ParallelogramPolyomino M N} {p : ℤ × ℤ} :
    p ∈ P.cellsZ2 ↔ ∃ (x : Fin M) (y : Fin N),
      P.lower.eastHeights x ≤ y.1 ∧ y.1 < P.upper.eastHeights x ∧ p = ((x.1 : ℤ), (y.1 : ℤ)) := by
  rw [ParallelogramPolyomino.cellsZ2_def, Finset.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, y⟩, hmem, rfl⟩
    rcases ParallelogramPolyomino.mem_cells.mp hmem with ⟨hl, hu⟩
    exact ⟨x, y, hl, hu, rfl⟩
  · rintro ⟨x, y, hl, hu, rfl⟩
    exact ⟨(x, y), ParallelogramPolyomino.mem_cells.mpr ⟨hl, hu⟩, rfl⟩

/-- The cardinality of `P.cellsZ2` equals `P.area`. -/
@[simp] theorem ParallelogramPolyomino.card_cellsZ2 {M N : ℕ}
    (P : ParallelogramPolyomino M N) : P.cellsZ2.card = P.area := by
  rw [ParallelogramPolyomino.cellsZ2_def, Finset.card_map, ParallelogramPolyomino.area_def]

/-- Every parallelogram polyomino on `[0, M] × [0, N]` (`M, N ≥ 1`) is a connected grid
polyomino (`Combinatorics.Grid.IsPolyomino`). -/
theorem ParallelogramPolyomino.isPolyomino_cellsZ2 {M N : ℕ} [NeZero M] [NeZero N]
    (P : ParallelogramPolyomino M N) : Combinatorics.Grid.IsPolyomino P.cellsZ2 := by
  let G := Combinatorics.Grid.polyominoGraph P.cellsZ2
  let mkVert (x : Fin M) (y : ℕ) (hl : P.lower.eastHeights x ≤ y)
      (hu : y < P.upper.eastHeights x) : P.cellsZ2 :=
    ⟨((x.1 : ℤ), (y : ℤ)), ParallelogramPolyomino.mem_cellsZ2.mpr
      ⟨x, ⟨y, hu.trans_le (P.upper.eastHeights_monotone_and_le.2 x)⟩, hl, hu, rfl⟩⟩
  let base (x : Fin M) : P.cellsZ2 :=
    mkVert x (P.lower.eastHeights x) le_rfl (P.lower_eastHeights_lt_upper x)
  have hcol : ∀ (x : Fin M) (d : ℕ) (hu : P.lower.eastHeights x + d < P.upper.eastHeights x),
      G.Reachable (base x) (mkVert x (P.lower.eastHeights x + d) (Nat.le_add_right _ _) hu) := by
    intro x d
    induction d with
    | zero =>
      intro hu
      have heq :
          base x = mkVert x (P.lower.eastHeights x + 0) (Nat.le_add_right _ _) hu :=
        Subtype.ext (by simp [base, mkVert])
      exact heq ▸ .refl _
    | succ d ih =>
      intro hu
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      rw [Combinatorics.Grid.polyominoGraph_adj]
      have hadj := Combinatorics.Grid.gridGraphZ2_adj_sub_one_snd
        (x.1 : ℤ) (((P.lower.eastHeights x + (d + 1) : ℕ) : ℤ))
      rw [show (((P.lower.eastHeights x + (d + 1) : ℕ) : ℤ) - 1) =
        ((P.lower.eastHeights x + d : ℕ) : ℤ) by omega] at hadj
      exact hadj.symm
  have hvert : ∀ (x : Fin M) (y : ℕ) (hl : P.lower.eastHeights x ≤ y)
      (hu : y < P.upper.eastHeights x), G.Reachable (base x) (mkVert x y hl hu) := by
    intro x y hl hu
    have hy_eq := Nat.add_sub_of_le hl
    have heq : mkVert x (P.lower.eastHeights x + (y - P.lower.eastHeights x))
        (Nat.le_add_right _ _) (by omega) = mkVert x y hl hu :=
      Subtype.ext (by simp [mkVert, hy_eq])
    exact heq ▸ hcol x (y - P.lower.eastHeights x) (by omega)
  have hhoriz : ∀ (k : ℕ) (hk : k < M), G.Reachable (base ⟨0, NeZero.pos M⟩) (base ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact .refl _
    | succ k ih =>
      intro hk1
      let x₀ : Fin M := ⟨k, Nat.lt_of_succ_lt hk1⟩
      let x₁ : Fin M := ⟨k + 1, hk1⟩
      have hl₀ := P.lower.eastHeights_monotone_and_le.1
        (show x₀ ≤ x₁ from Fin.mk_le_of_le_val (Nat.le_succ k))
      have hu₀ := P.lower_eastHeights_succ_lt_upper hk1
      have hadj : G.Adj (mkVert x₀ (P.lower.eastHeights x₁) hl₀ hu₀) (base x₁) := by
        rw [Combinatorics.Grid.polyominoGraph_adj]
        simp [base, mkVert, x₀, x₁, Nat.cast_add]
      exact (ih (Nat.lt_of_succ_lt hk1)).trans
        ((hvert x₀ (P.lower.eastHeights x₁) hl₀ hu₀).trans hadj.reachable)
  let v₀ := base ⟨0, NeZero.pos M⟩
  rw [Combinatorics.Grid.isPolyomino_iff]
  refine ⟨⟨v₀.1, v₀.2⟩, G.connected_iff_exists_forall_reachable.mpr ⟨v₀, fun ⟨p, hp⟩ ↦ ?_⟩⟩
  rcases ParallelogramPolyomino.mem_cellsZ2.mp hp with ⟨x, y, hl, hu, rfl⟩
  exact (hhoriz x.1 x.2).trans (hvert x y.1 hl hu)

/-- Every `P : ParallelogramPolyomino M N` (`M, N ≥ 1`) is a `P.area`-omino in $\mathbb{Z}^2$. -/
theorem ParallelogramPolyomino.isNOmino_cellsZ2 {M N : ℕ} [NeZero M] [NeZero N]
    (P : ParallelogramPolyomino M N) : Combinatorics.Grid.IsNOmino P.area P.cellsZ2 :=
  Combinatorics.Grid.isNOmino_iff.mpr ⟨P.isPolyomino_cellsZ2, P.card_cellsZ2⟩

end GridPolyominoBridge

/-! ### 2. Padded Ferrers difference and the Dukes–Le Borgne bridge `\Phi = Diff ∘ \Psi` -/

section PolyominoBridge

/-- First padded Ferrers diagram $F_1' \in \mathrm{Ferrers}_{m + 1, n + 1}$ obtained from
$F_1 \in \mathrm{Ferrers}_{m, n}$ by inserting an empty row `0` at the bottom and adding one cell
to the top row (giving `m + 1` cells in row `n`). -/
def padFirstFerrers {m n : ℕ} [NeZero n] (F₁ : Ferrers m n) : Ferrers (m + 1) (n + 1) :=
  let base : Fin (n + 1) → ℕ := Fin.cons 0 F₁.1.row
  have hbase_mono : Monotone base := by
    intro a b
    refine Fin.cases (fun _ ↦ Nat.zero_le _) (fun a' ↦ Fin.cases ?_ ?_ b) a
    · exact fun hab ↦ False.elim (not_lt_of_ge hab (Fin.succ_pos a'))
    · exact fun _ hab ↦ F₁.1.monotone_row (Fin.succ_le_succ_iff.mp hab)
  have hbase_le : ∀ a : Fin (n + 1), base a ≤ m :=
    fun a ↦ Fin.cases (Nat.zero_le m) (fun a' ↦ F₁.row_le a') a
  ⟨⟨Function.update base (Fin.last n) (m + 1), fun a b hab ↦ by
      by_cases hb : b = Fin.last n
      · subst hb
        simp only [Function.update_self]
        by_cases ha : a = Fin.last n
        · subst ha
          simp
        · rw [Function.update_of_ne ha]
          exact (hbase_le a).trans (Nat.le_succ m)
      · have ha : a ≠ Fin.last n := fun h ↦ hb (le_antisymm (Fin.le_last b) (h ▸ hab))
        simp only [Function.update_of_ne ha, Function.update_of_ne hb]
        exact hbase_mono hab⟩,
   by
     rw [show (⟨n + 1 - 1, Nat.sub_lt (Nat.succ_pos n) Nat.one_pos⟩ : Fin (n + 1)) = Fin.last n
       from Fin.ext (by simp)]
     simp⟩

@[simp] theorem padFirstFerrers_row_last {m n : ℕ} [NeZero n] (F₁ : Ferrers m n) :
    (padFirstFerrers F₁).1.row (Fin.last n) = m + 1 := by simp [padFirstFerrers]

@[simp] theorem padFirstFerrers_row_zero {m n : ℕ} [NeZero n] (F₁ : Ferrers m n) :
    (padFirstFerrers F₁).1.row 0 = 0 := by
  have hne : (0 : Fin (n + 1)) ≠ Fin.last n := Fin.ne_of_val_ne (Nat.ne_of_lt (NeZero.pos n))
  simp only [padFirstFerrers]
  rw [Function.update_of_ne hne, Fin.cons_zero]

theorem padFirstFerrers_row_castSucc_succ {m n : ℕ} [NeZero n] (F₁ : Ferrers m n)
    (r : ℕ) (hr : r + 1 < n) :
    (padFirstFerrers F₁).1.row (⟨r + 1, hr⟩ : Fin n).castSucc =
      F₁.1.row ⟨r, Nat.lt_of_succ_lt hr⟩ := by
  have hne : (⟨r + 1, hr⟩ : Fin n).castSucc ≠ Fin.last n := Fin.castSucc_ne_last _
  have heq : (⟨r + 1, hr⟩ : Fin n).castSucc = (⟨r, Nat.lt_of_succ_lt hr⟩ : Fin n).succ :=
    Fin.ext rfl
  simp only [padFirstFerrers]
  rw [Function.update_of_ne hne, heq, Fin.cons_succ]

/-- Second padded Ferrers diagram $F_2' \in \mathrm{Ferrers}_{m + 1, n + 1}$ obtained by adding
one cell to each row of $F_2$ and appending one full row of `m + 1` cells at the top. -/
def padSecondFerrers {m n : ℕ} (F₂ : FerrersDiagram n) (hle : ∀ j : Fin n, F₂.row j ≤ m) :
    Ferrers (m + 1) (n + 1) :=
  ⟨⟨Fin.snoc (fun j : Fin n ↦ F₂.row j + 1) (m + 1), fun a b hab ↦ by
      rcases Fin.eq_castSucc_or_eq_last a with ⟨j₁, rfl⟩ | rfl
      · rcases Fin.eq_castSucc_or_eq_last b with ⟨j₂, rfl⟩ | rfl
        · simp only [Fin.snoc_castSucc]
          exact Nat.add_le_add_right (F₂.monotone_row (Fin.castSucc_le_castSucc_iff.mp hab)) 1
        · simp only [Fin.snoc_castSucc, Fin.snoc_last]
          exact Nat.add_le_add_right (hle j₁) 1
      · have hb : b = Fin.last n := le_antisymm (Fin.le_last b) hab
        subst hb
        exact le_rfl⟩,
   by
     rw [show (⟨n + 1 - 1, Nat.sub_lt (Nat.succ_pos n) Nat.one_pos⟩ : Fin (n + 1)) = Fin.last n
       from Fin.ext (by simp)]
     simp⟩

@[simp] theorem padSecondFerrers_row_castSucc {m n : ℕ} [NeZero n] (F₂ : Ferrers m n)
    (y : Fin n) : (padSecondFerrers F₂.1 F₂.row_le).1.row y.castSucc = F₂.1.row y + 1 := by
  simp [padSecondFerrers]

@[simp] theorem padSecondFerrers_row_last {m n : ℕ} [NeZero n] (F₂ : Ferrers m n) :
    (padSecondFerrers F₂.1 F₂.row_le).1.row (Fin.last n) = m + 1 := by simp [padSecondFerrers]

/-- Strong compatibility of `(F₁, F₂)` is preserved under padding to `(F₁', F₂')`. -/
theorem isStronglyCompatible_padFerrers {m n : ℕ} [NeZero n] {F₁ F₂ : Ferrers m n}
    (h : IsStronglyCompatible F₁.1 F₂.1) :
    IsStronglyCompatible (padFirstFerrers F₁).1 (padSecondFerrers F₂.1 F₂.row_le).1 := by
  rw [isStronglyCompatible_iff_forall_le] at h ⊢
  intro a
  rcases Fin.eq_castSucc_or_eq_last a with ⟨y, rfl⟩ | rfl
  · rw [padSecondFerrers_row_castSucc]
    rcases Nat.eq_zero_or_pos y.1 with hy0 | hy_pos
    · rw [show y.castSucc = 0 from Fin.ext hy0, padFirstFerrers_row_zero]
      exact Nat.zero_le _
    · have hr : (y.1 - 1) + 1 < n := (Nat.sub_add_cancel hy_pos).symm ▸ y.2
      rw [show y = ⟨(y.1 - 1) + 1, hr⟩ from Fin.ext (Nat.sub_add_cancel hy_pos).symm,
        padFirstFerrers_row_castSucc_succ]
      have h1 := F₁.1.monotone_row (show (⟨y.1 - 1, Nat.lt_of_succ_lt hr⟩ : Fin n) ≤
        ⟨(y.1 - 1) + 1, hr⟩ from Fin.mk_le_of_le_val (Nat.le_succ _))
      have h2 := h ⟨(y.1 - 1) + 1, hr⟩
      omega
  · simp

/-- Padded cell-set difference $\mathrm{Diff}(F_1, F_2) = F_2' \setminus F_1'$. -/
def diffFerrersCells {m n : ℕ} [NeZero n] (F₁ F₂ : Ferrers m n) : Finset (ℕ × ℕ) :=
  (padSecondFerrers F₂.1 F₂.row_le).1.cells \ (padFirstFerrers F₁).1.cells

theorem diffFerrersCells_def {m n : ℕ} [NeZero n] (F₁ F₂ : Ferrers m n) :
    diffFerrersCells F₁ F₂ =
      (padSecondFerrers F₂.1 F₂.row_le).1.cells \ (padFirstFerrers F₁).1.cells := rfl

/-- Every cell `(x, y) ∈ diffFerrersCells F₁ F₂` lies inside `[0, m + 1) × [0, n)`. -/
theorem mem_diffFerrersCells_bounds {m n : ℕ} [NeZero n] {F₁ F₂ : Ferrers m n} {p : ℕ × ℕ}
    (hp : p ∈ diffFerrersCells F₁ F₂) : p.1 < m + 1 ∧ p.2 < n := by
  rcases Finset.mem_sdiff.mp hp with ⟨hp₂, hp₁⟩
  rcases FerrersDiagram.mem_cells.mp hp₂ with ⟨hy1, hx2⟩
  refine ⟨hx2.trans_le ((padSecondFerrers F₂.1 F₂.row_le).row_le ⟨p.2, hy1⟩), ?_⟩
  by_contra hge
  have hy_eq : (⟨p.2, hy1⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by
    change p.2 = n
    omega)
  rw [hy_eq, padSecondFerrers_row_last] at hx2
  exact hp₁ (FerrersDiagram.mem_cells.mpr
    ⟨hy1, by
      rw [hy_eq, padFirstFerrers_row_last]
      exact hx2⟩)

/-- Every bottom-`n` row of `padFirstFerrers F₁` has at most `m` cells. -/
theorem padFirstFerrers_row_castSucc_le {m n : ℕ} [NeZero n] (F₁ : Ferrers m n) (y : Fin n) :
    (padFirstFerrers F₁).1.row y.castSucc ≤ m := by
  rcases Nat.eq_zero_or_pos y.1 with hy0 | hy_pos
  · rw [show y.castSucc = 0 from Fin.ext hy0, padFirstFerrers_row_zero]
    exact Nat.zero_le m
  · have hr : (y.1 - 1) + 1 < n := (Nat.sub_add_cancel hy_pos).symm ▸ y.2
    rw [show y = ⟨(y.1 - 1) + 1, hr⟩ from Fin.ext (Nat.sub_add_cancel hy_pos).symm,
      padFirstFerrers_row_castSucc_succ]
    exact F₁.row_le _

/-- Upper path of $\mathrm{Diff}(F_1, F_2)$, with North-step abscissas from `padFirstFerrers`. -/
def diffUpperPath {m n : ℕ} [NeZero n] (F₁ : Ferrers m n) : NEPath (m + 1) n :=
  NEPath.ofNorthAbscissas (fun y : Fin n ↦ (padFirstFerrers F₁).1.row y.castSucc)
    (fun _ _ hy ↦ (padFirstFerrers F₁).1.monotone_row (Fin.castSucc_le_castSucc_iff.mpr hy))
    (fun y ↦ (padFirstFerrers_row_castSucc_le F₁ y).trans (Nat.le_succ m))

@[simp] theorem diffUpperPath_northAbscissas {m n : ℕ} [NeZero n] (F₁ : Ferrers m n) (y : Fin n) :
    (diffUpperPath F₁).northAbscissas y = (padFirstFerrers F₁).1.row y.castSucc :=
  congrFun (NEPath.northAbscissas_ofNorthAbscissas _ _ _) y

/-- Lower path of $\mathrm{Diff}(F_1, F_2)$, with North-step abscissas from `padSecondFerrers`. -/
def diffLowerPath {m n : ℕ} [NeZero n] (F₂ : Ferrers m n) : NEPath (m + 1) n :=
  NEPath.ofNorthAbscissas (fun y : Fin n ↦ (padSecondFerrers F₂.1 F₂.row_le).1.row y.castSucc)
    (fun _ _ hy ↦ (padSecondFerrers F₂.1 F₂.row_le).1.monotone_row
      (Fin.castSucc_le_castSucc_iff.mpr hy))
    (fun y ↦ (padSecondFerrers F₂.1 F₂.row_le).row_le y.castSucc)

@[simp] theorem diffLowerPath_northAbscissas {m n : ℕ} [NeZero n] (F₂ : Ferrers m n) (y : Fin n) :
    (diffLowerPath F₂).northAbscissas y = (padSecondFerrers F₂.1 F₂.row_le).1.row y.castSucc :=
  congrFun (NEPath.northAbscissas_ofNorthAbscissas _ _ _) y

/-- Construct $\mathrm{Diff}(F_1, F_2) \in \mathrm{ParaPoly}_{m + 1, n}$ from a strongly
compatible pair `(F₁, F₂) : Ferrers m n × Ferrers m n`. -/
def diffFerrersToPolyomino {m n : ℕ} [NeZero n]
    (P : {Q : Ferrers m n × Ferrers m n // IsStronglyCompatible Q.1.1 Q.2.1}) :
    ParallelogramPolyomino (m + 1) n where
  upper := diffUpperPath P.1.1
  lower := diffLowerPath P.1.2
  strict_above := by
    rw [strict_above_iff_boundary_and_sep]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h0 : 0 < (diffUpperPath P.1.1).eastHeights ⟨0, Nat.succ_pos m⟩ := by
        rw [(diffUpperPath P.1.1).lt_eastHeights_iff_northAbscissas_le ⟨0, Nat.succ_pos m⟩
          ⟨0, NeZero.pos n⟩, diffUpperPath_northAbscissas]
        change (padFirstFerrers P.1.1).1.row 0 ≤ 0
        rw [padFirstFerrers_row_zero]
      omega
    · let x_last : Fin (m + 1) := ⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) Nat.one_pos⟩
      let y_last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
      have hle_n := (diffUpperPath P.1.1).eastHeights_monotone_and_le.2 x_last
      have hgt : y_last.1 < (diffUpperPath P.1.1).eastHeights x_last := by
        rw [(diffUpperPath P.1.1).lt_eastHeights_iff_northAbscissas_le x_last y_last,
          diffUpperPath_northAbscissas]
        simpa [x_last] using padFirstFerrers_row_castSucc_le P.1.1 y_last
      have hn : 0 < n := NeZero.pos n
      change (diffUpperPath P.1.1).eastHeights x_last = n
      change n - 1 < _ at hgt
      omega
    · rw [diffLowerPath_northAbscissas, padSecondFerrers_row_castSucc]
      omega
    · rw [diffLowerPath_northAbscissas, padSecondFerrers_row_castSucc, P.1.2.row_last]
    · intro r hr
      rw [diffUpperPath_northAbscissas, diffLowerPath_northAbscissas,
        padFirstFerrers_row_castSucc_succ, padSecondFerrers_row_castSucc]
      have := (isStronglyCompatible_iff_forall_le P.1.1.1 P.1.2.1).mp P.2
        ⟨r, Nat.lt_of_succ_lt hr⟩
      omega

/-- **Geometric cell-set agreement**: the grid cells of `diffFerrersToPolyomino P` coincide with
the padded Ferrers cell-set difference `diffFerrersCells P.1.1 P.1.2 = F_2' \ F_1'`. -/
theorem cells_diffFerrersToPolyomino_eq_diffFerrersCells {m n : ℕ} [NeZero n]
    (P : {Q : Ferrers m n × Ferrers m n // IsStronglyCompatible Q.1.1 Q.2.1}) :
    (diffFerrersToPolyomino P).cells.map
        ⟨fun c : Fin (m + 1) × Fin n ↦ (c.1.1, c.2.1),
          fun _ _ h ↦ Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2)⟩ =
      diffFerrersCells P.1.1 P.1.2 := by
  set poly := diffFerrersToPolyomino P
  have hup_eq : poly.upper = diffUpperPath P.1.1 := rfl
  have hlow_eq : poly.lower = diffLowerPath P.1.2 := rfl
  ext ⟨x, y⟩
  simp only [Finset.mem_map, ParallelogramPolyomino.mem_cells, Prod.exists]
  constructor
  · rintro ⟨cx, cy, ⟨hlow, hup⟩, hxy⟩
    rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
    have hgal_u := (poly.upper.lt_eastHeights_iff_northAbscissas_le cx cy).mp hup
    have hgal_l : ¬ (poly.lower.northAbscissas cy ≤ cx.1) := fun hl ↦
      not_lt_of_ge hlow ((poly.lower.lt_eastHeights_iff_northAbscissas_le cx cy).mpr hl)
    rw [hup_eq, diffUpperPath_northAbscissas] at hgal_u
    rw [hlow_eq, diffLowerPath_northAbscissas] at hgal_l
    rw [diffFerrersCells_def, Finset.mem_sdiff, FerrersDiagram.mem_cells,
      FerrersDiagram.mem_cells]
    refine ⟨⟨cy.castSucc.2, ?_⟩, fun ⟨hy1, hx1⟩ ↦ ?_⟩
    · dsimp only
      rw [show (⟨cy.1, cy.castSucc.2⟩ : Fin (n + 1)) = cy.castSucc from Fin.ext rfl]
      omega
    · dsimp only at hx1
      rw [show (⟨cy.1, hy1⟩ : Fin (n + 1)) = cy.castSucc from Fin.ext rfl] at hx1
      omega
  · intro hp
    obtain ⟨hx, hy⟩ := mem_diffFerrersCells_bounds hp
    let cx : Fin (m + 1) := ⟨x, hx⟩
    let cy : Fin n := ⟨y, hy⟩
    refine ⟨cx, cy, ?_, rfl⟩
    rcases Finset.mem_sdiff.mp hp with ⟨hp₂, hp₁⟩
    rcases FerrersDiagram.mem_cells.mp hp₂ with ⟨hy₂, hx₂⟩
    rw [show (⟨y, hy₂⟩ : Fin (n + 1)) = cy.castSucc from Fin.ext rfl] at hx₂
    have hx₁ : (padFirstFerrers P.1.1).1.row cy.castSucc ≤ x := by
      by_contra hlt
      push Not at hlt
      exact hp₁ (FerrersDiagram.mem_cells.mpr ⟨cy.castSucc.2, hlt⟩)
    refine ⟨?_, (poly.upper.lt_eastHeights_iff_northAbscissas_le cx cy).mpr
      (by
        rw [hup_eq, diffUpperPath_northAbscissas]
        exact hx₁)⟩
    by_contra hgt
    push Not at hgt
    have hna := (poly.lower.lt_eastHeights_iff_northAbscissas_le cx cy).mp hgt
    rw [hlow_eq, diffLowerPath_northAbscissas] at hna
    dsimp only [cx] at hna
    omega

/-- The $\mathbb{Z}^2$ embedding of `diffFerrersCells P.1.1 P.1.2` for any strongly compatible
pair `P` is a connected grid polyomino (`Combinatorics.Grid.IsPolyomino`). -/
theorem isPolyomino_diffFerrersCellsZ2 {m n : ℕ} [NeZero n]
    (P : {Q : Ferrers m n × Ferrers m n // IsStronglyCompatible Q.1.1 Q.2.1}) :
    Combinatorics.Grid.IsPolyomino ((diffFerrersCells P.1.1 P.1.2).map
      ⟨fun p : ℕ × ℕ ↦ ((p.1 : ℤ), (p.2 : ℤ)),
       fun _ _ h ↦ Prod.ext (Int.ofNat.inj (Prod.mk.inj h).1)
         (Int.ofNat.inj (Prod.mk.inj h).2)⟩) := by
  have heq : (diffFerrersCells P.1.1 P.1.2).map ⟨fun p : ℕ × ℕ ↦ ((p.1 : ℤ), (p.2 : ℤ)),
      fun _ _ h ↦ Prod.ext (Int.ofNat.inj (Prod.mk.inj h).1)
        (Int.ofNat.inj (Prod.mk.inj h).2)⟩ = (diffFerrersToPolyomino P).cellsZ2 := by
    rw [← cells_diffFerrersToPolyomino_eq_diffFerrersCells P, Finset.map_map,
      ParallelogramPolyomino.cellsZ2_def]
    rfl
  rw [heq]
  exact (diffFerrersToPolyomino P).isPolyomino_cellsZ2

private theorem nePath_eq_of_northAbscissas_eq {M N : ℕ} {P₁ P₂ : NEPath M N}
    (h : P₁.northAbscissas = P₂.northAbscissas) : P₁ = P₂ := by
  have hcongr : ∀ (a₁ a₂ : Fin N → ℕ) (hm₁ : Monotone a₁) (hl₁ : ∀ y, a₁ y ≤ M)
      (hm₂ : Monotone a₂) (hl₂ : ∀ y, a₂ y ≤ M),
      a₁ = a₂ → NEPath.ofNorthAbscissas a₁ hm₁ hl₁ = NEPath.ofNorthAbscissas a₂ hm₂ hl₂ := by
    rintro _ _ _ _ _ _ rfl
    rfl
  rw [← P₁.ofNorthAbscissas_northAbscissas, ← P₂.ofNorthAbscissas_northAbscissas]
  exact hcongr _ _ _ _ _ _ h

/-- **Factorisation $\Phi = \mathrm{Diff} \circ \Psi$**: for every sorted deterministically
recurrent configuration $c \in \mathrm{DetSortedRec}_{m, n}$,
`dukesLeBorgneEquiv m n c = diffFerrersToPolyomino (detSortedRecFerrersEquiv m n c)`. -/
theorem dukesLeBorgneEquiv_eq_diffFerrers_comp {m n : ℕ} [NeZero n] (c : DetSortedRec m n) :
    dukesLeBorgneEquiv m n c = diffFerrersToPolyomino (detSortedRecFerrersEquiv m n c) := by
  let lhs := dukesLeBorgneEquiv m n c
  let rhs := diffFerrersToPolyomino (detSortedRecFerrersEquiv m n c)
  have hlhs_up : lhs.upper = dukesUpperPath c.1.1.top c.isSorted.1 c.1.top_lt := rfl
  have hlhs_low : lhs.lower = dukesLowerPath c.1.1.bot c.isSorted.2 c.1.bot_lt := rfl
  have hrhs_up : rhs.upper = diffUpperPath (detSortedRecFerrersEquiv m n c).1.1 := rfl
  have hrhs_low : rhs.lower = diffLowerPath (detSortedRecFerrersEquiv m n c).1.2 := rfl
  have hup_eq : lhs.upper = rhs.upper := by
    refine nePath_eq_of_northAbscissas_eq (funext fun y ↦ ?_)
    rw [hrhs_up, diffUpperPath_northAbscissas]
    rcases Nat.eq_zero_or_pos y.1 with hy0 | hy_pos
    · rw [show y.castSucc = 0 from Fin.ext hy0, padFirstFerrers_row_zero,
        show y = ⟨0, NeZero.pos n⟩ from Fin.ext hy0]
      have hlt0 : 0 < lhs.upper.eastHeights ⟨0, Nat.succ_pos m⟩ := by
        rw [hlhs_up]
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · rw [show (⟨0, Nat.succ_pos 0⟩ : Fin 1) = Fin.last 0 from rfl,
            dukesUpperPath_eastHeights_last]
          exact NeZero.pos n
        · rw [show (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = (⟨0, hm⟩ : Fin m).castSucc from rfl,
            dukesUpperPath_eastHeights_castSucc]
          omega
      exact Nat.le_zero.mp ((lhs.upper.lt_eastHeights_iff_northAbscissas_le ⟨0, Nat.succ_pos m⟩
        ⟨0, NeZero.pos n⟩).mp hlt0)
    · let r := y.1 - 1
      have hr : r + 1 < n := (Nat.sub_add_cancel hy_pos).symm ▸ y.2
      rw [show y = ⟨r + 1, hr⟩ from Fin.ext (Nat.sub_add_cancel hy_pos).symm,
        padFirstFerrers_row_castSucc_succ, detSortedRecFerrersEquiv_fst_row]
      have hfilt1 : (Finset.univ.filter fun x : Fin (m + 1) ↦ lhs.upper.eastHeights x ≤ r + 1) =
          Finset.univ.filter (fun x : Fin (m + 1) ↦
            x.1 < lhs.upper.northAbscissas ⟨r + 1, hr⟩) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hgal := lhs.upper.lt_eastHeights_iff_northAbscissas_le x ⟨r + 1, hr⟩
        dsimp only at hgal
        omega
      have hcard1 : (Finset.univ.filter fun x : Fin (m + 1) ↦
          lhs.upper.eastHeights x ≤ r + 1).card = lhs.upper.northAbscissas ⟨r + 1, hr⟩ := by
        rw [hfilt1, card_fin_filter_lt (lhs.upper.northAbscissas_monotone_and_le.2 ⟨r + 1, hr⟩)]
      rw [← hcard1, hlhs_up]
      have hmap : (Finset.univ.filter fun i : Fin m ↦ c.1.1.top i < r + 1).map Fin.castSuccEmb =
          Finset.univ.filter (fun x : Fin (m + 1) ↦
            (dukesUpperPath c.1.1.top c.isSorted.1 c.1.top_lt).eastHeights x ≤ r + 1) := by
        ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.coe_castSuccEmb]
        rcases Fin.eq_castSucc_or_eq_last x with ⟨i, rfl⟩ | rfl
        · simp only [Fin.castSucc_inj, exists_eq_right, dukesUpperPath_eastHeights_castSucc]
          omega
        · simp only [dukesUpperPath_eastHeights_last]
          exact ⟨fun ⟨i, _, hlast⟩ ↦ False.elim (Fin.castSucc_ne_last i hlast), fun _ ↦ by omega⟩
      rw [← hmap, Finset.card_map, thresholdCount_apply]
  have hlow_eq : lhs.lower = rhs.lower := nePath_eq_of_northAbscissas_eq (funext fun y ↦ by
    rw [hrhs_low, diffLowerPath_northAbscissas, padSecondFerrers_row_castSucc,
      detSortedRecFerrersEquiv_snd_row, hlhs_low, dukesLowerPath_northAbscissas, add_comm])
  ext t
  · exact congrFun (congrArg NEPath.steps hup_eq) t
  · exact congrFun (congrArg NEPath.steps hlow_eq) t

/-- Functional composition form of $\Phi = \mathrm{Diff} \circ \Psi$. -/
theorem dukesLeBorgneEquiv_coe_eq_diffFerrers_comp (m n : ℕ) [NeZero n] :
    (dukesLeBorgneEquiv m n : DetSortedRec m n → ParallelogramPolyomino (m + 1) n) =
      diffFerrersToPolyomino ∘ detSortedRecFerrersEquiv m n :=
  funext dukesLeBorgneEquiv_eq_diffFerrers_comp

/-- Bundled equivalence $\mathrm{Diff} : \{(F_1, F_2) \in \mathrm{Ferrers}_{m, n}^2 \mid
\mathrm{IsStronglyCompatible}\ F_1\ F_2\} \simeq \mathrm{ParaPoly}_{m + 1, n}$. -/
def diffFerrersEquiv (m n : ℕ) [NeZero n] :
    {Q : Ferrers m n × Ferrers m n // IsStronglyCompatible Q.1.1 Q.2.1} ≃
      ParallelogramPolyomino (m + 1) n where
  toFun := diffFerrersToPolyomino
  invFun P := detSortedRecFerrersEquiv m n ((dukesLeBorgneEquiv m n).symm P)
  left_inv Q := by
    have h := dukesLeBorgneEquiv_eq_diffFerrers_comp ((detSortedRecFerrersEquiv m n).symm Q)
    rw [(detSortedRecFerrersEquiv m n).apply_symm_apply] at h
    change detSortedRecFerrersEquiv m n
      ((dukesLeBorgneEquiv m n).symm (diffFerrersToPolyomino Q)) = Q
    rw [← h, (dukesLeBorgneEquiv m n).symm_apply_apply,
      (detSortedRecFerrersEquiv m n).apply_symm_apply]
  right_inv P := by
    change diffFerrersToPolyomino
      (detSortedRecFerrersEquiv m n ((dukesLeBorgneEquiv m n).symm P)) = P
    rw [← dukesLeBorgneEquiv_eq_diffFerrers_comp, (dukesLeBorgneEquiv m n).apply_symm_apply]

/-- Concrete padded Ferrers difference verification on $F_1 = F(1, 1, 3)$ and $F_2 = F(2, 2, 3)$:
$F_1' = F(0, 1, 1, 4)$, $F_2' = F(3, 3, 4, 4)$, $|F_2' \setminus F_1'| = 8$, and
$\Phi(0, 2, 2; 2, 2, 3) = \mathrm{Diff}(\Psi(0, 2, 2; 2, 2, 3))$. -/
theorem ex47_diffFerrers_properties :
    let P := detSortedRecFerrersEquiv 3 3 ex45DetSortedRec
    (padFirstFerrers P.1.1).1.row = ![0, 1, 1, 4] ∧
    (padSecondFerrers P.1.2.1 P.1.2.row_le).1.row = ![3, 3, 4, 4] ∧
    (diffFerrersCells P.1.1 P.1.2).card = 8 ∧
    dukesLeBorgneEquiv 3 3 ex45DetSortedRec = diffFerrersToPolyomino P := by
  rcases ex45_properties with ⟨hF₁, hF₂, -, -, -, hlev⟩
  set P := detSortedRecFerrersEquiv 3 3 ex45DetSortedRec
  have hp₁ : (padFirstFerrers P.1.1).1.row = ![0, 1, 1, 4] := by
    funext a
    fin_cases a
    · exact padFirstFerrers_row_zero P.1.1
    · exact (padFirstFerrers_row_castSucc_succ P.1.1 0 (by decide)).trans (congrFun hF₁ 0)
    · exact (padFirstFerrers_row_castSucc_succ P.1.1 1 (by decide)).trans (congrFun hF₁ 1)
    · exact padFirstFerrers_row_last P.1.1
  have hp₂ : (padSecondFerrers P.1.2.1 P.1.2.row_le).1.row = ![3, 3, 4, 4] := by
    funext a
    fin_cases a
    · exact (padSecondFerrers_row_castSucc P.1.2 0).trans (by
        rw [congrFun hF₂ 0]
        decide)
    · exact (padSecondFerrers_row_castSucc P.1.2 1).trans (by
        rw [congrFun hF₂ 1]
        decide)
    · exact (padSecondFerrers_row_castSucc P.1.2 2).trans (by
        rw [congrFun hF₂ 2]
        decide)
    · exact padSecondFerrers_row_last P.1.2
  have hcard : (diffFerrersCells P.1.1 P.1.2).card = 8 := by
    rw [← cells_diffFerrersToPolyomino_eq_diffFerrersCells P, Finset.card_map,
      ← ParallelogramPolyomino.area_def, ← dukesLeBorgneEquiv_eq_diffFerrers_comp]
    have := level_eq_area_dukesLeBorgneEquiv ex45DetSortedRec
    omega
  exact ⟨hp₁, hp₂, hcard, dukesLeBorgneEquiv_eq_diffFerrers_comp ex45DetSortedRec⟩

/-- Universal cell-set witness for the row-count subscript of `padSecondFerrers`: for every
`m : ℕ`, `n ≥ 1`, `F₂ : Ferrers m n`, and `G : Ferrers (m + 1) n`, `G.1.cells` never equals
`(padSecondFerrers F₂.1 F₂.row_le).1.cells` because `(0, n)` belongs to row `n` of the latter
(`n + 1` rows) whereas every cell of `G` has row coordinate `< n`. -/
theorem cells_ne_padSecondFerrers_of_ferrers {m n : ℕ} [NeZero n]
    (F₂ : Ferrers m n) (G : Ferrers (m + 1) n) :
    G.1.cells ≠ (padSecondFerrers F₂.1 F₂.row_le).1.cells := by
  intro heq
  have hmem : (0, n) ∈ (padSecondFerrers F₂.1 F₂.row_le).1.cells := by
    rw [FerrersDiagram.mem_cells]
    refine ⟨Nat.lt_succ_self n, ?_⟩
    dsimp only
    rw [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from Fin.ext rfl,
      padSecondFerrers_row_last]
    exact Nat.succ_pos m
  rw [← heq, FerrersDiagram.mem_cells] at hmem
  rcases hmem with ⟨hlt, -⟩
  exact lt_irrefl n hlt

/-- On $c = (0, 2, 2; 2, 2, 3) \in \mathrm{DetSortedRec}_{3, 3}$, the second padded diagram
$F_2' = F(3, 3, 4, 4) \in \mathrm{Ferrers}_{4, 4}$ has area `14`. -/
theorem padSecond_ex45_area :
    (padSecondFerrers (detSortedRecFerrersEquiv 3 3 ex45DetSortedRec).1.2.1
      (detSortedRecFerrersEquiv 3 3 ex45DetSortedRec).1.2.row_le).1.area = 14 := by
  rw [FerrersDiagram.area_def, ex47_diffFerrers_properties.2.1]
  decide

/-- No diagram in $\mathrm{Ferrers}_{4, 3}$ has area equal to $F_2' = F(3, 3, 4, 4)$, confirming
$F_2' \in \mathrm{Ferrers}_{m + 1, n + 1}$ rather than $\mathrm{Ferrers}_{m + 1, n}$. -/
theorem not_exists_ferrers_four_three_area_eq_padSecond_ex45 :
    ¬ ∃ G : Ferrers 4 3, G.1.area =
      (padSecondFerrers (detSortedRecFerrersEquiv 3 3 ex45DetSortedRec).1.2.1
        (detSortedRecFerrersEquiv 3 3 ex45DetSortedRec).1.2.row_le).1.area := by
  rintro ⟨G, hG⟩
  have := G.area_le
  rw [padSecond_ex45_area] at hG
  omega

end PolyominoBridge

end Papers.arxiv_2409_11811
