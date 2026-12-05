module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew C. Brady, "New Strongly Regular
   Graphs Found via Local Search for Partial Difference Sets", arXiv:2406.09550 (v2),
   https://arxiv.org/abs/2406.09550 (DOI: https://doi.org/10.37236/13296). Dedicated to the
   public domain (2024) under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Combinatorics.DifferenceSet.Defs
public import Papers.arxiv_2406_09550.Grid2D
public import Papers.arxiv_2406_09550.PcgsOrder

/-!
# 2D-Bucketed Regular Partial Difference Set Certificate Checker

This module provides the kernel-decidable 2D coordinate-grid certificate checker for regular
partial difference sets (`Finset.IsRegularMulPDS`) in finite groups used in the formalization of
Andrew C. Brady, *New Strongly Regular Graphs Found via Local Search for Partial Difference Sets*
(`arXiv:2406.09550v2`), in Lean with standard Lean axioms:

1. **Grid comparison and certificate checker (`checkSubRow2D`, `checkSubGrid2D`, `checkDiffRow2D`,
   `checkDiffGrid2D`, `checkCoordRegularPDS`)**:
   Verifies bijection length, coordinate duplicate-freeness, exclusion of the identity element,
   inverse closure via entrywise support containment, and regular `(ℓ, μ)` difference
   multiplicities in linear grid pass time.
2. **Soundness bridge and concrete witnesses (`isRegularMulPDS_of_checkCoordRegularPDS`,
   `isRegularMulPDS_paleyFive_of_checkCoordRegularPDS`,
   `checkCoordRegularPDS_zmod_five_one_two_eq_false`)**:
   Transports a positive `checkCoordRegularPDS` output across an equivalence `e : C ≃ G` to a
   certified `Finset.IsRegularMulPDS` proof in `G`, illustrated positively and negatively on
   `Multiplicative (ZMod 5)`.

## Main declarations

- `checkSubRow2D`, `checkSubGrid2D`, `checkDiffRow2D`, `checkDiffGrid2D`,
  `checkCoordRegularPDS`, `checkCoordRegularPDS_def`.
- `isRegularMulPDS_of_checkCoordRegularPDS`,
  `isRegularMulPDS_paleyFive_of_checkCoordRegularPDS`,
  `checkCoordRegularPDS_zmod_five_one_two_eq_false`.

## Source correspondence

- `SRG_paper_tex.tex` (`arXiv:2406.09550v2`):
  - Section `\label{M}` (group-ring partial difference set characterization and GAP `SmallGrp`
    multiplication tables): `checkCoordRegularPDS`, `isRegularMulPDS_of_checkCoordRegularPDS`.
-/

@[expose] public section

namespace Papers.arxiv_2406_09550

open Finset

/-! ### Full kernel-decidable `Finset.IsRegularMulPDS` certificate checker -/

/-- Checks entrywise support containment `a > 0 → b > 0` between two 1D `ℕ` rows. -/
def checkSubRow2D : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: as, b :: bs => ((a == 0) || decide (0 < b)) && checkSubRow2D as bs
  | _, _ => false

/-- Checks entrywise support containment `a > 0 → b > 0` between two 2D `ℕ` grids. -/
def checkSubGrid2D : List (List ℕ) → List (List ℕ) → Bool
  | [], [] => true
  | r₁ :: rs₁, r₂ :: rs₂ => checkSubRow2D r₁ r₂ && checkSubGrid2D rs₁ rs₂
  | _, _ => false

/-- Checks row `r` of a 2D difference-multiplicity grid `gr` against row `r` of the subset-count
grid `mr`, skipping the identity coordinate `(rOne, cOne)`. -/
def checkDiffRow2D (r rOne cOne ℓ μ c : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | v :: vs, m :: ms =>
      (((r == rOne) && (c == cOne)) || (v == if 0 < m then ℓ else μ)) &&
        checkDiffRow2D r rOne cOne ℓ μ (c + 1) vs ms
  | _, _ => false

/-- Checks all rows of a 2D difference-multiplicity grid `grid` against the subset-count grid
`countS`, skipping the identity coordinate `(rOne, cOne)`. -/
def checkDiffGrid2D (rOne cOne ℓ μ r : ℕ) : List (List ℕ) → List (List ℕ) → Bool
  | [], [] => true
  | gr :: grs, mr :: mrs =>
      checkDiffRow2D r rOne cOne ℓ μ 0 gr mr &&
        checkDiffGrid2D rOne cOne ℓ μ (r + 1) grs mrs
  | _, _ => false

/-- Kernel-computable 2D-bucketed certificate checker for a regular `(rows * cols, S.length, ℓ, μ)`
partial difference set in coordinate representation. -/
def checkCoordRegularPDS {C : Type*} (rows cols : ℕ) (row : C → Fin rows) (col : C → Fin cols)
    (oneC : C) (mulC : C → C → C) (invC : C → C) (allC S : List C) (ℓ μ : ℕ) : Bool :=
  let countS := countGrid2D rows cols row col S
  let countInvS := countGrid2D rows cols row col (S.map invC)
  let grid := diffGrid2D rows cols row col mulC invC S
  checkLengthEq allC (rows * cols) &&
    checkNodup2D rows cols row col allC &&
    checkNodupGrid2D countS &&
    (lookupGrid2D countS (row oneC).1 (col oneC).1 == 0) &&
    checkSubGrid2D countInvS countS &&
    checkDiffGrid2D (row oneC).1 (col oneC).1 ℓ μ 0 grid countS

lemma checkCoordRegularPDS_def {C : Type*} (rows cols : ℕ) (row : C → Fin rows)
    (col : C → Fin cols) (oneC : C) (mulC : C → C → C) (invC : C → C) (allC S : List C)
    (ℓ μ : ℕ) :
    checkCoordRegularPDS rows cols row col oneC mulC invC allC S ℓ μ =
      (let countS := countGrid2D rows cols row col S
      let countInvS := countGrid2D rows cols row col (S.map invC)
      let grid := diffGrid2D rows cols row col mulC invC S
      checkLengthEq allC (rows * cols) &&
        checkNodup2D rows cols row col allC &&
        checkNodupGrid2D countS &&
        (lookupGrid2D countS (row oneC).1 (col oneC).1 == 0) &&
        checkSubGrid2D countInvS countS &&
        checkDiffGrid2D (row oneC).1 (col oneC).1 ℓ μ 0 grid countS) := rfl

private lemma list_getD_eq_getElem {α : Type*} (L : List α) (d : α) {i : ℕ} (hi : i < L.length) :
    L.getD i d = L[i] := by
  simp [List.getD, List.getElem?_eq_getElem hi]

private lemma checkSubRow2D_imp {r₁ r₂ : List ℕ} {cols : ℕ}
    (h₁ : r₁.length = cols) (h₂ : r₂.length = cols)
    (hsub : checkSubRow2D r₁ r₂ = true) {c : ℕ} (hc : c < cols)
    (hpos : 0 < r₁[c]'(h₁ ▸ hc)) : 0 < r₂[c]'(h₂ ▸ hc) := by
  induction r₁ generalizing r₂ cols c with
  | nil => subst h₁; simp at hc
  | cons a as ih =>
    cases r₂ with
    | nil => subst h₂; simp at h₁
    | cons b bs =>
      cases cols with
      | zero => simp at h₁
      | succ cols' =>
        simp only [checkSubRow2D, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
          decide_eq_true_eq] at hsub
        cases c with
        | zero =>
          rcases hsub.1 with rfl | hb
          · simp at hpos
          · exact hb
        | succ c' =>
          exact ih (Nat.succ.inj h₁) (Nat.succ.inj h₂) hsub.2 (Nat.lt_of_succ_lt_succ hc) hpos

private lemma checkSubGrid2D_imp {rows cols : ℕ} {g₁ g₂ : List (List ℕ)}
    (hg₁ : IsGridShape rows cols g₁) (hg₂ : IsGridShape rows cols g₂)
    (hsub : checkSubGrid2D g₁ g₂ = true) {r c : ℕ} (hr : r < rows) (hc : c < cols)
    (hpos : 0 < lookupGrid2D g₁ r c) : 0 < lookupGrid2D g₂ r c := by
  induction g₁ generalizing g₂ rows r with
  | nil =>
    have := isGridShape_nil_eq_zero hg₁
    omega
  | cons r₁ rs₁ ih =>
    cases rows with
    | zero => omega
    | succ rows' =>
      cases g₂ with
      | nil => have := isGridShape_nil_eq_zero hg₂; omega
      | cons r₂ rs₂ =>
        obtain ⟨hr₁, hrs₁⟩ := isGridShape_cons_iff.mp hg₁
        obtain ⟨hr₂, hrs₂⟩ := isGridShape_cons_iff.mp hg₂
        simp only [checkSubGrid2D, Bool.and_eq_true] at hsub
        cases r with
        | zero =>
          rw [lookupGrid2D_def, List.getD_cons_zero, list_getD_eq_getElem r₁ 0 (hr₁ ▸ hc)] at hpos
          rw [lookupGrid2D_def, List.getD_cons_zero, list_getD_eq_getElem r₂ 0 (hr₂ ▸ hc)]
          exact checkSubRow2D_imp hr₁ hr₂ hsub.1 hc hpos
        | succ r' =>
          exact ih hrs₁ hrs₂ hsub.2 (Nat.lt_of_succ_lt_succ hr) hpos

private lemma checkDiffRow2D_imp {gr mr : List ℕ} {cols r rOne cOne ℓ μ c : ℕ}
    (hgr : gr.length = cols) (hmr : mr.length = cols)
    (hrow : checkDiffRow2D r rOne cOne ℓ μ c gr mr = true) {j : ℕ} (hj : j < cols) :
    (r = rOne ∧ c + j = cOne) ∨
      gr[j]'(hgr ▸ hj) = (if 0 < mr[j]'(hmr ▸ hj) then ℓ else μ) := by
  induction gr generalizing mr cols c j with
  | nil => subst hgr; simp at hj
  | cons v vs ih =>
    cases mr with
    | nil => subst hmr; simp at hgr
    | cons m ms =>
      cases cols with
      | zero => simp at hgr
      | succ cols' =>
        simp only [checkDiffRow2D, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hrow
        cases j with
        | zero =>
          rw [Nat.add_zero]
          exact hrow.1
        | succ j' =>
          have hstep := ih (Nat.succ.inj hgr) (Nat.succ.inj hmr) hrow.2
            (Nat.lt_of_succ_lt_succ hj)
          rwa [Nat.add_right_comm c 1 j'] at hstep

private lemma checkDiffGrid2D_imp {rows cols rOne cOne ℓ μ r : ℕ} {grid countS : List (List ℕ)}
    (hgrid : IsGridShape rows cols grid) (hcnt : IsGridShape rows cols countS)
    (hdiff : checkDiffGrid2D rOne cOne ℓ μ r grid countS = true)
    {i j : ℕ} (hi : i < rows) (hj : j < cols) :
    (r + i = rOne ∧ j = cOne) ∨
      lookupGrid2D grid i j = (if 0 < lookupGrid2D countS i j then ℓ else μ) := by
  induction grid generalizing countS rows r i with
  | nil =>
    have := isGridShape_nil_eq_zero hgrid
    omega
  | cons gr grs ih =>
    cases rows with
    | zero => omega
    | succ rows' =>
      cases countS with
      | nil => have := isGridShape_nil_eq_zero hcnt; omega
      | cons mr mrs =>
        obtain ⟨hgr, hgrs⟩ := isGridShape_cons_iff.mp hgrid
        obtain ⟨hmr, hmrs⟩ := isGridShape_cons_iff.mp hcnt
        simp only [checkDiffGrid2D, Bool.and_eq_true] at hdiff
        cases i with
        | zero =>
          rw [Nat.add_zero]
          have hcell := checkDiffRow2D_imp hgr hmr hdiff.1 hj
          rw [zero_add] at hcell
          rw [lookupGrid2D_def, lookupGrid2D_def, List.getD_cons_zero, List.getD_cons_zero,
            list_getD_eq_getElem gr 0 (hgr ▸ hj), list_getD_eq_getElem mr 0 (hmr ▸ hj)]
          exact hcell
        | succ i' =>
          have hstep := ih hgrs hmrs hdiff.2 (Nat.lt_of_succ_lt_succ hi)
          rwa [Nat.add_right_comm r 1 i'] at hstep

private lemma mulDiffCount_map_equiv_eq_card_filter {G C : Type*} [Group G] [DecidableEq G]
    [DecidableEq C] (e : C ≃ G) (mulC : C → C → C) (invC : C → C)
    (hmul : ∀ x y : C, e (mulC x y) = e x * e y) (hinv : ∀ x : C, e (invC x) = (e x)⁻¹)
    (A : Finset C) (g : G) :
    mulDiffCount (A.map e.toEmbedding) (A.map e.toEmbedding) g =
      #((A ×ˢ A).filter fun p ↦ mulC p.1 (invC p.2) = e.symm g) := by
  rw [mulDiffCount_def]
  refine Finset.card_bij (fun p _ ↦ (e.symm p.1, e.symm p.2)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rw [mem_filter, mem_product] at hp ⊢
    rcases mem_map.mp hp.1.1 with ⟨x, hx, rfl⟩
    rcases mem_map.mp hp.1.2 with ⟨y, hy, rfl⟩
    simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    refine ⟨⟨hx, hy⟩, e.injective ?_⟩
    rw [hmul, hinv, Equiv.apply_symm_apply]
    exact hp.2
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    injection h with h1 h2
    exact Prod.ext (e.symm.injective h1) (e.symm.injective h2)
  · rintro ⟨x, y⟩ hp
    rw [mem_filter, mem_product] at hp
    refine ⟨(e x, e y), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_map_of_mem e.toEmbedding hp.1.1, mem_map_of_mem e.toEmbedding hp.1.2⟩, ?_⟩, by simp⟩
    dsimp
    rw [← hinv, ← hmul, hp.2, Equiv.apply_symm_apply]

/-- Soundness bridge for 2D-bucketed regular partial difference set certification: if `e : C ≃ G`
transports `(oneC, mulC, invC)` to `(1, · * ·, ·⁻¹)`, `(row, col)` is jointly injective on `C`,
and `checkCoordRegularPDS rows cols row col oneC mulC invC allC S ℓ μ = true`, then
`S.toFinset.map e.toEmbedding` is a regular `(rows * cols, S.length, ℓ, μ)`-partial difference set
in `G`. -/
theorem isRegularMulPDS_of_checkCoordRegularPDS {G C : Type*} [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq C] (e : C ≃ G) (oneC : C)
    (mulC : C → C → C) (invC : C → C) (rows cols : ℕ) (row : C → Fin rows)
    (col : C → Fin cols) (allC S : List C) (ℓ μ : ℕ) (hone : e oneC = 1)
    (hmul : ∀ x y : C, e (mulC x y) = e x * e y) (hinv : ∀ x : C, e (invC x) = (e x)⁻¹)
    (hinj : ∀ x y : C, row x = row y → col x = col y → x = y)
    (hcheck : checkCoordRegularPDS rows cols row col oneC mulC invC allC S ℓ μ = true) :
    (S.toFinset.map e.toEmbedding).IsRegularMulPDS (rows * cols) S.length ℓ μ := by
  let _ : Fintype C := Fintype.ofEquiv G e.symm
  rw [checkCoordRegularPDS_def] at hcheck
  simp only [Bool.and_eq_true, beq_iff_eq, checkLengthEq_eq_true_iff] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨hall_len, hall_nd⟩, hS_nd_grid⟩, hone_zero⟩, hsub⟩, hdiff⟩
  have hS_nodup : S.Nodup := nodup_of_checkNodup2D hS_nd_grid
  have hcardC : Fintype.card C = rows * cols :=
    card_eq_mul_of_checkNodup2D hinj hall_len hall_nd
  have hcardG : Fintype.card G = rows * cols :=
    (Fintype.card_congr e.symm).trans hcardC
  let D : Finset G := S.toFinset.map e.toEmbedding
  have hcardD : #D = S.length := by
    rw [Finset.card_map, List.toFinset_card_of_nodup hS_nodup]
  have hmemD_iff : ∀ z : C, e z ∈ D ↔ z ∈ S := by
    intro z
    simp [D]
  have hone_notMem : (1 : G) ∉ D := by
    rw [← hone, hmemD_iff, ← pos_lookupGrid2D_countGrid2D_iff hinj S oneC, hone_zero]
    exact Nat.lt_irrefl 0
  have hinvClosed : D.IsInvClosed := by
    rw [isInvClosed_iff]
    intro d hd
    rcases mem_map.mp hd with ⟨x, hx, rfl⟩
    rw [List.mem_toFinset] at hx
    have hinv_mem_map : invC x ∈ S.map invC := List.mem_map_of_mem hx
    have hpos_inv : 0 < lookupGrid2D (countGrid2D rows cols row col (S.map invC))
        (row (invC x)).1 (col (invC x)).1 :=
      (pos_lookupGrid2D_countGrid2D_iff hinj (S.map invC) (invC x)).mpr hinv_mem_map
    have hpos_S : 0 < lookupGrid2D (countGrid2D rows cols row col S)
        (row (invC x)).1 (col (invC x)).1 :=
      checkSubGrid2D_imp (isGridShape_countGrid2D rows cols row col (S.map invC))
        (isGridShape_countGrid2D rows cols row col S) hsub (row (invC x)).2 (col (invC x)).2
        hpos_inv
    have hinv_in_S : invC x ∈ S := (pos_lookupGrid2D_countGrid2D_iff hinj S (invC x)).mp hpos_S
    have hed : (e x)⁻¹ = e (invC x) := (hinv x).symm
    change (e x)⁻¹ ∈ D
    rw [hed, hmemD_iff]
    exact hinv_in_S
  rw [isRegularMulPDS_iff, isMulPartialDifferenceSet_iff]
  refine ⟨⟨hcardG, hcardD, fun g hg1 ↦ ?_⟩, hone_notMem, hinvClosed⟩
  let z : C := e.symm g
  have hez : e z = g := e.apply_symm_apply g
  have hzne : ¬ ((row z).1 = (row oneC).1 ∧ (col z).1 = (col oneC).1) := by
    intro hrc
    have hzeq : z = oneC := (coord_eq_iff hinj z oneC).mp hrc
    exact hg1 (hez.symm.trans (hzeq ▸ hone))
  have hcell := checkDiffGrid2D_imp (isGridShape_diffGrid2D rows cols row col mulC invC S)
    (isGridShape_countGrid2D rows cols row col S) hdiff (row z).2 (col z).2
  rw [zero_add] at hcell
  have hval : lookupGrid2D (diffGrid2D rows cols row col mulC invC S) (row z).1 (col z).1 =
      if 0 < lookupGrid2D (countGrid2D rows cols row col S) (row z).1 (col z).1 then ℓ else μ :=
    hcell.resolve_left hzne
  have hcnt_eq : mulDiffCount D D g =
      lookupGrid2D (diffGrid2D rows cols row col mulC invC S) (row z).1 (col z).1 := by
    rw [mulDiffCount_map_equiv_eq_card_filter e mulC invC hmul hinv S.toFinset g,
      lookupGrid2D_diffGrid2D hS_nodup hinj z]
  have hg_mem_iff : g ∈ D ↔
      0 < lookupGrid2D (countGrid2D rows cols row col S) (row z).1 (col z).1 := by
    rw [← hez, hmemD_iff, pos_lookupGrid2D_countGrid2D_iff hinj S z]
  rw [hcnt_eq, hval]
  exact ⟨fun hgD ↦ by simp [hg_mem_iff.mp hgD], fun hgD ↦ by simp [mt hg_mem_iff.mpr hgD]⟩

/-! ### Concrete benchmark witnesses on `Multiplicative (ZMod 5)` -/

/-- Positive benchmark witness: certifying the Paley `(5, 2, 0, 1)` regular partial difference set
`{1, 4}` in `Multiplicative (ZMod 5)` via `isRegularMulPDS_of_checkCoordRegularPDS` and kernel
`decide`. -/
theorem isRegularMulPDS_paleyFive_of_checkCoordRegularPDS :
    (([1, 4] : List (ZMod 5)).toFinset.map Multiplicative.ofAdd.toEmbedding).IsRegularMulPDS
      (5 * 1) ([1, 4] : List (ZMod 5)).length 0 1 := by
  refine isRegularMulPDS_of_checkCoordRegularPDS Multiplicative.ofAdd (0 : ZMod 5) (· + ·) (- ·)
    5 1 (fun x ↦ ⟨x.val, x.val_lt⟩) (fun _ ↦ ⟨0, Nat.zero_lt_one⟩)
    [0, 1, 2, 3, 4] [1, 4] 0 1 rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) ?_ (by decide)
  intro x y hrow _
  exact ZMod.val_injective 5 (Fin.ext_iff.mp hrow)

/-- Negative benchmark witness: `{1, 2}` in `ZMod 5` is rejected by `checkCoordRegularPDS` for
parameters `(5, 2, 0, 1)`. -/
theorem checkCoordRegularPDS_zmod_five_one_two_eq_false :
    checkCoordRegularPDS 5 1 (fun x : ZMod 5 ↦ ⟨x.val, x.val_lt⟩)
      (fun _ ↦ ⟨0, Nat.zero_lt_one⟩) 0 (· + ·) (- ·) [0, 1, 2, 3, 4] [1, 2] 0 1 = false := by
  decide

end Papers.arxiv_2406_09550
