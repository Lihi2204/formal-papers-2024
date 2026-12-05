module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawe{\l} Pielasa, Matou\v{s}
   \v{S}afr\'anek, Anatoli Shatsila, "Exact values of generic subrank", arXiv:2408.07550 (v1),
   https://arxiv.org/abs/2408.07550v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07550.ProjectionMatrix
public import Papers.arxiv_2408_07550.UpperBoundCharts

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.RingTheory.MvPolynomial.Dominant

/-!
# Exact Values of Generic Subrank and Dimensions of Subrank Loci

Completes the formalization of Pielasa, Šafránek, and Shatsila, *Exact values of generic subrank*
(`Generic_subrank.tex`) on top of `ProjectionMatrix` and
`UpperBoundCharts`:

1. **Block lower-triangular Jacobian reduction**: on the standard chart `stdChartTag k r n hr` at
   `stdChartBase K hr a`, the Jacobian of `chartPoly` restricts via explicit disjoint row and
   column embeddings `(GoodTuple ⊕ OffDiagPair ⊕ TailDiag)` to a `3 × 3` block lower-triangular
   matrix whose top-left block is `projMatrix K k r n aFlat` and whose middle and bottom diagonal
   blocks are identities (`jacobiMatrixAt_chartPoly_stdBase_blockMinor`).
2. **DMZ generic subrank criterion (`Theorem \ref{thmgen}`, `Theorem \ref{dmz-gen}`)**: full row
   rank of `projMatrix` implies algebraic independence of `chartPoly`, Zariski density of
   `coordSubrankLocus K n r`, and `r ≤ PiTensorProduct.genericSubrank K n` over any infinite field
   `K`. Combined with `supermegatheorem_subrankComplement` and
   `UpperBoundCharts.genericSubrank_le_bound`, this yields the `↔` equivalence with slice-insertion
   generation over any infinite field (and in particular characteristic zero).
3. **Exact generic subrank formulas (`HighOrderMainCor`, `Theorem \ref{maincor}`,
   `Corollary \ref{simplemaincor}`, `Remark \ref{equivalence-remark}`)**: exact formulas in terms of
   `sSup`, `Nat.sqrt`, and `Nat.floor` of `Real.rpow`/`Real.sqrt` for arbitrary shapes
   `n : Fin k → ℕ` (`3 ≤ k`), symmetric shapes `fun _ : Fin k ↦ m`, and 3-tensors.
4. **Exact Zariski dimension of subrank loci (`Theorem \ref{dimension}`)**: combining
   `ProjectionMatrix.exists_projMatrix_rank_eq_card_col`,
   `jacobiMatrixAt_chartPoly_stdBase_blockMinor`, and
   `AlgebraicGeometry.le_topologicalKrullDim_image_poly_of_det_submatrix_ne_zero` with
   `UpperBoundCharts.topologicalKrullDim_zariskiClosure_coordSubrankLocus_le_of_le` proves
   `dim C_r = ∏ t, n t - r * (r ^ (k - 1) + (k - 1) - ∑ t, n t)` over any infinite field `K`
   (and in characteristic zero) whenever `genericSubrank K n < r` and `∀ t, r ≤ n t`.
5. **Non-vacuity and sharpness witnesses on `ℚ`**.

## Main declarations

- `jacobiMatrixAt_chartPoly_stdBase_blockMinor`, `le_genericSubrank_of_projMatrix_rank_eq`,
  `le_genericSubrank_of_iSup_sliceInsert_eq_top`,
  `exists_zariskiDense_linearIndependent_sliceInsert_eq_top`.
- `genericSubrank_ge_iff_exists_sliceInsert_eq_top`,
  `genericSubrank_ge_iff_exists_sliceInsert_eq_top_of_charZero`,
  `genericSubrank_finThree_ge_iff_exists_sliceInsert_eq_top`,
  `genericSubrank_finThree_ge_iff_exists_sliceInsert_eq_top_of_charZero`.
- `le_genericSubrank_of_bound`, `le_genericSubrank_iff_of_three_le`, `genericSubrank_eq_sSup`,
  `genericSubrank_le_sqrt_of_charZero`.
- `genericSubrank_eq_min_floor_rpow`, `genericSubrank_eq_min_floor_rpow_of_le`,
  `genericSubrank_const_eq_floor_rpow`, `genericSubrank_const_eq_floor_rpow_of_pos`,
  `genericSubrank_finThree_eq_min_sqrt`, `genericSubrank_finThree_eq_min_floor_sqrt`,
  `genericSubrank_finThree_const_eq_sqrt`, `genericSubrank_finThree_const_eq_floor_sqrt`.
- `topologicalKrullDim_coordSubrankLocus_eq`,
  `topologicalKrullDim_zariskiClosure_coordSubrankLocus_eq`,
  `topologicalKrullDim_coordSubrankLocus_eq_of_charZero`.
- `genericSubrank_finThree_four_rat`, `genericSubrank_finThree_six_rat`,
  `topologicalKrullDim_coordSubrankLocus_example_rat`.

## Source correspondence

- `Theorem \ref{thmgen}` (`Generic_subrank.tex`, lines 223–228):
  `genericSubrank_finThree_ge_iff_exists_sliceInsert_eq_top`,
  `genericSubrank_finThree_ge_iff_exists_sliceInsert_eq_top_of_charZero`.
- `Theorem \ref{dmz-gen}` (`Generic_subrank.tex`, lines 555–559):
  `genericSubrank_ge_iff_exists_sliceInsert_eq_top`,
  `genericSubrank_ge_iff_exists_sliceInsert_eq_top_of_charZero`
  (generalizing the source's copy-pasted `n_i - r ≤ r^2` to `n_i - r ≤ r^(k-1)`).
- `Remark \ref{equivalence-remark}` (`Generic_subrank.tex`, lines 513–516):
  `genericSubrank_le_sqrt_of_charZero`.
- `Theorem \ref{maincor}` (`Generic_subrank.tex`, lines 160–166 and 498–509):
  `genericSubrank_finThree_eq_min_sqrt`, `genericSubrank_finThree_eq_min_floor_sqrt`.
- `Corollary \ref{simplemaincor}` (`Generic_subrank.tex`, lines 153–156 and 511):
  `genericSubrank_finThree_const_eq_sqrt`, `genericSubrank_finThree_const_eq_floor_sqrt`.
- `HighOrderMainCor` (`Generic_subrank.tex`, lines 173–179 and 606–610):
  `genericSubrank_eq_min_floor_rpow`, `genericSubrank_eq_min_floor_rpow_of_le`,
  `genericSubrank_const_eq_floor_rpow`, `genericSubrank_const_eq_floor_rpow_of_pos`.
- `Theorem \ref{dimension}` (`Generic_subrank.tex`, lines 185–188 and 618–640):
  `topologicalKrullDim_coordSubrankLocus_eq`,
  `topologicalKrullDim_zariskiClosure_coordSubrankLocus_eq`,
  `topologicalKrullDim_coordSubrankLocus_eq_of_charZero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Arxiv240807550

/-! ### Block lower-triangular Jacobian reduction on the standard chart -/

section BlockJacobian

/-- Off-diagonal core `A`-left index `(t₀, (i, j))` with `i ≠ j` in `Fin r`. -/
abbrev OffDiagPair (k r : ℕ) : Type :=
  Fin k × {p : Fin r × Fin r // p.1 ≠ p.2}

/-- Outlier and `[r]`-diagonal coordinate index for `stdChartTag`. -/
abbrev TailDiag (k r : ℕ) (n : Fin k → ℕ) : Type :=
  {y : ∀ t : Fin k, Fin (n t) // ∃ t, r ≤ (y t).1} ⊕ Fin r

private lemma exists_ne_two {k : ℕ} (hk : 3 ≤ k) (t₁ t₂ : Fin k) :
    ∃ j : Fin k, j ≠ t₁ ∧ j ≠ t₂ := by
  have hlt : ({t₁, t₂} : Finset (Fin k)).card < (Finset.univ : Finset (Fin k)).card := by
    have : ({t₁, t₂} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨j, by simpa using hj⟩

private def rowGoodFun {k r : ℕ} [NeZero r] {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t)
    (p : GoodTuple k r) : ∀ t, Fin (n t) :=
  fun t ↦ Fin.castLE (hr t) (goodTupleToFin k r p t)

private lemma rowGoodFun_injective {k r : ℕ} [NeZero r] {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t) :
    Function.Injective (rowGoodFun hr) := fun _ _ h ↦
  goodTupleToFin_injective k r <| funext fun t ↦ Fin.castLE_injective (hr t) (congrFun h t)

private def rowOffFun {k r : ℕ} {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t) (q : OffDiagPair k r) :
    ∀ t, Fin (n t) :=
  Function.update (fun t ↦ Fin.castLE (hr t) q.2.1.2) q.1 (Fin.castLE (hr q.1) q.2.1.1)

private lemma rowOffFun_injective {k r : ℕ} (hk : 3 ≤ k) {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t) :
    Function.Injective (rowOffFun hr) := by
  rintro ⟨t₁, ⟨⟨a₁, b₁⟩, hab₁⟩⟩ ⟨t₂, ⟨⟨a₂, b₂⟩, hab₂⟩⟩ h
  obtain ⟨j, hj₁, hj₂⟩ := exists_ne_two hk t₁ t₂
  have hjb : b₁ = b₂ := by
    have hj := congrFun h j
    simp only [rowOffFun, Function.update_of_ne hj₁, Function.update_of_ne hj₂] at hj
    exact Fin.castLE_injective (hr j) hj
  subst hjb
  have ht : t₁ = t₂ := by
    by_contra hne
    have h1 := congrFun h t₁
    simp only [rowOffFun, Function.update_self, Function.update_of_ne hne] at h1
    exact hab₁ (Fin.castLE_injective (hr t₁) h1)
  subst ht
  have ha : a₁ = a₂ := by
    have h1 := congrFun h t₁
    simp only [rowOffFun, Function.update_self] at h1
    exact Fin.castLE_injective (hr t₁) h1
  subst ha; rfl

private lemma chartSupportIndex_injective {k r : ℕ} (hk : 0 < k) {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) : Function.Injective (chartSupportIndex hr) := by
  rintro (⟨y₁, t, ht⟩ | b₁) (⟨y₂, hy₂⟩ | b₂) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exfalso
    have hval := congrArg Fin.val (congrFun h t)
    simp only [chartSupportIndex_inl, chartSupportIndex_inr, Fin.val_castLE] at hval
    omega
  · exfalso; obtain ⟨t, ht⟩ := hy₂
    have hval := congrArg Fin.val (congrFun h t)
    simp only [chartSupportIndex_inr, chartSupportIndex_inl, Fin.val_castLE] at hval
    omega
  · exact congrArg Sum.inr <| Fin.castLE_injective (hr ⟨0, hk⟩) (congrFun h ⟨0, hk⟩)

private lemma rowGoodFun_ne_rowOffFun {k r : ℕ} [NeZero r] {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (p : GoodTuple k r) (q : OffDiagPair k r) :
    rowGoodFun hr p ≠ rowOffFun hr q := by
  intro h
  apply p.2 q.1
  intro i j hi hj
  have hci := congrFun h i
  have hcj := congrFun h j
  simp only [rowGoodFun, rowOffFun, Function.update_of_ne hi] at hci
  simp only [rowGoodFun, rowOffFun, Function.update_of_ne hj] at hcj
  have hpi := Fin.castLE_injective (hr i) hci
  have hpj := Fin.castLE_injective (hr j) hcj
  have hval : (p.1 i).val = (p.1 j).val := by
    simpa [goodTupleToFin_apply] using congrArg Fin.val (hpi.trans hpj.symm)
  exact ZMod.val_injective r hval

private lemma rowGoodFun_ne_chartSupportIndex {k r : ℕ} [NeZero r] (hk : 0 < k) {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (p : GoodTuple k r) (z : TailDiag k r n) :
    rowGoodFun hr p ≠ chartSupportIndex hr z := by
  intro h
  rcases z with ⟨y, t, ht⟩ | b
  · have hval := congrArg Fin.val (congrFun h t)
    simp only [rowGoodFun, chartSupportIndex_inl, Fin.val_castLE, goodTupleToFin_apply] at hval
    have hlt := ZMod.val_lt (p.1 t)
    omega
  · apply p.2 ⟨0, hk⟩
    intro i j _ _
    have hci := congrFun h i
    have hcj := congrFun h j
    simp only [rowGoodFun, chartSupportIndex_inr] at hci hcj
    have hpi := Fin.castLE_injective (hr i) hci
    have hpj := Fin.castLE_injective (hr j) hcj
    have hval : (p.1 i).val = (p.1 j).val := by
      simpa [goodTupleToFin_apply] using congrArg Fin.val (hpi.trans hpj.symm)
    exact ZMod.val_injective r hval

private lemma rowOffFun_ne_chartSupportIndex {k r : ℕ} (hk : 3 ≤ k) {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (q : OffDiagPair k r) (z : TailDiag k r n) :
    rowOffFun hr q ≠ chartSupportIndex hr z := by
  intro h
  rcases z with ⟨y, t, ht⟩ | b
  · have hval := congrArg Fin.val (congrFun h t)
    simp only [rowOffFun, chartSupportIndex_inl] at hval
    by_cases hqt : t = q.1
    · subst hqt; simp only [Function.update_self, Fin.val_castLE] at hval; omega
    · simp only [Function.update_of_ne hqt, Fin.val_castLE] at hval; omega
  · obtain ⟨j, hj, _⟩ := exists_ne_two hk q.1 q.1
    have hc1 := congrFun h q.1
    have hc2 := congrFun h j
    simp only [rowOffFun, Function.update_self, chartSupportIndex_inr] at hc1
    simp only [rowOffFun, Function.update_of_ne hj, chartSupportIndex_inr] at hc2
    have h1 := Fin.castLE_injective (hr q.1) hc1
    have h2 := Fin.castLE_injective (hr j) hc2
    exact q.2.2 (h1.trans h2.symm)

/-- Row embedding `(Fin d ⊕ OffDiagPair k r ⊕ TailDiag k r n) ↪ (∀ t, Fin (n t))` used for
the block lower-triangular Jacobian reduction at `stdChartBase`. -/
def rowBlockEmb {k r d : ℕ} [NeZero r] (hk : 3 ≤ k) {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (rSel : Fin d ↪ GoodTuple k r) :
    Fin d ⊕ OffDiagPair k r ⊕ TailDiag k r n ↪ ∀ t, Fin (n t) where
  toFun := Sum.elim (fun i t ↦ Fin.castLE (hr t) (goodTupleToFin k r (rSel i) t))
    (Sum.elim
      (fun q ↦ Function.update (fun t ↦ Fin.castLE (hr t) q.2.1.2) q.1
        (Fin.castLE (hr q.1) q.2.1.1))
      (chartSupportIndex hr))
  inj' := by
    rintro (i₁ | q₁ | z₁) (i₂ | q₂ | z₂) h
    · exact congrArg Sum.inl (rSel.injective (rowGoodFun_injective hr h))
    · exact absurd h (rowGoodFun_ne_rowOffFun hr (rSel i₁) q₂)
    · exact absurd h (rowGoodFun_ne_chartSupportIndex (by omega) hr (rSel i₁) z₂)
    · exact absurd h.symm (rowGoodFun_ne_rowOffFun hr (rSel i₂) q₁)
    · exact congrArg (Sum.inr ∘ Sum.inl) (rowOffFun_injective hk hr h)
    · exact absurd h (rowOffFun_ne_chartSupportIndex hk hr q₁ z₂)
    · exact absurd h.symm (rowGoodFun_ne_chartSupportIndex (by omega) hr (rSel i₂) z₁)
    · exact absurd h.symm (rowOffFun_ne_chartSupportIndex hk hr q₂ z₁)
    · exact congrArg (Sum.inr ∘ Sum.inr) (chartSupportIndex_injective (by omega) hr h)

/-- Column embedding `(Fin d ⊕ OffDiagPair k r ⊕ TailDiag k r n) ↪ ChartParam k r n stdChartTag`
matching `rowBlockEmb`. -/
def colBlockEmb {k r d : ℕ} [NeZero r] {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t)
    (cSel : Fin d ↪ ProjCol k r n) :
    Fin d ⊕ OffDiagPair k r ⊕ TailDiag k r n ↪ ChartParam k r n (stdChartTag k r n hr) where
  toFun := Sum.elim
    (fun i ↦ Sum.inl ⟨(cSel i).1, Sum.inr (⟨(cSel i).2.1.val, ZMod.val_lt _⟩, (cSel i).2.2)⟩)
    (Sum.elim (fun q ↦ Sum.inl ⟨q.1, Sum.inl q.2⟩) Sum.inr)
  inj' := by
    rintro (i₁ | q₁ | z₁) (i₂ | q₂ | z₂) h
    · simp only [Sum.elim_inl, Sum.inl.injEq] at h
      obtain ⟨ht, hw⟩ := Sigma.ext_iff.mp h
      rcases h₁ : cSel i₁ with ⟨t₁, m₁, s₁⟩
      rcases h₂ : cSel i₂ with ⟨t₂, m₂, s₂⟩
      rw [h₁, h₂] at ht hw
      dsimp only at ht hw
      subst ht
      rw [heq_eq_eq, Sum.inr.injEq, Prod.mk.injEq] at hw
      have hm : m₁ = m₂ := ZMod.val_injective r (congrArg Fin.val hw.1)
      have hs : s₁ = s₂ := by simpa using hw.2
      subst hm; subst hs
      exact congrArg Sum.inl (cSel.injective (h₁.trans h₂.symm))
    · exfalso
      have h' := congrArg (fun x : ChartParam k r n (stdChartTag k r n hr) ↦ match x with
        | Sum.inl ⟨_, Sum.inr _⟩ => true | _ => false) h
      simp at h'
    · exfalso; simp at h
    · exfalso
      have h' := congrArg (fun x : ChartParam k r n (stdChartTag k r n hr) ↦ match x with
        | Sum.inl ⟨_, Sum.inr _⟩ => true | _ => false) h
      simp at h'
    · have h' := congrArg (fun x : ChartParam k r n (stdChartTag k r n hr) ↦ match x with
        | Sum.inl ⟨t, Sum.inl p⟩ => some (t, p.1) | _ => none) h
      simp only [Sum.elim_inr, Sum.elim_inl, Option.some.injEq, Prod.ext_iff] at h'
      rcases q₁ with ⟨t₁, ⟨⟨a₁, b₁⟩, _⟩⟩; rcases q₂ with ⟨t₂, ⟨⟨a₂, b₂⟩, _⟩⟩
      dsimp only at h'; rcases h' with ⟨rfl, h1⟩; rcases h1 with ⟨rfl, rfl⟩; rfl
    · exfalso; simp at h
    · exfalso; simp at h
    · exfalso; simp at h
    · simpa using h

/-- Unfolding identity for `rowBlockEmb`. -/
theorem rowBlockEmb_def {k r d : ℕ} [NeZero r] (hk : 3 ≤ k) {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (rSel : Fin d ↪ GoodTuple k r) :
    ⇑(rowBlockEmb hk hr rSel) =
      Sum.elim (fun i t ↦ Fin.castLE (hr t) (goodTupleToFin k r (rSel i) t))
        (Sum.elim
          (fun q ↦ Function.update (fun t ↦ Fin.castLE (hr t) q.2.1.2) q.1
            (Fin.castLE (hr q.1) q.2.1.1))
          (chartSupportIndex hr)) := rfl

@[simp]
theorem rowBlockEmb_inl {k r d : ℕ} [NeZero r] (hk : 3 ≤ k) {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (rSel : Fin d ↪ GoodTuple k r) (i : Fin d) :
    rowBlockEmb hk hr rSel (Sum.inl i) =
      fun t ↦ Fin.castLE (hr t) (goodTupleToFin k r (rSel i) t) := rfl

@[simp]
theorem rowBlockEmb_inr_inl {k r d : ℕ} [NeZero r] (hk : 3 ≤ k) {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (rSel : Fin d ↪ GoodTuple k r) (q : OffDiagPair k r) :
    rowBlockEmb hk hr rSel (Sum.inr (Sum.inl q)) =
      Function.update (fun t ↦ Fin.castLE (hr t) q.2.1.2) q.1
        (Fin.castLE (hr q.1) q.2.1.1) := rfl

@[simp]
theorem rowBlockEmb_inr_inr {k r d : ℕ} [NeZero r] (hk : 3 ≤ k) {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (rSel : Fin d ↪ GoodTuple k r) (z : TailDiag k r n) :
    rowBlockEmb hk hr rSel (Sum.inr (Sum.inr z)) = chartSupportIndex hr z := rfl

/-- Unfolding identity for `colBlockEmb`. -/
theorem colBlockEmb_def {k r d : ℕ} [NeZero r] {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t)
    (cSel : Fin d ↪ ProjCol k r n) :
    ⇑(colBlockEmb hr cSel) = Sum.elim
      (fun i ↦ Sum.inl ⟨(cSel i).1, Sum.inr (⟨(cSel i).2.1.val, ZMod.val_lt _⟩, (cSel i).2.2)⟩)
      (Sum.elim (fun q ↦ Sum.inl ⟨q.1, Sum.inl q.2⟩) Sum.inr) := rfl

@[simp]
theorem colBlockEmb_inl {k r d : ℕ} [NeZero r] {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t)
    (cSel : Fin d ↪ ProjCol k r n) (i : Fin d) :
    colBlockEmb hr cSel (Sum.inl i) =
      Sum.inl ⟨(cSel i).1, Sum.inr (⟨(cSel i).2.1.val, ZMod.val_lt _⟩, (cSel i).2.2)⟩ := rfl

@[simp]
theorem colBlockEmb_inr_inl {k r d : ℕ} [NeZero r] {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t)
    (cSel : Fin d ↪ ProjCol k r n) (q : OffDiagPair k r) :
    colBlockEmb hr cSel (Sum.inr (Sum.inl q)) = Sum.inl ⟨q.1, Sum.inl q.2⟩ := rfl

@[simp]
theorem colBlockEmb_inr_inr {k r d : ℕ} [NeZero r] {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t)
    (cSel : Fin d ↪ ProjCol k r n) (z : TailDiag k r n) :
    colBlockEmb hr cSel (Sum.inr (Sum.inr z)) = Sum.inr z := rfl

private lemma card_rowBlockFull {k r : ℕ} [NeZero r] (hk : 3 ≤ k) {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) :
    Fintype.card (GoodTuple k r ⊕ OffDiagPair k r ⊕ TailDiag k r n) =
      Fintype.card (∀ t, Fin (n t)) := by
  classical
  have hgood := card_goodTuple_add k r hk
  have hoff : Fintype.card (OffDiagPair k r) = k * (r * (r - 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    let e : {p : Fin r × Fin r // p.1 ≠ p.2} ≃ (j : Fin r) × {i : Fin r // i ≠ j} :=
      ⟨fun p ↦ ⟨p.1.2, ⟨p.1.1, p.2⟩⟩, fun q ↦ ⟨(q.2.1, q.1), q.2.2⟩,
        fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
    rw [Fintype.card_congr e, Fintype.card_sigma]
    have hsub (j : Fin r) : Fintype.card {i : Fin r // i ≠ j} = r - 1 := by
      have hc := Fintype.card_congr (Equiv.sumCompl (fun i : Fin r ↦ i = j))
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique] at hc
      change 1 + Fintype.card {i : Fin r // i ≠ j} = r at hc
      omega
    simp_rw [hsub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have htail : Fintype.card (TailDiag k r n) + r ^ k = (∏ t, n t) + r := by
    let eCore : {y : ∀ t : Fin k, Fin (n t) // ¬ ∃ t, r ≤ (y t).1} ≃ (Fin k → Fin r) :=
      ⟨fun y t ↦ ⟨(y.1 t).1, Nat.lt_of_not_le (not_exists.mp y.2 t)⟩,
        fun x ↦ ⟨fun t ↦ Fin.castLE (hr t) (x t), by push Not; intro t; exact (x t).2⟩,
        fun ⟨_, _⟩ ↦ by ext t; rfl, fun _ ↦ by ext t; rfl⟩
    have hsum := Fintype.card_congr
      (Equiv.sumCompl (fun y : ∀ t : Fin k, Fin (n t) ↦ ∃ t, r ≤ (y t).1))
    rw [Fintype.card_sum, Fintype.card_congr eCore, Fintype.card_fun, Fintype.card_pi] at hsum
    simp only [Fintype.card_fin] at hsum
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  have hrpos : 1 ≤ r := NeZero.pos r
  have hle : (k - 1) * r ≤ k * r ^ 2 := by
    have h1 : 1 ≤ r ^ 2 := one_le_pow₀ hrpos
    nlinarith [show k - 1 ≤ k by omega, show r ≤ r ^ 2 by nlinarith]
  have hbad : k * (r * (r - 1)) + r = k * r ^ 2 - (k - 1) * r := by
    zify [hrpos, hle, show 1 ≤ k by omega]; ring
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_pi]
  simp only [Fintype.card_fin]
  omega

private lemma jacobi_block_11 {K : Type*} [Field K] {k r d : ℕ} [NeZero r]
    {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t)
    (a : ∀ t, Fin (n t - r) → ({j : Fin k // j ≠ t} → Fin r) → K)
    (rSel : Fin d ↪ GoodTuple k r) (cSel : Fin d ↪ ProjCol k r n) (i j : Fin d) :
    let aFlat : ProjVar k r n → K := fun ⟨t, s, v⟩ ↦ a t s (fun j ↦ ⟨(v j).val, ZMod.val_lt _⟩)
    TauCeti.jacobiMatrixAt (chartPoly K hr (stdChartTag k r n hr)) (stdChartBase K hr a)
        (rowGoodFun hr (rSel i))
        (Sum.inl ⟨(cSel j).1, Sum.inr (⟨(cSel j).2.1.val, ZMod.val_lt _⟩, (cSel j).2.2)⟩) =
      ((projMatrix K k r n aFlat).submatrix rSel cSel) i j := by
  intro aFlat
  rw [TauCeti.jacobiMatrixAt_apply, pderiv_chartPoly_stdBase_A_right]
  simp only [Matrix.submatrix_apply, projMatrix_apply, aFlat]
  set p := rSel i
  set c := cSel j
  have hcond : rowGoodFun hr p c.1 = Fin.castLE (hr c.1) ⟨c.2.1.val, ZMod.val_lt _⟩ ↔
      p.1 c.1 = c.2.1 := by
    rw [rowGoodFun, Fin.castLE_inj, Fin.ext_iff]
    exact ⟨fun h ↦ ZMod.val_injective r (by simpa [goodTupleToFin_apply] using h),
      fun h ↦ by simp [goodTupleToFin_apply, h]⟩
  by_cases hpc : p.1 c.1 = c.2.1
  · simp only [hcond.2 hpc, ↓reduceIte, hpc]
    have hupd : Function.update (rowGoodFun hr p) c.1 ⟨r + c.2.2.1, by omega⟩ =
        Function.update (fun t ↦ Fin.castLE (hr t) (goodTupleToFin k r p t)) c.1
          ⟨r + c.2.2.1, by omega⟩ := rfl
    rw [hupd, stdChartTensor_singleOutlier]; rfl
  · rw [ite_eq_right (mt hcond.1 hpc), ite_eq_right hpc]

private lemma jacobi_block_12 {K : Type*} [Field K] {k r : ℕ} [NeZero r]
    {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t)
    (a : ∀ t, Fin (n t - r) → ({j : Fin k // j ≠ t} → Fin r) → K)
    (p : GoodTuple k r) (q : OffDiagPair k r) :
    TauCeti.jacobiMatrixAt (chartPoly K hr (stdChartTag k r n hr)) (stdChartBase K hr a)
        (rowGoodFun hr p) (Sum.inl ⟨q.1, Sum.inl q.2⟩) = 0 := by
  rw [TauCeti.jacobiMatrixAt_apply, pderiv_chartPoly_stdBase_A_left]
  split_ifs with h
  · refine stdChartTensor_core_eq_zero hr a (fun t ↦ ?_) ?_
    · by_cases ht : t = q.1
      · subst ht; simp
      · rw [Function.update_of_ne ht]; exact ZMod.val_lt _
    · rintro ⟨b, hb⟩; apply p.2 q.1
      intro u v hu hv
      have hbu' := congrFun hb u
      have hbv' := congrFun hb v
      rw [Function.update_of_ne hu] at hbu'
      rw [Function.update_of_ne hv] at hbv'
      have hbu := Fin.castLE_injective (hr u) hbu'
      have hbv := Fin.castLE_injective (hr v) hbv'
      exact ZMod.val_injective r
        (by simpa [goodTupleToFin_apply] using congrArg Fin.val (hbu.trans hbv.symm))
  · rfl

private lemma jacobi_block_13 {K : Type*} [Field K] {k r : ℕ} [NeZero r] (hk : 0 < k)
    {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t)
    (a : ∀ t, Fin (n t - r) → ({j : Fin k // j ≠ t} → Fin r) → K)
    (p : GoodTuple k r) (z : TailDiag k r n) :
    TauCeti.jacobiMatrixAt (chartPoly K hr (stdChartTag k r n hr)) (stdChartBase K hr a)
        (rowGoodFun hr p) (Sum.inr z) = 0 := by
  rw [TauCeti.jacobiMatrixAt_apply, pderiv_chartPoly_stdBase_T hk]
  exact ite_eq_right fun h ↦ absurd h (rowGoodFun_ne_chartSupportIndex hk hr p z)

private lemma jacobi_block_22 {K : Type*} [Field K] {k r : ℕ} (hk : 3 ≤ k) {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (a : ∀ t, Fin (n t - r) → ({j : Fin k // j ≠ t} → Fin r) → K)
    [DecidableEq (OffDiagPair k r)] (q₁ q₂ : OffDiagPair k r) :
    TauCeti.jacobiMatrixAt (chartPoly K hr (stdChartTag k r n hr)) (stdChartBase K hr a)
        (rowOffFun hr q₁) (Sum.inl ⟨q₂.1, Sum.inl q₂.2⟩) = if q₁ = q₂ then 1 else 0 := by
  rw [TauCeti.jacobiMatrixAt_apply, pderiv_chartPoly_stdBase_A_left]
  by_cases ht : q₁.1 = q₂.1
  · rcases q₁ with ⟨t₀, p₁⟩; rcases q₂ with ⟨t₀', p₂⟩; dsimp only at ht; subst ht
    simp only [rowOffFun, Function.update_self, Fin.castLE_inj]
    by_cases ha : p₁.1.1 = p₂.1.1
    · simp only [ha, ↓reduceIte]
      by_cases hb : p₁.1.2 = p₂.1.2
      · have hp : p₁ = p₂ := Subtype.ext (Prod.ext ha hb)
        subst hp; simp only [↓reduceIte]
        have hdiag : Function.update (Function.update (fun t ↦ Fin.castLE (hr t) p₁.1.2)
            t₀ (Fin.castLE (hr t₀) p₁.1.1)) t₀ (Fin.castLE (hr t₀) p₁.1.2) =
            fun t ↦ Fin.castLE (hr t) p₁.1.2 := by
          ext t; by_cases h : t = t₀ <;> simp [h]
        rw [hdiag, stdChartTensor_diag]
      · have hne : (⟨t₀, p₁⟩ : OffDiagPair k r) ≠ ⟨t₀, p₂⟩ := fun h ↦
          hb (congrArg (fun q : OffDiagPair k r ↦ q.2.1.2) h)
        simp only [hne, ↓reduceIte]
        refine stdChartTensor_core_eq_zero hr a (fun t ↦ ?_) ?_
        · by_cases h : t = t₀
          · subst h; simp
          · rw [Function.update_of_ne h, Function.update_of_ne h]; exact (p₁.1.2).2
        · rintro ⟨b, hb'⟩; obtain ⟨j, hj, _⟩ := exists_ne_two hk t₀ t₀
          have h1 := Fin.castLE_injective (hr t₀) (by simpa using congrFun hb' t₀)
          have h2 := Fin.castLE_injective (hr j) (by simpa [hj] using congrFun hb' j)
          exact hb (h2.trans h1.symm)
    · have hne : (⟨t₀, p₁⟩ : OffDiagPair k r) ≠ ⟨t₀, p₂⟩ := fun h ↦
        ha (congrArg (fun q : OffDiagPair k r ↦ q.2.1.1) h)
      simp [ha, hne]
  · have hne : q₁ ≠ q₂ := fun h ↦ ht (congrArg Prod.fst h)
    simp only [hne, ↓reduceIte]
    split_ifs with h
    · refine stdChartTensor_core_eq_zero hr a (fun t ↦ ?_) ?_
      · by_cases h1 : t = q₂.1
        · subst h1; simp
        · rw [Function.update_of_ne h1]
          by_cases h2 : t = q₁.1
          · subst h2; simp [rowOffFun]
          · simp [rowOffFun, h2]
      · rintro ⟨b, hb⟩; obtain ⟨j, hj₁, hj₂⟩ := exists_ne_two hk q₁.1 q₂.1
        have h1 := Fin.castLE_injective (hr q₁.1) (by simpa [rowOffFun, ht] using congrFun hb q₁.1)
        have h2 := Fin.castLE_injective (hr j)
          (by simpa [rowOffFun, hj₁, hj₂] using congrFun hb j)
        exact q₁.2.2 (h1.trans h2.symm)
    · rfl

private lemma jacobi_block_23 {K : Type*} [Field K] {k r : ℕ} (hk : 3 ≤ k) {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (a : ∀ t, Fin (n t - r) → ({j : Fin k // j ≠ t} → Fin r) → K)
    (q : OffDiagPair k r) (z : TailDiag k r n) :
    TauCeti.jacobiMatrixAt (chartPoly K hr (stdChartTag k r n hr)) (stdChartBase K hr a)
        (rowOffFun hr q) (Sum.inr z) = 0 := by
  rw [TauCeti.jacobiMatrixAt_apply, pderiv_chartPoly_stdBase_T (by omega : 0 < k)]
  exact ite_eq_right fun h ↦ absurd h (rowOffFun_ne_chartSupportIndex hk hr q z)

private lemma jacobi_block_33 {K : Type*} [Field K] {k r : ℕ} (hk : 0 < k) {n : Fin k → ℕ}
    (hr : ∀ t, r ≤ n t) (a : ∀ t, Fin (n t - r) → ({j : Fin k // j ≠ t} → Fin r) → K)
    [DecidableEq (TailDiag k r n)] (z₁ z₂ : TailDiag k r n) :
    TauCeti.jacobiMatrixAt (chartPoly K hr (stdChartTag k r n hr)) (stdChartBase K hr a)
        (chartSupportIndex hr z₁) (Sum.inr z₂) = if z₁ = z₂ then 1 else 0 := by
  rw [TauCeti.jacobiMatrixAt_apply, pderiv_chartPoly_stdBase_T hk]
  by_cases hz : z₁ = z₂
  · subst hz; simp
  · simp only [hz, ↓reduceIte]
    exact ite_eq_right fun heq ↦ absurd (chartSupportIndex_injective hk hr heq) hz

/-- **Block lower-triangular Jacobian reduction**: for any `rSel : Fin d ↪ GoodTuple k r` and
`cSel : Fin d ↪ ProjCol k r n`, the `(Fin d ⊕ OffDiagPair k r ⊕ TailDiag k r n)`-indexed
submatrix of the Jacobian of `chartPoly` at `stdChartBase K hr a` is block lower-triangular with
diagonal blocks `(projMatrix K k r n aFlat).submatrix rSel cSel`, `1`, `1`, so its determinant
equals `((projMatrix K k r n aFlat).submatrix rSel cSel).det`. -/
theorem jacobiMatrixAt_chartPoly_stdBase_blockMinor {K : Type*} [Field K] {k r d : ℕ} [NeZero r]
    (hk : 3 ≤ k) {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t)
    [instDec : DecidableEq (Fin d ⊕ OffDiagPair k r ⊕ TailDiag k r n)]
    (a : ∀ t, Fin (n t - r) → ({j : Fin k // j ≠ t} → Fin r) → K)
    (rSel : Fin d ↪ GoodTuple k r) (cSel : Fin d ↪ ProjCol k r n) :
    let aFlat : ProjVar k r n → K := fun ⟨t, s, v⟩ ↦ a t s (fun j ↦ ⟨(v j).val, ZMod.val_lt _⟩)
    ((TauCeti.jacobiMatrixAt (chartPoly K hr (stdChartTag k r n hr))
        (stdChartBase K hr a)).submatrix (rowBlockEmb hk hr rSel) (colBlockEmb hr cSel)).det =
      ((projMatrix K k r n aFlat).submatrix rSel cSel).det := by
  classical
  have hdec : instDec =
      @instDecidableEqSum (Fin d) (OffDiagPair k r ⊕ TailDiag k r n)
        (inferInstanceAs (DecidableEq (Fin d)))
        (@instDecidableEqSum (OffDiagPair k r) (TailDiag k r n)
          (inferInstanceAs (DecidableEq (OffDiagPair k r)))
          (inferInstanceAs (DecidableEq (TailDiag k r n)))) :=
    Subsingleton.elim _ _
  rw [hdec]
  intro aFlat
  set J := TauCeti.jacobiMatrixAt (chartPoly K hr (stdChartTag k r n hr)) (stdChartBase K hr a)
  set A : Matrix (Fin d) (Fin d) K := (projMatrix K k r n aFlat).submatrix rSel cSel
  set B : Matrix (OffDiagPair k r ⊕ TailDiag k r n) (Fin d) K :=
    fun rw j ↦ J (rowBlockEmb hk hr rSel (Sum.inr rw)) (colBlockEmb hr cSel (Sum.inl j))
  set C : Matrix (TailDiag k r n) (OffDiagPair k r) K :=
    fun z q ↦ J (rowBlockEmb hk hr rSel (Sum.inr (Sum.inr z)))
      (colBlockEmb hr cSel (Sum.inr (Sum.inl q)))
  have hD : (J.submatrix (fun x ↦ rowBlockEmb hk hr rSel (Sum.inr x))
      (fun x ↦ colBlockEmb hr cSel (Sum.inr x))) =
      Matrix.fromBlocks (1 : Matrix (OffDiagPair k r) (OffDiagPair k r) K) 0 C
        (1 : Matrix (TailDiag k r n) (TailDiag k r n) K) := by
    ext (q₁ | z₁) (q₂ | z₂)
    · exact (jacobi_block_22 hk hr a q₁ q₂).trans Matrix.one_apply.symm
    · exact jacobi_block_23 hk hr a q₁ z₂
    · rfl
    · exact (jacobi_block_33 (by omega : 0 < k) hr a z₁ z₂).trans Matrix.one_apply.symm
  have hJ_blk : J.submatrix (rowBlockEmb hk hr rSel) (colBlockEmb hr cSel) =
      Matrix.fromBlocks A 0 B (Matrix.fromBlocks (1 : Matrix (OffDiagPair k r) (OffDiagPair k r) K)
        0 C (1 : Matrix (TailDiag k r n) (TailDiag k r n) K)) := by
    rw [← hD]
    ext (i | rw) (j | cw)
    · exact jacobi_block_11 hr a rSel cSel i j
    · rcases cw with q | z
      · exact jacobi_block_12 hr a (rSel i) q
      · exact jacobi_block_13 (by omega : 0 < k) hr a (rSel i) z
    · rfl
    · rfl
  rw [hJ_blk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, Matrix.det_one, mul_one, mul_one]

end BlockJacobian

/-! ### Zariski density and `Theorem \ref{thmgen}` / `Theorem \ref{dmz-gen}` -/

section GenericSubrankLower

private lemma dense_affineZariski_image_of_algebraicIndependent {K σ τ : Type*} [Field K]
    [Infinite K] (P : τ → MvPolynomial σ K)
    {h : MvPolynomial σ K} (hh : h ≠ 0) (halg : AlgebraicIndependent K P) :
    @Dense (τ → K) (AlgebraicGeometry.affineZariskiTopology K τ)
      ((fun x j ↦ MvPolynomial.aeval x (P j)) '' {x : σ → K | MvPolynomial.aeval x h ≠ 0}) := by
  classical
  rw [AlgebraicGeometry.dense_affineZariski_iff_vanishingIdeal_eq_bot, eq_bot_iff]
  intro Q hQ
  rw [Ideal.mem_bot]
  have hprod : MvPolynomial.aeval P Q * h = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_zero, ← MvPolynomial.aeval_eq_eval, map_mul]
    by_cases hx : MvPolynomial.aeval x h = 0
    · simp [hx]
    · have hQx := hQ (fun j ↦ MvPolynomial.aeval x (P j)) ⟨x, hx, rfl⟩
      have hcomp := DFunLike.congr_fun
        (MvPolynomial.comp_aeval (R := K) P (MvPolynomial.aeval x)) Q
      change MvPolynomial.aeval x (MvPolynomial.aeval P Q) = _ at hcomp
      rw [hcomp, hQx, zero_mul]
  exact halg.eq_zero_of_aeval_eq_zero Q ((mul_eq_zero.mp hprod).resolve_right hh)

private lemma exists_colSel_det_ne_zero_of_rank_eq_card_row {K α β : Type*} [Field K]
    [Fintype α] [Fintype β] (M : Matrix α β K) (hrank : M.rank = Fintype.card α) :
    ∃ cSel : Fin (Fintype.card α) ↪ β,
      (M.submatrix (Fintype.equivFin α).symm.toEmbedding cSel).det ≠ 0 := by
  classical
  have hMt_rank : M.transpose.rank = Fintype.card α := by rwa [Matrix.rank_transpose]
  have hMt_span : Submodule.span K (Set.range M.transpose.row) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (by rw [← Matrix.rank_eq_finrank_span_row, hMt_rank, Module.finrank_pi])
  obtain ⟨κ, f, hf_inj, hspan_f, hli_f⟩ := exists_linearIndependent' K M.transpose.row
  rw [hMt_span] at hspan_f
  have : Finite κ := Finite.of_injective f hf_inj
  let _ := Fintype.ofFinite κ
  have hcard_eq : Fintype.card κ = Fintype.card α := by
    have h1 := (linearIndependent_iff_card_eq_finrank_span.1 hli_f).symm
    rw [Set.finrank, hspan_f, finrank_top, Module.finrank_pi] at h1
    exact h1.symm
  let e : Fin (Fintype.card α) ≃ κ := (Fintype.equivFinOfCardEq hcard_eq).symm
  let cSel : Fin (Fintype.card α) ↪ β := ⟨f ∘ e, hf_inj.comp e.injective⟩
  have hsub_rank : (M.transpose.submatrix cSel (Fintype.equivFin α).symm.toEmbedding).rank =
      Fintype.card α := by
    have hli_sub : LinearIndependent K
        (M.transpose.submatrix cSel (Fintype.equivFin α).symm.toEmbedding).row :=
      Fintype.linearIndependent_iff.2 fun c hc i ↦ by
        have hc' : ∑ j, c j • (M.transpose.row ∘ f) (e j) = 0 := by
          ext a
          have hca := congrFun hc (Fintype.equivFin α a)
          simpa [Finset.sum_apply, Matrix.row_apply, cSel] using hca
        exact Fintype.linearIndependent_iff.1 (hli_f.comp e e.injective) c hc' i
    simpa using hli_sub.rank_matrix
  refine ⟨cSel, fun hdet0 ↦ ?_⟩
  rw [← Matrix.det_transpose] at hdet0
  obtain ⟨v, hv0, hvmul⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
  have hinj : Function.Injective
      (M.transpose.submatrix cSel (Fintype.equivFin α).symm.toEmbedding).mulVecLin :=
    LinearMap.injective_iff_surjective.2
      (Matrix.mulVec_surjective_iff_rank_eq_card.2 (by simpa using hsub_rank))
  exact hv0 (hinj (by simpa using hvmul))

/-- Over any infinite field `K`, if `3 ≤ k`, `[NeZero r]`, `∀ t, r ≤ n t`, and
`projMatrix K k r n aFlat` has full row rank `Fintype.card (GoodTuple k r)` for some `a`,
then `chartPoly` is algebraically independent, `coordSubrankLocus K n r` is Zariski-dense, and
`r ≤ PiTensorProduct.genericSubrank K n`. -/
theorem le_genericSubrank_of_projMatrix_rank_eq {K : Type*} [Field K] [Infinite K] {k r : ℕ}
    [NeZero r] (hk : 3 ≤ k) {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t)
    (a : ∀ t, Fin (n t - r) → ({j : Fin k // j ≠ t} → Fin r) → K)
    (hrank : (projMatrix K k r n
      (fun ⟨t, s, v⟩ ↦ a t s (fun j ↦ ⟨(v j).val, ZMod.val_lt _⟩))).rank =
        Fintype.card (GoodTuple k r)) :
    r ≤ PiTensorProduct.genericSubrank K n := by
  classical
  let α := stdChartTag k r n hr
  let P := chartPoly K hr α
  let v := stdChartBase K hr a
  let J := TauCeti.jacobiMatrixAt P v
  let rSel : Fin (Fintype.card (GoodTuple k r)) ↪ GoodTuple k r :=
    (Fintype.equivFin (GoodTuple k r)).symm.toEmbedding
  obtain ⟨cSel, hcDet⟩ := exists_colSel_det_ne_zero_of_rank_eq_card_row _ hrank
  have hminor : (J.submatrix (rowBlockEmb hk hr rSel) (colBlockEmb hr cSel)).det ≠ 0 := by
    dsimp only [J, P, v, α]
    rw [jacobiMatrixAt_chartPoly_stdBase_blockMinor hk hr a rSel cSel]
    exact hcDet
  have hrow_bij : Function.Bijective (rowBlockEmb hk hr rSel) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨(rowBlockEmb hk hr rSel).injective, by
      let eRow : Fin (Fintype.card (GoodTuple k r)) ⊕ OffDiagPair k r ⊕ TailDiag k r n ≃
          GoodTuple k r ⊕ OffDiagPair k r ⊕ TailDiag k r n :=
        Equiv.sumCongr (Fintype.equivFin (GoodTuple k r)).symm (Equiv.refl _)
      rw [Fintype.card_congr eRow, card_rowBlockFull hk hr]⟩
  let eRow := Equiv.ofBijective _ hrow_bij
  have hJ_surj : J.mulVec.Surjective := by
    have hsub_surj : (J.submatrix eRow (colBlockEmb hr cSel)).mulVec.Surjective :=
      Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
        (isUnit_iff_ne_zero.2 hminor))
    intro y
    obtain ⟨z, hz⟩ := hsub_surj (y ∘ eRow)
    let w : ChartParam k r n α → K := fun c ↦
      if h : ∃ j, colBlockEmb hr cSel j = c then z h.choose else 0
    refine ⟨w, funext fun x ↦ ?_⟩
    obtain ⟨i, rfl⟩ := eRow.surjective x
    have hy := congrFun hz i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply] at hy
    rw [← hy]
    change ∑ c : ChartParam k r n α, J (eRow i) c * w c = _
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (colBlockEmb hr cSel)))
      fun c _ hc ↦ by
        have hnc : ¬ ∃ j, colBlockEmb hr cSel j = c :=
          fun ⟨j, hj⟩ ↦ hc (hj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
        dsimp only [w]
        rw [dite_eq_right hnc, mul_zero],
      Finset.sum_image fun _ _ _ _ h ↦ (colBlockEmb hr cSel).injective h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hex : ∃ j', colBlockEmb hr cSel j' = colBlockEmb hr cSel j := ⟨j, rfl⟩
    dsimp only [w]
    rw [dite_eq_left hex, (colBlockEmb hr cSel).injective hex.choose_spec]
  have halg : AlgebraicIndependent K P :=
    TauCeti.algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt hJ_surj
  have hdet_ne : chartDetPoly K hr α ≠ 0 := fun h0 ↦ by
    have hv_mem := stdChartBase_mem_chartOpen (K := K) hr a
    rw [mem_chartOpen_iff, h0, map_zero] at hv_mem
    exact hv_mem rfl
  have hdense_img : @Dense ((∀ t, Fin (n t)) → K)
      (AlgebraicGeometry.affineZariskiTopology K (∀ t, Fin (n t)))
      (chartEval K hr α '' chartOpen K hr α) :=
    dense_affineZariski_image_of_algebraicIndependent P hdet_ne halg
  have hdense_locus : @Dense ((∀ t, Fin (n t)) → K)
      (AlgebraicGeometry.affineZariskiTopology K (∀ t, Fin (n t)))
      (PiTensorProduct.coordSubrankLocus K n r) :=
    @Dense.mono _ (AlgebraicGeometry.affineZariskiTopology K (∀ t, Fin (n t))) _ _
      (stdChartEval_image_chartOpen_subset_coordSubrankLocus (by omega : 2 ≤ k) hr) hdense_img
  exact (PiTensorProduct.le_genericSubrank_iff (by simpa using (by omega : 2 ≤ k)) n).2 hdense_locus

/-- Slice-generation lower bound: over any infinite field `K`, for `3 ≤ k` and `∀ t, r ≤ n t`,
if there exist subspaces `X t` of dimension at most `n t - r` such that
`(⨆ t, sliceInsert K t (X t)) ⊔ subrankComplementSpace K k r = ⊤`, then
`r ≤ PiTensorProduct.genericSubrank K n`. -/
theorem le_genericSubrank_of_iSup_sliceInsert_eq_top {K : Type*} [Field K] [Infinite K] {k r : ℕ}
    (hk : 3 ≤ k) {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t)
    (X : ∀ t : Fin k, Submodule K (({j : Fin k // j ≠ t} → Fin r) → K))
    (hdim : ∀ t, Module.finrank K (X t) ≤ n t - r)
    (htop : (⨆ t : Fin k, sliceInsert K t (X t)) ⊔ subrankComplementSpace K k r = ⊤) :
    r ≤ PiTensorProduct.genericSubrank K n := by
  classical
  rcases eq_or_ne r 0 with rfl | hr0
  · exact Nat.zero_le _
  · have _ : NeZero r := ⟨hr0⟩
    let a : ∀ t, Fin (n t - r) → ({j : Fin k // j ≠ t} → Fin r) → K := fun t s ↦
      if hs : s.1 < Module.finrank K (X t) then
        (Module.finBasis K (X t) ⟨s.1, hs⟩ : ({j : Fin k // j ≠ t} → Fin r) → K)
      else 0
    let X' : ∀ t : Fin k, Submodule K (({j : Fin k // j ≠ t} → Fin r) → K) :=
      fun t ↦ Submodule.span K (Set.range (a t))
    have hle (t : Fin k) : X t ≤ X' t := by
      have hspan : Submodule.span K (Set.range ((X t).subtype ∘ Module.finBasis K (X t))) =
          X t := by
        rw [Set.range_comp, ← Submodule.map_span, (Module.finBasis K (X t)).span_eq,
          Submodule.map_top, Submodule.range_subtype]
      rw [← hspan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine Submodule.subset_span ⟨⟨i.1, i.2.trans_le (hdim t)⟩, ?_⟩
      simp [a, i.2]
    have hslice_le (t : Fin k) : sliceInsert K t (X t) ≤ sliceInsert K t (X' t) :=
      fun _ hT m ↦ hle t (hT m)
    have htop' : (⨆ t : Fin k, sliceInsert K t (X' t)) ⊔ subrankComplementSpace K k r = ⊤ :=
      eq_top_iff.2 (htop ▸ sup_le_sup_right (iSup_mono hslice_le) _)
    have hrank := (iSup_sliceInsert_sup_subrankComplementSpace_eq_top_iff K n a).1.1 htop'
    exact le_genericSubrank_of_projMatrix_rank_eq hk hr a hrank

/-- **Zariski-dense linear-independent slice-generation witness** under
`r ^ (k - 1) + (k - 1) ≤ ∑ t, n t` and `∀ t, n t - r ≤ r ^ (k - 1)`:
over any infinite field `K`, there is a nonempty Zariski-open dense locus of slice tuples `a`
such that each `a t` is linearly independent (`finrank (span (a t)) = n t - r`) and
`(⨆ t, sliceInsert K t (span (a t))) ⊔ subrankComplementSpace K k r = ⊤`. -/
theorem exists_zariskiDense_linearIndependent_sliceInsert_eq_top {K : Type*} [Field K] [Infinite K]
    {k r : ℕ} (hk : 3 ≤ k) {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t)
    (hdim : ∀ t, n t - r ≤ r ^ (k - 1))
    (hbound : r ^ (k - 1) + (k - 1) ≤ ∑ t, n t) :
    let locus : Set (ProjVarFin k r n → K) :=
      {a | (∀ t, LinearIndependent K (fun (s : Fin (n t - r)) (v : {j : Fin k // j ≠ t} → Fin r) ↦
          a ⟨t, s, v⟩)) ∧
        (⨆ t : Fin k,
          sliceInsert K t (Submodule.span K (Set.range fun s v ↦ a ⟨t, s, v⟩))) ⊔
          subrankComplementSpace K k r = ⊤}
    (∃ U : Set (ProjVarFin k r n → K),
      @IsOpen (ProjVarFin k r n → K) (AlgebraicGeometry.affineZariskiTopology K _) U ∧
      U.Nonempty ∧ U ⊆ locus) ∧
    @Dense (ProjVarFin k r n → K) (AlgebraicGeometry.affineZariskiTopology K _) locus ∧
    locus.Nonempty := by
  classical
  intro locus
  obtain ⟨⟨P₁, hP₁ne, hP₁⟩, _, _, _⟩ := supermegatheorem_subrankComplement K hk hr hbound
  have hcard_dom (t : Fin k) : Fintype.card ({j : Fin k // j ≠ t} → Fin r) = r ^ (k - 1) := by
    rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_unique]
  have hcol_emb (t : Fin k) :
      ∃ _ : Fin (n t - r) ↪ ({j : Fin k // j ≠ t} → Fin r), True := by
    let e := Fintype.equivFin ({j : Fin k // j ≠ t} → Fin r)
    exact ⟨(Fin.castLEEmb (hdim t)).trans
      ((finCongr (hcard_dom t).symm).toEmbedding.trans e.symm.toEmbedding), trivial⟩
  choose colEmb _ using hcol_emb
  let minorPoly (t : Fin k) : MvPolynomial (ProjVarFin k r n) K :=
    (Matrix.of fun s₁ s₂ : Fin (n t - r) ↦ MvPolynomial.X ⟨t, s₁, colEmb t s₂⟩).det
  have hminor_ne (t : Fin k) : minorPoly t ≠ 0 := by
    let val₀ : ProjVarFin k r n → K := fun ⟨t', s', v'⟩ ↦
      if h : t' = t then
        if colEmb t (Fin.cast (by subst h; rfl) s') = (fun j ↦ v' ⟨j.1, h ▸ j.2⟩) then 1 else 0
      else 0
    have hev : MvPolynomial.eval val₀ (minorPoly t) = 1 := by
      dsimp only [minorPoly]
      rw [(MvPolynomial.eval val₀).map_det _]
      have hmat : ((MvPolynomial.eval val₀).mapMatrix
          (Matrix.of fun s₁ s₂ : Fin (n t - r) ↦
            MvPolynomial.X (R := K) ⟨t, s₁, colEmb t s₂⟩)) = 1 := by
        ext s₁ s₂
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, MvPolynomial.eval_X,
          val₀, ↓reduceDIte, Fin.cast_eq_self, Matrix.one_apply]
        by_cases hs : s₁ = s₂
        · subst hs; simp
        · simp only [hs, ↓reduceIte, ite_eq_right_iff]
          intro heq
          exact absurd ((colEmb t).injective (funext fun j ↦ congrFun heq j)) hs
      rw [hmat, Matrix.det_one]
    exact fun h0 ↦ one_ne_zero (by rw [← hev, h0, map_zero])
  let P : MvPolynomial (ProjVarFin k r n) K := P₁ * ∏ t : Fin k, minorPoly t
  have hPne : P ≠ 0 := mul_ne_zero hP₁ne (Finset.prod_ne_zero_iff.mpr fun t _ ↦ hminor_ne t)
  have hU_open : @IsOpen (ProjVarFin k r n → K) (AlgebraicGeometry.affineZariskiTopology K _)
      {a | MvPolynomial.eval a P ≠ 0} :=
    AlgebraicGeometry.isOpen_affineZariski_iff.2
      ⟨Ideal.span {P}, by ext a; simp [MvPolynomial.zeroLocus_span, MvPolynomial.aeval_def]⟩
  have hU_ne : {a : ProjVarFin k r n → K | MvPolynomial.eval a P ≠ 0}.Nonempty := by
    by_contra h0; rw [Set.not_nonempty_iff_eq_empty] at h0
    exact hPne (MvPolynomial.funext fun a ↦ by_contra fun ha ↦ h0.subset (ha : a ∈ _))
  have hU_dense : @Dense (ProjVarFin k r n → K) (AlgebraicGeometry.affineZariskiTopology K _)
      {a | MvPolynomial.eval a P ≠ 0} := by
    rw [AlgebraicGeometry.dense_affineZariski_iff_vanishingIdeal_eq_bot, eq_bot_iff]
    intro Q hQ; rw [Ideal.mem_bot]
    refine (mul_eq_zero.mp (MvPolynomial.funext fun a ↦ ?_)).resolve_left hPne
    by_cases ha : MvPolynomial.eval a P = 0
    · simp [ha]
    · simp [show MvPolynomial.eval a Q = 0 by simpa [MvPolynomial.aeval_def] using hQ a ha]
  have hsub : {a : ProjVarFin k r n → K | MvPolynomial.eval a P ≠ 0} ⊆ locus := fun a ha ↦ by
    simp only [Set.mem_ofPred_eq, P, map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
      Finset.mem_univ, forall_true_left] at ha
    refine ⟨fun t ↦ ?_, hP₁ a ha.1⟩
    let M : Matrix (Fin (n t - r)) (Fin (n t - r)) K :=
      Matrix.of fun s₁ s₂ ↦ a ⟨t, s₁, colEmb t s₂⟩
    have hdet : M.det ≠ 0 := by
      have hmt := ha.2 t
      dsimp only [minorPoly] at hmt
      rw [(MvPolynomial.eval a).map_det _] at hmt
      have hmeq : ((MvPolynomial.eval a).mapMatrix
          (Matrix.of fun s₁ s₂ : Fin (n t - r) ↦ MvPolynomial.X (R := K) ⟨t, s₁, colEmb t s₂⟩)) =
          M := by ext s₁ s₂; simp [M]
      rwa [hmeq] at hmt
    exact Fintype.linearIndependent_iff.2 fun c hc s ↦ by
      have hvec : M.transpose.mulVec c = 0 := by
        ext s₂
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply,
          Pi.zero_apply]
        simpa [Finset.sum_apply, mul_comm] using congrFun hc (colEmb t s₂)
      have hinj : Function.Injective M.transpose.mulVecLin :=
        LinearMap.injective_iff_surjective.2 <|
          Matrix.mulVec_surjective_iff_isUnit.2 <|
            (Matrix.isUnit_iff_isUnit_det _).2 <| isUnit_iff_ne_zero.2 <| by
              rwa [Matrix.det_transpose]
      exact congrFun (hinj (hvec.trans (LinearMap.map_zero M.transpose.mulVecLin).symm)) s
  exact ⟨⟨_, hU_open, hU_ne, hsub⟩,
    @Dense.mono _ (AlgebraicGeometry.affineZariskiTopology K _) _ _ hsub hU_dense,
    hU_ne.mono hsub⟩

/-- Higher-order DMZ subrank criterion (arbitrary infinite field `K`, sharpened to
`n t - r ≤ r ^ (k - 1)`): for `3 ≤ k`, `∀ t, r ≤ n t`, and `∀ t, n t - r ≤ r ^ (k - 1)`, we have
`r ≤ PiTensorProduct.genericSubrank K n` iff there exist subspaces `X t` of dimension `n t - r`
satisfying `(⨆ t, sliceInsert K t (X t)) ⊔ subrankComplementSpace K k r = ⊤`. -/
theorem genericSubrank_ge_iff_exists_sliceInsert_eq_top {K : Type*} [Field K] [Infinite K]
    {k r : ℕ} (hk : 3 ≤ k) {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t)
    (hdim : ∀ t, n t - r ≤ r ^ (k - 1)) :
    r ≤ PiTensorProduct.genericSubrank K n ↔
      ∃ X : ∀ t : Fin k, Submodule K (({j : Fin k // j ≠ t} → Fin r) → K),
        (∀ t, Module.finrank K (X t) = n t - r) ∧
        (⨆ t : Fin k, sliceInsert K t (X t)) ⊔ subrankComplementSpace K k r = ⊤ := by
  constructor
  · intro hle
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · refine ⟨fun _ ↦ ⊥, fun t ↦ ?_, by simp [subrankComplementSpace_zero]⟩
      have h0 := hdim t
      rw [zero_pow (by omega : k - 1 ≠ 0), Nat.sub_zero, Nat.le_zero] at h0
      simp [h0]
    · have hbound : r ^ (k - 1) + (k - 1) ≤ ∑ t, n t := not_lt.1 fun hlt ↦
        not_le.2 (genericSubrank_le_of_gt (by omega : 2 ≤ k) hr0 hlt).2 hle
      obtain ⟨_, _, ⟨a, ha_li, ha_top⟩⟩ :=
        exists_zariskiDense_linearIndependent_sliceInsert_eq_top (K := K) hk hr hdim hbound
      refine ⟨fun t ↦ Submodule.span K (Set.range fun s v ↦ a ⟨t, s, v⟩), fun t ↦ ?_, ha_top⟩
      simpa using finrank_span_eq_card (ha_li t)
  · rintro ⟨X, hfin, htop⟩
    exact le_genericSubrank_of_iSup_sliceInsert_eq_top hk hr X (fun t ↦ (hfin t).le) htop

/-- Characteristic-zero specialization of `genericSubrank_ge_iff_exists_sliceInsert_eq_top`. -/
theorem genericSubrank_ge_iff_exists_sliceInsert_eq_top_of_charZero {K : Type*} [Field K]
    [CharZero K] {k r : ℕ} (hk : 3 ≤ k) {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t)
    (hdim : ∀ t, n t - r ≤ r ^ (k - 1)) :
    r ≤ PiTensorProduct.genericSubrank K n ↔
      ∃ X : ∀ t : Fin k, Submodule K (({j : Fin k // j ≠ t} → Fin r) → K),
        (∀ t, Module.finrank K (X t) = n t - r) ∧
        (⨆ t : Fin k, sliceInsert K t (X t)) ⊔ subrankComplementSpace K k r = ⊤ :=
  genericSubrank_ge_iff_exists_sliceInsert_eq_top hk hr hdim

private theorem iSup_finThree_eq' {α : Type*} [CompleteLattice α] (f : Fin 3 → α) :
    (⨆ t : Fin 3, f t) = f 0 ⊔ f 1 ⊔ f 2 :=
  le_antisymm
    (iSup_le fun t ↦ by fin_cases t <;> simp [le_sup_of_le_left, le_sup_left, le_sup_right])
    (sup_le (sup_le (le_iSup f 0) (le_iSup f 1)) (le_iSup f 2))

/-- Three-tensor DMZ criterion over any infinite field `K`: for `r ≤ n 0, n 1, n 2` and
`n t - r ≤ r ^ 2`, `r ≤ PiTensorProduct.genericSubrank K n` iff there exist `X 0, X 1, X 2` of
dimensions `n 0 - r, n 1 - r, n 2 - r` satisfying
`sliceInsert K 0 (X 0) ⊔ sliceInsert K 1 (X 1) ⊔ sliceInsert K 2 (X 2) ⊔ W_r = ⊤`. -/
theorem genericSubrank_finThree_ge_iff_exists_sliceInsert_eq_top {K : Type*} [Field K] [Infinite K]
    {r : ℕ} {n : Fin 3 → ℕ} (hr : ∀ t, r ≤ n t) (hdim : ∀ t, n t - r ≤ r ^ 2) :
    r ≤ PiTensorProduct.genericSubrank K n ↔
      ∃ X : ∀ t : Fin 3, Submodule K (({j : Fin 3 // j ≠ t} → Fin r) → K),
        (∀ t, Module.finrank K (X t) = n t - r) ∧
        sliceInsert K 0 (X 0) ⊔ sliceInsert K 1 (X 1) ⊔ sliceInsert K 2 (X 2) ⊔
          subrankComplementSpace K 3 r = ⊤ := by
  simpa [iSup_finThree_eq'] using genericSubrank_ge_iff_exists_sliceInsert_eq_top (K := K)
    (k := 3) (by decide) hr (by simpa using hdim)

/-- Characteristic-zero specialization of
`genericSubrank_finThree_ge_iff_exists_sliceInsert_eq_top`. -/
theorem genericSubrank_finThree_ge_iff_exists_sliceInsert_eq_top_of_charZero {K : Type*} [Field K]
    [CharZero K] {r : ℕ} {n : Fin 3 → ℕ} (hr : ∀ t, r ≤ n t) (hdim : ∀ t, n t - r ≤ r ^ 2) :
    r ≤ PiTensorProduct.genericSubrank K n ↔
      ∃ X : ∀ t : Fin 3, Submodule K (({j : Fin 3 // j ≠ t} → Fin r) → K),
        (∀ t, Module.finrank K (X t) = n t - r) ∧
        sliceInsert K 0 (X 0) ⊔ sliceInsert K 1 (X 1) ⊔ sliceInsert K 2 (X 2) ⊔
          subrankComplementSpace K 3 r = ⊤ :=
  genericSubrank_finThree_ge_iff_exists_sliceInsert_eq_top hr hdim

end GenericSubrankLower

/-! ### Exact generic subrank formulas (`HighOrderMainCor`, `Theorem \ref{maincor}`,
`Corollary \ref{simplemaincor}`) -/

section ExactGenericSubrank

private lemma nat_eq_of_le_iff {a b : ℕ} (h : ∀ r : ℕ, r ≤ a ↔ r ≤ b) : a = b :=
  le_antisymm ((h a).1 le_rfl) ((h b).2 le_rfl)

/-- Lower bound from `supermegatheorem_projMatrix`: over any infinite field `K`, for `3 ≤ k`,
`∀ t, r ≤ n t`, and `r ^ (k - 1) + (k - 1) ≤ ∑ t, n t`, we have
`r ≤ PiTensorProduct.genericSubrank K n`. -/
theorem le_genericSubrank_of_bound {K : Type*} [Field K] [Infinite K] {k r : ℕ} (hk : 3 ≤ k)
    {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t) (hbound : r ^ (k - 1) + (k - 1) ≤ ∑ t, n t) :
    r ≤ PiTensorProduct.genericSubrank K n := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact Nat.zero_le _
  · have _ : NeZero r := ⟨hr0⟩
    obtain ⟨_, _, _, ⟨a, ha_top⟩⟩ := supermegatheorem_subrankComplement K hk hr hbound
    exact le_genericSubrank_of_iSup_sliceInsert_eq_top hk hr
      (fun t ↦ Submodule.span K (Set.range fun s v ↦ a ⟨t, s, v⟩))
      (fun t ↦ (finrank_range_le_card (fun s v ↦ a ⟨t, s, v⟩)).trans (by simp)) ha_top

/-- Exact threshold characterization of `PiTensorProduct.genericSubrank K n` for `3 ≤ k` over any
infinite field `K`: `r ≤ genericSubrank K n` iff `∀ t, r ≤ n t` and either `r = 0` or
`r ^ (k - 1) + (k - 1) ≤ ∑ t, n t`. -/
theorem le_genericSubrank_iff_of_three_le {K : Type*} [Field K] [Infinite K] {k r : ℕ}
    (hk : 3 ≤ k) {n : Fin k → ℕ} :
    r ≤ PiTensorProduct.genericSubrank K n ↔
      (∀ t, r ≤ n t) ∧ (r = 0 ∨ r ^ (k - 1) + (k - 1) ≤ ∑ t, n t) := by
  constructor
  · intro hle
    have hι : 2 ≤ Fintype.card (Fin k) := by simpa using (by omega : 2 ≤ k)
    refine ⟨fun t ↦ hle.trans (PiTensorProduct.genericSubrank_le_dim hι n t), ?_⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · exact Or.inl rfl
    · exact Or.inr <| not_lt.1 fun hlt ↦
        not_le.2 (genericSubrank_le_of_gt (by omega : 2 ≤ k) hr0 hlt).2 hle
  · rintro ⟨hr, rfl | hbound⟩
    · exact Nat.zero_le _
    · exact le_genericSubrank_of_bound hk hr hbound

/-- `sSup` characterization of `PiTensorProduct.genericSubrank K n` for `3 ≤ k` over any infinite
field `K` (valid for all `n`, including degenerate tuples with `n t = 0`). -/
theorem genericSubrank_eq_sSup {K : Type*} [Field K] [Infinite K] {k : ℕ} (hk : 3 ≤ k)
    (n : Fin k → ℕ) :
    PiTensorProduct.genericSubrank K n =
      sSup {r : ℕ | (∀ t, r ≤ n t) ∧ (r = 0 ∨ r ^ (k - 1) + (k - 1) ≤ ∑ t, n t)} := by
  refine le_antisymm ?_ ?_
  · apply le_csSup
    · refine ⟨n ⟨0, by omega⟩, fun r hr ↦ hr.1 ⟨0, by omega⟩⟩
    · exact (le_genericSubrank_iff_of_three_le hk).1 le_rfl
  · refine csSup_le ⟨0, fun _ ↦ Nat.zero_le _, Or.inl rfl⟩ fun r hr ↦ ?_
    exact (le_genericSubrank_iff_of_three_le hk).2 hr

/-- Upper bound for `k = 3` over any characteristic-zero field `K`:
`PiTensorProduct.genericSubrank K n ≤ Nat.sqrt (n 0 + n 1 + n 2 - 2)`. -/
theorem genericSubrank_le_sqrt_of_charZero {K : Type*} [Field K] [CharZero K] (n : Fin 3 → ℕ) :
    PiTensorProduct.genericSubrank K n ≤ Nat.sqrt (n 0 + n 1 + n 2 - 2) := by
  rw [Nat.le_sqrt]
  rcases Nat.eq_zero_or_pos (PiTensorProduct.genericSubrank K n) with h0 | _
  · simp [h0]
  · have hsum : (PiTensorProduct.genericSubrank K n) ^ 2 + 2 ≤ n 0 + n 1 + n 2 := by
      have h := (le_genericSubrank_iff_of_three_le (K := K) (by decide : 3 ≤ 3) (n := n)).1 le_rfl
      rcases h.2 with h0' | hle
      · omega
      · simpa [Fin.sum_univ_three, add_assoc] using hle
    have hsq : (PiTensorProduct.genericSubrank K n) ^ 2 ≤ n 0 + n 1 + n 2 - 2 := by omega
    simpa [pow_two] using hsq

private lemma le_floor_rpow_iff_pow_le {S d r : ℕ} (hd : 0 < d) :
    r ≤ Nat.floor ((S : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ↔ r ^ d ≤ S := by
  have hd_real : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg S) _), one_div]
  constructor
  · intro h
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg r) h d
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg S),
      inv_mul_cancel₀ hd_real, Real.rpow_one] at hpow
    exact_mod_cast hpow
  · intro h
    have hr_real : ((r : ℝ) ^ d) ≤ (S : ℝ) := by exact_mod_cast h
    have hrpow := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg r) d) hr_real
      (inv_nonneg.mpr (Nat.cast_nonneg d))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg r),
      mul_inv_cancel₀ hd_real, Real.rpow_one] at hrpow
    exact hrpow

/-- **`HighOrderMainCor` (general shape, guarded `ℕ`-subtraction)**: for `3 ≤ k` and ALL
`n : Fin k → ℕ` over any infinite field `K`,
`PiTensorProduct.genericSubrank K n = min (inf_t n t) ⌊(∑ t, n t - (k - 1))^(1/(k-1))⌋`. -/
theorem genericSubrank_eq_min_floor_rpow {K : Type*} [Field K] [Infinite K] {k : ℕ} (hk : 3 ≤ k)
    (n : Fin k → ℕ) :
    have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    PiTensorProduct.genericSubrank K n =
      min (Finset.univ.inf' Finset.univ_nonempty n)
        (Nat.floor (((∑ t, n t - (k - 1) : ℕ) : ℝ) ^ ((1 : ℝ) / ((k : ℝ) - 1)))) := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hk_cast : ((k : ℝ) - 1) = ((k - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hk_cast]
  refine nat_eq_of_le_iff fun r ↦ ?_
  rw [le_genericSubrank_iff_of_three_le hk, le_min_iff, Finset.le_inf'_iff,
    le_floor_rpow_iff_pow_le (by omega : 0 < k - 1)]
  simp only [Finset.mem_univ, forall_true_left]
  refine and_congr_right fun hr ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [zero_pow (by omega : k - 1 ≠ 0)]
  · have hge : ∀ t, 1 ≤ n t := fun t ↦ (Nat.pos_of_ne_zero hr0).trans_le (hr t)
    have hsum_ge : k - 1 ≤ ∑ t : Fin k, n t := by
      have hk_le : k ≤ ∑ t : Fin k, n t := by
        simpa using Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hge t
      omega
    exact ⟨fun h ↦ h.elim (fun h0 ↦ absurd h0 hr0) (fun hle ↦ by omega),
      fun h ↦ Or.inr (by omega)⟩

/-- **`HighOrderMainCor` (real subtraction when `k - 1 ≤ ∑ t, n t`)**: whenever `3 ≤ k` and
`k - 1 ≤ ∑ t, n t` (in particular whenever `∀ t, 1 ≤ n t`), over any infinite field `K`,
`PiTensorProduct.genericSubrank K n = min (inf_t n t) ⌊(∑ t, (n t : ℝ) - (k - 1))^(1/(k-1))⌋`. -/
theorem genericSubrank_eq_min_floor_rpow_of_le {K : Type*} [Field K] [Infinite K] {k : ℕ}
    (hk : 3 ≤ k) {n : Fin k → ℕ} (hsum : k - 1 ≤ ∑ t, n t) :
    have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    PiTensorProduct.genericSubrank K n =
      min (Finset.univ.inf' Finset.univ_nonempty n)
        (Nat.floor ((∑ t : Fin k, (n t : ℝ) - ((k : ℝ) - 1)) ^ ((1 : ℝ) / ((k : ℝ) - 1)))) := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  rw [genericSubrank_eq_min_floor_rpow hk]
  congr 2
  rw [Nat.cast_sub hsum, Nat.cast_sum, Nat.cast_sub (by omega), Nat.cast_one]

private lemma const_bound_le_pow {d m : ℕ} (hd : 2 ≤ d) :
    (d + 1) * (m + 1) - d ≤ (m + 1) ^ d := by
  have key : ∀ n ≥ 2, ∀ x : ℕ, n * x + x + 1 ≤ (x + 1) ^ n := by
    intro n hn x
    induction n, hn using Nat.le_induction with
    | base =>
      have hx : x ≤ x ^ 2 := by nlinarith
      nlinarith
    | succ n hn ih =>
      have hmul : (n * x + x + 1) * (x + 1) = (n + 1) * x + x + 1 + n * x ^ 2 + x ^ 2 := by ring
      calc
        (n + 1) * x + x + 1 ≤ (n * x + x + 1) * (x + 1) := by nlinarith
        _ ≤ (x + 1) ^ n * (x + 1) := Nat.mul_le_mul_right _ ih
        _ = (x + 1) ^ (n + 1) := by ring
  have h1 : (d + 1) * (m + 1) - d = d * m + m + 1 := by
    have hge : d ≤ (d + 1) * (m + 1) := by nlinarith
    zify [hge]; ring
  rw [h1]
  exact key d hd m

/-- **`HighOrderMainCor` (symmetric case, all `m : ℕ`)**: for `3 ≤ k` and ALL `m : ℕ` over any
infinite field `K`,
`PiTensorProduct.genericSubrank K (fun _ : Fin k ↦ m) = ⌊(k * m - (k - 1))^(1/(k-1))⌋`. -/
theorem genericSubrank_const_eq_floor_rpow {K : Type*} [Field K] [Infinite K] {k : ℕ} (hk : 3 ≤ k)
    (m : ℕ) :
    PiTensorProduct.genericSubrank K (fun _ : Fin k ↦ m) =
      Nat.floor (((k * m - (k - 1) : ℕ) : ℝ) ^ ((1 : ℝ) / ((k : ℝ) - 1))) := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  rw [genericSubrank_eq_min_floor_rpow hk]
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun _ : Fin k ↦ m) = m := by
    apply le_antisymm
    · exact Finset.inf'_le _ (Finset.mem_univ ⟨0, by omega⟩)
    · exact Finset.le_inf' _ _ fun _ _ ↦ le_rfl
  have hsum : ∑ _ : Fin k, m = k * m := by simp
  rw [hinf, hsum, min_eq_right]
  rw [show ((k : ℝ) - 1) = ((k - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_one]]
  rw [← Nat.lt_succ_iff, Nat.floor_lt (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have hle_pow : k * m - (k - 1) ≤ m ^ (k - 1) := by
    rcases m with _ | m'
    · simp
    · have hd := const_bound_le_pow (d := k - 1) (m := m') (by omega)
      rwa [show (k - 1) + 1 = k by omega] at hd
  have hlt_nat : k * m - (k - 1) < (m + 1) ^ (k - 1) :=
    hle_pow.trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self m) (by omega))
  have hlt_real : ((k * m - (k - 1) : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) ^ (k - 1) := by
    exact_mod_cast hlt_nat
  have hk_pos : (0 : ℝ) < (1 : ℝ) / ((k - 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    positivity
  have hrpow := Real.rpow_lt_rpow (Nat.cast_nonneg _) hlt_real hk_pos
  have hk_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), one_div,
    mul_inv_cancel₀ hk_ne, Real.rpow_one] at hrpow
  simpa [one_div, Nat.cast_add, Nat.cast_one] using hrpow

/-- **`HighOrderMainCor` (symmetric case, real subtraction for `1 ≤ m`)**: for `3 ≤ k` and `1 ≤ m`
over any infinite field `K`,
`PiTensorProduct.genericSubrank K (fun _ : Fin k ↦ m) = ⌊(k * m - (k - 1))^(1/(k-1))⌋`. -/
theorem genericSubrank_const_eq_floor_rpow_of_pos {K : Type*} [Field K] [Infinite K] {k : ℕ}
    (hk : 3 ≤ k) {m : ℕ} (hm : 1 ≤ m) :
    PiTensorProduct.genericSubrank K (fun _ : Fin k ↦ m) =
      Nat.floor (((k : ℝ) * (m : ℝ) - ((k : ℝ) - 1)) ^ ((1 : ℝ) / ((k : ℝ) - 1))) := by
  rw [genericSubrank_const_eq_floor_rpow hk m]
  have hle : k - 1 ≤ k * m := (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_right k hm)
  rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]

/-- Exact 3-tensor generic subrank formula (`Nat.sqrt` form): for ALL `n₀ n₁ n₂ : ℕ` over any
infinite field `K`, `PiTensorProduct.genericSubrank K ![n₀, n₁, n₂]` equals
`min n₀ (min n₁ (min n₂ (Nat.sqrt (n₀ + n₁ + n₂ - 2))))`. -/
theorem genericSubrank_finThree_eq_min_sqrt {K : Type*} [Field K] [Infinite K]
    (n₀ n₁ n₂ : ℕ) :
    PiTensorProduct.genericSubrank K ![n₀, n₁, n₂] =
      min n₀ (min n₁ (min n₂ (Nat.sqrt (n₀ + n₁ + n₂ - 2)))) := by
  refine nat_eq_of_le_iff fun r ↦ ?_
  rw [le_genericSubrank_iff_of_three_le (by decide : 3 ≤ 3)]
  have hforall : (∀ t : Fin 3, r ≤ ![n₀, n₁, n₂] t) ↔ r ≤ n₀ ∧ r ≤ n₁ ∧ r ≤ n₂ :=
    ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ t ↦ by fin_cases t <;> assumption⟩
  have hsum : (∑ t : Fin 3, ![n₀, n₁, n₂] t) = n₀ + n₁ + n₂ := by
    simp [Fin.sum_univ_three, add_assoc]
  rw [hforall, hsum]
  simp only [Nat.reduceSub, pow_two, le_min_iff, Nat.le_sqrt]
  constructor
  · rintro ⟨⟨h0, h1, h2⟩, h⟩
    refine ⟨h0, h1, h2, ?_⟩
    rcases h with rfl | hle
    · simp
    · omega
  · rintro ⟨h0, h1, h2, hsq⟩
    refine ⟨⟨h0, h1, h2⟩, ?_⟩
    rcases eq_or_ne r 0 with rfl | hr0
    · exact Or.inl rfl
    · right; omega

/-- Exact 3-tensor generic subrank formula (`Nat.floor (Real.sqrt ...)` form): for ALL
`n₀ n₁ n₂ : ℕ` over any infinite field `K`, `PiTensorProduct.genericSubrank K ![n₀, n₁, n₂]`
equals `min n₀ (min n₁ (min n₂ ⌊√(n₀ + n₁ + n₂ - 2)⌋))`. -/
theorem genericSubrank_finThree_eq_min_floor_sqrt {K : Type*} [Field K] [Infinite K]
    (n₀ n₁ n₂ : ℕ) :
    PiTensorProduct.genericSubrank K ![n₀, n₁, n₂] =
      min n₀ (min n₁ (min n₂ (Nat.floor (Real.sqrt ((n₀ : ℝ) + n₁ + n₂ - 2))))) := by
  rw [genericSubrank_finThree_eq_min_sqrt]
  by_cases h : 2 ≤ n₀ + n₁ + n₂
  · congr 3
    refine nat_eq_of_le_iff fun r ↦ ?_
    rw [Nat.le_sqrt, Nat.le_floor_iff (Real.sqrt_nonneg _), Real.le_sqrt (Nat.cast_nonneg r)
      (by exact_mod_cast (by omega : 0 ≤ (n₀ : ℤ) + n₁ + n₂ - 2))]
    have hcast : ((n₀ + n₁ + n₂ - 2 : ℕ) : ℝ) = (n₀ : ℝ) + n₁ + n₂ - 2 := by
      rw [Nat.cast_sub h]; push_cast; ring
    rw [← hcast, ← sq]
    norm_cast
  · have hzero : n₀ + n₁ + n₂ - 2 = 0 := by omega
    have hneg : (n₀ : ℝ) + n₁ + n₂ - 2 ≤ 0 := by
      have : (n₀ + n₁ + n₂ : ℝ) ≤ 2 := by exact_mod_cast (by omega : n₀ + n₁ + n₂ ≤ 2)
      linarith
    rw [hzero, Nat.sqrt_zero, Real.sqrt_eq_zero_of_nonpos hneg, Nat.floor_zero]

/-- Symmetric 3-tensor generic subrank formula (`Nat.sqrt` form): for ALL `m : ℕ` over any
infinite field `K`,
`PiTensorProduct.genericSubrank K (fun _ : Fin 3 ↦ m) = Nat.sqrt (3 * m - 2)`. -/
theorem genericSubrank_finThree_const_eq_sqrt {K : Type*} [Field K] [Infinite K] (m : ℕ) :
    PiTensorProduct.genericSubrank K (fun _ : Fin 3 ↦ m) = Nat.sqrt (3 * m - 2) := by
  have heq : (fun _ : Fin 3 ↦ m) = ![m, m, m] := by ext i; fin_cases i <;> rfl
  rw [heq, genericSubrank_finThree_eq_min_sqrt]
  have hsum : m + m + m - 2 = 3 * m - 2 := by omega
  rw [hsum, ← min_assoc, min_self, ← min_assoc, min_self, min_eq_right]
  refine Nat.lt_succ_iff.1 (Nat.sqrt_lt'.2 ?_)
  rcases m with _ | m'
  · simp
  · rw [show 3 * (m' + 1) - 2 = 3 * m' + 1 by omega]
    nlinarith

/-- Symmetric 3-tensor generic subrank formula (`Nat.floor (Real.sqrt ...)` form): for ALL `m : ℕ`
over any infinite field `K`,
`PiTensorProduct.genericSubrank K (fun _ : Fin 3 ↦ m) = ⌊√(3 * m - 2)⌋`. -/
theorem genericSubrank_finThree_const_eq_floor_sqrt {K : Type*} [Field K] [Infinite K] (m : ℕ) :
    PiTensorProduct.genericSubrank K (fun _ : Fin 3 ↦ m) =
      Nat.floor (Real.sqrt (3 * (m : ℝ) - 2)) := by
  have heq : (fun _ : Fin 3 ↦ m) = ![m, m, m] := by ext i; fin_cases i <;> rfl
  rw [heq, genericSubrank_finThree_eq_min_floor_sqrt]
  have hsum : (m : ℝ) + m + m - 2 = 3 * (m : ℝ) - 2 := by ring
  rw [hsum, ← min_assoc, min_self, ← min_assoc, min_self, min_eq_right]
  by_cases hm : m = 0
  · subst hm; norm_num [Real.sqrt_eq_zero_of_nonpos]
  · rw [← Nat.lt_add_one_iff, Nat.floor_lt (Real.sqrt_nonneg _), Real.sqrt_lt' (by positivity),
      Nat.cast_add, Nat.cast_one]
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    nlinarith

end ExactGenericSubrank

/-! ### Exact dimension of `coordSubrankLocus` (`Theorem \ref{dimension}`) -/

section DimensionTheorem

private lemma det_submatrix_equiv_eq' {K α β : Type*} [CommRing K] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α α K) (e : β ≃ α) :
    (A.submatrix e e).det = A.det :=
  Matrix.det_reindex_self e.symm A

private lemma le_topologicalKrullDim_stdChart_image {K : Type*} [Field K] [Infinite K]
    {k r : ℕ} [NeZero r] (hk : 3 ≤ k) {n : Fin k → ℕ} (hr : ∀ t, r ≤ n t)
    (hbound : ∑ t, n t < r ^ (k - 1) + (k - 1)) :
    ((∏ t, n t - r * (r ^ (k - 1) + (k - 1) - ∑ t, n t) : ℕ) : WithBot ℕ∞) ≤
      @topologicalKrullDim
        {y // y ∈ chartEval K hr (stdChartTag k r n hr) ''
          chartOpen K hr (stdChartTag k r n hr)}
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology K (∀ t, Fin (n t)))) := by
  classical
  obtain ⟨aFlat, rowSel, _, _, _⟩ := exists_projMatrix_rank_eq_card_col K hk hr hbound
  let a : ∀ t, Fin (n t - r) → ({j : Fin k // j ≠ t} → Fin r) → K :=
    fun t s v ↦ aFlat ⟨t, s, fun j ↦ (v j).1⟩
  have ha_eq : (fun ⟨t, s, v⟩ ↦ a t s (fun j ↦ ⟨(v j).val, ZMod.val_lt _⟩)) = aFlat := by
    funext ⟨t, s, v⟩
    simp only [a]
    congr 1; refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (funext fun j ↦ ?_)))
    exact ZMod.natCast_zmod_val (v j)
  let d : ℕ := Fintype.card (ProjCol k r n)
  let eCol : Fin d ≃ ProjCol k r n := (Fintype.equivFin (ProjCol k r n)).symm
  let rSel : Fin d ↪ GoodTuple k r := eCol.toEmbedding.trans rowSel
  let cSel : Fin d ↪ ProjCol k r n := eCol.toEmbedding
  have hdet_proj : ((projMatrix K k r n aFlat).submatrix rSel cSel).det ≠ 0 := by
    have hre : (projMatrix K k r n aFlat).submatrix rSel cSel =
        ((projMatrix K k r n aFlat).submatrix rowSel id).submatrix eCol eCol := rfl
    rwa [hre, det_submatrix_equiv_eq']
  let α := stdChartTag k r n hr
  let N : ℕ := Fintype.card (ChartParam k r n α)
  have hcard_blk : Fintype.card (Fin d ⊕ OffDiagPair k r ⊕ TailDiag k r n) = N := by
    rw [Fintype.card_sum, Fintype.card_sum]
    have hparam : N = Fintype.card (ProjCol k r n) +
        Fintype.card (OffDiagPair k r) + Fintype.card (TailDiag k r n) := by
      have hα : ∀ t : Fin k, (α t).2 = id := fun _ ↦ rfl
      dsimp only [N]
      rw [Fintype.card_sum, Fintype.card_sigma, card_projCol, Fintype.card_prod, Fintype.card_fin]
      simp_rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hα, id_eq]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, ← Finset.mul_sum]
      ring
    rw [Fintype.card_fin]; dsimp only [d]; omega
  let eBlk : Fin N ≃ Fin d ⊕ OffDiagPair k r ⊕ TailDiag k r n :=
    (Fintype.equivFinOfCardEq hcard_blk).symm
  let rIdx : Fin N ↪ ∀ t, Fin (n t) := eBlk.toEmbedding.trans (rowBlockEmb hk hr rSel)
  let cIdx : Fin N ↪ ChartParam k r n α := eBlk.toEmbedding.trans (colBlockEmb hr cSel)
  have hdet_J : ((TauCeti.jacobiMatrixAt (chartPoly K hr α) (stdChartBase K hr a)).submatrix
      rIdx cIdx).det ≠ 0 := by
    have hre :
        (TauCeti.jacobiMatrixAt (chartPoly K hr α) (stdChartBase K hr a)).submatrix rIdx cIdx =
          ((TauCeti.jacobiMatrixAt (chartPoly K hr α) (stdChartBase K hr a)).submatrix
            (rowBlockEmb hk hr rSel) (colBlockEmb hr cSel)).submatrix eBlk eBlk := rfl
    rw [hre, det_submatrix_equiv_eq']
    dsimp only [α]
    rw [jacobiMatrixAt_chartPoly_stdBase_blockMinor hk hr a rSel cSel, ha_eq]
    exact hdet_proj
  have hdim_img := AlgebraicGeometry.le_topologicalKrullDim_image_poly_of_det_submatrix_ne_zero
    (chartPoly K hr α) (AlgebraicGeometry.isOpen_affineZariski_basicOpen (chartDetPoly K hr α))
    (stdChartBase_mem_chartOpen hr a) rIdx cIdx hdet_J
  rw [← card_chartParam_of_le (by omega : 1 ≤ k) hr hbound.le α]
  exact hdim_img

/-- Exact Zariski-closure dimension of a coordinate subrank locus over any infinite field `K`:
for `3 ≤ k`, `genericSubrank K n < r`, and `∀ t, r ≤ n t`, the Zariski closure of
`PiTensorProduct.coordSubrankLocus K n r` has topological Krull dimension
`∏ t, n t - r * (r ^ (k - 1) + (k - 1) - ∑ t, n t)`. -/
theorem topologicalKrullDim_zariskiClosure_coordSubrankLocus_eq {K : Type*} [Field K] [Infinite K]
    {k r : ℕ} (hk : 3 ≤ k) {n : Fin k → ℕ} (hlt : PiTensorProduct.genericSubrank K n < r)
    (hr : ∀ t, r ≤ n t) :
    @topologicalKrullDim
        {T // T ∈ MvPolynomial.zariskiClosure K (PiTensorProduct.coordSubrankLocus K n r)}
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology K (∀ t, Fin (n t)))) =
      ((∏ t, n t - r * (r ^ (k - 1) + (k - 1) - ∑ t, n t) : ℕ) : WithBot ℕ∞) := by
  have hr_pos : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  have _ : NeZero r := ⟨hr_pos.ne'⟩
  have hbound : ∑ t, n t < r ^ (k - 1) + (k - 1) := not_le.1 fun hge ↦
    not_le.2 hlt (le_genericSubrank_of_bound hk hr hge)
  refine le_antisymm
    (topologicalKrullDim_zariskiClosure_coordSubrankLocus_le_of_le (by omega : 2 ≤ k) hr hbound.le)
    ((le_topologicalKrullDim_stdChart_image (K := K) hk hr hbound).trans ?_)
  exact @AlgebraicGeometry.topologicalKrullDim_subspace_mono ((∀ t, Fin (n t)) → K)
    (AlgebraicGeometry.affineZariskiTopology K (∀ t, Fin (n t))) _ _
    ((stdChartEval_image_chartOpen_subset_coordSubrankLocus (by omega : 2 ≤ k) hr).trans
      ((MvPolynomial.zariskiClosure K).le_closure _))

/-- Exact Zariski dimension of a constructible coordinate subrank locus over any infinite field `K`:
for `3 ≤ k`, `genericSubrank K n < r`, and `∀ t, r ≤ n t`,
`PiTensorProduct.coordSubrankLocus K n r` has topological Krull dimension
`∏ t, n t - r * (r ^ (k - 1) + (k - 1) - ∑ t, n t)`. -/
theorem topologicalKrullDim_coordSubrankLocus_eq {K : Type*} [Field K] [Infinite K]
    {k r : ℕ} (hk : 3 ≤ k) {n : Fin k → ℕ} (hlt : PiTensorProduct.genericSubrank K n < r)
    (hr : ∀ t, r ≤ n t) :
    @topologicalKrullDim {T // T ∈ PiTensorProduct.coordSubrankLocus K n r}
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology K (∀ t, Fin (n t)))) =
      ((∏ t, n t - r * (r ^ (k - 1) + (k - 1) - ∑ t, n t) : ℕ) : WithBot ℕ∞) := by
  have hr_pos : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  have _ : NeZero r := ⟨hr_pos.ne'⟩
  have hbound : ∑ t, n t < r ^ (k - 1) + (k - 1) := not_le.1 fun hge ↦
    not_le.2 hlt (le_genericSubrank_of_bound hk hr hge)
  refine le_antisymm
    (topologicalKrullDim_coordSubrankLocus_le_of_le (by omega : 2 ≤ k) hr hbound.le)
    ((le_topologicalKrullDim_stdChart_image (K := K) hk hr hbound).trans ?_)
  exact @AlgebraicGeometry.topologicalKrullDim_subspace_mono ((∀ t, Fin (n t)) → K)
    (AlgebraicGeometry.affineZariskiTopology K (∀ t, Fin (n t))) _ _
    (stdChartEval_image_chartOpen_subset_coordSubrankLocus (by omega : 2 ≤ k) hr)

/-- Characteristic-zero specialization of `topologicalKrullDim_coordSubrankLocus_eq`. -/
theorem topologicalKrullDim_coordSubrankLocus_eq_of_charZero {K : Type*} [Field K] [CharZero K]
    {k r : ℕ} (hk : 3 ≤ k) {n : Fin k → ℕ} (hlt : PiTensorProduct.genericSubrank K n < r)
    (hr : ∀ t, r ≤ n t) :
    @topologicalKrullDim {T // T ∈ PiTensorProduct.coordSubrankLocus K n r}
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology K (∀ t, Fin (n t)))) =
      ((∏ t, n t - r * (r ^ (k - 1) + (k - 1) - ∑ t, n t) : ℕ) : WithBot ℕ∞) :=
  topologicalKrullDim_coordSubrankLocus_eq hk hlt hr

end DimensionTheorem

/-! ### Non-vacuity and sharpness witnesses on `ℚ` -/

section Witnesses

private lemma nat_sqrt_eq_of {a b : ℕ} (h1 : b * b ≤ a) (h2 : a < (b + 1) ^ 2) :
    Nat.sqrt a = b :=
  le_antisymm (Nat.lt_succ_iff.1 (Nat.sqrt_lt'.2 h2)) (Nat.le_sqrt.2 h1)

/-- Positive/negative generic subrank witness on `ℚ`: in `ℚ^{4, 4, 4}`, `genericSubrank = 3`,
`coordSubrankLocus ℚ ![4, 4, 4] 3` is Zariski-dense, and `coordSubrankLocus ℚ ![4, 4, 4] 4` is
nonempty yet not Zariski-dense. -/
theorem genericSubrank_finThree_four_rat :
    PiTensorProduct.genericSubrank ℚ ![4, 4, 4] = 3 ∧
      @Dense ((∀ t : Fin 3, Fin (![4, 4, 4] t)) → ℚ)
        (AlgebraicGeometry.affineZariskiTopology ℚ _)
        (PiTensorProduct.coordSubrankLocus ℚ ![4, 4, 4] 3) ∧
      ¬ @Dense ((∀ t : Fin 3, Fin (![4, 4, 4] t)) → ℚ)
        (AlgebraicGeometry.affineZariskiTopology ℚ _)
        (PiTensorProduct.coordSubrankLocus ℚ ![4, 4, 4] 4) := by
  have hval : PiTensorProduct.genericSubrank ℚ ![4, 4, 4] = 3 := by
    rw [genericSubrank_finThree_eq_min_sqrt,
      nat_sqrt_eq_of (a := 4 + 4 + 4 - 2) (b := 3) (by decide) (by decide)]
    decide
  refine ⟨hval, ?_, ?_⟩
  · exact (PiTensorProduct.le_genericSubrank_iff (by decide : 2 ≤ Fintype.card (Fin 3))
      ![4, 4, 4]).1 hval.ge
  · exact (genericSubrank_le_of_gt (K := ℚ) (k := 3) (r := 4) (by decide) (by decide)
      (by simp [Fin.sum_univ_three])).1

/-- Symmetric 3-tensor witness over `ℚ`: `genericSubrank ℚ (fun _ : Fin 3 ↦ 6) = 4`. -/
theorem genericSubrank_finThree_six_rat :
    PiTensorProduct.genericSubrank ℚ (fun _ : Fin 3 ↦ 6) = 4 := by
  rw [genericSubrank_finThree_const_eq_sqrt]
  exact nat_sqrt_eq_of (by decide) (by decide)

/-- Concrete subrank-locus dimension witness on `ℚ`: in `ℚ^{3, 3, 4}`, `genericSubrank = 2 < 3`,
and `coordSubrankLocus ℚ ![3, 3, 4] 3` has exact Zariski dimension `33 < 36`. -/
theorem topologicalKrullDim_coordSubrankLocus_example_rat :
    PiTensorProduct.genericSubrank ℚ ![3, 3, 4] = 2 ∧
      @topologicalKrullDim {T // T ∈ PiTensorProduct.coordSubrankLocus ℚ ![3, 3, 4] 3}
          (@instTopologicalSpaceSubtype _ _
            (AlgebraicGeometry.affineZariskiTopology ℚ (∀ t, Fin (![3, 3, 4] t)))) =
        (33 : ℕ) := by
  have hgen : PiTensorProduct.genericSubrank ℚ ![3, 3, 4] = 2 := by
    rw [genericSubrank_finThree_eq_min_sqrt,
      nat_sqrt_eq_of (a := 3 + 3 + 4 - 2) (b := 2) (by decide) (by decide)]
    decide
  refine ⟨hgen, ?_⟩
  have hlt : PiTensorProduct.genericSubrank ℚ ![3, 3, 4] < 3 := by rw [hgen]; decide
  have hdim := topologicalKrullDim_coordSubrankLocus_eq (K := ℚ) (k := 3) (r := 3) (n := ![3, 3, 4])
    (by decide) hlt (fun t ↦ by fin_cases t <;> decide)
  simpa [Fin.prod_univ_three, Fin.sum_univ_three] using hdim

end Witnesses

end Arxiv240807550
