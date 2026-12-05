module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Lazar, Svante Linusson,
   "Set-Valued Catalan Combinatorics", arXiv:2410.04860, https://arxiv.org/abs/2410.04860, DOI:
   https://doi.org/10.1137/24m1700533. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04860.PermBijection

import Mathlib.Data.Nat.Choose.Basic
import TauCeti.Combinatorics.Enumerative.Catalan

/-!
# Near-Rectangular and Skew Two-Row Set-Valued Tableaux

This module formalizes the near-rectangular $(b + 1, b)$ and skew $(b + 1, b)/(1)$ two-row
enumeration identities from Corollary `\label{cor:More shapes}` in Section 2 of
`arXiv:2410.04860v2`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_04860.TwoRowPlusOneZeroIndex`,
  `Papers.arxiv_2410_04860.TwoRowPlusOneZeroFixedTotal`,
  `Papers.arxiv_2410_04860.TwoRowPlusOneZeroFixedTotal.equivTwoRowRectSucc`,
  `Papers.arxiv_2410_04860.TwoRowPlusOneZeroFixedTotal.equivUnrestricted`,
  `Papers.arxiv_2410_04860.card_twoRowPlusOneZeroFixedTotal`,
  `Papers.arxiv_2410_04860.succ_mul_catalan_sub_catalan`,
  `Papers.arxiv_2410_04860.card_twoRowPlusOneZeroFixedTotal_eq_div`.
- `Papers.arxiv_2410_04860.TwoRowSkewOneIndex`,
  `Papers.arxiv_2410_04860.TwoRowSkewOneFixedTotal`,
  `Papers.arxiv_2410_04860.TwoRowSkewOneFixedTotal.equivUnrestricted`,
  `Papers.arxiv_2410_04860.TwoRowSkewOneFixedTotal.equivTwoRowPlusOneZeroSucc`,
  `Papers.arxiv_2410_04860.card_twoRowSkewOneFixedTotal`,
  `Papers.arxiv_2410_04860.erratum_eq_305_counterexample_three`.

## Source correspondence

Anchored to `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860v2`,
Section 2, Corollary `\label{cor:More shapes}`, lines 301–313).

## Formalization Notes

In Eq. (305) of `\label{cor:More shapes}` (`arXiv:2410.04860v2`), the Catalan difference
$\mathrm{Cat}(n) - 2\mathrm{Cat}(n-1) + \mathrm{Cat}(n-2)$ has shifted indices: at $n = 3$ there
are $6$ skew tableaux (`card_twoRowSkewOneFixedTotal`), whereas the unshifted formula yields
$5 - 4 + 1 = 2$ (`erratum_eq_305_counterexample_three`). The repaired identity is
$\mathrm{Cat}(n+1) - 2\mathrm{Cat}(n) + \mathrm{Cat}(n-1)$ for all $n \ge 2$.
-/

public section

namespace Papers.arxiv_2410_04860

open Finset Order TauCeti

/-! ### Generic maximum/dual deletion equivalences on set-valued linear extensions -/

private lemma max_entry_mem_of_top {P : Type*} [PartialOrder P] [Fintype P] {k : ℕ}
    (S : SetValuedLinearExtension P k) (pMax : P) (htop : ∀ p : P, p ≤ pMax)
    (hpos : 0 < Fintype.card P + k) :
    (⟨Fintype.card P + k - 1, by omega⟩ : Fin (Fintype.card P + k)) ∈ S pMax := by
  set xMax : Fin (Fintype.card P + k) := ⟨Fintype.card P + k - 1, by omega⟩
  obtain ⟨p, hp⟩ := S.mem_exists xMax
  rcases eq_or_ne p pMax with rfl | hne
  · exact hp
  · obtain ⟨y, hy⟩ := S.nonempty_apply pMax
    have hlt := Fin.lt_def.mp (S.lt_of_mem_of_lt hp hy (lt_of_le_of_ne (htop p) hne))
    have hy_lt : y.val < Fintype.card P + k := y.isLt
    change Fintype.card P + k - 1 < y.val at hlt; omega

private lemma one_le_extra_of_two_le_card_cell {P : Type*} [PartialOrder P] [Fintype P] {k : ℕ}
    (S : SetValuedLinearExtension P k) {c₀ : P} (hc₀ : 2 ≤ (S c₀).card) : 1 ≤ k := by
  classical
  have hsum := S.sum_card
  have hsplit := Finset.add_sum_erase Finset.univ (fun c : P ↦ (S c).card) (Finset.mem_univ c₀)
  have hrest : Fintype.card P - 1 ≤ ∑ c ∈ Finset.univ.erase c₀, (S c).card := by
    calc Fintype.card P - 1
        = (Finset.univ.erase c₀).card := (Finset.card_erase_of_mem (Finset.mem_univ c₀)).symm
      _ = ∑ _c ∈ Finset.univ.erase c₀, 1 := by simp
      _ ≤ ∑ c ∈ Finset.univ.erase c₀, (S c).card :=
          Finset.sum_le_sum fun c _ ↦ Finset.card_pos.mpr (S.nonempty_apply c)
  have hpos : 0 < Fintype.card P := Fintype.card_pos_iff.mpr ⟨c₀⟩
  omega

private def castExtraEquiv {P : Type*} [PartialOrder P] [Fintype P] {k₁ k₂ : ℕ} (h : k₁ = k₂) :
    SetValuedLinearExtension P k₁ ≃ SetValuedLinearExtension P k₂ := by
  subst h; exact Equiv.refl _

private lemma card_castExtraEquiv {P : Type*} [PartialOrder P] [Fintype P] {k₁ k₂ : ℕ}
    (h : k₁ = k₂) (S : SetValuedLinearExtension P k₁) (p : P) :
    (castExtraEquiv h S p).card = (S p).card := by
  subst h; rfl

private lemma castExtraEquiv_symm_cancel {P : Type*} [PartialOrder P] [Fintype P] {k₁ k₂ : ℕ}
    (h : k₁ = k₂) (S : SetValuedLinearExtension P k₁) :
    castExtraEquiv h.symm (castExtraEquiv h S) = S := by
  subst h; rfl

private def sigmaSplitEquiv {ι : Type*} {F : ι → Type*} (Q : ∀ i, F i → Prop)
    [∀ i, DecidablePred (Q i)] :
    (Σ i, F i) ≃ (Σ i, {x : F i // Q i x}) ⊕ (Σ i, {x : F i // ¬ Q i x}) where
  toFun p := if h : Q p.1 p.2 then Sum.inl ⟨p.1, p.2, h⟩ else Sum.inr ⟨p.1, p.2, h⟩
  invFun := Sum.elim (fun p ↦ ⟨p.1, p.2.1⟩) (fun p ↦ ⟨p.1, p.2.1⟩)
  left_inv p := by by_cases h : Q p.1 p.2 <;> simp [h]
  right_inv x := by rcases x with ⟨i, x, h⟩ | ⟨i, x, h⟩ <;> simp [h]

private def sigmaFilterIndexEquiv {ι : Type*} {F : ι → Type*} (P : ι → Prop)
    (hEmpty : ∀ i, ¬ P i → IsEmpty (F i)) :
    (Σ i, F i) ≃ Σ i : {i : ι // P i}, F i.1 where
  toFun p := ⟨⟨p.1, by_contra fun hn ↦ (hEmpty p.1 hn).false p.2⟩, p.2⟩
  invFun p := ⟨p.1.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma finCongr_rev_rev {m n : ℕ} (h : m = n) (x : Fin n) :
    (finCongr h ((finCongr h).symm x).rev).rev = x := by
  subst h; simp

private lemma finCongr_symm_rev_rev {m n : ℕ} (h : m = n) (y : Fin m) :
    ((finCongr h).symm (finCongr h y).rev).rev = y := by
  subst h; simp

private noncomputable def dualFwdFun {P : Type*} [PartialOrder P] [Fintype P] (k : ℕ)
    (S : SetValuedLinearExtension P k) : Fin (Fintype.card Pᵒᵈ + k) → Pᵒᵈ :=
  fun i ↦ OrderDual.toDual
    (S.cellOf (finCongr (congrArg (· + k) (Fintype.card_congr OrderDual.ofDual)) i).rev)

private lemma dualFwdFun_surjective {P : Type*} [PartialOrder P] [Fintype P] (k : ℕ)
    (S : SetValuedLinearExtension P k) :
    Function.Surjective (dualFwdFun k S) := fun q ↦ by
  obtain ⟨j, hj⟩ := S.cellOf_surjective (OrderDual.ofDual q)
  refine ⟨(finCongr (congrArg (· + k) (Fintype.card_congr OrderDual.ofDual))).symm j.rev, ?_⟩
  dsimp only [dualFwdFun]
  rw [Equiv.apply_symm_apply, Fin.rev_rev, hj, OrderDual.toDual_ofDual]

private lemma dualFwdFun_lt {P : Type*} [PartialOrder P] [Fintype P] (k : ℕ)
    (S : SetValuedLinearExtension P k) :
    ∀ ⦃x y : Fin (Fintype.card Pᵒᵈ + k)⦄, dualFwdFun k S x < dualFwdFun k S y → x < y :=
  fun x y hxy ↦ by
    have hlt : S.cellOf (finCongr _ y).rev < S.cellOf (finCongr _ x).rev :=
      OrderDual.toDual_lt_toDual.mp hxy
    exact Fin.lt_def.mpr (Fin.lt_def.mp (Fin.rev_lt_rev.mp (S.lt_of_cellOf_lt hlt)))

private noncomputable def dualFwd {P : Type*} [PartialOrder P] [Fintype P] (k : ℕ)
    (S : SetValuedLinearExtension P k) : SetValuedLinearExtension Pᵒᵈ k :=
  SetValuedLinearExtension.ofCellOf (dualFwdFun k S)
    (dualFwdFun_surjective k S) (dualFwdFun_lt k S)

private noncomputable def dualBwdFun {P : Type*} [PartialOrder P] [Fintype P] (k : ℕ)
    (T : SetValuedLinearExtension Pᵒᵈ k) : Fin (Fintype.card P + k) → P :=
  fun i ↦ OrderDual.ofDual
    (T.cellOf ((finCongr (congrArg (· + k) (Fintype.card_congr OrderDual.ofDual))).symm i).rev)

private lemma dualBwdFun_surjective {P : Type*} [PartialOrder P] [Fintype P] (k : ℕ)
    (T : SetValuedLinearExtension Pᵒᵈ k) :
    Function.Surjective (dualBwdFun k T) := fun p ↦ by
  obtain ⟨j, hj⟩ := T.cellOf_surjective (OrderDual.toDual p)
  refine ⟨finCongr (congrArg (· + k) (Fintype.card_congr OrderDual.ofDual)) j.rev, ?_⟩
  dsimp only [dualBwdFun]
  rw [Equiv.symm_apply_apply, Fin.rev_rev, hj, OrderDual.ofDual_toDual]

private lemma dualBwdFun_lt {P : Type*} [PartialOrder P] [Fintype P] (k : ℕ)
    (T : SetValuedLinearExtension Pᵒᵈ k) :
    ∀ ⦃x y : Fin (Fintype.card P + k)⦄, dualBwdFun k T x < dualBwdFun k T y → x < y :=
  fun x y hxy ↦ by
    have hlt : T.cellOf ((finCongr _).symm y).rev < T.cellOf ((finCongr _).symm x).rev :=
      OrderDual.ofDual_lt_ofDual.mpr hxy
    exact Fin.lt_def.mpr (Fin.lt_def.mp (Fin.rev_lt_rev.mp (T.lt_of_cellOf_lt hlt)))

private noncomputable def dualBwd {P : Type*} [PartialOrder P] [Fintype P] (k : ℕ)
    (T : SetValuedLinearExtension Pᵒᵈ k) : SetValuedLinearExtension P k :=
  SetValuedLinearExtension.ofCellOf (dualBwdFun k T)
    (dualBwdFun_surjective k T) (dualBwdFun_lt k T)

private noncomputable def dualEquiv (P : Type*) [PartialOrder P] [Fintype P] (k : ℕ) :
    SetValuedLinearExtension P k ≃ SetValuedLinearExtension Pᵒᵈ k where
  toFun := dualFwd k
  invFun := dualBwd k
  left_inv S := SetValuedLinearExtension.ext fun p ↦ Finset.ext fun x ↦ by
    dsimp only [dualFwd, dualBwd]
    rw [SetValuedLinearExtension.mem_ofCellOf, SetValuedLinearExtension.mem_iff_cellOf_eq]
    dsimp only [dualBwdFun]
    rw [SetValuedLinearExtension.cellOf_ofCellOf]
    dsimp only [dualFwdFun]
    rw [OrderDual.ofDual_toDual, finCongr_rev_rev _ x]
  right_inv T := SetValuedLinearExtension.ext fun q ↦ Finset.ext fun y ↦ by
    dsimp only [dualFwd, dualBwd]
    rw [SetValuedLinearExtension.mem_ofCellOf, SetValuedLinearExtension.mem_iff_cellOf_eq]
    dsimp only [dualFwdFun]
    rw [SetValuedLinearExtension.cellOf_ofCellOf]
    dsimp only [dualBwdFun]
    rw [OrderDual.toDual_ofDual, finCongr_symm_rev_rev _ y]

private lemma card_dualEquiv_apply {P : Type*} [PartialOrder P] [Fintype P] (k : ℕ)
    (S : SetValuedLinearExtension P k) (p : P) :
    (dualEquiv P k S (OrderDual.toDual p)).card = (S p).card := by
  let hc : Fintype.card Pᵒᵈ + k = Fintype.card P + k :=
    congrArg (· + k) (Fintype.card_congr OrderDual.ofDual)
  let e : Fin (Fintype.card P + k) ≃ Fin (Fintype.card Pᵒᵈ + k) :=
    Fin.revPerm.trans (finCongr hc).symm
  have hmap : dualEquiv P k S (OrderDual.toDual p) = (S p).map e.toEmbedding := by
    ext x; rw [Finset.mem_map]
    change x ∈ dualFwd k S (OrderDual.toDual p) ↔ _
    dsimp only [dualFwd]
    rw [SetValuedLinearExtension.mem_ofCellOf]
    dsimp only [dualFwdFun]
    refine ⟨fun hx ↦ ⟨(finCongr hc x).rev,
      SetValuedLinearExtension.mem_iff_cellOf_eq.mpr (OrderDual.toDual.injective hx), ?_⟩, ?_⟩
    · simp only [Equiv.coe_toEmbedding, e, Equiv.trans_apply, Fin.revPerm_apply]
      exact finCongr_symm_rev_rev hc x
    · rintro ⟨y, hy, rfl⟩
      simp only [Equiv.coe_toEmbedding, e, Equiv.trans_apply, Fin.revPerm_apply,
        Equiv.apply_symm_apply, Fin.rev_rev, SetValuedLinearExtension.mem_iff_cellOf_eq.mp hy]
  rw [hmap, Finset.card_map]

private lemma max_cell_eq_singleton {P : Type*} [PartialOrder P] [Fintype P]
    (pMax : P) (htop : ∀ p : P, p ≤ pMax) {k m : ℕ} (hcard : Fintype.card P = m + 1)
    (S : SetValuedLinearExtension P k) (h1 : (S pMax).card = 1) :
    S pMax = {⟨m + k, by omega⟩} := by
  let xMax : Fin (Fintype.card P + k) := ⟨m + k, by omega⟩
  have hxMax_eq : xMax = ⟨Fintype.card P + k - 1, by omega⟩ := Fin.ext (by dsimp [xMax]; omega)
  have hxMax : xMax ∈ S pMax := hxMax_eq ▸ max_entry_mem_of_top S pMax htop (by omega)
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
  have hyEq : y = xMax := (Finset.mem_singleton.mp (by rw [hy] at hxMax; exact hxMax)).symm
  subst hyEq; exact hy

private noncomputable def dropSingleFwdFun {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] (pMax : P) (htop : ∀ p : P, p ≤ pMax)
    (e : {p : P // p ≠ pMax} ≃o Q) (hcard : Fintype.card P = Fintype.card Q + 1) (k : ℕ)
    (S : SetValuedLinearExtension P k) (h1 : (S pMax).card = 1) :
    Fin (Fintype.card Q + k) → Q :=
  fun i ↦ e ⟨S.cellOf ⟨i.val, by omega⟩, fun hEq ↦ by
    have hm : (⟨i.val, by omega⟩ : Fin (Fintype.card P + k)) ∈ S pMax :=
      SetValuedLinearExtension.mem_iff_cellOf_eq.mpr hEq
    rw [max_cell_eq_singleton pMax htop hcard S h1, Finset.mem_singleton] at hm
    have hv := congrArg Fin.val hm; dsimp only at hv; omega⟩

private lemma dropSingleFwdFun_surjective {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] (pMax : P) (htop : ∀ p : P, p ≤ pMax)
    (e : {p : P // p ≠ pMax} ≃o Q) (hcard : Fintype.card P = Fintype.card Q + 1) (k : ℕ)
    (S : SetValuedLinearExtension P k) (h1 : (S pMax).card = 1) :
    Function.Surjective (dropSingleFwdFun pMax htop e hcard k S h1) := fun q ↦ by
  let xMax : Fin (Fintype.card P + k) := ⟨Fintype.card Q + k, by omega⟩
  have hxMax_eq : xMax = ⟨Fintype.card P + k - 1, by omega⟩ := Fin.ext (by dsimp [xMax]; omega)
  have hxMax : xMax ∈ S pMax := hxMax_eq ▸ max_entry_mem_of_top S pMax htop (by omega)
  let c := (e.symm q).1
  have hx_ne : S.minEntry c ≠ xMax := fun hEq ↦
    Finset.disjoint_left.mp (S.pairwise_disjoint (e.symm q).2) (S.minEntry_mem c) (hEq ▸ hxMax)
  have hlt : (S.minEntry c).val < Fintype.card Q + k := by
    have hv : (S.minEntry c).val ≠ xMax.val := fun h ↦ hx_ne (Fin.ext h)
    have := (S.minEntry c).isLt; dsimp only [xMax] at hv; omega
  refine ⟨⟨(S.minEntry c).val, hlt⟩, ?_⟩
  have hfin : (⟨(S.minEntry c).val, (by omega : (S.minEntry c).val <
      Fintype.card P + k)⟩ : Fin (Fintype.card P + k)) = S.minEntry c := Fin.ext rfl
  dsimp only [dropSingleFwdFun]
  exact e.toEquiv.eq_symm_apply.mp (Subtype.ext (by
    change S.cellOf ⟨(S.minEntry c).val, _⟩ = c
    rw [hfin, SetValuedLinearExtension.cellOf_minEntry]))

private lemma dropSingleFwdFun_lt {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] (pMax : P) (htop : ∀ p : P, p ≤ pMax)
    (e : {p : P // p ≠ pMax} ≃o Q) (hcard : Fintype.card P = Fintype.card Q + 1) (k : ℕ)
    (S : SetValuedLinearExtension P k) (h1 : (S pMax).card = 1) :
    ∀ ⦃x y : Fin (Fintype.card Q + k)⦄,
      dropSingleFwdFun pMax htop e hcard k S h1 x <
        dropSingleFwdFun pMax htop e hcard k S h1 y → x < y := fun x y hxy ↦ by
  dsimp only [dropSingleFwdFun] at hxy
  exact Fin.lt_def.mpr (Fin.lt_def.mp (S.lt_of_cellOf_lt (e.lt_iff_lt.mp hxy)))

private noncomputable def dropSingleFwd {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] (pMax : P) (htop : ∀ p : P, p ≤ pMax)
    (e : {p : P // p ≠ pMax} ≃o Q) (hcard : Fintype.card P = Fintype.card Q + 1) (k : ℕ)
    (S : SetValuedLinearExtension P k) (h1 : (S pMax).card = 1) :
    SetValuedLinearExtension Q k :=
  SetValuedLinearExtension.ofCellOf (dropSingleFwdFun pMax htop e hcard k S h1)
    (dropSingleFwdFun_surjective pMax htop e hcard k S h1)
    (dropSingleFwdFun_lt pMax htop e hcard k S h1)

private noncomputable def dropSingleBwdFun {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] (pMax : P) (e : {p : P // p ≠ pMax} ≃o Q) (k : ℕ)
    (T : SetValuedLinearExtension Q k) : Fin (Fintype.card P + k) → P :=
  fun i ↦ if hi : i.val < Fintype.card Q + k then (e.symm (T.cellOf ⟨i.val, hi⟩)).1 else pMax

private lemma dropSingleBwdFun_surjective {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] (pMax : P) (e : {p : P // p ≠ pMax} ≃o Q)
    (hcard : Fintype.card P = Fintype.card Q + 1) (k : ℕ)
    (T : SetValuedLinearExtension Q k) :
    Function.Surjective (dropSingleBwdFun pMax e k T) := fun p ↦ by
  let xMax : Fin (Fintype.card P + k) := ⟨Fintype.card Q + k, by omega⟩
  by_cases hp : p = pMax
  · subst hp; refine ⟨xMax, ?_⟩
    dsimp only [dropSingleBwdFun, xMax]; split_ifs with hlt <;> [omega; rfl]
  · obtain ⟨i, hi⟩ := T.cellOf_surjective (e ⟨p, hp⟩)
    refine ⟨⟨i.val, by omega⟩, ?_⟩
    dsimp only [dropSingleBwdFun]; split_ifs with hlt <;> [simp [hi]; omega]

private lemma dropSingleBwdFun_lt {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] (pMax : P) (htop : ∀ p : P, p ≤ pMax)
    (e : {p : P // p ≠ pMax} ≃o Q) (hcard : Fintype.card P = Fintype.card Q + 1) (k : ℕ)
    (T : SetValuedLinearExtension Q k) :
    ∀ ⦃x y : Fin (Fintype.card P + k)⦄,
      dropSingleBwdFun pMax e k T x < dropSingleBwdFun pMax e k T y → x < y := fun x y hxy ↦ by
  by_cases hy : y.val < Fintype.card Q + k
  · have hx : x.val < Fintype.card Q + k := by
      by_contra hnx; dsimp only [dropSingleBwdFun] at hxy
      split_ifs at hxy
      exact (htop (dropSingleBwdFun pMax e k T y)).not_gt
        (by simpa [dropSingleBwdFun, hy] using hxy)
    dsimp only [dropSingleBwdFun] at hxy
    split_ifs at hxy
    have hltQ : T.cellOf ⟨x.val, hx⟩ < T.cellOf ⟨y.val, hy⟩ := e.symm.lt_iff_lt.mp hxy
    exact Fin.lt_def.mpr (Fin.lt_def.mp (T.lt_of_cellOf_lt hltQ))
  · have hx : x.val < Fintype.card Q + k := by
      by_contra hnx; dsimp only [dropSingleBwdFun] at hxy
      split_ifs at hxy
      exact (htop _).not_gt hxy
    exact Fin.lt_def.mpr (by omega)

private noncomputable def dropSingleBwd {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] (pMax : P) (htop : ∀ p : P, p ≤ pMax)
    (e : {p : P // p ≠ pMax} ≃o Q) (hcard : Fintype.card P = Fintype.card Q + 1) (k : ℕ)
    (T : SetValuedLinearExtension Q k) : SetValuedLinearExtension P k :=
  SetValuedLinearExtension.ofCellOf (dropSingleBwdFun pMax e k T)
    (dropSingleBwdFun_surjective pMax e hcard k T)
    (dropSingleBwdFun_lt pMax htop e hcard k T)

private noncomputable def dropTopSingleEquiv {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] (pMax : P) (htop : ∀ p : P, p ≤ pMax)
    (e : {p : P // p ≠ pMax} ≃o Q) (hcard : Fintype.card P = Fintype.card Q + 1) (k : ℕ) :
    {S : SetValuedLinearExtension P k // (S pMax).card = 1} ≃ SetValuedLinearExtension Q k := by
  classical
  let xMax : Fin (Fintype.card P + k) := ⟨Fintype.card Q + k, by omega⟩
  have hxMax_eq : xMax = ⟨Fintype.card P + k - 1, by omega⟩ := Fin.ext (by dsimp [xMax]; omega)
  refine
    { toFun := fun ⟨S, h1⟩ ↦ dropSingleFwd pMax htop e hcard k S h1
      invFun := fun T ↦
        have h1 : (dropSingleBwd pMax htop e hcard k T pMax).card = 1 := by
          refine Finset.card_eq_one.mpr ⟨xMax, Finset.ext fun x ↦ ?_⟩
          dsimp only [dropSingleBwd]
          rw [SetValuedLinearExtension.mem_ofCellOf, Finset.mem_singleton]
          refine ⟨fun hgx ↦ ?_, fun hEq ↦ ?_⟩
          · by_cases hx : x.val < Fintype.card Q + k
            · dsimp only [dropSingleBwdFun] at hgx; split_ifs at hgx
              exact absurd hgx (e.symm (T.cellOf ⟨x.val, hx⟩)).2
            · exact Fin.ext (by dsimp only [xMax]; omega)
          · subst hEq; dsimp only [dropSingleBwdFun, xMax]; split_ifs <;> [omega; rfl]
        ⟨dropSingleBwd pMax htop e hcard k T, h1⟩
      left_inv := fun ⟨S, h1⟩ ↦ Subtype.ext <| SetValuedLinearExtension.ext fun p ↦
        Finset.ext fun x ↦ by
          dsimp only [dropSingleBwd, dropSingleFwd]
          rw [SetValuedLinearExtension.mem_ofCellOf, SetValuedLinearExtension.mem_iff_cellOf_eq]
          have hxMax : xMax ∈ S pMax := hxMax_eq ▸ max_entry_mem_of_top S pMax htop (by omega)
          by_cases hx : x.val < Fintype.card Q + k
          · dsimp only [dropSingleBwdFun]; split_ifs
            rw [SetValuedLinearExtension.cellOf_ofCellOf]
            dsimp only [dropSingleFwdFun]; rw [OrderIso.symm_apply_apply]
          · have hxeq : x = xMax := Fin.ext (by dsimp only [xMax]; omega)
            dsimp only [dropSingleBwdFun]; split_ifs
            rw [hxeq, SetValuedLinearExtension.mem_iff_cellOf_eq.mp hxMax]
      right_inv := fun T ↦ SetValuedLinearExtension.ext fun q ↦ Finset.ext fun x ↦ by
        dsimp only [dropSingleFwd]
        rw [SetValuedLinearExtension.mem_ofCellOf, SetValuedLinearExtension.mem_iff_cellOf_eq]
        dsimp only [dropSingleFwdFun]
        have hcell : (dropSingleBwd pMax htop e hcard k T).cellOf ⟨x.val, by omega⟩ =
            (e.symm (T.cellOf x)).1 := by
          dsimp only [dropSingleBwd]
          rw [SetValuedLinearExtension.cellOf_ofCellOf]
          dsimp only [dropSingleBwdFun]; split_ifs with hlt
          · exact congrArg (fun u ↦ (e.symm (T.cellOf u)).1) (Fin.ext rfl)
          · exact absurd x.isLt hlt
        have heval : e ⟨(dropSingleBwd pMax htop e hcard k T).cellOf ⟨x.val, by omega⟩,
            fun hEq ↦ (e.symm (T.cellOf x)).2 (hcell.symm.trans hEq)⟩ = T.cellOf x := by
          calc e ⟨_, _⟩ = e (e.symm (T.cellOf x)) := congrArg e (Subtype.ext hcell)
            _ = T.cellOf x := e.apply_symm_apply _
        rw [heval] }

private noncomputable def dropMultiFwdFun {P : Type*} [PartialOrder P] [Fintype P] (k : ℕ)
    (S : SetValuedLinearExtension P (k + 1)) : Fin (Fintype.card P + k) → P :=
  fun i ↦ S.cellOf ⟨i.val, by omega⟩

private lemma dropMultiFwdFun_surjective {P : Type*} [PartialOrder P] [Fintype P]
    (pMax : P) (htop : ∀ p : P, p ≤ pMax) (k : ℕ)
    (S : SetValuedLinearExtension P (k + 1)) (h2 : 2 ≤ (S pMax).card) :
    Function.Surjective (dropMultiFwdFun k S) := by
  classical
  intro c
  let xMax : Fin (Fintype.card P + (k + 1)) := ⟨Fintype.card P + k, by omega⟩
  have hxMax : xMax ∈ S pMax := by
    have hxMax_eq : xMax = ⟨Fintype.card P + (k + 1) - 1, by omega⟩ := Fin.ext (by dsimp [xMax])
    exact hxMax_eq ▸ max_entry_mem_of_top S pMax htop (by omega)
  by_cases hc : c = pMax
  · subst hc
    obtain ⟨y, hy⟩ := Finset.exists_mem_ne h2 xMax
    have hlt : y.val < Fintype.card P + k := by
      have hv : y.val ≠ xMax.val := fun h ↦ hy.2 (Fin.ext h)
      have := y.isLt; dsimp only [xMax] at hv; omega
    exact ⟨⟨y.val, hlt⟩, SetValuedLinearExtension.mem_iff_cellOf_eq.mp hy.1⟩
  · have hx_ne : S.minEntry c ≠ xMax := fun hEq ↦
      Finset.disjoint_left.mp (S.pairwise_disjoint hc) (S.minEntry_mem c) (hEq ▸ hxMax)
    have hlt : (S.minEntry c).val < Fintype.card P + k := by
      have hv : (S.minEntry c).val ≠ xMax.val := fun h ↦ hx_ne (Fin.ext h)
      have := (S.minEntry c).isLt; dsimp only [xMax] at hv; omega
    refine ⟨⟨(S.minEntry c).val, hlt⟩, ?_⟩
    have hfin : ∀ h', (⟨(S.minEntry c).val, h'⟩ : Fin (Fintype.card P + (k + 1))) =
        S.minEntry c := fun _ ↦ Fin.ext rfl
    dsimp only [dropMultiFwdFun]
    rw [hfin, SetValuedLinearExtension.cellOf_minEntry]

private lemma dropMultiFwdFun_lt {P : Type*} [PartialOrder P] [Fintype P] (k : ℕ)
    (S : SetValuedLinearExtension P (k + 1)) :
    ∀ ⦃x y : Fin (Fintype.card P + k)⦄, dropMultiFwdFun k S x < dropMultiFwdFun k S y → x < y :=
  fun _ _ hxy ↦ Fin.lt_def.mpr (Fin.lt_def.mp (S.lt_of_cellOf_lt hxy))

private noncomputable def dropMultiFwd {P : Type*} [PartialOrder P] [Fintype P]
    (pMax : P) (htop : ∀ p : P, p ≤ pMax) (k : ℕ)
    (S : SetValuedLinearExtension P (k + 1)) (h2 : 2 ≤ (S pMax).card) :
    SetValuedLinearExtension P k :=
  SetValuedLinearExtension.ofCellOf (dropMultiFwdFun k S)
    (dropMultiFwdFun_surjective pMax htop k S h2) (dropMultiFwdFun_lt k S)

private noncomputable def dropMultiBwdFun {P : Type*} [PartialOrder P] [Fintype P]
    (pMax : P) (k : ℕ) (T : SetValuedLinearExtension P k) :
    Fin (Fintype.card P + (k + 1)) → P :=
  fun i ↦ if hi : i.val < Fintype.card P + k then T.cellOf ⟨i.val, hi⟩ else pMax

private lemma dropMultiBwdFun_surjective {P : Type*} [PartialOrder P] [Fintype P]
    (pMax : P) (k : ℕ) (T : SetValuedLinearExtension P k) :
    Function.Surjective (dropMultiBwdFun pMax k T) := fun c ↦ by
  obtain ⟨i, hi⟩ := T.cellOf_surjective c
  refine ⟨⟨i.val, by omega⟩, ?_⟩
  dsimp only [dropMultiBwdFun]; split_ifs with hlt <;> [exact hi; omega]

private lemma dropMultiBwdFun_lt {P : Type*} [PartialOrder P] [Fintype P]
    (pMax : P) (htop : ∀ p : P, p ≤ pMax) (k : ℕ) (T : SetValuedLinearExtension P k) :
    ∀ ⦃x y : Fin (Fintype.card P + (k + 1))⦄,
      dropMultiBwdFun pMax k T x < dropMultiBwdFun pMax k T y → x < y := fun x y hxy ↦ by
  by_cases hy : y.val < Fintype.card P + k
  · have hx : x.val < Fintype.card P + k := by
      by_contra hnx; dsimp only [dropMultiBwdFun] at hxy
      split_ifs at hxy
      exact (htop (T.cellOf ⟨y.val, hy⟩)).not_gt hxy
    dsimp only [dropMultiBwdFun] at hxy
    split_ifs at hxy
    exact Fin.lt_def.mpr (Fin.lt_def.mp (T.lt_of_cellOf_lt hxy))
  · have hx : x.val < Fintype.card P + k := by
      by_contra hnx; dsimp only [dropMultiBwdFun] at hxy
      split_ifs at hxy
      exact (htop _).not_gt hxy
    exact Fin.lt_def.mpr (by omega)

private noncomputable def dropMultiBwd {P : Type*} [PartialOrder P] [Fintype P]
    (pMax : P) (htop : ∀ p : P, p ≤ pMax) (k : ℕ) (T : SetValuedLinearExtension P k) :
    SetValuedLinearExtension P (k + 1) :=
  SetValuedLinearExtension.ofCellOf (dropMultiBwdFun pMax k T)
    (dropMultiBwdFun_surjective pMax k T) (dropMultiBwdFun_lt pMax htop k T)

private noncomputable def dropTopMultiEquiv {P : Type*} [PartialOrder P] [Fintype P]
    (pMax : P) (htop : ∀ p : P, p ≤ pMax) (k : ℕ) :
    {S : SetValuedLinearExtension P (k + 1) // 2 ≤ (S pMax).card} ≃
      SetValuedLinearExtension P k := by
  classical
  let xMax : Fin (Fintype.card P + (k + 1)) := ⟨Fintype.card P + k, by omega⟩
  have hxMax_eq : xMax = ⟨Fintype.card P + (k + 1) - 1, by omega⟩ :=
    Fin.ext (by dsimp [xMax])
  refine
    { toFun := fun ⟨S, h2⟩ ↦ dropMultiFwd pMax htop k S h2
      invFun := fun T ↦
        have h2 : 2 ≤ (dropMultiBwd pMax htop k T pMax).card := by
          let i0 : Fin (Fintype.card P + (k + 1)) := ⟨(T.minEntry pMax).val, by omega⟩
          have hi0 : i0 ∈ dropMultiBwd pMax htop k T pMax := by
            dsimp only [dropMultiBwd]
            rw [SetValuedLinearExtension.mem_ofCellOf]
            dsimp only [dropMultiBwdFun, i0]; split_ifs with hlt
            · exact SetValuedLinearExtension.cellOf_minEntry T pMax
            · exact absurd (T.minEntry pMax).isLt hlt
          have hx : xMax ∈ dropMultiBwd pMax htop k T pMax := by
            dsimp only [dropMultiBwd]
            rw [SetValuedLinearExtension.mem_ofCellOf]
            dsimp only [dropMultiBwdFun, xMax]; split_ifs <;> [omega; rfl]
          have hne : i0 ≠ xMax := fun h ↦ by
            have hv := congrArg Fin.val h; have := (T.minEntry pMax).isLt
            have hi0v : i0.val = (T.minEntry pMax).val := rfl
            have hxv : xMax.val = Fintype.card P + k := rfl
            omega
          exact Nat.succ_le_of_lt (Finset.one_lt_card.mpr ⟨i0, hi0, xMax, hx, hne⟩)
        ⟨dropMultiBwd pMax htop k T, h2⟩
      left_inv := fun ⟨S, h2⟩ ↦ Subtype.ext <| SetValuedLinearExtension.ext fun c ↦
        Finset.ext fun x ↦ by
          dsimp only [dropMultiBwd, dropMultiFwd]
          rw [SetValuedLinearExtension.mem_ofCellOf, SetValuedLinearExtension.mem_iff_cellOf_eq]
          have hxMax : xMax ∈ S pMax := hxMax_eq ▸ max_entry_mem_of_top S pMax htop (by omega)
          by_cases hx : x.val < Fintype.card P + k
          · dsimp only [dropMultiBwdFun]; split_ifs
            rw [SetValuedLinearExtension.cellOf_ofCellOf]
            dsimp only [dropMultiFwdFun]
            have hx_eq : (⟨x.val, by omega⟩ : Fin (Fintype.card P + (k + 1))) = x := Fin.ext rfl
            rw [hx_eq]
          · have hxeq : x = xMax := Fin.ext (by dsimp only [xMax]; omega)
            dsimp only [dropMultiBwdFun]; split_ifs
            rw [hxeq, SetValuedLinearExtension.mem_iff_cellOf_eq.mp hxMax]
      right_inv := fun T ↦ SetValuedLinearExtension.ext fun c ↦ Finset.ext fun x ↦ by
        dsimp only [dropMultiFwd, dropMultiBwd]
        rw [SetValuedLinearExtension.mem_ofCellOf, SetValuedLinearExtension.mem_iff_cellOf_eq]
        dsimp only [dropMultiFwdFun]
        rw [SetValuedLinearExtension.cellOf_ofCellOf]
        dsimp only [dropMultiBwdFun]; split_ifs with hlt
        · have hx' : (⟨x.val, hlt⟩ : Fin (Fintype.card P + k)) = x := Fin.ext rfl
          rw [hx']
        · exact absurd x.isLt hlt }

/-! ### Near-rectangular shapes $\bigsqcup_{2b + 1 + k = n} \mathrm{SYT}^{+k}(b + 1, b)$ -/

/-- Index `(b, k)` satisfying `2 * b + 1 + k = n` for `TwoRowPlusOneZeroFixedTotal n`. -/
@[ext]
structure TwoRowPlusOneZeroIndex (n : ℕ) where
  /-- Number of columns in the second row of `(b + 1, b)`. -/
  b : ℕ
  /-- Number of extra entries in the set-valued tableau. -/
  k : ℕ
  /-- Total-entry constraint `2 * b + 1 + k = n`. -/
  two_mul_add_one_add : 2 * b + 1 + k = n
  deriving DecidableEq

noncomputable instance TwoRowPlusOneZeroIndex.instFintype (n : ℕ) :
    Fintype (TwoRowPlusOneZeroIndex n) := by
  classical
  exact Fintype.ofInjective
    (fun p : TwoRowPlusOneZeroIndex n ↦
      (⟨p.b, by have := p.two_mul_add_one_add; omega⟩ : Fin (n + 1)))
    fun p q h ↦ by
      have hb : p.b = q.b := congrArg Fin.val h
      cases p; cases q; dsimp only at hb; subst hb; congr 1; omega

/-- The disjoint union $\bigsqcup_{2b + 1 + k = n} \mathrm{SYT}^{+k}(b + 1, b)$ of near-rectangular
two-row set-valued standard Young tableaux with $n$ total entries. -/
abbrev TwoRowPlusOneZeroFixedTotal (n : ℕ) : Type :=
  Σ p : TwoRowPlusOneZeroIndex n, SetValuedSYT (twoRow (p.b + 1) p.b (Nat.le_succ _)) p.k

private lemma mem_twoRowRect_max {b : ℕ} (hb : 1 ≤ b) : (1, b - 1) ∈ (twoRowRect b).cells :=
  (mem_twoRow_iff le_rfl).mpr (Or.inr ⟨rfl, by omega⟩)

private lemma le_twoRowRect_max {b : ℕ} (hb : 1 ≤ b) (c : ↥(twoRowRect b).cells) :
    c ≤ ⟨(1, b - 1), mem_twoRowRect_max hb⟩ := by
  rcases c with ⟨⟨i, j⟩, hc⟩
  change i ≤ 1 ∧ j ≤ b - 1
  rcases (mem_twoRow_iff le_rfl).mp hc with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by omega, by omega⟩

private def rectEraseMaxIso (b : ℕ) (hb : 1 ≤ b) :
    {c : ↥(twoRowRect b).cells // c ≠ ⟨(1, b - 1), mem_twoRowRect_max hb⟩} ≃o
      ↥(twoRow ((b - 1) + 1) (b - 1) (Nat.le_succ _)).cells where
  toFun c := ⟨c.1.1, by
    rcases (mem_twoRow_iff le_rfl).mp c.1.2 with ⟨hr, hj⟩ | ⟨hr, hj⟩
    · exact (mem_twoRow_iff (Nat.le_succ _)).mpr (Or.inl ⟨hr, by omega⟩)
    · have hne : c.1.1.2 ≠ b - 1 := fun hcol ↦ c.2 (Subtype.ext (Prod.ext hr hcol))
      exact (mem_twoRow_iff (Nat.le_succ _)).mpr (Or.inr ⟨hr, by omega⟩)⟩
  invFun c := ⟨⟨c.1, by
    rcases (mem_twoRow_iff (Nat.le_succ _)).mp c.2 with ⟨hr, hj⟩ | ⟨hr, hj⟩
    · exact (mem_twoRow_iff le_rfl).mpr (Or.inl ⟨hr, by omega⟩)
    · exact (mem_twoRow_iff le_rfl).mpr (Or.inr ⟨hr, by omega⟩)⟩, fun hEq ↦ by
    have := congrArg (fun u : ↥(twoRowRect b).cells ↦ u.1) hEq
    rcases (mem_twoRow_iff (Nat.le_succ _)).mp c.2 with ⟨_, _⟩ | ⟨_, hj⟩
    · simp_all
    · simp_all⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Canonical equivalence between `TwoRowRectFixedTotal (n + 1)` and
`TwoRowPlusOneZeroFixedTotal n ⊕ TwoRowRectFixedTotal n` for $1 \le n$, partitioning by whether
entry $n$ is alone in the bottom-right cell `(1, b - 1)`. -/
noncomputable def TwoRowPlusOneZeroFixedTotal.equivTwoRowRectSucc {n : ℕ} (_hn : 1 ≤ n) :
    TwoRowRectFixedTotal (n + 1) ≃ TwoRowPlusOneZeroFixedTotal n ⊕ TwoRowRectFixedTotal n := by
  classical
  let Q (p : TwoRowRectIndex (n + 1)) (S : SetValuedSYT (twoRowRect p.b) p.k) : Prop :=
    (S ⟨(1, p.b - 1), mem_twoRowRect_max p.one_le_b⟩).card = 1
  let eLeftIdx : TwoRowRectIndex (n + 1) ≃ TwoRowPlusOneZeroIndex n :=
    { toFun := fun p ↦ ⟨p.b - 1, p.k, by have := p.one_le_b; have := p.two_mul_add; omega⟩
      invFun := fun q ↦ ⟨q.b + 1, q.k, Nat.succ_pos _, by have := q.two_mul_add_one_add; omega⟩
      left_inv := fun p ↦ TwoRowRectIndex.ext (by dsimp only; have := p.one_le_b; omega) rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have eLeft : (Σ p, {S : SetValuedSYT (twoRowRect p.b) p.k // Q p S}) ≃
      TwoRowPlusOneZeroFixedTotal n :=
    Equiv.sigmaCongr eLeftIdx fun p ↦
      dropTopSingleEquiv
        (P := ↥(twoRowRect p.b).cells)
        (Q := ↥(twoRow ((eLeftIdx p).b + 1) (eLeftIdx p).b (Nat.le_succ _)).cells)
        ⟨(1, p.b - 1), mem_twoRowRect_max p.one_le_b⟩
        (le_twoRowRect_max p.one_le_b) (rectEraseMaxIso p.b p.one_le_b)
        (by
          change Fintype.card ↥(twoRowRect p.b).cells =
            Fintype.card ↥(twoRow (p.b - 1 + 1) (p.b - 1) (Nat.le_succ _)).cells + 1
          rw [SetValuedSYT.card_cells_eq, SetValuedSYT.card_cells_eq, card_twoRow, card_twoRow]
          have := p.one_le_b; omega)
        p.k
  have hEmptyR : ∀ p : TwoRowRectIndex (n + 1), ¬ 1 ≤ p.k →
      IsEmpty {S : SetValuedSYT (twoRowRect p.b) p.k // ¬ Q p S} := fun p hk ↦
    ⟨fun ⟨S, hne⟩ ↦ hk <| one_le_extra_of_two_le_card_cell S
        (c₀ := ⟨(1, p.b - 1), mem_twoRowRect_max p.one_le_b⟩) <| by
      have hpos : 0 < (S ⟨(1, p.b - 1), mem_twoRowRect_max p.one_le_b⟩).card :=
        Finset.card_pos.mpr (S.nonempty_apply _)
      dsimp only [Q] at hne; omega⟩
  let eRightIdx : {p : TwoRowRectIndex (n + 1) // 1 ≤ p.k} ≃ TwoRowRectIndex n :=
    { toFun := fun p ↦
        ⟨p.1.b, p.1.k - 1, p.1.one_le_b, by have := p.1.two_mul_add; have := p.2; omega⟩
      invFun := fun q ↦
        ⟨⟨q.b, q.k + 1, q.one_le_b, by have := q.two_mul_add; omega⟩, Nat.succ_pos _⟩
      left_inv := fun p ↦ Subtype.ext (TwoRowRectIndex.ext rfl (Nat.sub_add_cancel p.2))
      right_inv := fun ⟨_, _, _, _⟩ ↦ TwoRowRectIndex.ext rfl rfl }
  have eRight : (Σ p, {S : SetValuedSYT (twoRowRect p.b) p.k // ¬ Q p S}) ≃
      TwoRowRectFixedTotal n :=
    (sigmaFilterIndexEquiv (fun p ↦ 1 ≤ p.k) hEmptyR).trans <|
      Equiv.sigmaCongr eRightIdx fun p ↦
        let hk : p.1.k = (eRightIdx p).k + 1 := by
          have hk_eq : (eRightIdx p).k = p.1.k - 1 := rfl
          have := p.2; omega
        let eGe : {S : SetValuedSYT (twoRowRect p.1.b) p.1.k // ¬ Q p.1 S} ≃
            {S : SetValuedSYT (twoRowRect (eRightIdx p).b) ((eRightIdx p).k + 1) //
              2 ≤ (S ⟨(1, p.1.b - 1), mem_twoRowRect_max p.1.one_le_b⟩).card} :=
          { toFun := fun ⟨S, hne⟩ ↦ ⟨castExtraEquiv hk S, by
              have hpos : 0 < (S ⟨(1, p.1.b - 1), mem_twoRowRect_max p.1.one_le_b⟩).card :=
                Finset.card_pos.mpr (S.nonempty_apply _)
              dsimp only [Q] at hne
              rw [card_castExtraEquiv]
              omega⟩
            invFun := fun ⟨S, h2⟩ ↦ ⟨castExtraEquiv hk.symm S, fun h1 ↦ by
              dsimp only [Q] at h1
              rw [card_castExtraEquiv] at h1
              omega⟩
            left_inv := fun ⟨S, _⟩ ↦ Subtype.ext (castExtraEquiv_symm_cancel hk S)
            right_inv := fun ⟨S, _⟩ ↦ Subtype.ext (castExtraEquiv_symm_cancel hk.symm S) }
        eGe.trans (dropTopMultiEquiv (P := ↥(twoRowRect (eRightIdx p).b).cells)
          ⟨(1, p.1.b - 1), mem_twoRowRect_max p.1.one_le_b⟩
          (le_twoRowRect_max p.1.one_le_b) (eRightIdx p).k)
  exact (sigmaSplitEquiv Q).trans (Equiv.sumCongr eLeft eRight)

/-- Unrestricted sum equivalence for `TwoRowPlusOneZeroFixedTotal n`. -/
def TwoRowPlusOneZeroFixedTotal.equivUnrestricted (n : ℕ) :
    TwoRowPlusOneZeroFixedTotal n ≃
      Σ p : {p : ℕ × ℕ // 2 * p.1 + 1 + p.2 = n},
        SetValuedSYT (twoRow (p.1.1 + 1) p.1.1 (Nat.le_succ _)) p.1.2 where
  toFun T := ⟨⟨(T.1.b, T.1.k), T.1.two_mul_add_one_add⟩, T.2⟩
  invFun T := ⟨⟨T.1.1.1, T.1.1.2, T.1.2⟩, T.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- First identity of `\label{cor:More shapes}` (Eq. (304)): for all $n \ge 2$,
`Fintype.card (TwoRowPlusOneZeroFixedTotal n) = catalan n - catalan (n - 1)`. -/
theorem card_twoRowPlusOneZeroFixedTotal {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (TwoRowPlusOneZeroFixedTotal n) = catalan n - catalan (n - 1) := by
  have h := Fintype.card_congr (TwoRowPlusOneZeroFixedTotal.equivTwoRowRectSucc (n := n) (by omega))
  rw [Fintype.card_sum, card_twoRowRectFixedTotal_eq_catalan (by omega),
    card_twoRowRectFixedTotal_eq_catalan hn, show n + 1 - 1 = n by omega] at h
  omega

/-- Cleared-denominator identity for Eq. (304): for all $n \ge 2$,
`(n + 1) * (catalan n - catalan (n - 1)) = 3 * (2 * n - 2).choose n`. -/
theorem succ_mul_catalan_sub_catalan {n : ℕ} (hn : 2 ≤ n) :
    (n + 1) * (catalan n - catalan (n - 1)) = 3 * (2 * n - 2).choose n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 - 1 = m + 1 by omega, show 2 * (m + 2) - 2 = 2 * m + 2 by omega,
    show m + 2 + 1 = m + 3 by omega]
  have hcat := Nat.add_two_mul_catalan_succ (m + 1)
  rw [show m + 1 + 2 = m + 3 by omega, show 2 * (m + 1) + 1 = 2 * m + 3 by omega] at hcat
  have hsub : (m + 3) * (catalan (m + 2) - catalan (m + 1)) = 3 * (m + 1) * catalan (m + 1) := by
    rw [Nat.mul_sub_left_distrib, hcat, ← Nat.mul_sub_right_distrib,
      show 2 * (2 * m + 3) - (m + 3) = 3 * (m + 1) by omega]
  have hcb : (2 * m + 2).choose (m + 1) = (m + 2) * catalan (m + 1) := by
    simpa [Nat.centralBinom_eq_two_mul_choose, show 2 * (m + 1) = 2 * m + 2 by omega] using
      (succ_mul_catalan_eq_centralBinom (m + 1)).symm
  have hch := Nat.choose_succ_right_eq (2 * m + 2) (m + 1)
  rw [show m + 1 + 1 = m + 2 by omega, show 2 * m + 2 - (m + 1) = m + 1 by omega, hcb] at hch
  have hch2 : (2 * m + 2).choose (m + 2) = (m + 1) * catalan (m + 1) :=
    Nat.eq_of_mul_eq_mul_right (Nat.succ_pos (m + 1)) (by rw [Nat.succ_eq_add_one, hch]; ring)
  rw [hsub, hch2]; ring

/-- Division form of Eq. (304): for all $n \ge 2$,
`Fintype.card (TwoRowPlusOneZeroFixedTotal n) = 3 * (2 * n - 2).choose n / (n + 1)`. -/
theorem card_twoRowPlusOneZeroFixedTotal_eq_div {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (TwoRowPlusOneZeroFixedTotal n) = 3 * (2 * n - 2).choose n / (n + 1) := by
  rw [card_twoRowPlusOneZeroFixedTotal hn]
  exact Nat.eq_div_of_mul_eq_right (Nat.succ_ne_zero n) (succ_mul_catalan_sub_catalan hn)

/-! ### Skew two-row shapes $\bigsqcup_{1 \le b,\, 2b + k = n} \mathrm{SYT}^{+k}((b + 1, b) / (1))$
and Eq. (305) erratum -/

/-- Index `(b, k)` satisfying `1 ≤ b ∧ 2 * b + k = n` for `TwoRowSkewOneFixedTotal n`. -/
@[ext]
structure TwoRowSkewOneIndex (n : ℕ) where
  /-- Number of columns in the second row of `(b + 1, b)/(1)`. -/
  b : ℕ
  /-- Number of extra entries in the set-valued skew tableau. -/
  k : ℕ
  /-- Minimum column condition `1 ≤ b`. -/
  one_le_b : 1 ≤ b
  /-- Total-entry constraint `2 * b + k = n`. -/
  two_mul_add : 2 * b + k = n
  deriving DecidableEq

noncomputable instance TwoRowSkewOneIndex.instFintype (n : ℕ) :
    Fintype (TwoRowSkewOneIndex n) := by
  classical
  exact Fintype.ofInjective
    (fun p : TwoRowSkewOneIndex n ↦
      (⟨p.b, by have := p.two_mul_add; omega⟩ : Fin (n + 1)))
    fun p q h ↦ by
      have hb : p.b = q.b := congrArg Fin.val h
      cases p; cases q; dsimp only at hb; subst hb; congr 1; omega

/-- The disjoint union $\bigsqcup_{1 \le b,\, 2b + k = n} \mathrm{SYT}^{+k}((b + 1, b) / (1))$ of
skew two-row set-valued standard Young tableaux with $n$ total entries. -/
abbrev TwoRowSkewOneFixedTotal (n : ℕ) : Type :=
  Σ p : TwoRowSkewOneIndex n,
    SkewSetValuedSYT (twoRow 1 0 (Nat.zero_le 1)) (twoRow (p.b + 1) p.b (Nat.le_succ _)) p.k

private lemma one_zero_le_twoRow_succ (b : ℕ) :
    twoRow 1 0 (Nat.zero_le 1) ≤ twoRow (b + 1) b (Nat.le_succ _) := by
  intro c hc; rw [mem_twoRow_iff] at hc ⊢
  rcases hc with ⟨h0, hj⟩ | ⟨_, hj⟩
  · exact Or.inl ⟨h0, by omega⟩
  · omega

/-- For $1 \le n$, `TwoRowSkewOneFixedTotal n` is equivalent to the unrestricted disjoint union over
all `2 * b + k = n` because `(1, 0)/(1)` is empty and $n > 0$. -/
def TwoRowSkewOneFixedTotal.equivUnrestricted {n : ℕ} (hn : 1 ≤ n) :
    TwoRowSkewOneFixedTotal n ≃
      Σ p : TwoRowRectUnrestrictedIndex n,
        SkewSetValuedSYT (twoRow 1 0 (Nat.zero_le 1))
          (twoRow (p.b + 1) p.b (Nat.le_succ _)) p.k where
  toFun T := ⟨⟨T.1.b, T.1.k, T.1.two_mul_add⟩, T.2⟩
  invFun T :=
    have hb : 1 ≤ T.1.b := by
      by_contra hnb
      rcases T with ⟨⟨b, k, hbk⟩, S⟩; change ¬ 1 ≤ b at hnb; change 2 * b + k = n at hbk
      obtain rfl : b = 0 := by omega
      have : IsEmpty
          ↥((twoRow 1 0 (Nat.zero_le 1)).cells \ (twoRow 1 0 (Nat.zero_le 1)).cells) :=
        ⟨fun x ↦ absurd x.2 (by simp)⟩
      exact (SetValuedLinearExtension.isEmpty_of_isEmpty (by omega : 0 < k)).false S
    ⟨⟨T.1.b, T.1.k, hb, T.1.two_mul_add⟩, T.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma mem_twoRowPlusOne_min (b : ℕ) :
    (0, 0) ∈ (twoRow (b + 1) b (Nat.le_succ _)).cells :=
  (mem_twoRow_iff (Nat.le_succ _)).mpr (Or.inl ⟨rfl, Nat.succ_pos _⟩)

private lemma dual_le_min (b : ℕ) (c : (↥(twoRow (b + 1) b (Nat.le_succ _)).cells)ᵒᵈ) :
    c ≤ OrderDual.toDual ⟨(0, 0), mem_twoRowPlusOne_min b⟩ :=
  OrderDual.le_toDual.mpr (Subtype.mk_le_mk.mpr ⟨Nat.zero_le _, Nat.zero_le _⟩)

private def plusOneEraseMinIso (b : ℕ) :
    {c : (↥(twoRow (b + 1) b (Nat.le_succ _)).cells)ᵒᵈ //
        c ≠ OrderDual.toDual ⟨(0, 0), mem_twoRowPlusOne_min b⟩} ≃o
      (↥((twoRow (b + 1) b (Nat.le_succ _)).cells \ (twoRow 1 0 (Nat.zero_le 1)).cells))ᵒᵈ where
  toFun c := OrderDual.toDual ⟨(OrderDual.ofDual c.1).1, Finset.mem_sdiff.mpr
    ⟨(OrderDual.ofDual c.1).2, fun h10 ↦ by
      rw [YoungDiagram.mem_cells, mem_twoRow_iff] at h10
      rcases h10 with ⟨hr, hj⟩ | ⟨_, hj⟩
      · exact c.2 (congrArg OrderDual.toDual (Subtype.ext (Prod.ext hr (Nat.lt_one_iff.mp hj))))
      · omega⟩⟩
  invFun c :=
    ⟨OrderDual.toDual ⟨(OrderDual.ofDual c).1, (Finset.mem_sdiff.mp (OrderDual.ofDual c).2).1⟩,
      fun hEq ↦ (Finset.mem_sdiff.mp (OrderDual.ofDual c).2).2 <| by
        have hv := congrArg (fun u : (↥(twoRow (b + 1) b (Nat.le_succ _)).cells)ᵒᵈ ↦
          (OrderDual.ofDual u).1) hEq
        change (OrderDual.ofDual c).1 = (0, 0) at hv
        rw [hv]; exact (mem_twoRow_iff (Nat.zero_le 1)).mpr (Or.inl ⟨rfl, zero_lt_one⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Canonical equivalence `TwoRowPlusOneZeroFixedTotal (n + 1) ≃ TwoRowSkewOneFixedTotal n ⊕
TwoRowPlusOneZeroFixedTotal n` for $1 \le n$, partitioning by whether entry $0$ is alone in
`(0, 0)`. -/
noncomputable def TwoRowSkewOneFixedTotal.equivTwoRowPlusOneZeroSucc {n : ℕ} (hn : 1 ≤ n) :
    TwoRowPlusOneZeroFixedTotal (n + 1) ≃
      TwoRowSkewOneFixedTotal n ⊕ TwoRowPlusOneZeroFixedTotal n := by
  classical
  let Q (p : TwoRowPlusOneZeroIndex (n + 1))
      (S : SetValuedSYT (twoRow (p.b + 1) p.b (Nat.le_succ _)) p.k) : Prop :=
    (S ⟨(0, 0), mem_twoRowPlusOne_min p.b⟩).card = 1
  have hEmptyL : ∀ p : TwoRowPlusOneZeroIndex (n + 1), ¬ 1 ≤ p.b →
      IsEmpty {S : SetValuedSYT (twoRow (p.b + 1) p.b (Nat.le_succ _)) p.k // Q p S} := by
    intro p hnb
    rcases p with ⟨b, k, hbk⟩; dsimp only at hnb ⊢
    obtain rfl : b = 0 := by omega
    refine ⟨fun ⟨S, h1⟩ ↦ ?_⟩
    have hsum := S.sum_card
    have hcard1 : Fintype.card ↥(twoRow (0 + 1) 0 (Nat.le_succ _)).cells = 1 := by
      rw [SetValuedSYT.card_cells_eq, card_twoRow]
    have hu : (Finset.univ : Finset ↥(twoRow (0 + 1) 0 (Nat.le_succ _)).cells) =
        {⟨(0, 0), mem_twoRowPlusOne_min 0⟩} := by
      ext c; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      rcases (mem_twoRow_iff (Nat.le_succ _)).mp c.2 with ⟨hr, hj⟩ | ⟨_, hj⟩
      · exact Subtype.ext (Prod.ext hr (Nat.lt_one_iff.mp hj))
      · omega
    dsimp only [Q] at h1
    rw [hu, Finset.sum_singleton] at hsum; omega
  let eLeftIdx : {p : TwoRowPlusOneZeroIndex (n + 1) // 1 ≤ p.b} ≃ TwoRowSkewOneIndex n :=
    { toFun := fun p ↦ ⟨p.1.b, p.1.k, p.2, by have := p.1.two_mul_add_one_add; omega⟩
      invFun := fun q ↦ ⟨⟨q.b, q.k, by have := q.two_mul_add; omega⟩, q.one_le_b⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have eLeft : (Σ p, {S : SetValuedSYT (twoRow (p.b + 1) p.b (Nat.le_succ _)) p.k // Q p S}) ≃
      TwoRowSkewOneFixedTotal n :=
    (sigmaFilterIndexEquiv (fun p ↦ 1 ≤ p.b) hEmptyL).trans <|
      Equiv.sigmaCongr eLeftIdx fun p ↦
        let P₀ := ↥(twoRow (p.1.b + 1) p.1.b (Nat.le_succ _)).cells
        let Q₀ := ↥((twoRow (p.1.b + 1) p.1.b (Nat.le_succ _)).cells \
          (twoRow 1 0 (Nat.zero_le 1)).cells)
        let eDual :
            {S : SetValuedLinearExtension P₀ p.1.k //
              (S ⟨(0, 0), mem_twoRowPlusOne_min p.1.b⟩).card = 1} ≃
            {S : SetValuedLinearExtension P₀ᵒᵈ p.1.k //
              (S (OrderDual.toDual ⟨(0, 0), mem_twoRowPlusOne_min p.1.b⟩)).card = 1} :=
          (dualEquiv P₀ p.1.k).subtypeEquiv fun S ↦ by
            rw [card_dualEquiv_apply]
        let eDrop :
            {S : SetValuedLinearExtension P₀ᵒᵈ p.1.k //
              (S (OrderDual.toDual ⟨(0, 0), mem_twoRowPlusOne_min p.1.b⟩)).card = 1} ≃
            SetValuedLinearExtension Q₀ᵒᵈ p.1.k :=
          dropTopSingleEquiv (P := P₀ᵒᵈ) (Q := Q₀ᵒᵈ)
            (OrderDual.toDual ⟨(0, 0), mem_twoRowPlusOne_min p.1.b⟩)
            (dual_le_min p.1.b) (plusOneEraseMinIso p.1.b)
            (by
              have hc1 : (twoRow (p.1.b + 1) p.1.b (Nat.le_succ _)).cells.card =
                  (twoRow (p.1.b + 1) p.1.b (Nat.le_succ _)).card :=
                (Fintype.card_coe _).symm.trans (SetValuedSYT.card_cells_eq _)
              have hc2 : (twoRow 1 0 (Nat.zero_le 1)).cells.card =
                  (twoRow 1 0 (Nat.zero_le 1)).card :=
                (Fintype.card_coe _).symm.trans (SetValuedSYT.card_cells_eq _)
              dsimp only [P₀, Q₀]
              rw [Fintype.card_congr OrderDual.ofDual, Fintype.card_congr OrderDual.ofDual,
                Fintype.card_coe, Fintype.card_coe,
                Finset.card_sdiff_of_subset
                  (Finset.coe_subset.mp (one_zero_le_twoRow_succ p.1.b)),
                hc1, hc2, card_twoRow, card_twoRow]
              omega)
            p.1.k
        (eDual.trans eDrop).trans (dualEquiv Q₀ p.1.k).symm
  have hEmptyR : ∀ p : TwoRowPlusOneZeroIndex (n + 1), ¬ 1 ≤ p.k →
      IsEmpty {S : SetValuedSYT (twoRow (p.b + 1) p.b (Nat.le_succ _)) p.k // ¬ Q p S} := by
    intro p hnk
    refine ⟨fun ⟨S, hne⟩ ↦ hnk <| one_le_extra_of_two_le_card_cell S
        (c₀ := ⟨(0, 0), mem_twoRowPlusOne_min p.b⟩) <| by
      have hpos : 0 < (S ⟨(0, 0), mem_twoRowPlusOne_min p.b⟩).card :=
        Finset.card_pos.mpr (S.nonempty_apply _)
      dsimp only [Q] at hne; omega⟩
  let eRightIdx : {p : TwoRowPlusOneZeroIndex (n + 1) // 1 ≤ p.k} ≃ TwoRowPlusOneZeroIndex n :=
    { toFun := fun p ↦
        ⟨p.1.b, p.1.k - 1, by have := p.1.two_mul_add_one_add; have := p.2; omega⟩
      invFun := fun q ↦
        ⟨⟨q.b, q.k + 1, by have := q.two_mul_add_one_add; omega⟩, Nat.succ_pos _⟩
      left_inv := fun p ↦ by
        rcases p with ⟨⟨b, k, hbk⟩, hk⟩
        exact Subtype.ext (TwoRowPlusOneZeroIndex.ext rfl (Nat.sub_add_cancel hk))
      right_inv := fun ⟨_, _, _⟩ ↦ TwoRowPlusOneZeroIndex.ext rfl rfl }
  have eRight : (Σ p, {S : SetValuedSYT (twoRow (p.b + 1) p.b (Nat.le_succ _)) p.k // ¬ Q p S}) ≃
      TwoRowPlusOneZeroFixedTotal n :=
    (sigmaFilterIndexEquiv (fun p ↦ 1 ≤ p.k) hEmptyR).trans <|
      Equiv.sigmaCongr eRightIdx fun p ↦
        let P₀ := ↥(twoRow (p.1.b + 1) p.1.b (Nat.le_succ _)).cells
        let hk : p.1.k = (eRightIdx p).k + 1 := by
          have hk_eq : (eRightIdx p).k = p.1.k - 1 := rfl
          have := p.2; omega
        let eDual : {S : SetValuedSYT (twoRow (p.1.b + 1) p.1.b (Nat.le_succ _)) p.1.k //
              ¬ Q p.1 S} ≃
            {S : SetValuedLinearExtension P₀ᵒᵈ ((eRightIdx p).k + 1) //
              2 ≤ (S (OrderDual.toDual ⟨(0, 0), mem_twoRowPlusOne_min p.1.b⟩)).card} :=
          { toFun := fun ⟨S, hne⟩ ↦ ⟨castExtraEquiv hk (dualEquiv P₀ p.1.k S), by
              have hpos : 0 < (S ⟨(0, 0), mem_twoRowPlusOne_min p.1.b⟩).card :=
                Finset.card_pos.mpr (S.nonempty_apply _)
              dsimp only [Q] at hne
              rw [card_castExtraEquiv, card_dualEquiv_apply]
              omega⟩
            invFun := fun ⟨S, h2⟩ ↦ ⟨(dualEquiv P₀ p.1.k).symm (castExtraEquiv hk.symm S),
              fun h1 ↦ by
                dsimp only [Q] at h1
                have hcd := card_dualEquiv_apply p.1.k
                  ((dualEquiv P₀ p.1.k).symm (castExtraEquiv hk.symm S))
                  ⟨(0, 0), mem_twoRowPlusOne_min p.1.b⟩
                rw [Equiv.apply_symm_apply, card_castExtraEquiv] at hcd
                omega⟩
            left_inv := fun ⟨S, _⟩ ↦ Subtype.ext <| by
              dsimp only
              rw [castExtraEquiv_symm_cancel hk, Equiv.symm_apply_apply]
            right_inv := fun ⟨S, _⟩ ↦ Subtype.ext <| by
              dsimp only
              rw [Equiv.apply_symm_apply, castExtraEquiv_symm_cancel hk.symm] }
        (eDual.trans (dropTopMultiEquiv (P := P₀ᵒᵈ)
          (OrderDual.toDual ⟨(0, 0), mem_twoRowPlusOne_min p.1.b⟩)
          (dual_le_min p.1.b) (eRightIdx p).k)).trans (dualEquiv P₀ (eRightIdx p).k).symm
  exact (sigmaSplitEquiv Q).trans (Equiv.sumCongr eLeft eRight)

/-- Repaired second identity of `\label{cor:More shapes}` (Eq. (305) repaired): for all $n \ge 2$,
`Fintype.card (TwoRowSkewOneFixedTotal n) = catalan (n + 1) - 2 * catalan n + catalan (n - 1)`. -/
theorem card_twoRowSkewOneFixedTotal {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (TwoRowSkewOneFixedTotal n) =
      catalan (n + 1) - 2 * catalan n + catalan (n - 1) := by
  have h := Fintype.card_congr
    (TwoRowSkewOneFixedTotal.equivTwoRowPlusOneZeroSucc (n := n) (by omega))
  rw [Fintype.card_sum, card_twoRowPlusOneZeroFixedTotal (by omega),
    card_twoRowPlusOneZeroFixedTotal hn, show n + 1 - 1 = n by omega] at h
  have hle1 : catalan (n - 1) ≤ catalan n := by
    have h1 := Nat.add_two_mul_catalan_succ (n - 1)
    rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega] at h1
    exact Nat.le_of_mul_le_mul_left (by rw [h1]; exact Nat.mul_le_mul_right _ (by omega))
      (Nat.succ_pos n)
  have hle2 : 2 * catalan n ≤ catalan (n + 1) := by
    have h1 := Nat.add_two_mul_catalan_succ n
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos (n + 1))
    rw [h1]
    calc (n + 2) * (2 * catalan n) = (2 * n + 4) * catalan n := by ring
      _ ≤ (2 * (2 * n + 1)) * catalan n := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Counterexample to Eq. (305) of `\label{cor:More shapes}` as written in `arXiv:2410.04860v2`:
at $n = 3$, `Fintype.card (TwoRowSkewOneFixedTotal 3) = 6`, whereas the paper's unshifted RHS
`catalan 3 - 2 * catalan 2 + catalan 1` equals $2$. -/
theorem erratum_eq_305_counterexample_three :
    Fintype.card (TwoRowSkewOneFixedTotal 3) = 6 ∧
      6 ≠ catalan 3 - 2 * catalan 2 + catalan 1 := by
  have h := card_twoRowSkewOneFixedTotal (n := 3) (by decide)
  have h4 : catalan 4 = 14 := by
    have := Nat.add_two_mul_catalan_succ 3
    rw [show 3 + 1 = 4 by rfl, catalan_three] at this; omega
  rw [h4, catalan_three, catalan_two] at h
  refine ⟨h, ?_⟩
  rw [catalan_three, catalan_two, catalan_one]; decide

end Papers.arxiv_2410_04860
