module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel Chen, "Alternative Proof of the Determinant of Complete Non-Ambiguous Trees",
arXiv:2404.04058 (v1), https://arxiv.org/abs/2404.04058v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Order-Preserving Subset Interweaving Signs and Block Matrix Determinants

This module formalizes the subset-interweaving bijections, permutation signs, and block
determinant identities used in Step 3 of Proposition 4.2 of Daniel Chen, *Alternative Proof of
the Determinant of Complete Non-Ambiguous Trees* (`arXiv:2404.04058v1`).

## Main declarations

- `Papers.arxiv_2404_04058.card_compl_eq_sub`,
  `Papers.arxiv_2404_04058.subsetSplitEquiv` (`_def`, `_inl`, `_inr`, `_inl_mem`,
  `_inr_notMem`, `_inl_lt_inl`, `_inr_lt_inr`, `_symm_of_mem`, `_symm_of_notMem`,
  `_inl_zero`, `_inl_eq_zero_iff`, `_inr_zero`, `_inr_eq_zero_iff`): order-preserving bijection
  `Fin k ⊕ Fin (n - k) ≃ Fin n` enumerating `S` on the left and `Sᶜ` on the right.
- `Papers.arxiv_2404_04058.stdBlockEquiv`, `Papers.arxiv_2404_04058.subsetSplitPerm`, and
  `Papers.arxiv_2404_04058.sign_subsetSplitPerm`: canonical block equivalence and subset-split
  permutation on `Fin n` with exact sign `(-1) ^ (∑ x ∈ S, x.val + k * (k - 1) / 2)`.
- `Papers.arxiv_2404_04058.sign_subsetSplitEquiv_trans_symm`,
  `Papers.arxiv_2404_04058.card_insert_zero_eq`, and
  `Papers.arxiv_2404_04058.sign_col_trans_row_symm`: relative sign
  `(-1) ^ (∑ x ∈ R_sub, x.val + ∑ y ∈ C_sub, y.val)` for interweaving row choices containing `0`
  against column choices omitting `0`.
- `Papers.arxiv_2404_04058.interweaveGrid`, `Papers.arxiv_2404_04058.boolGridToMatrix`,
  `Papers.arxiv_2404_04058.interweaveMatrix`,
  `Papers.arxiv_2404_04058.det_eq_of_submatrix_fromBlocks_of_card_eq`,
  `Papers.arxiv_2404_04058.det_eq_of_submatrix_fromBlocks`,
  `Papers.arxiv_2404_04058.det_interweaveMatrix`,
  `Papers.arxiv_2404_04058.boolGridToMatrix_interweaveGrid`, and
  `Papers.arxiv_2404_04058.det_interweaveGrid`: interweaved boolean grids and block matrices
  together with the signed product determinant formula.

## Source correspondence

- Section 4, Proposition 4.2, Step 3 (`main.tex` lines 163–166):
  `Papers.arxiv_2404_04058.subsetSplitEquiv`,
  `Papers.arxiv_2404_04058.sign_subsetSplitPerm`,
  `Papers.arxiv_2404_04058.sign_col_trans_row_symm`,
  `Papers.arxiv_2404_04058.interweaveGrid`,
  `Papers.arxiv_2404_04058.det_interweaveMatrix`,
  `Papers.arxiv_2404_04058.det_interweaveGrid`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_04058

/-! ### Order-preserving subset split equivalences -/

/-- The complement of a `k`-element subset `S` of `Fin n` has cardinality `n - k`. -/
theorem card_compl_eq_sub {n k : ℕ} {S : Finset (Fin n)} (hS : S.card = k) :
    Sᶜ.card = n - k := by
  rw [Finset.card_compl, Fintype.card_fin, hS]

/-- Order-preserving equivalence `Fin k ⊕ Fin (n - k) ≃ Fin n` placing `S` in increasing order
on the left summand and `Sᶜ` in increasing order on the right summand. -/
def subsetSplitEquiv {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k) :
    Fin k ⊕ Fin (n - k) ≃ Fin n :=
  ((S.orderIsoOfFin hS).toEquiv.sumCongr
    ((Sᶜ.orderIsoOfFin (card_compl_eq_sub hS)).toEquiv.trans
      (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl))).trans
    (Equiv.sumCompl (· ∈ S))

/-- Definitional expansion of `subsetSplitEquiv`. -/
theorem subsetSplitEquiv_def {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k) :
    subsetSplitEquiv S hS =
      ((S.orderIsoOfFin hS).toEquiv.sumCongr
        ((Sᶜ.orderIsoOfFin (card_compl_eq_sub hS)).toEquiv.trans
          (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl))).trans
        (Equiv.sumCompl (· ∈ S)) :=
  rfl

/-- Evaluation of `subsetSplitEquiv` on the left summand `Sum.inl a`. -/
@[simp]
theorem subsetSplitEquiv_inl {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k) (a : Fin k) :
    subsetSplitEquiv S hS (Sum.inl a) = S.orderEmbOfFin hS a :=
  rfl

/-- Evaluation of `subsetSplitEquiv` on the right summand `Sum.inr b`. -/
@[simp]
theorem subsetSplitEquiv_inr {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k)
    (b : Fin (n - k)) :
    subsetSplitEquiv S hS (Sum.inr b) = Sᶜ.orderEmbOfFin (card_compl_eq_sub hS) b :=
  rfl

/-- Elements mapped from `Sum.inl a` lie in `S`. -/
theorem subsetSplitEquiv_inl_mem {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k)
    (a : Fin k) : subsetSplitEquiv S hS (Sum.inl a) ∈ S := by
  simp

/-- Elements mapped from `Sum.inr b` do not lie in `S`. -/
theorem subsetSplitEquiv_inr_notMem {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k)
    (b : Fin (n - k)) : subsetSplitEquiv S hS (Sum.inr b) ∉ S := by
  rw [subsetSplitEquiv_inr, ← Finset.mem_compl]
  exact Finset.orderEmbOfFin_mem Sᶜ (card_compl_eq_sub hS) b

/-- `subsetSplitEquiv` is strictly increasing on the left summand `Fin k`. -/
theorem subsetSplitEquiv_inl_lt_inl {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k)
    {a₁ a₂ : Fin k} (h : a₁ < a₂) :
    subsetSplitEquiv S hS (Sum.inl a₁) < subsetSplitEquiv S hS (Sum.inl a₂) := by
  simpa using (S.orderEmbOfFin hS).strictMono h

/-- `subsetSplitEquiv` is strictly increasing on the right summand `Fin (n - k)`. -/
theorem subsetSplitEquiv_inr_lt_inr {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k)
    {b₁ b₂ : Fin (n - k)} (h : b₁ < b₂) :
    subsetSplitEquiv S hS (Sum.inr b₁) < subsetSplitEquiv S hS (Sum.inr b₂) := by
  simpa using (Sᶜ.orderEmbOfFin (card_compl_eq_sub hS)).strictMono h

/-- Inverse membership characterization for `subsetSplitEquiv`: an element of `S` has preimage
under `Sum.inl` given by `S.orderIsoOfFin hS`. -/
theorem subsetSplitEquiv_symm_of_mem {n k : ℕ} {S : Finset (Fin n)} (hS : S.card = k)
    {x : Fin n} (hx : x ∈ S) :
    (subsetSplitEquiv S hS).symm x = Sum.inl ((S.orderIsoOfFin hS).symm ⟨x, hx⟩) := by
  apply (subsetSplitEquiv S hS).injective
  rw [Equiv.apply_symm_apply, subsetSplitEquiv_inl, ← Finset.coe_orderIsoOfFin_apply]
  simp

/-- Inverse membership characterization for `subsetSplitEquiv`: an element outside `S` has
preimage under `Sum.inr` given by `Sᶜ.orderIsoOfFin`. -/
theorem subsetSplitEquiv_symm_of_notMem {n k : ℕ} {S : Finset (Fin n)} (hS : S.card = k)
    {x : Fin n} (hx : x ∉ S) :
    (subsetSplitEquiv S hS).symm x =
      Sum.inr ((Sᶜ.orderIsoOfFin (card_compl_eq_sub hS)).symm ⟨x, Finset.mem_compl.mpr hx⟩) := by
  apply (subsetSplitEquiv S hS).injective
  rw [Equiv.apply_symm_apply, subsetSplitEquiv_inr, ← Finset.coe_orderIsoOfFin_apply]
  simp

/-- When `0 ∈ S` and `0 < k`, `subsetSplitEquiv S hS` maps `Sum.inl ⟨0, hk⟩` to `⟨0, hn⟩`. -/
theorem subsetSplitEquiv_inl_zero {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k)
    {hn : 0 < n} (h0 : (⟨0, hn⟩ : Fin n) ∈ S) (hk : 0 < k) :
    subsetSplitEquiv S hS (Sum.inl ⟨0, hk⟩) = ⟨0, hn⟩ := by
  rw [subsetSplitEquiv_inl, Finset.orderEmbOfFin_zero]
  exact Fin.ext (Nat.eq_zero_of_le_zero (Finset.min'_le S ⟨0, hn⟩ h0))

/-- When `0 ∈ S`, `subsetSplitEquiv S hS (Sum.inl a) = ⟨0, hn⟩` holds iff `a.val = 0`. -/
theorem subsetSplitEquiv_inl_eq_zero_iff {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k)
    {hn : 0 < n} (h0 : (⟨0, hn⟩ : Fin n) ∈ S) (a : Fin k) :
    subsetSplitEquiv S hS (Sum.inl a) = ⟨0, hn⟩ ↔ a.val = 0 := by
  constructor
  · intro ha
    have heq := (subsetSplitEquiv S hS).injective
      (ha.trans (subsetSplitEquiv_inl_zero S hS h0 a.pos).symm)
    simpa using congrArg Fin.val (Sum.inl.inj heq)
  · intro ha0
    rw [show a = ⟨0, a.pos⟩ from Fin.ext ha0]
    exact subsetSplitEquiv_inl_zero S hS h0 a.pos

/-- When `0 ∉ S` and `0 < n - k`, `subsetSplitEquiv S hS` maps `Sum.inr ⟨0, hnk⟩` to `⟨0, hn⟩`. -/
theorem subsetSplitEquiv_inr_zero {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k)
    {hn : 0 < n} (h0 : (⟨0, hn⟩ : Fin n) ∉ S) (hnk : 0 < n - k) :
    subsetSplitEquiv S hS (Sum.inr ⟨0, hnk⟩) = ⟨0, hn⟩ := by
  rw [subsetSplitEquiv_inr, Finset.orderEmbOfFin_zero]
  exact Fin.ext (Nat.eq_zero_of_le_zero (Finset.min'_le Sᶜ ⟨0, hn⟩ (Finset.mem_compl.mpr h0)))

/-- When `0 ∉ S`, `subsetSplitEquiv S hS (Sum.inr b) = ⟨0, hn⟩` holds iff `b.val = 0`. -/
theorem subsetSplitEquiv_inr_eq_zero_iff {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k)
    {hn : 0 < n} (h0 : (⟨0, hn⟩ : Fin n) ∉ S) (b : Fin (n - k)) :
    subsetSplitEquiv S hS (Sum.inr b) = ⟨0, hn⟩ ↔ b.val = 0 := by
  constructor
  · intro hb
    have heq := (subsetSplitEquiv S hS).injective
      (hb.trans (subsetSplitEquiv_inr_zero S hS h0 b.pos).symm)
    simpa using congrArg Fin.val (Sum.inr.inj heq)
  · intro hb0
    rw [show b = ⟨0, b.pos⟩ from Fin.ext hb0]
    exact subsetSplitEquiv_inr_zero S hS h0 b.pos

/-! ### Subset-split permutation on `Fin n` and exact sign formula -/

/-- Standard block equivalence `Fin k ⊕ Fin (n - k) ≃ Fin n` placing `Fin k` in `[0, k)` and
`Fin (n - k)` in `[k, n)`. -/
def stdBlockEquiv {n k : ℕ} (hk : k ≤ n) : Fin k ⊕ Fin (n - k) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))

/-- Evaluation of `stdBlockEquiv` on the left summand `Sum.inl a`. -/
@[simp]
theorem val_stdBlockEquiv_inl {n k : ℕ} (hk : k ≤ n) (a : Fin k) :
    (stdBlockEquiv hk (Sum.inl a) : ℕ) = a := by
  simp [stdBlockEquiv]

/-- Evaluation of `stdBlockEquiv` on the right summand `Sum.inr b`. -/
@[simp]
theorem val_stdBlockEquiv_inr {n k : ℕ} (hk : k ≤ n) (b : Fin (n - k)) :
    (stdBlockEquiv hk (Sum.inr b) : ℕ) = k + b := by
  simp [stdBlockEquiv]

/-- The permutation of `Fin n` sending indices `[0, k)` to `S` in increasing order and indices
`[k, n)` to `Sᶜ` in increasing order. -/
def subsetSplitPerm {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k) : Equiv.Perm (Fin n) :=
  (stdBlockEquiv (hS ▸ S.card_le_univ.trans_eq (Fintype.card_fin n))).symm.trans
    (subsetSplitEquiv S hS)

private lemma sum_fin_val (k : ℕ) : ∑ a : Fin k, a.val = k * (k - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, ih]
    cases k with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel,
        show (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) from by ring,
        Nat.add_mul_div_left _ _ (by decide), add_comm]

private lemma invCount_add_sum_fin_val {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k) :
    (∑ a : Fin k, (Finset.univ.filter fun b : Fin (n - k) ↦
        subsetSplitEquiv S hS (Sum.inr b) < subsetSplitEquiv S hS (Sum.inl a)).card) +
      k * (k - 1) / 2 = ∑ x ∈ S, x.val := by
  let e := subsetSplitEquiv S hS
  have hdiff : ∀ a : Fin k,
      (Finset.univ.filter fun b : Fin (n - k) ↦ e (Sum.inr b) < e (Sum.inl a)).card =
        (Finset.Iio (e (Sum.inl a)) \ S).card := by
    intro a
    refine Finset.card_bij (fun b _ ↦ e (Sum.inr b))
      (fun b hb ↦ Finset.mem_sdiff.mpr
        ⟨Finset.mem_Iio.mpr (by simpa using hb), subsetSplitEquiv_inr_notMem S hS b⟩)
      (fun _ _ _ _ heq ↦ Sum.inr.inj (e.injective heq)) ?_
    intro y hy
    rcases Finset.mem_sdiff.mp hy with ⟨hy_lt, hy_nmem⟩
    rcases hpre : e.symm y with a' | b
    · have hy_eq : e (Sum.inl a') = y := by rw [← hpre, e.apply_symm_apply]
      exact False.elim (hy_nmem (hy_eq ▸ subsetSplitEquiv_inl_mem S hS a'))
    · have hy_eq : e (Sum.inr b) = y := by rw [← hpre, e.apply_symm_apply]
      exact ⟨b, by simpa [hy_eq] using Finset.mem_Iio.mp hy_lt, hy_eq⟩
  have hinter : ∀ a : Fin k, (Finset.Iio (e (Sum.inl a)) ∩ S).card = a.val := by
    intro a
    rw [← Fin.card_Iio a]
    refine (Finset.card_bij (fun a' _ ↦ e (Sum.inl a'))
      (fun a' ha' ↦ Finset.mem_inter.mpr
        ⟨Finset.mem_Iio.mpr (subsetSplitEquiv_inl_lt_inl S hS (Finset.mem_Iio.mp ha')),
          subsetSplitEquiv_inl_mem S hS a'⟩)
      (fun _ _ _ _ heq ↦ Sum.inl.inj (e.injective heq)) ?_).symm
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hx_lt, hx_mem⟩
    rcases hpre : e.symm x with a' | b
    · have hx_eq : e (Sum.inl a') = x := by rw [← hpre, e.apply_symm_apply]
      refine ⟨a', Finset.mem_Iio.mpr ?_, hx_eq⟩
      by_contra hnot
      rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hlt
      · exact lt_irrefl _ (hx_eq ▸ Finset.mem_Iio.mp hx_lt)
      · exact lt_asymm (hx_eq ▸ Finset.mem_Iio.mp hx_lt) (subsetSplitEquiv_inl_lt_inl S hS hlt)
    · exact False.elim (subsetSplitEquiv_inr_notMem S hS b ((by rw [← hpre, e.apply_symm_apply] :
        e (Sum.inr b) = x) ▸ hx_mem))
  have hsum_left :
      (∑ a : Fin k, (Finset.univ.filter fun b : Fin (n - k) ↦
          e (Sum.inr b) < e (Sum.inl a)).card) + k * (k - 1) / 2 =
        ∑ a : Fin k, (e (Sum.inl a)).val := by
    rw [← sum_fin_val k, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [hdiff a, ← hinter a, Finset.card_sdiff_add_card_inter, Fin.card_Iio]
  rw [hsum_left]
  refine Finset.sum_bij (fun a _ ↦ e (Sum.inl a)) (fun a _ ↦ subsetSplitEquiv_inl_mem S hS a)
      (fun _ _ _ _ heq ↦ Sum.inl.inj (e.injective heq)) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
  rcases hpre : e.symm x with a | b
  · exact ⟨a, Finset.mem_univ a, by rw [← hpre, e.apply_symm_apply]⟩
  · exact False.elim (subsetSplitEquiv_inr_notMem S hS b ((by rw [← hpre, e.apply_symm_apply] :
      e (Sum.inr b) = x) ▸ hx))

private lemma prod_subsetSplitPerm_sign_eq {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k) :
    (Equiv.Perm.sign (subsetSplitPerm S hS) : ℤ) =
      (-1 : ℤ) ^ (∑ a : Fin k, (Finset.univ.filter fun b : Fin (n - k) ↦
        subsetSplitEquiv S hS (Sum.inr b) < subsetSplitEquiv S hS (Sum.inl a)).card) := by
  let b := stdBlockEquiv (hS ▸ S.card_le_univ.trans_eq (Fintype.card_fin n))
  let e := subsetSplitEquiv S hS
  let σ := subsetSplitPerm S hS
  have hσ_apply : ∀ u, σ (b u) = e u := fun u ↦ by simp [σ, subsetSplitPerm, b, e]
  have hsign : (σ.sign : ℤ) =
      ∏ p : Fin n × Fin n, (if p.1 < p.2 ∧ ¬ σ p.1 < σ p.2 then (-1 : ℤ) else 1) := by
    rw [Equiv.Perm.sign_eq_prod_prod_Ioi σ, Units.coe_prod]
    have hrow : ∀ i : Fin n,
        ((∏ j ∈ Finset.Ioi i, (if σ i < σ j then (1 : ℤˣ) else -1) : ℤˣ) : ℤ) =
          ∏ j : Fin n, (if i < j ∧ ¬ σ i < σ j then (-1 : ℤ) else 1) := by
      intro i
      rw [Units.coe_prod, show Finset.Ioi i = Finset.univ.filter (fun j ↦ i < j) from by ext; simp,
        Finset.prod_filter]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hij : i < j <;> by_cases hσij : σ i < σ j <;> simp [hij, hσij]
    simp_rw [hrow]
    exact (Fintype.prod_prod_type
      (fun p : Fin n × Fin n ↦ if p.1 < p.2 ∧ ¬ σ p.1 < σ p.2 then (-1 : ℤ) else 1)).symm
  rw [hsign, ← Fintype.prod_equiv (b.prodCongr b) _ _ (fun _ ↦ rfl), Fintype.prod_prod_type]
  simp_rw [Equiv.prodCongr_apply, Prod.map_apply, hσ_apply, Fintype.prod_sum_type,
    Finset.prod_mul_distrib]
  have hll : (∏ a₁ : Fin k, ∏ a₂ : Fin k,
      if b (Sum.inl a₁) < b (Sum.inl a₂) ∧ ¬ e (Sum.inl a₁) < e (Sum.inl a₂)
        then (-1 : ℤ) else 1) = 1 := by
    refine Fintype.prod_eq_one _ fun a₁ ↦ Fintype.prod_eq_one _ fun a₂ ↦ ?_
    split_ifs with h
    · exact False.elim (h.2 (subsetSplitEquiv_inl_lt_inl S hS
        (Fin.lt_def.mpr (by simpa only [Fin.lt_def, b, val_stdBlockEquiv_inl] using h.1))))
    · rfl
  have hrl : (∏ b' : Fin (n - k), ∏ a : Fin k,
      if b (Sum.inr b') < b (Sum.inl a) ∧ ¬ e (Sum.inr b') < e (Sum.inl a)
        then (-1 : ℤ) else 1) = 1 := by
    refine Fintype.prod_eq_one _ fun b' ↦ Fintype.prod_eq_one _ fun a ↦ ?_
    split_ifs with h
    · have hlt : k + b'.val < a.val := by
        simpa only [Fin.lt_def, b, val_stdBlockEquiv_inr, val_stdBlockEquiv_inl] using h.1
      omega
    · rfl
  have hrr : (∏ b₁ : Fin (n - k), ∏ b₂ : Fin (n - k),
      if b (Sum.inr b₁) < b (Sum.inr b₂) ∧ ¬ e (Sum.inr b₁) < e (Sum.inr b₂)
        then (-1 : ℤ) else 1) = 1 := by
    refine Fintype.prod_eq_one _ fun b₁ ↦ Fintype.prod_eq_one _ fun b₂ ↦ ?_
    split_ifs with h
    · have hv : k + b₁.val < k + b₂.val := by
        simpa only [Fin.lt_def, b, val_stdBlockEquiv_inr] using h.1
      exact False.elim (h.2 (subsetSplitEquiv_inr_lt_inr S hS (Fin.lt_def.mpr (by omega))))
    · rfl
  rw [hll, hrl, hrr, one_mul, mul_one, mul_one]
  have hlr : (∏ a : Fin k, ∏ j : Fin (n - k),
      if b (Sum.inl a) < b (Sum.inr j) ∧ ¬ e (Sum.inl a) < e (Sum.inr j) then (-1 : ℤ) else 1) =
        ∏ a : Fin k, (-1 : ℤ) ^ (Finset.univ.filter fun j : Fin (n - k) ↦
          e (Sum.inr j) < e (Sum.inl a)).card := by
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hcond : ∀ j : Fin (n - k),
        (b (Sum.inl a) < b (Sum.inr j) ∧ ¬ e (Sum.inl a) < e (Sum.inr j)) ↔
          e (Sum.inr j) < e (Sum.inl a) := fun j ↦ by
      have hblt : b (Sum.inl a) < b (Sum.inr j) := by
        rw [Fin.lt_def, val_stdBlockEquiv_inl, val_stdBlockEquiv_inr]; omega
      have hne : e (Sum.inl a) ≠ e (Sum.inr j) := fun heq ↦ by cases e.injective heq
      exact ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp h.2) hne.symm, fun hlt ↦ ⟨hblt, not_lt_of_gt hlt⟩⟩
    simp_rw [hcond]
    rw [← Finset.prod_filter, Finset.prod_const]
  rw [hlr, Finset.prod_pow_eq_pow_sum]

/-- Exact sign formula for the subset-split permutation:
`(subsetSplitPerm S hS).sign = (-1) ^ (∑ x ∈ S, x.val + k * (k - 1) / 2)`. -/
theorem sign_subsetSplitPerm {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k) :
    (Equiv.Perm.sign (subsetSplitPerm S hS) : ℤ) =
      (-1 : ℤ) ^ ((∑ x ∈ S, x.val) + k * (k - 1) / 2) := by
  rw [prod_subsetSplitPerm_sign_eq S hS, ← invCount_add_sum_fin_val S hS]
  have hpow :
      ((-1 : ℤ) ^ ((∑ a : Fin k, (Finset.univ.filter fun b : Fin (n - k) ↦
          subsetSplitEquiv S hS (Sum.inr b) < subsetSplitEquiv S hS (Sum.inl a)).card) +
        k * (k - 1) / 2 + k * (k - 1) / 2)) =
        (-1 : ℤ) ^ (∑ a : Fin k, (Finset.univ.filter fun b : Fin (n - k) ↦
          subsetSplitEquiv S hS (Sum.inr b) < subsetSplitEquiv S hS (Sum.inl a)).card) := by
    rw [add_assoc, pow_add, ← two_mul, pow_mul]; simp
  simpa [add_assoc] using hpow.symm

/-! ### Relative sign of row vs column interweaving choices -/

/-- Sign of the composite permutation `(subsetSplitEquiv C hC).trans (subsetSplitEquiv R hR).symm`
comparing two `k`-element subsets `R` and `C` of `Fin n`. -/
theorem sign_subsetSplitEquiv_trans_symm {n k : ℕ} (R C : Finset (Fin n))
    (hR : R.card = k) (hC : C.card = k) :
    (Equiv.Perm.sign ((subsetSplitEquiv C hC).trans (subsetSplitEquiv R hR).symm) : ℤ) =
      (-1 : ℤ) ^ ((∑ x ∈ R, x.val) + (∑ y ∈ C, y.val)) := by
  let b := stdBlockEquiv (hR ▸ R.card_le_univ.trans_eq (Fintype.card_fin n))
  have hconj :
      (b.symm.trans ((subsetSplitEquiv C hC).trans (subsetSplitEquiv R hR).symm)).trans b =
        (subsetSplitPerm C hC).trans (subsetSplitPerm R hR).symm := by
    ext x
    rfl
  have hsign :
      Equiv.Perm.sign ((subsetSplitEquiv C hC).trans (subsetSplitEquiv R hR).symm) =
        Equiv.Perm.sign (subsetSplitPerm R hR) * Equiv.Perm.sign (subsetSplitPerm C hC) := by
    rw [← Equiv.Perm.sign_symm_trans_trans
        ((subsetSplitEquiv C hC).trans (subsetSplitEquiv R hR).symm) b,
      hconj, Equiv.Perm.sign_trans, Equiv.Perm.sign_symm]
  rw [hsign, Units.val_mul, sign_subsetSplitPerm R hR, sign_subsetSplitPerm C hC, ← pow_add]
  have hexp :
      (∑ x ∈ R, x.val) + k * (k - 1) / 2 + ((∑ y ∈ C, y.val) + k * (k - 1) / 2) =
        (∑ x ∈ R, x.val) + (∑ y ∈ C, y.val) + 2 * (k * (k - 1) / 2) := by
    omega
  rw [hexp, pow_add, pow_mul]
  simp

/-- Cardinality of `insert 0 R_sub` when `0 ∉ R_sub`, `R_sub.card = k - 1`, and `1 ≤ k`. -/
theorem card_insert_zero_eq {n k : ℕ} (hk : 1 ≤ k) (hn : 0 < n) {R_sub : Finset (Fin n)}
    (hR0 : (⟨0, hn⟩ : Fin n) ∉ R_sub) (hR : R_sub.card = k - 1) :
    (insert (⟨0, hn⟩ : Fin n) R_sub).card = k := by
  rw [Finset.card_insert_of_notMem hR0, hR]
  omega

/-- Relative sign for CNAT interweaving choices: inserting row `0` into `R_sub` does not change
the row sum, so the relative sign depends only on `∑ x ∈ R_sub, x.val + ∑ y ∈ C_sub, y.val`. -/
theorem sign_col_trans_row_symm {n k : ℕ} (hk : 1 ≤ k) (hn : 0 < n)
    {R_sub C_sub : Finset (Fin n)} (hR0 : (⟨0, hn⟩ : Fin n) ∉ R_sub)
    (hR : R_sub.card = k - 1) (hC : C_sub.card = k) :
    (Equiv.Perm.sign ((subsetSplitEquiv C_sub hC).trans
        (subsetSplitEquiv (insert (⟨0, hn⟩ : Fin n) R_sub)
          (card_insert_zero_eq hk hn hR0 hR)).symm) : ℤ) =
      (-1 : ℤ) ^ ((∑ x ∈ R_sub, x.val) + (∑ y ∈ C_sub, y.val)) := by
  rw [sign_subsetSplitEquiv_trans_symm (insert (⟨0, hn⟩ : Fin n) R_sub) C_sub
      (card_insert_zero_eq hk hn hR0 hR) hC,
    Finset.sum_insert hR0, Fin.val_mk, zero_add]

/-! ### Interweaved boolean grids and block matrices -/

/-- Interweave a `k × k` boolean grid `M` on `(insert 0 R_sub) × C_sub` and an `(n - k) × (n - k)`
boolean grid `M'` on `(insert 0 R_sub)ᶜ × C_subᶜ`, placing `true` at `(Sum.inl 0, Sum.inr 0)` (the
root entry `(0, 0)` when `0 ∉ C_sub`) and `false` elsewhere in the off-diagonal blocks. -/
def interweaveGrid {n k : ℕ} (hk : 1 ≤ k) (hn : 0 < n)
    {R_sub C_sub : Finset (Fin n)} (hR0 : (⟨0, hn⟩ : Fin n) ∉ R_sub)
    (hR : R_sub.card = k - 1) (hC : C_sub.card = k)
    (M : Fin k → Fin k → Bool) (M' : Fin (n - k) → Fin (n - k) → Bool) :
    Fin n → Fin n → Bool :=
  let e_row := subsetSplitEquiv (insert (⟨0, hn⟩ : Fin n) R_sub)
    (card_insert_zero_eq hk hn hR0 hR)
  let e_col := subsetSplitEquiv C_sub hC
  fun i j ↦ match e_row.symm i, e_col.symm j with
    | Sum.inl a, Sum.inl b => M a b
    | Sum.inr a, Sum.inr b => M' a b
    | Sum.inl a, Sum.inr b => decide (a.val = 0 ∧ b.val = 0)
    | Sum.inr _, Sum.inl _ => false

/-- Block-coordinate evaluation of `interweaveGrid` along `(e_row u, e_col v)`. -/
@[simp]
theorem interweaveGrid_apply_e_row_e_col {n k : ℕ} (hk : 1 ≤ k) (hn : 0 < n)
    {R_sub C_sub : Finset (Fin n)} (hR0 : (⟨0, hn⟩ : Fin n) ∉ R_sub)
    (hR : R_sub.card = k - 1) (hC : C_sub.card = k)
    (M : Fin k → Fin k → Bool) (M' : Fin (n - k) → Fin (n - k) → Bool)
    (u v : Fin k ⊕ Fin (n - k)) :
    interweaveGrid hk hn hR0 hR hC M M'
        (subsetSplitEquiv (insert (⟨0, hn⟩ : Fin n) R_sub)
          (card_insert_zero_eq hk hn hR0 hR) u)
        (subsetSplitEquiv C_sub hC v) =
      match u, v with
      | Sum.inl a, Sum.inl b => M a b
      | Sum.inr a, Sum.inr b => M' a b
      | Sum.inl a, Sum.inr b => decide (a.val = 0 ∧ b.val = 0)
      | Sum.inr _, Sum.inl _ => false := by
  simp [interweaveGrid]

/-- When `0 ∉ C_sub`, the root entry `(0, 0)` of `interweaveGrid` is `true`. -/
theorem interweaveGrid_zero_zero {n k : ℕ} (hk : 1 ≤ k) (hn : 0 < n)
    {R_sub C_sub : Finset (Fin n)} (hR0 : (⟨0, hn⟩ : Fin n) ∉ R_sub)
    (hR : R_sub.card = k - 1) (hC0 : (⟨0, hn⟩ : Fin n) ∉ C_sub) (hC : C_sub.card = k)
    (M : Fin k → Fin k → Bool) (M' : Fin (n - k) → Fin (n - k) → Bool) :
    interweaveGrid hk hn hR0 hR hC M M' ⟨0, hn⟩ ⟨0, hn⟩ = true := by
  have hnk : 0 < n - k := by
    rw [← card_compl_eq_sub hC]
    exact Finset.card_pos.mpr ⟨⟨0, hn⟩, Finset.mem_compl.mpr hC0⟩
  have hrow0 :
      subsetSplitEquiv (insert (⟨0, hn⟩ : Fin n) R_sub)
        (card_insert_zero_eq hk hn hR0 hR) (Sum.inl ⟨0, hk⟩) = ⟨0, hn⟩ :=
    subsetSplitEquiv_inl_zero _ _ (Finset.mem_insert_self _ _) hk
  have hcol0 : subsetSplitEquiv C_sub hC (Sum.inr ⟨0, hnk⟩) = ⟨0, hn⟩ :=
    subsetSplitEquiv_inr_zero C_sub hC hC0 hnk
  rw [congrArg₂ (interweaveGrid hk hn hR0 hR hC M M') hrow0.symm hcol0.symm,
    interweaveGrid_apply_e_row_e_col]
  simp

/-- Pointwise evaluation of `interweaveGrid` on the upper-left block `(insert 0 R_sub) × C_sub`. -/
theorem interweaveGrid_apply_mem {n k : ℕ} (hk : 1 ≤ k) (hn : 0 < n)
    {R_sub C_sub : Finset (Fin n)} (hR0 : (⟨0, hn⟩ : Fin n) ∉ R_sub)
    (hR : R_sub.card = k - 1) (hC : C_sub.card = k)
    (M : Fin k → Fin k → Bool) (M' : Fin (n - k) → Fin (n - k) → Bool)
    {i j : Fin n} (hi : i ∈ insert (⟨0, hn⟩ : Fin n) R_sub) (hj : j ∈ C_sub) :
    interweaveGrid hk hn hR0 hR hC M M' i j =
      M (((insert (⟨0, hn⟩ : Fin n) R_sub).orderIsoOfFin
            (card_insert_zero_eq hk hn hR0 hR)).symm ⟨i, hi⟩)
        ((C_sub.orderIsoOfFin hC).symm ⟨j, hj⟩) := by
  simp [interweaveGrid, subsetSplitEquiv_symm_of_mem _ hi, subsetSplitEquiv_symm_of_mem _ hj]

/-- Pointwise evaluation of `interweaveGrid` on `(insert 0 R_sub)ᶜ × C_subᶜ`. -/
theorem interweaveGrid_apply_notMem {n k : ℕ} (hk : 1 ≤ k) (hn : 0 < n)
    {R_sub C_sub : Finset (Fin n)} (hR0 : (⟨0, hn⟩ : Fin n) ∉ R_sub)
    (hR : R_sub.card = k - 1) (hC : C_sub.card = k)
    (M : Fin k → Fin k → Bool) (M' : Fin (n - k) → Fin (n - k) → Bool)
    {i j : Fin n} (hi : i ∉ insert (⟨0, hn⟩ : Fin n) R_sub) (hj : j ∉ C_sub) :
    interweaveGrid hk hn hR0 hR hC M M' i j =
      M' (((insert (⟨0, hn⟩ : Fin n) R_sub)ᶜ.orderIsoOfFin
            (card_compl_eq_sub (card_insert_zero_eq hk hn hR0 hR))).symm
            ⟨i, Finset.mem_compl.mpr hi⟩)
        ((C_subᶜ.orderIsoOfFin (card_compl_eq_sub hC)).symm
          ⟨j, Finset.mem_compl.mpr hj⟩) := by
  simp [interweaveGrid, subsetSplitEquiv_symm_of_notMem _ hi,
    subsetSplitEquiv_symm_of_notMem _ hj]

/-- Pointwise evaluation of `interweaveGrid` on the zeroed lower-left block
`(insert 0 R_sub)ᶜ × C_sub`. -/
theorem interweaveGrid_apply_notMem_mem {n k : ℕ} (hk : 1 ≤ k) (hn : 0 < n)
    {R_sub C_sub : Finset (Fin n)} (hR0 : (⟨0, hn⟩ : Fin n) ∉ R_sub)
    (hR : R_sub.card = k - 1) (hC : C_sub.card = k)
    (M : Fin k → Fin k → Bool) (M' : Fin (n - k) → Fin (n - k) → Bool)
    {i j : Fin n} (hi : i ∉ insert (⟨0, hn⟩ : Fin n) R_sub) (hj : j ∈ C_sub) :
    interweaveGrid hk hn hR0 hR hC M M' i j = false := by
  simp [interweaveGrid, subsetSplitEquiv_symm_of_notMem _ hi,
    subsetSplitEquiv_symm_of_mem _ hj]

/-- Pointwise evaluation of `interweaveGrid` on the upper-right block `(insert 0 R_sub) × C_subᶜ`
when `0 ∉ C_sub`: only `(0, 0)` is `true`. -/
theorem interweaveGrid_apply_mem_notMem {n k : ℕ} (hk : 1 ≤ k) (hn : 0 < n)
    {R_sub C_sub : Finset (Fin n)} (hR0 : (⟨0, hn⟩ : Fin n) ∉ R_sub)
    (hR : R_sub.card = k - 1) (hC0 : (⟨0, hn⟩ : Fin n) ∉ C_sub) (hC : C_sub.card = k)
    (M : Fin k → Fin k → Bool) (M' : Fin (n - k) → Fin (n - k) → Bool)
    {i j : Fin n} (hi : i ∈ insert (⟨0, hn⟩ : Fin n) R_sub) (hj : j ∉ C_sub) :
    interweaveGrid hk hn hR0 hR hC M M' i j = decide (i = ⟨0, hn⟩ ∧ j = ⟨0, hn⟩) := by
  let hRf := card_insert_zero_eq hk hn hR0 hR
  let e_row := subsetSplitEquiv (insert (⟨0, hn⟩ : Fin n) R_sub) hRf
  let e_col := subsetSplitEquiv C_sub hC
  obtain ⟨a, ha⟩ : ∃ a : Fin k, e_row (Sum.inl a) = i := by
    refine ⟨((insert (⟨0, hn⟩ : Fin n) R_sub).orderIsoOfFin hRf).symm ⟨i, hi⟩, ?_⟩
    rw [show e_row (Sum.inl _) = _ from rfl, subsetSplitEquiv_inl,
      ← Finset.coe_orderIsoOfFin_apply]
    simp
  obtain ⟨b, hb⟩ : ∃ b : Fin (n - k), e_col (Sum.inr b) = j := by
    refine ⟨(C_subᶜ.orderIsoOfFin (card_compl_eq_sub hC)).symm ⟨j, Finset.mem_compl.mpr hj⟩, ?_⟩
    rw [show e_col (Sum.inr _) = _ from rfl, subsetSplitEquiv_inr,
      ← Finset.coe_orderIsoOfFin_apply]
    simp
  rw [← ha, ← hb, interweaveGrid_apply_e_row_e_col]
  have ha0 : e_row (Sum.inl a) = ⟨0, hn⟩ ↔ a.val = 0 :=
    subsetSplitEquiv_inl_eq_zero_iff _ hRf (Finset.mem_insert_self _ _) a
  have hb0 : e_col (Sum.inr b) = ⟨0, hn⟩ ↔ b.val = 0 :=
    subsetSplitEquiv_inr_eq_zero_iff C_sub hC hC0 b
  simp [ha0, hb0]

/-- Convert a boolean grid `Fin m → Fin n → Bool` into a `0`/`1` integer matrix. -/
def boolGridToMatrix {m n : ℕ} (G : Fin m → Fin n → Bool) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j ↦ if G i j then 1 else 0

/-- Entrywise evaluation of `boolGridToMatrix`. -/
@[simp]
theorem boolGridToMatrix_apply {m n : ℕ} (G : Fin m → Fin n → Bool) (i : Fin m) (j : Fin n) :
    boolGridToMatrix G i j = if G i j then 1 else 0 :=
  rfl

/-- Interweave square blocks `M` and `M'` with upper-right block `B` and zero lower-left block
using the CNAT row/column equivalences `e_row` and `e_col`. -/
def interweaveMatrix {α : Type*} [Zero α] {n k : ℕ} (hk : 1 ≤ k) (hn : 0 < n)
    {R_sub C_sub : Finset (Fin n)} (hR0 : (⟨0, hn⟩ : Fin n) ∉ R_sub)
    (hR : R_sub.card = k - 1) (hC : C_sub.card = k)
    (M : Matrix (Fin k) (Fin k) α) (M' : Matrix (Fin (n - k)) (Fin (n - k)) α)
    (B : Matrix (Fin k) (Fin (n - k)) α) : Matrix (Fin n) (Fin n) α :=
  (Matrix.fromBlocks M B 0 M').reindex
    (subsetSplitEquiv (insert (⟨0, hn⟩ : Fin n) R_sub) (card_insert_zero_eq hk hn hR0 hR))
    (subsetSplitEquiv C_sub hC)

/-- Extracting the block submatrix of `interweaveMatrix` recovers `Matrix.fromBlocks M B 0 M'`. -/
@[simp]
theorem interweaveMatrix_submatrix {α : Type*} [Zero α] {n k : ℕ} (hk : 1 ≤ k) (hn : 0 < n)
    {R_sub C_sub : Finset (Fin n)} (hR0 : (⟨0, hn⟩ : Fin n) ∉ R_sub)
    (hR : R_sub.card = k - 1) (hC : C_sub.card = k)
    (M : Matrix (Fin k) (Fin k) α) (M' : Matrix (Fin (n - k)) (Fin (n - k)) α)
    (B : Matrix (Fin k) (Fin (n - k)) α) :
    (interweaveMatrix hk hn hR0 hR hC M M' B).submatrix
        (subsetSplitEquiv (insert (⟨0, hn⟩ : Fin n) R_sub) (card_insert_zero_eq hk hn hR0 hR))
        (subsetSplitEquiv C_sub hC) =
      Matrix.fromBlocks M B 0 M' := by
  ext u v
  simp [interweaveMatrix, Matrix.reindex_apply]

/-- General determinant formula for a matrix whose `submatrix` along two subset-split equivalences
is block upper-triangular. -/
theorem det_eq_of_submatrix_fromBlocks_of_card_eq {α : Type*} [CommRing α] {n k : ℕ}
    (R C : Finset (Fin n)) (hR : R.card = k) (hC : C.card = k)
    (T : Matrix (Fin n) (Fin n) α)
    (M : Matrix (Fin k) (Fin k) α) (B : Matrix (Fin k) (Fin (n - k)) α)
    (M' : Matrix (Fin (n - k)) (Fin (n - k)) α)
    (hT : T.submatrix (subsetSplitEquiv R hR) (subsetSplitEquiv C hC) =
      Matrix.fromBlocks M B 0 M') :
    T.det = (-1 : α) ^ ((∑ x ∈ R, x.val) + (∑ y ∈ C, y.val)) * M.det * M'.det := by
  let e_row := subsetSplitEquiv R hR
  let e_col := subsetSplitEquiv C hC
  have hT_re : T = (Matrix.fromBlocks M B 0 M').reindex e_row e_col := by
    ext i j
    have hpt := congrFun (congrFun hT (e_row.symm i)) (e_col.symm j)
    simpa [Matrix.reindex_apply, e_row, e_col] using hpt
  rw [hT_re, Matrix.det_reindex, Matrix.det_fromBlocks_zero₂₁]
  have hsign : ((Equiv.Perm.sign (e_col.trans e_row.symm) : ℤ) : α) =
      (-1 : α) ^ ((∑ x ∈ R, x.val) + (∑ y ∈ C, y.val)) := by
    simpa [e_row, e_col] using
      congrArg (Int.cast (R := α)) (sign_subsetSplitEquiv_trans_symm R C hR hC)
  rw [hsign, mul_assoc]

/-- Determinant of any matrix `T` whose submatrix along the CNAT row/column split equivalences
is block upper-triangular with diagonal blocks `M` and `M'`. -/
theorem det_eq_of_submatrix_fromBlocks {α : Type*} [CommRing α] {n k : ℕ} (hk : 1 ≤ k)
    (hn : 0 < n) {R_sub C_sub : Finset (Fin n)} (hR0 : (⟨0, hn⟩ : Fin n) ∉ R_sub)
    (hR : R_sub.card = k - 1) (hC : C_sub.card = k)
    (T : Matrix (Fin n) (Fin n) α)
    (M : Matrix (Fin k) (Fin k) α) (B : Matrix (Fin k) (Fin (n - k)) α)
    (M' : Matrix (Fin (n - k)) (Fin (n - k)) α)
    (hT : T.submatrix
        (subsetSplitEquiv (insert (⟨0, hn⟩ : Fin n) R_sub) (card_insert_zero_eq hk hn hR0 hR))
        (subsetSplitEquiv C_sub hC) =
      Matrix.fromBlocks M B 0 M') :
    T.det = (-1 : α) ^ ((∑ x ∈ R_sub, x.val) + (∑ y ∈ C_sub, y.val)) * M.det * M'.det := by
  rw [det_eq_of_submatrix_fromBlocks_of_card_eq (insert (⟨0, hn⟩ : Fin n) R_sub) C_sub
      (card_insert_zero_eq hk hn hR0 hR) hC T M B M' hT,
    Finset.sum_insert hR0, Fin.val_mk, zero_add]

/-- Determinant formula for `interweaveMatrix` over any commutative ring. -/
theorem det_interweaveMatrix {α : Type*} [CommRing α] {n k : ℕ} (hk : 1 ≤ k) (hn : 0 < n)
    {R_sub C_sub : Finset (Fin n)} (hR0 : (⟨0, hn⟩ : Fin n) ∉ R_sub)
    (hR : R_sub.card = k - 1) (hC : C_sub.card = k)
    (M : Matrix (Fin k) (Fin k) α) (M' : Matrix (Fin (n - k)) (Fin (n - k)) α)
    (B : Matrix (Fin k) (Fin (n - k)) α) :
    (interweaveMatrix hk hn hR0 hR hC M M' B).det =
      (-1 : α) ^ ((∑ x ∈ R_sub, x.val) + (∑ y ∈ C_sub, y.val)) * M.det * M'.det :=
  det_eq_of_submatrix_fromBlocks hk hn hR0 hR hC (interweaveMatrix hk hn hR0 hR hC M M' B) M B M'
    (interweaveMatrix_submatrix hk hn hR0 hR hC M M' B)

/-- `boolGridToMatrix` turns `interweaveGrid` into `interweaveMatrix` over `ℤ`. -/
theorem boolGridToMatrix_interweaveGrid {n k : ℕ} (hk : 1 ≤ k) (hn : 0 < n)
    {R_sub C_sub : Finset (Fin n)} (hR0 : (⟨0, hn⟩ : Fin n) ∉ R_sub)
    (hR : R_sub.card = k - 1) (hC : C_sub.card = k)
    (M : Fin k → Fin k → Bool) (M' : Fin (n - k) → Fin (n - k) → Bool) :
    boolGridToMatrix (interweaveGrid hk hn hR0 hR hC M M') =
      interweaveMatrix hk hn hR0 hR hC (boolGridToMatrix M) (boolGridToMatrix M')
        (boolGridToMatrix fun a b ↦ decide (a.val = 0 ∧ b.val = 0)) := by
  let e_row := subsetSplitEquiv (insert (⟨0, hn⟩ : Fin n) R_sub) (card_insert_zero_eq hk hn hR0 hR)
  let e_col := subsetSplitEquiv C_sub hC
  ext i j
  rcases hri : e_row.symm i with a | a <;> rcases hcj : e_col.symm j with b | b <;>
    simp [interweaveGrid, interweaveMatrix, Matrix.reindex_apply, e_row, e_col, hri, hcj]

/-- Determinant formula for the `0`/`1` integer matrix of an interweaved boolean grid. -/
theorem det_interweaveGrid {n k : ℕ} (hk : 1 ≤ k) (hn : 0 < n)
    {R_sub C_sub : Finset (Fin n)} (hR0 : (⟨0, hn⟩ : Fin n) ∉ R_sub)
    (hR : R_sub.card = k - 1) (hC : C_sub.card = k)
    (M : Fin k → Fin k → Bool) (M' : Fin (n - k) → Fin (n - k) → Bool) :
    (boolGridToMatrix (interweaveGrid hk hn hR0 hR hC M M')).det =
      (-1 : ℤ) ^ ((∑ x ∈ R_sub, x.val) + (∑ y ∈ C_sub, y.val)) *
        (boolGridToMatrix M).det * (boolGridToMatrix M').det := by
  rw [boolGridToMatrix_interweaveGrid, det_interweaveMatrix]

/-! ### Concrete small-parameter witnesses -/

private lemma boolGridToMatrix_diag (k : ℕ) :
    boolGridToMatrix (fun i j : Fin k ↦ decide (i.val = j.val)) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [boolGridToMatrix]
  · simp [boolGridToMatrix, hij, Fin.val_injective.ne hij]

private lemma boolGridToMatrix_one_true :
    boolGridToMatrix (fun _ _ : Fin 1 ↦ true) = 1 := by
  ext i j
  have hij : i = j := Fin.ext (by omega)
  subst hij
  simp [boolGridToMatrix]

/-- Witness for `n = 3, k = 1` with `R_sub = ∅` and `C_sub = {1}`: determinant `-1`. -/
theorem det_interweaveGrid_witness_three_one :
    let R_sub : Finset (Fin 3) := ∅
    let C_sub : Finset (Fin 3) := {1}
    let M : Fin 1 → Fin 1 → Bool := fun _ _ ↦ true
    let M' : Fin (3 - 1) → Fin (3 - 1) → Bool := fun i j ↦ decide (i.val = j.val)
    (boolGridToMatrix (interweaveGrid (n := 3) (k := 1) (R_sub := R_sub) (C_sub := C_sub)
        (by decide) (by decide) (by decide) (by decide) (by decide) M M')).det = -1 := by
  intro R_sub C_sub M M'
  rw [det_interweaveGrid, boolGridToMatrix_diag 2,
    show boolGridToMatrix M = 1 from boolGridToMatrix_one_true]
  norm_num [R_sub, C_sub]

/-- Witness for `n = 3, k = 2` with `R_sub = {2}` and `C_sub = {1, 2}`: determinant `-1`. -/
theorem det_interweaveGrid_witness_three_two_odd :
    let R_sub : Finset (Fin 3) := {2}
    let C_sub : Finset (Fin 3) := {1, 2}
    let M : Fin 2 → Fin 2 → Bool := fun i j ↦ decide (i.val = j.val)
    let M' : Fin (3 - 2) → Fin (3 - 2) → Bool := fun _ _ ↦ true
    (boolGridToMatrix (interweaveGrid (n := 3) (k := 2) (R_sub := R_sub) (C_sub := C_sub)
        (by decide) (by decide) (by decide) (by decide) (by decide) M M')).det = -1 := by
  intro R_sub C_sub M M'
  rw [det_interweaveGrid, boolGridToMatrix_diag 2,
    show boolGridToMatrix M' = 1 from boolGridToMatrix_one_true]
  norm_num [R_sub, C_sub]

/-- Witness for `n = 3, k = 2` with `R_sub = {1}` and `C_sub = {1, 2}`: determinant `1`. -/
theorem det_interweaveGrid_witness_three_two_even :
    let R_sub : Finset (Fin 3) := {1}
    let C_sub : Finset (Fin 3) := {1, 2}
    let M : Fin 2 → Fin 2 → Bool := fun i j ↦ decide (i.val = j.val)
    let M' : Fin (3 - 2) → Fin (3 - 2) → Bool := fun _ _ ↦ true
    (boolGridToMatrix (interweaveGrid (n := 3) (k := 2) (R_sub := R_sub) (C_sub := C_sub)
        (by decide) (by decide) (by decide) (by decide) (by decide) M M')).det = 1 := by
  intro R_sub C_sub M M'
  rw [det_interweaveGrid, boolGridToMatrix_diag 2,
    show boolGridToMatrix M' = 1 from boolGridToMatrix_one_true]
  norm_num [R_sub, C_sub]

end Papers.arxiv_2404_04058

end
