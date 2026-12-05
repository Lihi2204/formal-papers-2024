module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriy Tarannikov, "On the number of
   partitions of the hypercube ${\bf Z}_q^n$ into large subcubes", arXiv:2411.04479,
   https://arxiv.org/abs/2411.04479, DOI: https://doi.org/10.33048/semi.2024.21.096. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2411_04479.BangOperation
public import Papers.arxiv_2411_04479.IntroductionBounds
public import Papers.arxiv_2411_04479.Transfractal

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Expandable Star Matrices and Exact Thresholds (Sections 6–7)

This module formalizes Section 6 and the main threshold and asymptotic theorems of Section 7
of Yuriy Tarannikov's preprint `arXiv:2411.04479`:

1. **Non-expandable matrices (`IsNonExpandable`)**: An A-primitive equidimension partition
   matrix is *non-expandable* if no bang (`bangMatrix M hM i a`) strictly increases its number
   of columns.
2. **Characterization of non-expandable matrices**:
   - Every column `s` of a non-expandable matrix `M` ($q \ge 2$) has size $q^l$ for some
     $l \ge 1$ and is the leading column of a transfractal submatrix `(R, C)` of `M`
     (`nonExpandable_col_leadingCol`).
   - Every non-expandable A-primitive equidimension partition matrix ($q \ge 2$) is a fractal
     star matrix (`nonExpandable_isFractal`).
   - Conversely, every fractal star matrix ($q \ge 2$) is non-expandable
     (`isFractal_isNonExpandable`).
3. **Exact threshold and extremal count (`nCoord_eq_geomSum`, `tight_values`, `th_asymp`)**:
   - $N_q^{\mathrm{coord}}(m) = \frac{q^m - 1}{q - 1}$ and
     $c_q^{\mathrm{coord}*}\!\left(\frac{q^m - 1}{q - 1}, m\right) =
     \left(\frac{q^m - 1}{q - 1}\right)!$ (`tight_values`).
   - For fixed integers $q \ge 2$ and $m \ge 0$,
     $c_q^{\mathrm{coord}}(n, m) \sim n^{(q^m - 1)/(q - 1)}$ as $n \to \infty$ (`th_asymp`).

## Main declarations

- `Papers.arxiv_2411_04479.IsNonExpandable`, `Papers.arxiv_2411_04479.isNonExpandable_def`,
  `Papers.arxiv_2411_04479.isNonExpandable_iff`,
  `Papers.arxiv_2411_04479.bang_vanished_cols_subset`.
- `Papers.arxiv_2411_04479.nonExpandable_col_leadingCol`,
  `Papers.arxiv_2411_04479.nonExpandable_isFractal`,
  `Papers.arxiv_2411_04479.nCoord_eq_geomSum`,
  `Papers.arxiv_2411_04479.isFractal_isNonExpandable`.
- `Papers.arxiv_2411_04479.isFractal_of_aprimitive_on_geomSum`,
  `Papers.arxiv_2411_04479.tight_values`,
  `Papers.arxiv_2411_04479.th_asymp`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.04479`):
- Section 6: `IsNonExpandable`, `nonExpandable_col_leadingCol`,
  `nonExpandable_isFractal`, `isFractal_isNonExpandable`.
- Section 1 & Section 7: `tight_values`, `th_asymp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_04479

section NonExpandable

/-- An equidimension codimension-`m` partition matrix `M` is *non-expandable* if it is
A-primitive and no bang operation on any column `i` and symbol `a` strictly increases its
number of columns. -/
def IsNonExpandable {q r n m : ℕ} (M : StarMatrix q r n)
    (hM : IsEquidimPartitionMatrix M m) : Prop :=
  IsAPrimitiveMatrix M ∧ ∀ (i : Fin n) (a : Fin q), bangKeepCard M hM i a ≤ n

lemma isNonExpandable_def {q r n m : ℕ} (M : StarMatrix q r n)
    (hM : IsEquidimPartitionMatrix M m) :
    IsNonExpandable M hM =
      (IsAPrimitiveMatrix M ∧ ∀ (i : Fin n) (a : Fin q), bangKeepCard M hM i a ≤ n) := rfl

@[simp, grind =]
lemma isNonExpandable_iff {q r n m : ℕ} (M : StarMatrix q r n)
    (hM : IsEquidimPartitionMatrix M m) :
    IsNonExpandable M hM ↔
      IsAPrimitiveMatrix M ∧ ∀ (i : Fin n) (a : Fin q), bangKeepCard M hM i a ≤ n := Iff.rfl

/-- Exact formula for `bangKeepCard M hM s a` in terms of original columns whose support is
contained in rows with value `≠ a` in column `s`. -/
lemma bang_vanished_cols_subset {q r n m : ℕ} {M : StarMatrix q r n}
    (hM : IsEquidimPartitionMatrix M m) (s : Fin n) (a : Fin q) :
    bangKeepCard M hM s a =
      (n - 1) - (Finset.univ.filter fun j : Fin n ↦
        j ≠ s ∧ colSupp M j ⊆ Finset.univ.filter fun r' ↦
          ∃ b : Fin q, b ≠ a ∧ M r' s = some b).card +
      colSize M s / q := by
  classical
  have hq : 1 ≤ q := Nat.succ_le_of_lt a.pos
  rw [bangMatrix_colCount_formula hq hM s a]
  let allNe : Finset { j : Fin n // j ≠ s } := Finset.univ
  let keepNe := Finset.univ.filter fun j : { j : Fin n // j ≠ s } ↦
    ∃ r' : Fin r, (M r' j.1).isSome ∧ (M r' s = none ∨ M r' s = some a)
  let dropNe := Finset.univ.filter fun j : { j : Fin n // j ≠ s } ↦
    ¬ ∃ r' : Fin r, (M r' j.1).isSome ∧ (M r' s = none ∨ M r' s = some a)
  have hpart : keepNe.card + dropNe.card = allNe.card := by
    simpa [keepNe, dropNe, allNe] using
      Finset.card_filter_add_card_filter_not (s := allNe)
        (p := fun j : { j : Fin n // j ≠ s } ↦
          ∃ r' : Fin r, (M r' j.1).isSome ∧ (M r' s = none ∨ M r' s = some a))
  have hallNe : allNe.card = n - 1 := by
    dsimp only [allNe]
    rw [Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin]
    have h1 : Fintype.card { j : Fin n // j = s } = 1 := Fintype.card_unique
    rw [h1]
  have hdrop : dropNe.card = (Finset.univ.filter fun j : Fin n ↦
      j ≠ s ∧ colSupp M j ⊆ Finset.univ.filter fun r' ↦
        ∃ b : Fin q, b ≠ a ∧ M r' s = some b).card := by
    refine Finset.card_bij (fun j _ ↦ j.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro j hj
      simp only [dropNe, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and] at hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2, fun r' hr' ↦ ?_⟩
      rw [mem_colSupp_iff] at hr'
      have hno := hj r' hr'
      cases hs_val : M r' s with
      | none => exact absurd (Or.inl hs_val) hno
      | some b =>
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, fun hba ↦ ?_, hs_val⟩
        exact hno (Or.inr (hba ▸ hs_val))
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j, hj.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rintro ⟨r', hr'j, hr's⟩
      have hsub := hj.2 (mem_colSupp_iff.mpr hr'j)
      rw [Finset.mem_filter] at hsub
      rcases hsub.2 with ⟨b, hba, hrb⟩
      rcases hr's with hnone | ha
      · rw [hnone] at hrb; simp at hrb
      · rw [ha] at hrb; exact hba (Option.some.inj hrb).symm
  have hdrop_le : dropNe.card ≤ n - 1 := by
    rw [← hallNe]; exact Finset.card_filter_le _ _
  have hkeep_eq : keepNe.card = (n - 1) - dropNe.card := by omega
  change keepNe.card + colSize M s / q =
    (n - 1) - (Finset.univ.filter fun j : Fin n ↦
      j ≠ s ∧ colSupp M j ⊆ Finset.univ.filter fun r' ↦
        ∃ b : Fin q, b ≠ a ∧ M r' s = some b).card +
    colSize M s / q
  rw [hkeep_eq, hdrop]

private lemma exists_ne_fin {q : ℕ} (hq : 2 ≤ q) (a : Fin q) : ∃ b : Fin q, b ≠ a := by
  let b : Fin q := ⟨(a.1 + 1) % q, Nat.mod_lt _ (by omega)⟩
  refine ⟨b, fun h ↦ ?_⟩
  have := congrArg Fin.val h; simp only [b] at this
  have ha := a.2
  by_cases hlast : a.1 + 1 = q
  · rw [hlast, Nat.mod_self] at this; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at this; omega

private lemma mem_transfractal_of_supp_subset {q r n d : ℕ} (hq : 2 ≤ q)
    {M : StarMatrix q r n} (hM : IsEquidimPartitionMatrix M d) (hprim : IsAPrimitiveMatrix M)
    {R : Finset (Fin r)} {C : Finset (Fin n)} (hT : IsTransfractal M R C)
    {j : Fin n} (hsub : colSupp M j ⊆ R) : j ∈ C := by
  by_contra hjC
  obtain ⟨r₀, hr₀⟩ := hprim j
  have hr₀R : r₀ ∈ R := hsub hr₀
  have hconst : ∀ r' ∈ R, M r' j = M r₀ j :=
    fun r' hr' ↦ rows_of_transfractal hq hM hT hr' hr₀R hjC
  rw [mem_colSupp_iff] at hr₀
  obtain ⟨a₀, ha₀⟩ := Option.isSome_iff_exists.mp hr₀
  obtain ⟨b₀, hb₀_ne⟩ := exists_ne_fin hq a₀
  have hb_ex : ∃ rb : Fin r, M rb j = some b₀ := by
    have h1 := card_col_eq_some_const hM j a₀ b₀
    have hpos : 0 < (Finset.univ.filter fun x : Fin r ↦ M x j = some a₀).card :=
      Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩⟩
    rw [h1, Finset.card_pos] at hpos
    rcases hpos with ⟨rb, hrb⟩
    exact ⟨rb, (Finset.mem_filter.mp hrb).2⟩
  rcases hb_ex with ⟨rb, hrb⟩
  have hrbR : rb ∈ R := hsub (mem_colSupp_iff.mpr (by simp [hrb]))
  have hEq := (hconst rb hrbR).symm.trans hrb
  rw [ha₀] at hEq
  exact hb₀_ne (Option.some.inj hEq).symm

private lemma nonExpandable_col_leadingCol_base {q r n m : ℕ} (hq : 2 ≤ q)
    {M : StarMatrix q r n} (hM : IsEquidimPartitionMatrix M m)
    (s : Fin n) (hs_card : colSize M s = q * 1) :
    ∃ l : ℕ, 1 ≤ l ∧ colSize M s = q ^ l ∧
      ∃ (R : Finset (Fin r)) (C : Finset (Fin n)),
        IsTransfractal M R C ∧ IsLeadingCol M R C s := by
  rw [mul_one] at hs_card
  let eC : ({s} : Finset (Fin n)) ≃ Fin (geomSum q 1) :=
    { toFun := fun _ ↦ ⟨0, geomSum_pos Nat.one_pos⟩
      invFun := fun _ ↦ ⟨s, Finset.mem_singleton_self s⟩
      left_inv := fun ⟨j, hj⟩ ↦ by simp [Finset.mem_singleton.mp hj]
      right_inv := fun i ↦ Fin.ext (by
        have hlt : i.1 < 1 := by
          calc i.1 < geomSum q 1 := i.2
            _ = 1 := geomSum_one q
        exact (Nat.lt_one_iff.mp hlt).symm) }
  have hcardR : (colSupp M s).card = q ^ 1 := by simpa [colSize_def] using hs_card
  have hval_bij : ∀ a : Fin q, ∃ r' : colSupp M s, M r'.1 s = some a := fun a ↦ by
    have ha_card : (Finset.univ.filter fun r' : Fin r ↦ M r' s = some a).card = 1 := by
      have h1 := colSize_eq_mul_card_eq_some hM s a
      rw [hs_card] at h1
      exact Nat.mul_left_cancel (by omega : 0 < q) (by simpa using h1.symm)
    rw [Finset.card_eq_one] at ha_card
    rcases ha_card with ⟨r', hr'⟩
    have hr'mem : M r' s = some a := by
      have hmem : r' ∈ Finset.univ.filter fun x : Fin r ↦ M x s = some a := by
        rw [hr']; exact Finset.mem_singleton_self r'
      exact (Finset.mem_filter.mp hmem).2
    exact ⟨⟨r', mem_colSupp_iff.mpr (by simp [hr'mem])⟩, hr'mem⟩
  choose fR hfR_eq using hval_bij
  have hfR_inj : Function.Injective fR := fun a₁ a₂ h ↦
    Option.some.inj ((hfR_eq a₁).symm.trans (h ▸ hfR_eq a₂))
  let eR_base : Fin q ≃ colSupp M s :=
    Equiv.ofBijective fR ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hfR_inj, by rw [Fintype.card_fin, Fintype.card_coe, hcardR, pow_one]⟩)
  let eR : (colSupp M s) ≃ Fin (q ^ 1) :=
    eR_base.symm.trans ((Equiv.prodUnique (Fin q) (Fin 1)).symm.trans
      ((Equiv.prodCongr (Equiv.refl (Fin q)) (finCongr (pow_zero q).symm)).trans
        (fractalRowEquiv q 0)))
  have hEq : ∀ (i : colSupp M s) (j : ({s} : Finset (Fin n))),
      M i.1 j.1 = fractalMatrix q 1 (eR i) (eC j) := by
    intro i j
    have hj : j.1 = s := Finset.mem_singleton.mp j.2
    have hcol : eC j = fractalColEquiv q 0 (Sum.inl ()) := Fin.ext (by
      change (eC j).1 = (fractalColEquiv q 0 (Sum.inl ())).1
      rw [fractalColEquiv_inl]; rfl)
    rw [hj, hcol]
    have ha : M i.1 s = some (eR_base.symm i) := by
      have hi : i = eR_base (eR_base.symm i) := (eR_base.apply_symm_apply i).symm
      conv_lhs => rw [hi]
      exact hfR_eq (eR_base.symm i)
    rw [ha]
    have hrow : eR i = fractalRowEquiv q 0 (eR_base.symm i, ⟨0, by simp⟩) := rfl
    rw [hrow, fractalMatrix_succ_inl]
  refine ⟨1, le_rfl, by simpa using hs_card, colSupp M s, {s}, ⟨?_, 1, eR, eC, hEq⟩,
    Finset.mem_singleton_self s, rfl⟩
  intro j hj
  rw [Finset.mem_singleton.mp hj]

private abbrev rStripe {q r n : ℕ} (M : StarMatrix q r n) (s : Fin n) (i : Fin q) :
    Finset (Fin r) :=
  Finset.univ.filter fun r' ↦ M r' s = some i

private abbrev maxInStripe {q r n : ℕ} (M : StarMatrix q r n) (s : Fin n) (i : Fin q) :
    Finset (Fin n) :=
  Finset.univ.filter fun t ↦ colSupp M t ⊆ rStripe M s i ∧
    ∀ t' : Fin n, colSupp M t' ⊆ rStripe M s i → colSupp M t ⊆ colSupp M t' →
      colSupp M t' = colSupp M t

private lemma maxInStripe_pairwiseDisjoint {q r n m : ℕ} (hq : 2 ≤ q)
    {M : StarMatrix q r n} (hM : IsEquidimPartitionMatrix M m) (hprim : IsAPrimitiveMatrix M)
    (s : Fin n) (k : ℕ) (hs_card : colSize M s = q * k)
    (ih : ∀ k' < k, ∀ j : Fin n, colSize M j = q * k' →
      ∃ l : ℕ, 1 ≤ l ∧ colSize M j = q ^ l ∧
        ∃ (Rj : Finset (Fin r)) (Cj : Finset (Fin n)),
          IsTransfractal M Rj Cj ∧ IsLeadingCol M Rj Cj j)
    (i : Fin q) {t₁ t₂ : Fin n} (ht₁ : t₁ ∈ maxInStripe M s i) (ht₂ : t₂ ∈ maxInStripe M s i)
    (hne : t₁ ≠ t₂) : Disjoint (colSupp M t₁) (colSupp M t₂) := by
  have hRstripe_card : (rStripe M s i).card = k := by
    have h1 := colSize_eq_mul_card_eq_some hM s i
    rw [hs_card] at h1
    exact Nat.mul_left_cancel (by omega : 0 < q) h1.symm
  have hk_pos : 1 ≤ k := by
    obtain ⟨r₀, hr₀⟩ := hprim t₁
    have h1 := Finset.card_le_card (Finset.mem_filter.mp ht₁).2.1
    have h2 : 1 ≤ (colSupp M t₁).card := Finset.card_pos.mpr ⟨r₀, hr₀⟩
    rw [hRstripe_card] at h1
    omega
  have hstripe_tr : ∀ j : Fin n, colSupp M j ⊆ rStripe M s i →
      ∃ l : ℕ, 1 ≤ l ∧ colSize M j = q ^ l ∧
        ∃ (Rj : Finset (Fin r)) (Cj : Finset (Fin n)),
          IsTransfractal M Rj Cj ∧ IsLeadingCol M Rj Cj j := fun j hj_sub ↦ by
    have hle : colSize M j ≤ k := by
      rw [colSize_def, ← hRstripe_card]; exact Finset.card_le_card hj_sub
    obtain ⟨k', hk'⟩ := dvd_colSize hM j
    exact ih k' (by have : q * k' ≤ k := hk' ▸ hle; nlinarith) j hk'
  rw [Finset.mem_filter] at ht₁ ht₂
  obtain ⟨_, _, _, R₁, C₁, hT₁, ht₁_lead⟩ := hstripe_tr t₁ ht₁.2.1
  obtain ⟨_, _, _, R₂, C₂, hT₂, ht₂_lead⟩ := hstripe_tr t₂ ht₂.2.1
  by_cases ht₂C₁ : t₂ ∈ C₁
  · have hsub21 : colSupp M t₂ ⊆ R₁ := hT₁.1 t₂ ht₂C₁
    rw [← ht₁_lead.2] at hsub21
    have heq := ht₂.2.2 t₁ ht₁.2.1 hsub21
    have ht₂_lead' : IsLeadingCol M R₁ C₁ t₂ := ⟨ht₂C₁, heq.symm.trans ht₁_lead.2⟩
    exact absurd ((existsUnique_isLeadingCol hq hT₁ ⟨t₁, ht₁_lead.1⟩).unique
      ht₁_lead ht₂_lead') hne
  · rcases disjoint_or_inserted_and_eq_of_transfractal hq hM hT₁ ht₁_lead.1 ht₂C₁ with
      hdisj | ⟨hins, _⟩
    · exact hdisj
    · exfalso
      have heq := ht₁.2.2 t₂ ht₂.2.1 hins
      have hT₁_sub : R₁ = R₂ := ht₁_lead.2.symm.trans (heq.symm.trans ht₂_lead.2)
      by_cases ht₁C₂ : t₁ ∈ C₂
      · have ht₁_lead' : IsLeadingCol M R₂ C₂ t₁ := ⟨ht₁C₂, ht₁_lead.2.trans hT₁_sub⟩
        exact absurd ((existsUnique_isLeadingCol hq hT₂ ⟨t₂, ht₂_lead.1⟩).unique
          ht₁_lead' ht₂_lead) hne
      · have hC_sub12 : C₁ ⊆ C₂ := fun j hj1 ↦
          mem_transfractal_of_supp_subset hq hM hprim hT₂ (hT₁_sub ▸ hT₁.1 j hj1)
        exact ht₁C₂ (hC_sub12 ht₁_lead.1)

private lemma drop_cols_in_maxInStripe {q r n m : ℕ} (hq : 2 ≤ q)
    {M : StarMatrix q r n} (hM : IsEquidimPartitionMatrix M m) (hprim : IsAPrimitiveMatrix M)
    (s : Fin n) (k : ℕ) (hk_pos : 1 ≤ k) (hs_card : colSize M s = q * k)
    (hRstripe_card : ∀ i : Fin q, (rStripe M s i).card = k)
    (ih : ∀ k' < k, ∀ j : Fin n, colSize M j = q * k' →
      ∃ l : ℕ, 1 ≤ l ∧ colSize M j = q ^ l ∧
        ∃ (Rj : Finset (Fin r)) (Cj : Finset (Fin n)),
          IsTransfractal M Rj Cj ∧ IsLeadingCol M Rj Cj j)
    (a : Fin q) (j : Fin n)
    (hj_sub : colSupp M j ⊆ Finset.univ.filter fun r' ↦ ∃ b : Fin q, b ≠ a ∧ M r' s = some b) :
    ∃ b : Fin q, b ≠ a ∧ ∃ t ∈ maxInStripe M s b,
      ∀ (R_t : Finset (Fin r)) (C_t : Finset (Fin n)),
        IsTransfractal M R_t C_t → IsLeadingCol M R_t C_t t → j ∈ C_t := by
  have hsingle : ∃ b : Fin q, b ≠ a ∧ colSupp M j ⊆ rStripe M s b := by
    have hcard_lt : colSize M j < q * k := by
      have hsub' : colSupp M j ⊆
          (Finset.univ.filter fun b : Fin q ↦ b ≠ a).biUnion (rStripe M s) := by
        intro r' hr'
        have h1 := hj_sub hr'
        rw [Finset.mem_filter] at h1
        rcases h1.2 with ⟨b, hba, hrb⟩
        exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrb⟩⟩
      have hcard1 : colSize M j ≤
          ((Finset.univ.filter fun b : Fin q ↦ b ≠ a).biUnion (rStripe M s)).card := by
        rw [colSize_def]; exact Finset.card_le_card hsub'
      have hdisj : ((Finset.univ.filter fun b : Fin q ↦ b ≠ a) : Set (Fin q)).PairwiseDisjoint
          (rStripe M s) := fun b₁ _ b₂ _ hne ↦ by
        simp only [Function.onFun, Finset.disjoint_left, rStripe, Finset.mem_filter,
          Finset.mem_univ, true_and]
        intro r' h₁ h₂
        exact hne (Option.some.inj (h₁.symm.trans h₂))
      have hcard2 : ((Finset.univ.filter fun b : Fin q ↦ b ≠ a).biUnion (rStripe M s)).card =
          (q - 1) * k := by
        rw [Finset.card_biUnion hdisj]
        have hconst : ∀ b ∈ Finset.univ.filter (fun b : Fin q ↦ b ≠ a),
            (rStripe M s b).card = k := fun b _ ↦ hRstripe_card b
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        congr 1
        rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin]
      have hlt : (q - 1) * k < q * k := by
        have hq1 : (q - 1) + 1 = q := by omega
        calc (q - 1) * k < (q - 1) * k + k := Nat.lt_add_of_pos_right hk_pos
          _ = ((q - 1) + 1) * k := by ring
          _ = q * k := by rw [hq1]
      omega
    obtain ⟨k', hk'⟩ := dvd_colSize hM j
    obtain ⟨_, _, _, Rj, Cj, hTj, hjL⟩ := ih k' (by nlinarith) j hk'
    have hsCj : s ∉ Cj := fun hsC ↦ by
      have hle := Finset.card_le_card (hTj.1 s hsC)
      rw [← hjL.2, ← colSize_def, ← colSize_def, hs_card] at hle
      omega
    rcases disjoint_or_inserted_and_eq_of_transfractal hq hM hTj hjL.1 hsCj with
      hdisj | ⟨_, b, hb⟩
    · exfalso
      obtain ⟨r₀, hr₀⟩ := hprim j
      have hr₀_s := hj_sub hr₀
      rw [Finset.mem_filter] at hr₀_s
      rcases hr₀_s.2 with ⟨b, _, hrb⟩
      exact Finset.disjoint_left.mp hdisj hr₀ (mem_colSupp_iff.mpr (by simp [hrb]))
    · obtain ⟨r₀, hr₀⟩ := hprim j
      have hrb := hb r₀ hr₀
      have hr₀_s := hj_sub hr₀
      rw [Finset.mem_filter] at hr₀_s
      rcases hr₀_s.2 with ⟨b', hb'a, hrb'⟩
      rw [hrb] at hrb'
      exact ⟨b, Option.some.inj hrb' ▸ hb'a, fun r' hr' ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb r' hr'⟩⟩
  obtain ⟨b, hba, hjb⟩ := hsingle
  let S_j := Finset.univ.filter fun t : Fin n ↦
    colSupp M t ⊆ rStripe M s b ∧ colSupp M j ⊆ colSupp M t
  have hSne : S_j.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjb, Finset.Subset.rfl⟩⟩
  obtain ⟨t, htS, htmax⟩ := S_j.exists_max_image (fun t ↦ (colSupp M t).card) hSne
  rw [Finset.mem_filter] at htS
  refine ⟨b, hba, t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htS.2.1, fun t' ht'sub ht_t' ↦ ?_⟩,
    fun R_t C_t hT htL ↦ ?_⟩
  · exact (Finset.eq_of_subset_of_card_le ht_t'
      (htmax t' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'sub, htS.2.2.trans ht_t'⟩))).symm
  · by_contra hjCt
    rcases disjoint_or_inserted_and_eq_of_transfractal hq hM hT htL.1 hjCt with
      hdisj | ⟨hins, _⟩
    · obtain ⟨r₀, hr₀⟩ := hprim j
      exact Finset.disjoint_left.mp hdisj (htS.2.2 hr₀) hr₀
    · have heq : colSupp M j = colSupp M t := Finset.Subset.antisymm htS.2.2 hins
      exact hjCt (mem_transfractal_of_supp_subset hq hM hprim hT (htL.2 ▸ heq ▸ Finset.Subset.rfl))

private lemma stripeSum_bound_aux {q r n m : ℕ} (hq : 2 ≤ q)
    {M : StarMatrix q r n} (hM : IsEquidimPartitionMatrix M m) (hprim : IsAPrimitiveMatrix M)
    (s : Fin n) (k : ℕ) (hRstripe_card : ∀ i : Fin q, (rStripe M s i).card = k)
    (hmax_disj : ∀ i : Fin q, ∀ {t₁ t₂ : Fin n},
      t₁ ∈ maxInStripe M s i → t₂ ∈ maxInStripe M s i → t₁ ≠ t₂ →
        Disjoint (colSupp M t₁) (colSupp M t₂))
    (lC : { p : Fin q × Fin n // p.2 ∈ maxInStripe M s p.1 } → ℕ)
    (C_C : { p : Fin q × Fin n // p.2 ∈ maxInStripe M s p.1 } → Finset (Fin n))
    (hszC : ∀ p, colSize M p.1.2 = q ^ lC p)
    (hcardC : ∀ p, (C_C p).card = geomSum q (lC p))
    (i : Fin q) :
    let stripeSum := ∑ t : { t : Fin n // t ∈ maxInStripe M s i }, (C_C ⟨(i, t.1), t.2⟩).card
    (q - 1) * stripeSum ≤ k - 1 ∧
    (k - 1 = (q - 1) * stripeSum → (maxInStripe M s i).Nonempty →
      (maxInStripe M s i).card = 1) := by
  intro stripeSum
  have hsum_le_k : (∑ t : { t : Fin n // t ∈ maxInStripe M s i }, colSize M t.1) ≤ k := by
    have hdisj : ((Finset.univ : Finset { t : Fin n // t ∈ maxInStripe M s i }) :
        Set { t : Fin n // t ∈ maxInStripe M s i }).PairwiseDisjoint fun t ↦ colSupp M t.1 :=
      fun t₁ _ t₂ _ hne_t ↦ hmax_disj i t₁.2 t₂.2 (fun h ↦ hne_t (Subtype.ext h))
    have hbi_sub : (Finset.univ : Finset { t : Fin n // t ∈ maxInStripe M s i }).biUnion
        (fun t ↦ colSupp M t.1) ⊆ rStripe M s i := by
      intro r' hr'
      rw [Finset.mem_biUnion] at hr'
      rcases hr' with ⟨t, _, hr't⟩
      exact (Finset.mem_filter.mp t.2).2.1 hr't
    calc
      (∑ t : { t : Fin n // t ∈ maxInStripe M s i }, colSize M t.1)
          = ((Finset.univ : Finset { t : Fin n // t ∈ maxInStripe M s i }).biUnion
            fun t ↦ colSupp M t.1).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (rStripe M s i).card := Finset.card_le_card hbi_sub
      _ = k := hRstripe_card i
  have hmul_eq : (q - 1) * stripeSum =
      ∑ t : { t : Fin n // t ∈ maxInStripe M s i }, (colSize M t.1 - 1) := by
    dsimp only [stripeSum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hcardC ⟨(i, t.1), t.2⟩, mul_sub_one_mul_geomSum _ _ (by omega),
      ← hszC ⟨(i, t.1), t.2⟩]
  have hsub1 : (∑ t : { t : Fin n // t ∈ maxInStripe M s i }, (colSize M t.1 - 1)) +
      (maxInStripe M s i).card =
      ∑ t : { t : Fin n // t ∈ maxInStripe M s i }, colSize M t.1 := by
    have hge1 : ∀ t : { t : Fin n // t ∈ maxInStripe M s i }, 1 ≤ colSize M t.1 := fun t ↦
      le_trans (by omega : 1 ≤ q) (le_colSize_of_isAPrimitive hM.1 hprim t.1)
    calc
      (∑ t : { t : Fin n // t ∈ maxInStripe M s i }, (colSize M t.1 - 1)) +
          (maxInStripe M s i).card
          = (∑ t : { t : Fin n // t ∈ maxInStripe M s i }, (colSize M t.1 - 1)) +
              ∑ _t : { t : Fin n // t ∈ maxInStripe M s i }, 1 := by simp
      _ = ∑ t : { t : Fin n // t ∈ maxInStripe M s i }, ((colSize M t.1 - 1) + 1) := by
            rw [← Finset.sum_add_distrib]
      _ = ∑ t : { t : Fin n // t ∈ maxInStripe M s i }, colSize M t.1 :=
            Finset.sum_congr rfl fun t _ ↦ Nat.sub_add_cancel (hge1 t)
  by_cases hne_i : (maxInStripe M s i).Nonempty
  · have hcard_pos : 1 ≤ (maxInStripe M s i).card := Finset.card_pos.mpr hne_i
    exact ⟨by omega, fun _ _ ↦ by omega⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne_i
    have hzero : stripeSum = 0 := by
      dsimp only [stripeSum]
      rw [Finset.sum_eq_zero]
      intro t
      exfalso
      exact Finset.notMem_empty t.1 (hne_i ▸ t.2)
    rw [hzero, mul_zero]
    exact ⟨Nat.zero_le _, fun _ hne ↦ absurd hne (by simp [hne_i])⟩

private lemma nonExpandable_stripeSum_eq_all {q r n m : ℕ} (hq : 2 ≤ q)
    {M : StarMatrix q r n} (hM : IsEquidimPartitionMatrix M m)
    (hne : IsNonExpandable M hM) (s : Fin n) (k : ℕ) (hk2 : 2 ≤ k)
    (hs_card : colSize M s = q * k)
    (hRstripe_card : ∀ i : Fin q, (rStripe M s i).card = k)
    (ih : ∀ k' < k, ∀ j : Fin n, colSize M j = q * k' →
      ∃ l : ℕ, 1 ≤ l ∧ colSize M j = q ^ l ∧
        ∃ (Rj : Finset (Fin r)) (Cj : Finset (Fin n)),
          IsTransfractal M Rj Cj ∧ IsLeadingCol M Rj Cj j)
    (R_C : { p : Fin q × Fin n // p.2 ∈ maxInStripe M s p.1 } → Finset (Fin r))
    (C_C : { p : Fin q × Fin n // p.2 ∈ maxInStripe M s p.1 } → Finset (Fin n))
    (hTC : ∀ p, IsTransfractal M (R_C p) (C_C p))
    (hLC : ∀ p, IsLeadingCol M (R_C p) (C_C p) p.1.2)
    (hstripe_aux : ∀ i : Fin q,
      (q - 1) * (∑ t : { t : Fin n // t ∈ maxInStripe M s i }, (C_C ⟨(i, t.1), t.2⟩).card) ≤
        k - 1) :
    ∀ i : Fin q,
      (q - 1) * (∑ t : { t : Fin n // t ∈ maxInStripe M s i }, (C_C ⟨(i, t.1), t.2⟩).card) =
        k - 1 := by
  have hprim : IsAPrimitiveMatrix M := hne.1
  let stripeSum : Fin q → ℕ := fun i ↦
    ∑ t : { t : Fin n // t ∈ maxInStripe M s i }, (C_C ⟨(i, t.1), t.2⟩).card
  have hdrop_le : ∀ a : Fin q,
      (Finset.univ.filter fun j : Fin n ↦
        j ≠ s ∧ colSupp M j ⊆ Finset.univ.filter fun r' ↦
          ∃ b : Fin q, b ≠ a ∧ M r' s = some b).card ≤
        ∑ b ∈ Finset.univ.filter (fun b : Fin q ↦ b ≠ a), stripeSum b := by
    intro a
    let dropSet := Finset.univ.filter fun j : Fin n ↦
      j ≠ s ∧ colSupp M j ⊆ Finset.univ.filter fun r' ↦ ∃ b : Fin q, b ≠ a ∧ M r' s = some b
    let coverSet := (Finset.univ.filter fun b : Fin q ↦ b ≠ a).biUnion fun b ↦
      (maxInStripe M s b).attach.biUnion fun t ↦ C_C ⟨(b, t.1), t.2⟩
    have hsub_drop : dropSet ⊆ coverSet := by
      intro j hj
      rw [Finset.mem_filter] at hj
      obtain ⟨b, hba, t, ht, hj_in⟩ := drop_cols_in_maxInStripe hq hM hprim s k (by omega)
        hs_card hRstripe_card ih a j hj.2.2
      have hjC := hj_in (R_C ⟨(b, t), ht⟩) (C_C ⟨(b, t), ht⟩)
        (hTC ⟨(b, t), ht⟩) (hLC ⟨(b, t), ht⟩)
      exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩,
        Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, hjC⟩⟩
    calc
      dropSet.card ≤ coverSet.card := Finset.card_le_card hsub_drop
      _ ≤ ∑ b ∈ Finset.univ.filter (fun b : Fin q ↦ b ≠ a),
          ((maxInStripe M s b).attach.biUnion fun t ↦ C_C ⟨(b, t.1), t.2⟩).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ b ∈ Finset.univ.filter (fun b : Fin q ↦ b ≠ a),
          ∑ t ∈ (maxInStripe M s b).attach, (C_C ⟨(b, t.1), t.2⟩).card :=
            Finset.sum_le_sum fun b _ ↦ Finset.card_biUnion_le
      _ = ∑ b ∈ Finset.univ.filter (fun b : Fin q ↦ b ≠ a), stripeSum b := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            dsimp only [stripeSum]
            refine Finset.sum_bij (fun t _ ↦ ⟨t.1, t.2⟩) (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Subtype.ext (congrArg Subtype.val h))
              (fun t _ ↦ ⟨⟨t.1, t.2⟩, Finset.mem_attach _ _, rfl⟩) (fun _ _ ↦ rfl)
  have hbang_ge : ∀ a : Fin q, k - 1 ≤
      ∑ b ∈ Finset.univ.filter (fun b : Fin q ↦ b ≠ a), stripeSum b := by
    intro a
    have hne_a := hne.2 s a
    rw [bang_vanished_cols_subset hM s a, hs_card, Nat.mul_div_right _ (by omega)] at hne_a
    have hs_pos : 1 ≤ n := Fin.pos s
    have hdla := hdrop_le a
    have hdrop_le_n1 : (Finset.univ.filter fun j : Fin n ↦
        j ≠ s ∧ colSupp M j ⊆ Finset.univ.filter fun r' ↦
          ∃ b : Fin q, b ≠ a ∧ M r' s = some b).card ≤ n - 1 := by
      calc _ ≤ (Finset.univ.erase s).card := Finset.card_le_card fun j hj ↦ by
              rw [Finset.mem_filter] at hj; exact Finset.mem_erase.mpr ⟨hj.2.1, Finset.mem_univ _⟩
        _ = n - 1 := by simp [Finset.card_erase_of_mem]
    omega
  intro i
  obtain ⟨a, hia'⟩ := exists_ne_fin hq i
  have hia : i ≠ a := hia'.symm
  have hbang_mul := Nat.mul_le_mul_left (q - 1) (hbang_ge a)
  have hsum_le : ∑ b ∈ Finset.univ.filter (fun b : Fin q ↦ b ≠ a), (q - 1) * stripeSum b ≤
      ∑ _b ∈ Finset.univ.filter (fun b : Fin q ↦ b ≠ a), (k - 1) :=
    Finset.sum_le_sum fun b _ ↦ hstripe_aux b
  have hconst_sum : ∑ _b ∈ Finset.univ.filter (fun b : Fin q ↦ b ≠ a), (k - 1) =
      (q - 1) * (k - 1) := by
    rw [Finset.sum_const, smul_eq_mul, Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  have hsum_eq : ∑ b ∈ Finset.univ.filter (fun b : Fin q ↦ b ≠ a), (q - 1) * stripeSum b =
      ∑ _b ∈ Finset.univ.filter (fun b : Fin q ↦ b ≠ a), (k - 1) := by
    rw [← Finset.mul_sum] at hsum_le ⊢
    omega
  by_contra hlt_ne
  have hlt_strict : (q - 1) * stripeSum i < k - 1 := lt_of_le_of_ne (hstripe_aux i) hlt_ne
  dsimp only [stripeSum] at hlt_strict
  have hstrict_sum := Finset.sum_lt_sum (s := Finset.univ.filter fun b : Fin q ↦ b ≠ a)
    (fun b _ ↦ hstripe_aux b) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hia⟩, hlt_strict⟩
  dsimp only [stripeSum] at hsum_eq
  omega

private lemma nonExpandable_stripe_unique {q r n m : ℕ} (hq : 2 ≤ q)
    {M : StarMatrix q r n} (hM : IsEquidimPartitionMatrix M m)
    (hne : IsNonExpandable M hM) (s : Fin n) (k : ℕ) (hk2 : 2 ≤ k)
    (hs_card : colSize M s = q * k)
    (hRstripe_card : ∀ i : Fin q, (rStripe M s i).card = k)
    (ih : ∀ k' < k, ∀ j : Fin n, colSize M j = q * k' →
      ∃ l : ℕ, 1 ≤ l ∧ colSize M j = q ^ l ∧
        ∃ (Rj : Finset (Fin r)) (Cj : Finset (Fin n)),
          IsTransfractal M Rj Cj ∧ IsLeadingCol M Rj Cj j) :
    ∀ i : Fin q, ∃ t_i ∈ maxInStripe M s i,
      colSize M t_i = k ∧
      ∃ (l_i : ℕ) (R_i : Finset (Fin r)) (C_i : Finset (Fin n)),
        1 ≤ l_i ∧ k = q ^ l_i ∧ R_i = rStripe M s i ∧
        IsTransfractal M R_i C_i ∧ IsLeadingCol M R_i C_i t_i := by
  have hprim : IsAPrimitiveMatrix M := hne.1
  have hmax_non_overlap : ∀ (i : Fin q) {t₁ t₂ : Fin n},
      t₁ ∈ maxInStripe M s i → t₂ ∈ maxInStripe M s i → t₁ ≠ t₂ →
      Disjoint (colSupp M t₁) (colSupp M t₂) :=
    fun i _ _ ht₁ ht₂ hne' ↦
      maxInStripe_pairwiseDisjoint hq hM hprim s k hs_card ih i ht₁ ht₂ hne'
  have hmax_choose : ∀ i : Fin q, ∀ t ∈ maxInStripe M s i,
      ∃ (l : ℕ) (R_t : Finset (Fin r)) (C_t : Finset (Fin n)),
        1 ≤ l ∧ colSize M t = q ^ l ∧ IsTransfractal M R_t C_t ∧
          IsLeadingCol M R_t C_t t ∧ C_t.card = geomSum q l := by
    intro i t ht
    rw [Finset.mem_filter] at ht
    have hle : colSize M t ≤ k := by
      rw [colSize_def, ← hRstripe_card i]; exact Finset.card_le_card ht.2.1
    obtain ⟨k', hk'⟩ := dvd_colSize hM t
    obtain ⟨l, hl, hsz, R_t, C_t, hT, htL⟩ := ih k' (by nlinarith) t hk'
    obtain ⟨m', hR', hC'⟩ := hT.card_eq
    have hm' : l = m' := Nat.pow_right_injective hq <| by
      have h1 : R_t.card = q ^ l := htL.2 ▸ (colSize_def M t ▸ hsz)
      exact h1.symm.trans hR'
    rw [hm'] at hl hsz
    exact ⟨m', R_t, C_t, hl, hsz, hT, htL, hC'⟩
  have hmax_pack : ∀ p : { p : Fin q × Fin n // p.2 ∈ maxInStripe M s p.1 },
      ∃ (l : ℕ) (R_t : Finset (Fin r)) (C_t : Finset (Fin n)),
        1 ≤ l ∧ colSize M p.1.2 = q ^ l ∧ IsTransfractal M R_t C_t ∧
          IsLeadingCol M R_t C_t p.1.2 ∧ C_t.card = geomSum q l :=
    fun p ↦ hmax_choose p.1.1 p.1.2 p.2
  choose lC R_C C_C hlC hszC hTC hLC hcardC using hmax_pack
  let stripeSum : Fin q → ℕ := fun i ↦
    ∑ t : { t : Fin n // t ∈ maxInStripe M s i }, (C_C ⟨(i, t.1), t.2⟩).card
  have hstripe_aux : ∀ i : Fin q, (q - 1) * stripeSum i ≤ k - 1 ∧
      (k - 1 = (q - 1) * stripeSum i → (maxInStripe M s i).Nonempty →
        (maxInStripe M s i).card = 1) :=
    fun i ↦ stripeSum_bound_aux hq hM hprim s k hRstripe_card
      hmax_non_overlap lC C_C hszC hcardC i
  have hstripe_eq_all := nonExpandable_stripeSum_eq_all hq hM hne s k hk2 hs_card
    hRstripe_card ih R_C C_C hTC hLC (fun i ↦ (hstripe_aux i).1)
  intro i
  have heq_i := hstripe_eq_all i
  change (q - 1) * stripeSum i = k - 1 at heq_i
  have hne_i : (maxInStripe M s i).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : stripeSum i = 0 := by
      dsimp only [stripeSum]
      rw [Finset.sum_eq_zero]
      intro t; exfalso; exact Finset.notMem_empty t.1 (hemp ▸ t.2)
    rw [hzero, mul_zero] at heq_i
    omega
  have hcard_one : (maxInStripe M s i).card = 1 := (hstripe_aux i).2 heq_i.symm hne_i
  rw [Finset.card_eq_one] at hcard_one
  rcases hcard_one with ⟨t_i, ht_i_eq⟩
  have ht_i_mem : t_i ∈ maxInStripe M s i := ht_i_eq ▸ Finset.mem_singleton_self t_i
  have hstripe_val : stripeSum i = (C_C ⟨(i, t_i), ht_i_mem⟩).card := by
    dsimp only [stripeSum]
    have huniq : ∀ t : { t : Fin n // t ∈ maxInStripe M s i },
        t = ⟨t_i, ht_i_mem⟩ := fun t ↦
      Subtype.ext (Finset.mem_singleton.mp (ht_i_eq ▸ t.2))
    rw [Finset.sum_eq_single ⟨t_i, ht_i_mem⟩ (fun t _ hne ↦ absurd (huniq t) hne)
      (fun habs ↦ absurd (Finset.mem_univ _) habs)]
  have hsz_k : colSize M t_i = k := by
    have h2 : (q - 1) * (C_C ⟨(i, t_i), ht_i_mem⟩).card = colSize M t_i - 1 := by
      rw [hcardC ⟨(i, t_i), ht_i_mem⟩, mul_sub_one_mul_geomSum _ _ (by omega),
        ← hszC ⟨(i, t_i), ht_i_mem⟩]
    rw [← hstripe_val, heq_i] at h2
    have hpos : 1 ≤ colSize M t_i :=
      le_trans (by omega : 1 ≤ q) (le_colSize_of_isAPrimitive hM.1 hprim t_i)
    omega
  have hR_eq : R_C ⟨(i, t_i), ht_i_mem⟩ = rStripe M s i := by
    have heqR : R_C ⟨(i, t_i), ht_i_mem⟩ = colSupp M t_i := (hLC ⟨(i, t_i), ht_i_mem⟩).2.symm
    apply Finset.eq_of_subset_of_card_le
    · rw [heqR]; exact (Finset.mem_filter.mp ht_i_mem).2.1
    · rw [heqR, hRstripe_card i, ← colSize_def, hsz_k]
  exact ⟨t_i, ht_i_mem, hsz_k, lC ⟨(i, t_i), ht_i_mem⟩, R_C ⟨(i, t_i), ht_i_mem⟩,
    C_C ⟨(i, t_i), ht_i_mem⟩, hlC ⟨(i, t_i), ht_i_mem⟩,
    hsz_k ▸ hszC ⟨(i, t_i), ht_i_mem⟩, hR_eq, hTC ⟨(i, t_i), ht_i_mem⟩,
    hLC ⟨(i, t_i), ht_i_mem⟩⟩

private lemma nonExpandableRowEquiv_pair_eq {q r n l₀ : ℕ} (M : StarMatrix q r n) (s : Fin n)
    (eRi : ∀ i : Fin q, rStripe M s i ≃ Fin (q ^ l₀))
    {r' : Fin r} {i : Fin q} (hval : (M r' s).isSome) (hi : M r' s = some i) :
    ((⟨(M r' s).get hval, eRi ((M r' s).get hval)
        ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Option.some_get hval).symm⟩⟩⟩ :
        Fin q × Fin (q ^ l₀))) =
      (i, eRi i ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩) := by
  have hget : (M r' s).get hval = i := Option.some.inj ((Option.some_get hval).trans hi)
  have h1 : ∀ (a b : Fin q) (h : a = b) (ha : M r' s = some a) (hb : M r' s = some b),
      HEq (eRi a ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩)
        (eRi b ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩) := by
    rintro a b rfl ha hb; exact HEq.rfl
  exact Prod.ext hget (eq_of_heq (h1 ((M r' s).get hval) i hget
    (Option.some_get hval).symm hi))

private noncomputable def nonExpandableRowEquiv {q r n l₀ : ℕ} (M : StarMatrix q r n) (s : Fin n)
    (eRi : ∀ i : Fin q, rStripe M s i ≃ Fin (q ^ l₀)) :
    (colSupp M s) ≃ Fin (q ^ (l₀ + 1)) :=
  { toFun := fun r' ↦
      if hval : (M r'.1 s).isSome then
        let i := (M r'.1 s).get hval
        fractalRowEquiv q l₀ (i, eRi i ⟨r'.1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Option.some_get hval).symm⟩⟩)
      else
        Fin.elim0 (by
          have hr' := r'.2; rw [mem_colSupp_iff] at hr'; exact absurd hr' hval)
    invFun := fun idx ↦
      let p := (fractalRowEquiv q l₀).symm idx
      let r' := (eRi p.1).symm p.2
      ⟨r'.1, mem_colSupp_iff.mpr (by have hr' := (Finset.mem_filter.mp r'.2).2; simp [hr'])⟩
    left_inv := fun ⟨r', hr'⟩ ↦ by
      cases hi : M r' s with
      | none => exfalso; rw [mem_colSupp_iff, hi] at hr'; simp at hr'
      | some i =>
        dsimp only
        have hval : (M r' s).isSome := by simp [hi]
        rw [dite_eq_left hval, nonExpandableRowEquiv_pair_eq M s eRi hval hi,
          Equiv.symm_apply_apply]
        apply Subtype.ext
        change ((eRi i).symm (eRi i ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)).1 = r'
        rw [(eRi i).symm_apply_apply]
    right_inv := fun idx ↦ by
      dsimp only
      set p := (fractalRowEquiv q l₀).symm idx
      set r' := (eRi p.1).symm p.2
      have hr'val : M r'.1 s = some p.1 := (Finset.mem_filter.mp r'.2).2
      have hval : (M r'.1 s).isSome := by simp [hr'val]
      rw [dite_eq_left hval, nonExpandableRowEquiv_pair_eq M s eRi hval hr'val]
      have hr'eq : (⟨r'.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'val⟩⟩ :
          rStripe M s p.1) = r' := by ext; rfl
      rw [hr'eq, (eRi p.1).apply_symm_apply, Prod.mk.eta,
        (fractalRowEquiv q l₀).apply_symm_apply] }

private lemma nonExpandableRowEquiv_apply {q r n l₀ : ℕ} (M : StarMatrix q r n) (s : Fin n)
    (eRi : ∀ i : Fin q, rStripe M s i ≃ Fin (q ^ l₀))
    {r' : Fin r} (hr' : r' ∈ colSupp M s) {i : Fin q} (hi : M r' s = some i) :
    nonExpandableRowEquiv M s eRi ⟨r', hr'⟩ = fractalRowEquiv q l₀
      (i, eRi i ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩) := by
  have hval : (M r' s).isSome := by simp [hi]
  dsimp only [nonExpandableRowEquiv, Equiv.coe_fn_mk]
  rw [dite_eq_left hval, nonExpandableRowEquiv_pair_eq M s eRi hval hi]

private lemma nonExpandable_assemble_transfractal {q r n : ℕ} (hq : 2 ≤ q)
    {M : StarMatrix q r n} (hprim : IsAPrimitiveMatrix M)
    (s : Fin n) (k : ℕ) (hs_card : colSize M s = q * k)
    (hRstripe_card : ∀ i : Fin q, (rStripe M s i).card = k)
    (hstripe_unique : ∀ i : Fin q, ∃ t_i ∈ maxInStripe M s i,
      colSize M t_i = k ∧
      ∃ (l_i : ℕ) (R_i : Finset (Fin r)) (C_i : Finset (Fin n)),
        1 ≤ l_i ∧ k = q ^ l_i ∧ R_i = rStripe M s i ∧
        IsTransfractal M R_i C_i ∧ IsLeadingCol M R_i C_i t_i) :
    ∃ l : ℕ, 1 ≤ l ∧ colSize M s = q ^ l ∧
      ∃ (R : Finset (Fin r)) (C : Finset (Fin n)),
        IsTransfractal M R C ∧ IsLeadingCol M R C s := by
  classical
  choose t_s ht_s hsz_s l_s R_s C_s hl_s hk_pow_s hR_s hT_s hL_s using hstripe_unique
  let i₀ : Fin q := ⟨0, by omega⟩
  let l₀ : ℕ := l_s i₀
  have hl₀ : 1 ≤ l₀ := hl_s i₀
  have hk_pow : k = q ^ l₀ := hk_pow_s i₀
  have hC_disj : ((Finset.univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint C_s := by
    intro i₁ _ i₂ _ hne_i
    change Disjoint (C_s i₁) (C_s i₂)
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    obtain ⟨r₀, hr₀⟩ := hprim j
    have hr₁ : r₀ ∈ rStripe M s i₁ := hR_s i₁ ▸ (hT_s i₁).1 j hj₁ hr₀
    have hr₂ : r₀ ∈ rStripe M s i₂ := hR_s i₂ ▸ (hT_s i₂).1 j hj₂ hr₀
    rw [Finset.mem_filter] at hr₁ hr₂
    exact hne_i (Option.some.inj (hr₁.2.symm.trans hr₂.2))
  have hs_not_C : ∀ i : Fin q, s ∉ C_s i := fun i hsC ↦ by
    have hk_pos : 1 ≤ k := hk_pow ▸ Nat.one_le_pow _ _ (by omega)
    have hle := Finset.card_le_card ((hT_s i).1 s hsC)
    rw [hR_s i, hRstripe_card i, ← colSize_def, hs_card] at hle
    nlinarith
  let R := colSupp M s
  let C := insert s ((Finset.univ : Finset (Fin q)).biUnion C_s)
  have hC_sub : ∀ j ∈ C, colSupp M j ⊆ R := fun j hj ↦ by
    rw [Finset.mem_insert, Finset.mem_biUnion] at hj
    rcases hj with rfl | ⟨i, _, hjCi⟩
    · exact Finset.Subset.rfl
    · intro r' hr'
      have hr'i : r' ∈ rStripe M s i := hR_s i ▸ (hT_s i).1 j hjCi hr'
      rw [Finset.mem_filter] at hr'i
      exact mem_colSupp_iff.mpr (by simp [hr'i.2])
  have heRC_each : ∀ i : Fin q,
      ∃ (eRi : rStripe M s i ≃ Fin (q ^ l₀)) (eCi : C_s i ≃ Fin (geomSum q l₀)),
        ∀ (r' : rStripe M s i) (j : C_s i),
          M r'.1 j.1 = fractalMatrix q l₀ (eRi r') (eCi j) := fun i ↦ by
    rcases hT_s i with ⟨_, m_i, eRi, eCi, hEqi⟩
    have hm_i : m_i = l₀ := Nat.pow_right_injective hq <| by
      have h1 : (R_s i).card = q ^ m_i := by simpa using Fintype.card_congr eRi
      have h2 : (R_s i).card = q ^ l₀ := by rw [hR_s i, hRstripe_card i, hk_pow]
      exact h1.symm.trans h2
    subst hm_i
    let convR : rStripe M s i ≃ R_s i :=
      { toFun := fun x ↦ ⟨x.1, (hR_s i).symm ▸ x.2⟩
        invFun := fun x ↦ ⟨x.1, (hR_s i) ▸ x.2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact ⟨convR.trans eRi, eCi, fun r' j ↦ hEqi ⟨r'.1, (hR_s i).symm ▸ r'.2⟩ j⟩
  choose eRi eCi hEqi using heRC_each
  let eR : R ≃ Fin (q ^ (l₀ + 1)) := nonExpandableRowEquiv M s eRi
  have hC_mem_unique : ∀ j ∈ C, j = s ∨ ∃ i : Fin q, j ∈ C_s i := fun j hj ↦ by
    rw [Finset.mem_insert, Finset.mem_biUnion] at hj
    rcases hj with rfl | ⟨i, _, hj⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i, hj⟩
  let toColSum : C → Unit ⊕ (Fin q × Fin (geomSum q l₀)) := fun j ↦
    if hj : j.1 = s then Sum.inl ()
    else
      let hex : ∃ i : Fin q, j.1 ∈ C_s i :=
        (hC_mem_unique j.1 j.2).elim (fun h1 ↦ absurd h1 hj) id
      Sum.inr (Classical.choose hex, eCi (Classical.choose hex) ⟨j.1, Classical.choose_spec hex⟩)
  let invColSum : Unit ⊕ (Fin q × Fin (geomSum q l₀)) → C := fun
    | Sum.inl _ => ⟨s, Finset.mem_insert_self _ _⟩
    | Sum.inr (i, k') => ⟨((eCi i).symm k').1,
        Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ _, ((eCi i).symm k').2⟩)⟩
  have htoColSum_inr : ∀ (j : C) (i : Fin q) (hjC : j.1 ∈ C_s i),
      toColSum j = Sum.inr (i, eCi i ⟨j.1, hjC⟩) := fun j i hjC ↦ by
    have hne : j.1 ≠ s := fun heq ↦ hs_not_C i (heq ▸ hjC)
    dsimp only [toColSum]
    rw [dite_eq_right hne]
    have hex_eq : Classical.choose (show ∃ x : Fin q, j.1 ∈ C_s x from
        (hC_mem_unique j.1 j.2).elim (fun h1 ↦ absurd h1 hne) id) = i := by
      generalize_proofs hex
      by_contra hne_i
      exact Finset.disjoint_left.mp
        (hC_disj (Finset.mem_univ _) (Finset.mem_univ _) hne_i) (Classical.choose_spec hex) hjC
    generalize_proofs hex
    congr 1
    refine Prod.ext hex_eq ?_
    have h1 : ∀ (a b : Fin q) (h : a = b) (ha : j.1 ∈ C_s a) (hb : j.1 ∈ C_s b),
        HEq (eCi a ⟨j.1, ha⟩) (eCi b ⟨j.1, hb⟩) := by rintro a b rfl ha hb; exact HEq.rfl
    exact eq_of_heq (h1 (Classical.choose hex) i hex_eq (Classical.choose_spec hex) hjC)
  let eCSum : C ≃ Unit ⊕ (Fin q × Fin (geomSum q l₀)) :=
    { toFun := toColSum
      invFun := invColSum
      left_inv := fun ⟨j, hj⟩ ↦ by
        rcases hC_mem_unique j hj with rfl | ⟨i, hiC⟩
        · dsimp only [toColSum, invColSum]; simp
        · rw [htoColSum_inr ⟨j, hj⟩ i hiC]
          dsimp only [invColSum]
          apply Subtype.ext
          change ((eCi i).symm (eCi i ⟨j, hiC⟩)).1 = j
          rw [(eCi i).symm_apply_apply]
      right_inv := fun x ↦ by
        cases x with
        | inl u => have hu : u = () := Subsingleton.elim u (); subst hu; simp [toColSum, invColSum]
        | inr p =>
          rcases p with ⟨i, k'⟩
          dsimp only [invColSum]
          rw [htoColSum_inr _ i ((eCi i).symm k').2]
          simp }
  let eC : C ≃ Fin (geomSum q (l₀ + 1)) := eCSum.trans (fractalColEquiv q l₀)
  have hEq_final : ∀ (r' : R) (j : C),
      M r'.1 j.1 = fractalMatrix q (l₀ + 1) (eR r') (eC j) := fun r' j ↦ by
    have hcol_eq : ∀ x, eCSum j = x → eC j = fractalColEquiv q l₀ x := fun x hx ↦ by
      dsimp only [eC, Equiv.trans_apply]; rw [hx]
    rcases hrow_val : M r'.1 s with _ | a
    · exfalso; have hr' := r'.2; rw [mem_colSupp_iff, hrow_val] at hr'; simp at hr'
    · have heR_eq : eR r' = fractalRowEquiv q l₀
          (a, eRi a ⟨r'.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrow_val⟩⟩) :=
        nonExpandableRowEquiv_apply M s eRi r'.2 hrow_val
      by_cases hjs : j.1 = s
      · have hjSum : eCSum j = Sum.inl () := by
          dsimp only [eCSum, Equiv.coe_fn_mk, toColSum]; simp [hjs]
        rw [hjs, hrow_val, hcol_eq _ hjSum, heR_eq, fractalMatrix_succ_inl]
      · obtain ⟨b, hjb⟩ := (hC_mem_unique j.1 j.2).elim (fun h1 ↦ absurd h1 hjs) id
        rw [hcol_eq _ (htoColSum_inr j b hjb), heR_eq, fractalMatrix_succ_inr]
        by_cases hba : b = a
        · subst hba; simp only [↓reduceIte]
          exact hEqi b ⟨r'.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrow_val⟩⟩ ⟨j.1, hjb⟩
        · simp only [hba, ↓reduceIte]
          by_contra hnot_none
          have hsome : r'.1 ∈ colSupp M j.1 :=
            mem_colSupp_iff.mpr (Option.isSome_iff_ne_none.mpr hnot_none)
          have hr'b : r'.1 ∈ rStripe M s b := hR_s b ▸ (hT_s b).1 j.1 hjb hsome
          rw [Finset.mem_filter, hrow_val] at hr'b
          exact hba (Option.some.inj hr'b.2.symm)
  refine ⟨l₀ + 1, by omega, by simpa [hk_pow, pow_succ'] using hs_card,
    R, C, ⟨hC_sub, l₀ + 1, eR, eC, hEq_final⟩, Finset.mem_insert_self _ _, rfl⟩

private lemma nonExpandable_col_leadingCol_aux {q r n m : ℕ} (hq : 2 ≤ q)
    {M : StarMatrix q r n} (hM : IsEquidimPartitionMatrix M m)
    (hne : IsNonExpandable M hM) :
    ∀ k : ℕ, ∀ s : Fin n, colSize M s = q * k →
      ∃ l : ℕ, 1 ≤ l ∧ colSize M s = q ^ l ∧
        ∃ (R : Finset (Fin r)) (C : Finset (Fin n)),
          IsTransfractal M R C ∧ IsLeadingCol M R C s := by
  have hprim : IsAPrimitiveMatrix M := hne.1
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s hs_card
    have hs_ge_q : q ≤ colSize M s := le_colSize_of_isAPrimitive hM.1 hprim s
    have hk_pos : 1 ≤ k := by nlinarith
    by_cases hk1 : k = 1
    · subst hk1
      exact nonExpandable_col_leadingCol_base hq hM s hs_card
    · have hk2 : 2 ≤ k := by omega
      have hRstripe_card : ∀ i : Fin q, (rStripe M s i).card = k := fun i ↦ by
        have h1 := colSize_eq_mul_card_eq_some hM s i
        rw [hs_card] at h1
        exact Nat.mul_left_cancel (by omega : 0 < q) h1.symm
      have hstripe_unique :=
        nonExpandable_stripe_unique hq hM hne s k hk2 hs_card hRstripe_card ih
      exact nonExpandable_assemble_transfractal hq hprim s k hs_card hRstripe_card hstripe_unique

/-- If `M` is a non-expandable equidimension codimension-`m` partition matrix over
$\mathbf{Z}_q^n$ ($q \ge 2$), then every column `s : Fin n` of `M` has size `colSize M s = q ^ l`
for some `l ≥ 1` and is the leading column of some transfractal submatrix `(R, C)` of `M`. -/
theorem nonExpandable_col_leadingCol {q r n m : ℕ} (hq : 2 ≤ q)
    {M : StarMatrix q r n} (hM : IsEquidimPartitionMatrix M m)
    (hne : IsNonExpandable M hM) (s : Fin n) :
    ∃ l : ℕ, 1 ≤ l ∧ colSize M s = q ^ l ∧
      ∃ (R : Finset (Fin r)) (C : Finset (Fin n)),
        IsTransfractal M R C ∧ IsLeadingCol M R C s := by
  obtain ⟨k, hk⟩ := dvd_colSize hM s
  exact nonExpandable_col_leadingCol_aux hq hM hne k s hk

/-- Every non-expandable equidimension codimension-`m` partition matrix `M` ($q \ge 2$) is a
fractal star matrix. -/
theorem nonExpandable_isFractal {q r n m : ℕ} (hq : 2 ≤ q)
    {M : StarMatrix q r n} (hM : IsEquidimPartitionMatrix M m)
    (hne : IsNonExpandable M hM) :
    IsFractalMatrix M := by
  classical
  have hprim : IsAPrimitiveMatrix M := hne.1
  by_cases hn : n = 0
  · subst hn
    have hm : m = 0 := by have := hM.le_dim (by omega); omega
    subst hm
    have hr : r = q ^ 0 := hM.rows_eq_pow (by omega)
    refine ⟨0, finCongr hr, finCongr (geomSum_zero q).symm, fun i j ↦ Fin.elim0 j⟩
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have hm' : m = 0 := by omega
      subst hm'
      obtain ⟨i, a, ha⟩ := hprim.exists_some ⟨0, hn_pos⟩
      have hfix : fixedCount (M i) = 0 := hM.2 i
      have hpos : 0 < fixedCount (M i) := Finset.card_pos.mpr
        ⟨⟨0, hn_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ha]⟩⟩
      omega
    let S_all : Finset (Fin n) := Finset.univ
    have hSne : S_all.Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
    obtain ⟨t₁, _, ht₁_max⟩ := S_all.exists_max_image (fun j ↦ (colSupp M j).card) hSne
    have hmax_all_ins : ∀ j : Fin n, IsInsertedInto M j t₁ := by
      intro j
      by_contra hnot
      let U : Finset (Fin n) := Finset.univ.filter fun t : Fin n ↦ ¬ IsInsertedInto M t t₁
      have hUne : U.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩⟩
      obtain ⟨t₂, ht₂U, _⟩ := U.exists_max_image (fun t ↦ (colSupp M t).card) hUne
      have ht₂_not : ¬ IsInsertedInto M t₂ t₁ := (Finset.mem_filter.mp ht₂U).2
      obtain ⟨_, _, _, R₁, C₁, hT₁, ht₁L⟩ := nonExpandable_col_leadingCol hq hM hne t₁
      obtain ⟨_, _, _, R₂, C₂, hT₂, ht₂L⟩ := nonExpandable_col_leadingCol hq hM hne t₂
      have ht₂C₁ : t₂ ∉ C₁ := fun hmem ↦ by
        have hsub : colSupp M t₂ ⊆ colSupp M t₁ := ht₁L.2 ▸ hT₁.1 t₂ hmem
        exact ht₂_not hsub
      have hdisj : Disjoint (colSupp M t₁) (colSupp M t₂) := by
        rcases disjoint_or_inserted_and_eq_of_transfractal hq hM hT₁ ht₁L.1 ht₂C₁ with
          hd | ⟨hins, _⟩
        · exact hd
        · exfalso
          have hcard := ht₁_max t₂ (Finset.mem_univ _)
          have heq := Finset.eq_of_subset_of_card_le hins hcard
          exact ht₂_not (by rw [isInsertedInto_iff, heq])
      obtain ⟨r₁, hr₁⟩ := hprim t₁
      obtain ⟨r₂, hr₂⟩ := hprim t₂
      have hne_r : r₁ ≠ r₂ := fun heq ↦
        Finset.disjoint_left.mp hdisj hr₁ (heq ▸ hr₂)
      obtain ⟨s, a₁, a₂, hs₁, hs₂, _⟩ := exists_ne_some_of_ne_row (by omega) hM.1 hne_r
      have hsC₁ : s ∉ C₁ := fun hmem ↦ by
        have hr₂R₁ : r₂ ∈ R₁ := hT₁.1 s hmem (mem_colSupp_iff.mpr (by simp [hs₂]))
        exact Finset.disjoint_left.mp hdisj (ht₁L.2 ▸ hr₂R₁) hr₂
      have hsC₂ : s ∉ C₂ := fun hmem ↦ by
        have hr₁R₂ : r₁ ∈ R₂ := hT₂.1 s hmem (mem_colSupp_iff.mpr (by simp [hs₁]))
        exact Finset.disjoint_left.mp hdisj hr₁ (ht₂L.2 ▸ hr₁R₂)
      have hins₁ : IsInsertedInto M t₁ s := by
        rcases disjoint_or_inserted_and_eq_of_transfractal hq hM hT₁ ht₁L.1 hsC₁ with
          hd | ⟨hins, _⟩
        · exfalso
          exact Finset.disjoint_left.mp hd hr₁ (mem_colSupp_iff.mpr (by simp [hs₁]))
        · exact hins
      have hins₂ : IsInsertedInto M t₂ s := by
        rcases disjoint_or_inserted_and_eq_of_transfractal hq hM hT₂ ht₂L.1 hsC₂ with
          hd | ⟨hins, _⟩
        · exfalso
          exact Finset.disjoint_left.mp hd hr₂ (mem_colSupp_iff.mpr (by simp [hs₂]))
        · exact hins
      have hcard_s : (colSupp M s).card ≤ (colSupp M t₁).card := ht₁_max s (Finset.mem_univ _)
      have heq_st1 : colSupp M s = colSupp M t₁ :=
        (Finset.eq_of_subset_of_card_le hins₁ hcard_s).symm
      exact ht₂_not (hins₂.trans (by rw [isInsertedInto_iff, heq_st1]))
    have hall_t₁ : colSupp M t₁ = Finset.univ := by
      ext i
      simp only [Finset.mem_univ, iff_true]
      have hfix : fixedCount (M i) = m := hM.2 i
      have hpos : 0 < fixedCount (M i) := by omega
      rw [fixedCount_def, Finset.card_pos] at hpos
      rcases hpos with ⟨j, hj⟩
      rw [Finset.mem_filter] at hj
      exact hmax_all_ins j (mem_colSupp_iff.mpr hj.2)
    obtain ⟨_, _, _, R₁, C₁, hT₁, ht₁L⟩ := nonExpandable_col_leadingCol hq hM hne t₁
    have hR₁_univ : R₁ = Finset.univ := ht₁L.2.symm.trans hall_t₁
    have hC₁_univ : C₁ = Finset.univ := by
      ext j
      simp only [Finset.mem_univ, iff_true]
      exact mem_transfractal_of_supp_subset hq hM hprim hT₁ (hR₁_univ ▸ Finset.subset_univ _)
    rcases hT₁ with ⟨_, m', eR₁, eC₁, hEq₁⟩
    let eR : Fin r ≃ Fin (q ^ m') :=
      (Equiv.subtypeUnivEquiv (fun x ↦ hR₁_univ ▸ Finset.mem_univ x)).symm.trans eR₁
    let eC : Fin n ≃ Fin (geomSum q m') :=
      (Equiv.subtypeUnivEquiv (fun j ↦ hC₁_univ ▸ Finset.mem_univ j)).symm.trans eC₁
    exact ⟨m', eR, eC, fun i j ↦ hEq₁ ⟨i, hR₁_univ ▸ Finset.mem_univ i⟩
      ⟨j, hC₁_univ ▸ Finset.mem_univ j⟩⟩

private lemma bangKeepCard_le_nCoord {q r n m : ℕ} (hq : 2 ≤ q)
    {M : StarMatrix q r n} (hM : IsEquidimPartitionMatrix M m) (i : Fin n) (a : Fin q) :
    bangKeepCard M hM i a ≤ nCoord q m := by
  by_contra hlt
  push Not at hlt
  have hz := cCoordStar_eq_zero_of_nCoord_lt' hq hlt
  have hp : 0 < cCoordStar q (bangKeepCard M hM i a) m := by
    classical
    rw [cCoordStar_def, Finset.card_pos]
    let M' := bangMatrix M hM i a
    have hM' := bangMatrix_isEquidimPartitionMatrix (by omega) hM i a
    have hprim' := bangMatrix_isAPrimitiveMatrix hM i a
    exact ⟨rowSet M', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hM'.isSubcubePartition_rowSet,
      (isAPrimitiveMatrix_iff_isAPrimitivePartition_rowSet hq M').mp hprim'⟩⟩
  omega

/-- Exact value of the threshold dimension: $N_q^{\mathrm{coord}}(m) = \mathrm{geomSum}\ q\ m$
for $q \ge 2$ and $m \ge 0$. -/
theorem nCoord_eq_geomSum {q m : ℕ} (hq : 2 ≤ q) : nCoord q m = geomSum q m := by
  apply le_antisymm _ (geomSum_le_nCoord hq)
  have hpos := cCoordStar_nCoord_pos (q := q) (m := m) hq
  classical
  rw [cCoordStar_def, Finset.card_pos] at hpos
  rcases hpos with ⟨P, hP⟩
  rw [Finset.mem_filter] at hP
  obtain ⟨M, hM, hprim, _⟩ :=
    exists_aprimitive_starMatrix_of_isSubcubePartition hq hP.2.1 hP.2.2
  have hne : IsNonExpandable M hM :=
    ⟨hprim, fun i a ↦ bangKeepCard_le_nCoord hq hM i a⟩
  obtain ⟨m', eR, eC, _⟩ := nonExpandable_isFractal hq hM hne
  have hm_eq : m = m' := by
    have h1 : q ^ m = q ^ m' := by simpa using Fintype.card_congr eR
    exact Nat.pow_right_injective hq h1
  have hcard : nCoord q m = geomSum q m' := by simpa using Fintype.card_congr eC
  rw [hcard, hm_eq]

/-- Every fractal star matrix over $\mathbf{Z}_q$ ($q \ge 2$) is non-expandable. -/
theorem isFractal_isNonExpandable {q r n m : ℕ} (hq : 2 ≤ q)
    {M : StarMatrix q r n} (hM : IsEquidimPartitionMatrix M m)
    (hfrac : IsFractalMatrix M) :
    IsNonExpandable M hM := by
  refine ⟨hfrac.isAPrimitiveMatrix (by omega), fun i a ↦ ?_⟩
  rcases hfrac.isEquidimPartitionMatrix with ⟨m', hr', hn', _⟩
  have hm_eq : m = m' := by
    have h1 := hM.rows_eq_pow (by omega)
    rw [hr'] at h1
    exact Nat.pow_right_injective hq h1.symm
  calc
    bangKeepCard M hM i a ≤ nCoord q m := bangKeepCard_le_nCoord hq hM i a
    _ = geomSum q m := nCoord_eq_geomSum hq
    _ = geomSum q m' := congrArg (geomSum q) hm_eq
    _ = n := hn'.symm

end NonExpandable

/-! ### Section 7: Exact Thresholds and Main Asymptotic Theorem -/

section MainTheorems

/-- Every A-primitive equidimension codimension-`m` subcube partition on `(q^m - 1)/(q - 1)`
coordinates ($q \ge 2$) is defined by a fractal star matrix. -/
theorem isFractal_of_aprimitive_on_geomSum {q m : ℕ} (hq : 2 ≤ q)
    {P : Finset (Finset (Fin (geomSum q m) → Fin q))}
    (hP : IsSubcubePartition q (geomSum q m) m P) (hprim : IsAPrimitivePartition P) :
    ∃ M : StarMatrix q (q ^ m) (geomSum q m), IsFractalMatrix M ∧ rowSet M = P := by
  obtain ⟨M, hM, hprimM, hrow⟩ := exists_aprimitive_starMatrix_of_isSubcubePartition hq hP hprim
  have hne : IsNonExpandable M hM := ⟨hprimM, fun i a ↦ by
    have h1 := bangKeepCard_le_nCoord hq hM i a
    rwa [nCoord_eq_geomSum hq] at h1⟩
  exact ⟨M, nonExpandable_isFractal hq hM hne, hrow⟩

/-- Exact values of the threshold dimension and extremal partition count for $q \ge 2$ and
$m \ge 0$:
$$N_q^{\mathrm{coord}}(m) = \frac{q^m - 1}{q - 1}, \qquad
  c_q^{\mathrm{coord}*}\!\left(\frac{q^m - 1}{q - 1}, m\right) =
    \left(\frac{q^m - 1}{q - 1}\right)!.$$ -/
theorem tight_values {q m : ℕ} (hq : 2 ≤ q) :
    nCoord q m = (q ^ m - 1) / (q - 1) ∧
    cCoordStar q ((q ^ m - 1) / (q - 1)) m = Nat.factorial ((q ^ m - 1) / (q - 1)) := by
  have hn_eq : nCoord q m = geomSum q m := nCoord_eq_geomSum hq
  have hdiv : (q ^ m - 1) / (q - 1) = geomSum q m := (geomSum_eq_div (m := m) hq).symm
  rw [hdiv]
  refine ⟨hn_eq, ?_⟩
  classical
  have hset : (Finset.univ.filter fun P : Finset (Finset (Fin (geomSum q m) → Fin q)) ↦
      IsSubcubePartition q (geomSum q m) m P ∧ IsAPrimitivePartition P) =
      Finset.univ.filter fun P : Finset (Finset (Fin (geomSum q m) → Fin q)) ↦
        ∃ M : StarMatrix q (q ^ m) (geomSum q m), IsFractalMatrix M ∧ rowSet M = P := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hP, hprim⟩
      exact isFractal_of_aprimitive_on_geomSum hq hP hprim
    · rintro ⟨M, hfrac, rfl⟩
      rcases hfrac.isEquidimPartitionMatrix with ⟨m', hr', _, hM'⟩
      have hm_eq : m' = m := (Nat.pow_right_injective hq (by simpa using hr')).symm
      subst hm_eq
      exact ⟨hM'.isSubcubePartition_rowSet,
        (isAPrimitiveMatrix_iff_isAPrimitivePartition_rowSet hq M).mp
          (hfrac.isAPrimitiveMatrix (by omega))⟩
  rw [cCoordStar_def, hset]
  exact number_of_different_partitions_for_fractal hq m

/-- Main asymptotic theorem: for fixed integers $q \ge 2$ and $m \ge 0$ (in particular positive
integers $m \ge 1$), as $n \to \infty$,
$$c_q^{\mathrm{coord}}(n, m) \sim n^{\frac{q^m - 1}{q - 1}}.$$ -/
theorem th_asymp {q m : ℕ} (hq : 2 ≤ q) :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ ↦ (cCoord q n m : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ ((q ^ m - 1) / (q - 1))) := by
  have hgen := cCoord_isEquivalent (m := m) hq
  obtain ⟨hn_eq, hc_eq⟩ := tight_values (q := q) (m := m) hq
  rw [hn_eq, hc_eq] at hgen
  have hne : (Nat.factorial ((q ^ m - 1) / (q - 1)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  refine hgen.trans_eventuallyEq (Filter.Eventually.of_forall fun n ↦ ?_)
  change (Nat.factorial ((q ^ m - 1) / (q - 1)) : ℝ) /
      (Nat.factorial ((q ^ m - 1) / (q - 1)) : ℝ) * (n : ℝ) ^ ((q ^ m - 1) / (q - 1)) =
    (n : ℝ) ^ ((q ^ m - 1) / (q - 1))
  rw [div_self hne, one_mul]

end MainTheorems

end Papers.arxiv_2411_04479
