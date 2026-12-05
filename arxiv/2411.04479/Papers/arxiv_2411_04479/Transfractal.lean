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

public import Papers.arxiv_2411_04479.Fractal
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith

/-!
# Transfractals, Leading Columns, and External Row Uniformity

This module continues Section 4 of Yuriy Tarannikov's preprint `arXiv:2411.04479`, formalizing
transfractal submatrices, leading columns, the recursive cover by the leading rod and smaller
sub-transfractals, and the external row uniformity theorem (Lemma 4) with its column-insertion
corollary (Corollary 1):

1. **Transfractals (`IsTransfractal`, `IsLeadingCol`)**: submatrices $(R, C)$ whose external
   entries in columns $C$ are all `*` and whose restriction is fractal, unique leading column
   for $C \neq \emptyset$, decomposition into the leading rod and $q$ disjoint smaller
   transfractals, and the fact that every column of a fractal is a leading column of some
   transfractal.
2. **External row uniformity & column insertion**: any two rows of a transfractal in an
   equidimension partition matrix agree on all columns outside the transfractal
   (`rows_of_transfractal`); consequently, every transfractal column and external column either
   have disjoint supports or the transfractal column is inserted into the external column with
   constant value along its support (`disjoint_or_inserted_and_eq_of_transfractal`).

## Main declarations

- `Papers.arxiv_2411_04479.IsTransfractal`, `Papers.arxiv_2411_04479.IsLeadingCol`,
  `Papers.arxiv_2411_04479.existsUnique_isLeadingCol`,
  `Papers.arxiv_2411_04479.transfractal_cover_by_leadingCol_and_subtransfractals`,
  `Papers.arxiv_2411_04479.exists_isTransfractal_isLeadingCol`.
- `Papers.arxiv_2411_04479.rows_of_transfractal`,
  `Papers.arxiv_2411_04479.disjoint_or_inserted_and_eq_of_transfractal`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.04479`, Section 4):
- Transfractals, leading column, Observations 2–3: `IsTransfractal`, `IsLeadingCol`,
  `existsUnique_isLeadingCol`, `transfractal_cover_by_leadingCol_and_subtransfractals`,
  `exists_isTransfractal_isLeadingCol`.
- Lemma 4 & Corollary 1: `rows_of_transfractal`, `disjoint_or_inserted_and_eq_of_transfractal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_04479

/-! ### Transfractals, Leading Columns, and Rods (Observations 2 & 3) -/

section Transfractals

/-- A submatrix `(R, C)` of a star matrix `M` is a *transfractal* if:
1. every column `j ∈ C` has only `*` (`none`) outside `R` (`colSupp M j ⊆ R`), and
2. the submatrix `M|_R,C` is a fractal matrix of order `m` for some `m` (up to bijections
   `R ≃ Fin (q ^ m)` and `C ≃ Fin (geomSum q m)`). -/
def IsTransfractal {q r n : ℕ} (M : StarMatrix q r n) (R : Finset (Fin r))
    (C : Finset (Fin n)) : Prop :=
  (∀ j ∈ C, colSupp M j ⊆ R) ∧
  ∃ m : ℕ, ∃ (eR : R ≃ Fin (q ^ m)) (eC : C ≃ Fin (geomSum q m)),
    ∀ (i : R) (j : C), M i.1 j.1 = fractalMatrix q m (eR i) (eC j)

lemma isTransfractal_def {q r n : ℕ} (M : StarMatrix q r n) (R : Finset (Fin r))
    (C : Finset (Fin n)) :
    IsTransfractal M R C =
      ((∀ j ∈ C, colSupp M j ⊆ R) ∧
      ∃ m : ℕ, ∃ (eR : R ≃ Fin (q ^ m)) (eC : C ≃ Fin (geomSum q m)),
        ∀ (i : R) (j : C), M i.1 j.1 = fractalMatrix q m (eR i) (eC j)) := rfl

lemma isTransfractal_iff {q r n : ℕ} (M : StarMatrix q r n) (R : Finset (Fin r))
    (C : Finset (Fin n)) :
    IsTransfractal M R C ↔
      (∀ j ∈ C, colSupp M j ⊆ R) ∧
      ∃ m : ℕ, ∃ (eR : R ≃ Fin (q ^ m)) (eC : C ≃ Fin (geomSum q m)),
        ∀ (i : R) (j : C), M i.1 j.1 = fractalMatrix q m (eR i) (eC j) := Iff.rfl

lemma IsTransfractal.card_eq {q r n : ℕ} {M : StarMatrix q r n} {R : Finset (Fin r)}
    {C : Finset (Fin n)} (hT : IsTransfractal M R C) :
    ∃ m : ℕ, R.card = q ^ m ∧ C.card = geomSum q m := by
  rcases hT with ⟨_, m, eR, eC, _⟩
  exact ⟨m, by simpa using Fintype.card_congr eR, by simpa using Fintype.card_congr eC⟩

/-- Column `t` is a *leading column* of the transfractal `(R, C)` if `t ∈ C` and `colSupp M t = R`
(i.e. `colSize M t = R.card`). -/
def IsLeadingCol {q r n : ℕ} (M : StarMatrix q r n) (R : Finset (Fin r))
    (C : Finset (Fin n)) (t : Fin n) : Prop :=
  t ∈ C ∧ colSupp M t = R

lemma isLeadingCol_def {q r n : ℕ} (M : StarMatrix q r n) (R : Finset (Fin r))
    (C : Finset (Fin n)) (t : Fin n) :
    IsLeadingCol M R C t = (t ∈ C ∧ colSupp M t = R) := rfl

@[simp, grind =]
lemma isLeadingCol_iff {q r n : ℕ} (M : StarMatrix q r n) (R : Finset (Fin r))
    (C : Finset (Fin n)) (t : Fin n) :
    IsLeadingCol M R C t ↔ t ∈ C ∧ colSupp M t = R := Iff.rfl

/-- Every nonempty transfractal ($q \ge 2$, $C \neq \emptyset$, i.e. order $m \ge 1$) has a
unique leading column. -/
theorem existsUnique_isLeadingCol {q r n : ℕ} (hq : 2 ≤ q) {M : StarMatrix q r n}
    {R : Finset (Fin r)} {C : Finset (Fin n)} (hT : IsTransfractal M R C)
    (hC : C.Nonempty) : ∃! t : Fin n, IsLeadingCol M R C t := by
  rcases hT with ⟨hsub, m, eR, eC, hEq⟩
  have hm : 1 ≤ m := by
    by_contra hm0; have hm' : m = 0 := by omega
    have hcardC : C.card = 0 := by simpa [hm'] using Fintype.card_congr eC
    rw [Finset.card_eq_zero] at hcardC
    exact Finset.notMem_empty hC.choose (hcardC ▸ hC.choose_spec)
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', rfl⟩
  let col0 := fractalColEquiv q m' (Sum.inl ())
  let t : Fin n := (eC.symm col0).1
  have htC : t ∈ C := (eC.symm col0).2
  have hcol0 : colSupp M t = R := by
    ext i; rw [mem_colSupp_iff]
    refine ⟨fun hi ↦ hsub t htC (mem_colSupp_iff.mpr hi), fun hiR ↦ ?_⟩
    have hM := hEq ⟨i, hiR⟩ (eC.symm col0); change M i t = _ at hM
    rw [hM, Equiv.apply_symm_apply]
    rcases (fractalRowEquiv q m').surjective (eR ⟨i, hiR⟩) with ⟨⟨a, i'⟩, hri⟩
    rw [← hri, fractalMatrix_succ_inl]; simp
  refine ⟨t, ⟨htC, hcol0⟩, fun t' ⟨ht'C, ht'supp⟩ ↦ ?_⟩
  rcases (fractalColEquiv q m').surjective (eC ⟨t', ht'C⟩) with ⟨x, hx⟩
  cases x with
  | inl u =>
    have hu : u = () := Subsingleton.elim u (); subst hu
    exact congrArg Subtype.val (eC.eq_symm_apply.mpr hx.symm)
  | inr pC =>
    rcases pC with ⟨b, j'⟩; exfalso
    let b' : Fin q := ⟨(b.1 + 1) % q, Nat.mod_lt _ (by omega)⟩
    have hbb' : b ≠ b' := fun h ↦ by
      have := congrArg Fin.val h; simp only [b'] at this; have hb1 := b.isLt
      by_cases hlast : b.1 + 1 = q
      · rw [hlast, Nat.mod_self] at this; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    let iR := eR.symm (fractalRowEquiv q m' (b', ⟨0, pow_pos (by omega) m'⟩))
    have hi_supp : iR.1 ∈ colSupp M t' := ht'supp.symm ▸ iR.2
    rw [mem_colSupp_iff] at hi_supp
    have hM := hEq iR ⟨t', ht'C⟩; change M iR.1 t' = _ at hM
    rw [hM, Equiv.apply_symm_apply, ← hx, fractalMatrix_succ_inr_ne q m' hbb'] at hi_supp
    simp at hi_supp

/-- In a transfractal `(R, C)` of order `m + 1` with leading column `t`, `R` is
partitioned into `q` disjoint stripes `R_a = {r ∈ R | M r t = some a}` and `C \ {t}` is
partitioned into `q` pairwise disjoint column sets `C_a` such that each `(R_a, C_a)` is a
transfractal of order `m`, and every numerical entry of `M` in `R × C` lies either in the rod
of `t` or in one of the `q` sub-transfractals `(R_a, C_a)`. -/
theorem transfractal_cover_by_leadingCol_and_subtransfractals {q r n : ℕ}
    {M : StarMatrix q r n} {R : Finset (Fin r)} {C : Finset (Fin n)} {m : ℕ}
    (hsub : ∀ j ∈ C, colSupp M j ⊆ R)
    (eR : R ≃ Fin (q ^ (m + 1))) (eC : C ≃ Fin (geomSum q (m + 1)))
    (hEq : ∀ (i : R) (j : C), M i.1 j.1 = fractalMatrix q (m + 1) (eR i) (eC j)) :
    ∃ (t : Fin n) (R' : Fin q → Finset (Fin r)) (C' : Fin q → Finset (Fin n)),
      IsLeadingCol M R C t ∧ (∀ a, R' a = R.filter fun i ↦ M i t = some a) ∧
      ((Finset.univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint R' ∧
      (Finset.univ : Finset (Fin q)).biUnion R' = R ∧
      ((Finset.univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint C' ∧
      (Finset.univ : Finset (Fin q)).biUnion C' = C.erase t ∧
      (∀ a, IsTransfractal M (R' a) (C' a) ∧ (R' a).card = q ^ m ∧ (C' a).card = geomSum q m) ∧
      (∀ i ∈ R, ∀ j ∈ C, (M i j).isSome →
        j = t ∨ ∃ a : Fin q, i ∈ R' a ∧ j ∈ C' a) := by
  let col0 := fractalColEquiv q m (Sum.inl ())
  let t : Fin n := (eC.symm col0).1
  have htC : t ∈ C := (eC.symm col0).2
  have ht_lead : IsLeadingCol M R C t := by
    refine ⟨htC, ?_⟩; ext i; rw [mem_colSupp_iff]
    refine ⟨fun hi ↦ hsub t htC (mem_colSupp_iff.mpr hi), fun hiR ↦ ?_⟩
    have hM := hEq ⟨i, hiR⟩ (eC.symm col0); change M i t = _ at hM
    rw [hM, Equiv.apply_symm_apply]
    rcases (fractalRowEquiv q m).surjective (eR ⟨i, hiR⟩) with ⟨⟨a, i'⟩, ha⟩
    rw [← ha, fractalMatrix_succ_inl]; simp
  let R' : Fin q → Finset (Fin r) := fun a ↦ R.filter fun i ↦ M i t = some a
  let C' : Fin q → Finset (Fin n) := fun a ↦
    C.filter fun j ↦ ∃ j' : Fin (geomSum q m), ∀ hj : j ∈ C,
      eC ⟨j, hj⟩ = fractalColEquiv q m (Sum.inr (a, j'))
  have hMt : ∀ (i : R), M i.1 t = some ((fractalRowEquiv q m).symm (eR i)).1 := fun i ↦ by
    have hM := hEq i (eC.symm col0); change M i.1 t = _ at hM
    rw [hM, Equiv.apply_symm_apply]
    rcases (fractalRowEquiv q m).surjective (eR i) with ⟨⟨a, i'⟩, ha⟩; rw [← ha]; simp [col0]
  refine ⟨t, R', C', ht_lead, fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a₁ _ a₂ _ hne; simp only [Function.onFun, Finset.disjoint_left, R', Finset.mem_filter]
    intro i hi₁ hi₂; exact hne (Option.some.inj (hi₁.2.symm.trans hi₂.2))
  · ext i; simp only [R', Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨fun ⟨_, hi, _⟩ ↦ hi, fun hiR ↦ ⟨_, hiR, hMt ⟨i, hiR⟩⟩⟩
  · intro a₁ _ a₂ _ hne; simp only [Function.onFun, Finset.disjoint_left, C', Finset.mem_filter]
    intro j hj₁ hj₂; rcases hj₁.2 with ⟨j₁, hj₁'⟩; rcases hj₂.2 with ⟨j₂, hj₂'⟩
    have := (fractalColEquiv q m).injective ((hj₁' hj₁.1).symm.trans (hj₂' hj₂.1))
    simp only [Sum.inr.injEq, Prod.mk.injEq] at this; exact hne this.1
  · ext j; simp only [C', Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, Finset.mem_erase,
      true_and]
    constructor
    · rintro ⟨a, hjC, j', hj'⟩; refine ⟨fun hjt ↦ ?_, hjC⟩
      have h2 := congrArg eC (Subtype.ext hjt : (⟨j, hjC⟩ : C) = eC.symm col0)
      rw [Equiv.apply_symm_apply, hj' hjC] at h2
      have := (fractalColEquiv q m).injective h2; simp at this
    · rintro ⟨hjt, hjC⟩
      rcases (fractalColEquiv q m).surjective (eC ⟨j, hjC⟩) with ⟨x, hx⟩
      cases x with
      | inl u =>
        have hu : u = () := Subsingleton.elim u (); subst hu; exfalso; apply hjt
        exact congrArg Subtype.val (eC.eq_symm_apply.mpr hx.symm)
      | inr pC => rcases pC with ⟨a, j'⟩; exact ⟨a, hjC, j', fun _ ↦ hx.symm⟩
  · intro a
    let eRa : R' a ≃ Fin (q ^ m) :=
      { toFun := fun i ↦ ((fractalRowEquiv q m).symm (eR ⟨i.1, (Finset.mem_filter.mp i.2).1⟩)).2
        invFun := fun i' ↦ ⟨(eR.symm (fractalRowEquiv q m (a, i'))).1,
          Finset.mem_filter.mpr ⟨(eR.symm _).2, by
            rw [hMt, Equiv.apply_symm_apply, Equiv.symm_apply_apply]⟩⟩
        left_inv := fun ⟨i, hi⟩ ↦ by
          have hiR : i ∈ R := (Finset.mem_filter.mp hi).1
          have ha : ((fractalRowEquiv q m).symm (eR ⟨i, hiR⟩)).1 = a :=
            Option.some.inj ((hMt ⟨i, hiR⟩).symm.trans (Finset.mem_filter.mp hi).2)
          apply Subtype.ext; change (eR.symm (fractalRowEquiv q m (a,
            ((fractalRowEquiv q m).symm (eR ⟨i, hiR⟩)).2))).1 = i
          conv_lhs => rw [← ha, Prod.mk.eta, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
        right_inv := fun i' ↦ by simp }
    let toFunCa : C' a → Fin (geomSum q m) := fun j ↦
      Classical.choose (Finset.mem_filter.mp j.2).2
    let invFunCa : Fin (geomSum q m) → C' a := fun j' ↦
      ⟨(eC.symm (fractalColEquiv q m (Sum.inr (a, j')))).1,
        Finset.mem_filter.mpr ⟨(eC.symm _).2, j', fun _ ↦ Equiv.apply_symm_apply _ _⟩⟩
    let eCa : C' a ≃ Fin (geomSum q m) :=
      { toFun := toFunCa
        invFun := invFunCa
        left_inv := fun ⟨j, hj⟩ ↦ by
          have hjf := Finset.mem_filter.mp hj
          apply Subtype.ext
          change (eC.symm (fractalColEquiv q m (Sum.inr (a, Classical.choose hjf.2)))).1 = j
          have hsub : eC.symm (fractalColEquiv q m (Sum.inr (a, Classical.choose hjf.2))) =
              ⟨j, hjf.1⟩ := (eC.symm_apply_eq).mpr (Classical.choose_spec hjf.2 hjf.1).symm
          exact congrArg Subtype.val hsub
        right_inv := fun j' ↦ by
          have hmem := (invFunCa j').2
          have h2 := Classical.choose_spec (Finset.mem_filter.mp hmem).2
            (eC.symm (fractalColEquiv q m (Sum.inr (a, j')))).2
          have h1 : eC (eC.symm (fractalColEquiv q m (Sum.inr (a, j')))) =
              fractalColEquiv q m (Sum.inr (a, j')) := Equiv.apply_symm_apply _ _
          have h3 := (fractalColEquiv q m).injective (h1.symm.trans h2)
          simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at h3; exact h3.symm }
    have hRa_sub : ∀ j ∈ C' a, colSupp M j ⊆ R' a := fun j hj i hi ↦ by
      rw [Finset.mem_filter] at hj; rw [mem_colSupp_iff] at hi
      have hiR : i ∈ R := hsub j hj.1 (mem_colSupp_iff.mpr hi)
      rw [Finset.mem_filter]; refine ⟨hiR, ?_⟩
      rcases hj.2 with ⟨j', hj'⟩
      have hMij := hEq ⟨i, hiR⟩ ⟨j, hj.1⟩; change M i j = _ at hMij
      rw [hMij, hj' hj.1] at hi
      rcases (fractalRowEquiv q m).surjective (eR ⟨i, hiR⟩) with ⟨⟨b, i'⟩, hb⟩; rw [← hb] at hi
      by_cases hba : a = b
      · rw [hMt ⟨i, hiR⟩, ← hb, Equiv.symm_apply_apply, hba]
      · rw [fractalMatrix_succ_inr_ne q m hba] at hi; simp at hi
    have hTa : IsTransfractal M (R' a) (C' a) := ⟨hRa_sub, m, eRa, eCa, fun i j ↦ by
      have hiR : i.1 ∈ R := (Finset.mem_filter.mp i.2).1
      have hjC : j.1 ∈ C := (Finset.mem_filter.mp j.2).1
      have ha_row : ((fractalRowEquiv q m).symm (eR ⟨i.1, hiR⟩)).1 = a :=
        Option.some.inj ((hMt ⟨i.1, hiR⟩).symm.trans (Finset.mem_filter.mp i.2).2)
      have hj_col : eC ⟨j.1, hjC⟩ = fractalColEquiv q m (Sum.inr (a, eCa j)) :=
        Classical.choose_spec (Finset.mem_filter.mp j.2).2 hjC
      have hMij := hEq ⟨i.1, hiR⟩ ⟨j.1, hjC⟩; change M i.1 j.1 = _ at hMij
      rw [hMij, hj_col]
      have hRe : eR ⟨i.1, hiR⟩ = fractalRowEquiv q m (a, eRa i) := by
        have hcomp : (a, eRa i) = (fractalRowEquiv q m).symm (eR ⟨i.1, hiR⟩) :=
          Prod.ext ha_row.symm rfl
        rw [hcomp, Equiv.apply_symm_apply]
      rw [hRe, fractalMatrix_succ_inr_same]⟩
    refine ⟨hTa, by simpa using Fintype.card_congr eRa, by simpa using Fintype.card_congr eCa⟩
  · intro i hiR j hjC hsome
    by_cases hjt : j = t
    · left; exact hjt
    · right
      rcases (fractalColEquiv q m).surjective (eC ⟨j, hjC⟩) with ⟨x, hx⟩
      cases x with
      | inl u =>
        have hu : u = () := Subsingleton.elim u (); subst hu; exfalso; apply hjt
        exact congrArg Subtype.val (eC.eq_symm_apply.mpr hx.symm)
      | inr pC =>
        rcases pC with ⟨a, j'⟩
        have hMij := hEq ⟨i, hiR⟩ ⟨j, hjC⟩; change M i j = _ at hMij; rw [hMij, ← hx] at hsome
        rcases (fractalRowEquiv q m).surjective (eR ⟨i, hiR⟩) with ⟨⟨b, i'⟩, hb⟩
        rw [← hb] at hsome
        by_cases hab : a = b
        · refine ⟨a, Finset.mem_filter.mpr ⟨hiR, ?_⟩,
            Finset.mem_filter.mpr ⟨hjC, j', fun _ ↦ hx.symm⟩⟩
          rw [hMt ⟨i, hiR⟩, ← hb, Equiv.symm_apply_apply, hab]
        · rw [fractalMatrix_succ_inr_ne q m hab] at hsome; simp at hsome

private lemma fractalMatrix_exists_transfractal (q : ℕ) :
    ∀ (m : ℕ) (j : Fin (geomSum q m)),
      ∃ (R : Finset (Fin (q ^ m))) (C : Finset (Fin (geomSum q m))),
        IsTransfractal (fractalMatrix q m) R C ∧ IsLeadingCol (fractalMatrix q m) R C j := by
  intro m; induction m with
  | zero => intro j; exact Fin.elim0 (Fin.cast (geomSum_zero q) j)
  | succ m ih =>
    intro j; rcases (fractalColEquiv q m).surjective j with ⟨x, rfl⟩
    cases x with
    | inl u =>
      have hu : u = () := Subsingleton.elim u (); subst hu
      refine ⟨Finset.univ, Finset.univ, ⟨fun _ _ _ _ ↦ Finset.mem_univ _, m + 1,
        Equiv.subtypeUnivEquiv Finset.mem_univ, Equiv.subtypeUnivEquiv Finset.mem_univ,
        fun _ _ ↦ rfl⟩, ⟨Finset.mem_univ _, ?_⟩⟩
      ext i; simp only [mem_colSupp_iff, Finset.mem_univ, iff_true]
      rcases (fractalRowEquiv q m).surjective i with ⟨⟨a, i'⟩, rfl⟩; simp
    | inr pC =>
      rcases pC with ⟨a, j'⟩
      obtain ⟨R', C', ⟨hsub', m', eR', eC', hEq'⟩, ⟨hj'C', hj'supp⟩⟩ := ih j'
      let rowEmb : Fin (q ^ m) ↪ Fin (q ^ (m + 1)) :=
        ⟨fun i' ↦ fractalRowEquiv q m (a, i'), fun _ _ h ↦
          ((fractalRowEquiv q m).injective h |> Prod.mk.inj).2⟩
      let colEmb : Fin (geomSum q m) ↪ Fin (geomSum q (m + 1)) :=
        ⟨fun k' ↦ fractalColEquiv q m (Sum.inr (a, k')), fun _ _ h ↦ by
          have := (fractalColEquiv q m).injective h
          simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at this; exact this⟩
      let R := R'.map rowEmb; let C := C'.map colEmb
      have hsub : ∀ k ∈ C, colSupp (fractalMatrix q (m + 1)) k ⊆ R := fun k hk i hi ↦ by
        simp only [C, Finset.mem_map] at hk; rcases hk with ⟨k', hk'C', rfl⟩
        rw [mem_colSupp_iff] at hi
        rcases (fractalRowEquiv q m).surjective i with ⟨⟨b, i'⟩, rfl⟩
        by_cases hba : a = b
        · subst hba; change (fractalMatrix q (m + 1) (fractalRowEquiv q m (a, i'))
            (fractalColEquiv q m (Sum.inr (a, k')))).isSome = true at hi
          rw [fractalMatrix_succ_inr_same] at hi
          exact Finset.mem_map.mpr ⟨i', hsub' k' hk'C' (mem_colSupp_iff.mpr hi), rfl⟩
        · change (fractalMatrix q (m + 1) (fractalRowEquiv q m (b, i'))
            (fractalColEquiv q m (Sum.inr (a, k')))).isSome = true at hi
          rw [fractalMatrix_succ_inr_ne q m hba] at hi; simp at hi
      have hrowEmb : ∀ i', rowEmb i' = fractalRowEquiv q m (a, i') := fun _ ↦ rfl
      have hcolEmb : ∀ k', colEmb k' = fractalColEquiv q m (Sum.inr (a, k')) := fun _ ↦ rfl
      let eR : R ≃ Fin (q ^ m') :=
        { toFun := fun i ↦ eR' ⟨((fractalRowEquiv q m).symm i.1).2, by
            rcases Finset.mem_map.mp i.2 with ⟨i', hi', hiEq⟩
            rw [hrowEmb] at hiEq; simpa [← hiEq] using hi'⟩
          invFun := fun y ↦ ⟨rowEmb (eR'.symm y).1, Finset.mem_map.mpr ⟨_, (eR'.symm y).2, rfl⟩⟩
          left_inv := fun ⟨i, hi⟩ ↦ by
            rcases Finset.mem_map.mp hi with ⟨i', _, hiEq⟩
            rw [hrowEmb] at hiEq; apply Subtype.ext; dsimp only; rw [hrowEmb]
            have hinv : ((fractalRowEquiv q m).symm i).2 = i' := by
              rw [← hiEq, Equiv.symm_apply_apply]
            simpa [hinv] using hiEq
          right_inv := fun y ↦ by
            dsimp only
            have h1 : ((fractalRowEquiv q m).symm (rowEmb (eR'.symm y).1)).2 = (eR'.symm y).1 := by
              rw [hrowEmb, Equiv.symm_apply_apply]
            have h2 : (⟨((fractalRowEquiv q m).symm (rowEmb (eR'.symm y).1)).2,
                by rcases Finset.mem_map.mp (Finset.mem_map.mpr ⟨_, (eR'.symm y).2, rfl⟩) with
                  ⟨i', hi', hiEq⟩; rw [hrowEmb] at hiEq; simpa [← hiEq] using hi'⟩ : R') =
                eR'.symm y := Subtype.ext h1
            rw [h2, Equiv.apply_symm_apply] }
      let eC : C ≃ Fin (geomSum q m') :=
        { toFun := fun k ↦ eC' ⟨match (fractalColEquiv q m).symm k.1 with
            | Sum.inr p => p.2 | Sum.inl _ => j', by
            rcases Finset.mem_map.mp k.2 with ⟨k', hk', hkEq⟩
            rw [hcolEmb] at hkEq; simpa [← hkEq] using hk'⟩
          invFun := fun y ↦ ⟨colEmb (eC'.symm y).1, Finset.mem_map.mpr ⟨_, (eC'.symm y).2, rfl⟩⟩
          left_inv := fun ⟨k, hk⟩ ↦ by
            rcases Finset.mem_map.mp hk with ⟨k', _, hkEq⟩
            rw [hcolEmb] at hkEq; apply Subtype.ext; dsimp only; rw [hcolEmb]
            have hinv : (match (fractalColEquiv q m).symm k with
                | Sum.inr p => p.2 | Sum.inl _ => j') = k' := by
              rw [← hkEq, Equiv.symm_apply_apply]
            simpa [hinv] using hkEq
          right_inv := fun y ↦ by
            dsimp only
            have h1 : (match (fractalColEquiv q m).symm (colEmb (eC'.symm y).1) with
                | Sum.inr p => p.2 | Sum.inl _ => j') = (eC'.symm y).1 := by
              rw [hcolEmb, Equiv.symm_apply_apply]
            have h2 : (⟨match (fractalColEquiv q m).symm (colEmb (eC'.symm y).1) with
                | Sum.inr p => p.2 | Sum.inl _ => j',
                by rcases Finset.mem_map.mp (Finset.mem_map.mpr ⟨_, (eC'.symm y).2, rfl⟩) with
                  ⟨k', hk', hkEq⟩; rw [hcolEmb] at hkEq; simpa [← hkEq] using hk'⟩ : C') =
                eC'.symm y := Subtype.ext h1
            rw [h2, Equiv.apply_symm_apply] }
      refine ⟨R, C, ⟨hsub, m', eR, eC, fun i k ↦ ?_⟩, Finset.mem_map.mpr ⟨j', hj'C', rfl⟩, ?_⟩
      · rcases Finset.mem_map.mp i.2 with ⟨i', hi', hiEq⟩
        rcases Finset.mem_map.mp k.2 with ⟨k', hk', hkEq⟩
        rw [hrowEmb] at hiEq; rw [hcolEmb] at hkEq
        rw [← hiEq, ← hkEq, fractalMatrix_succ_inr_same, hEq' ⟨i', hi'⟩ ⟨k', hk'⟩]
        congr 1 <;> simp [eR, eC, ← hiEq, ← hkEq]
      · ext i; rw [mem_colSupp_iff]
        rcases (fractalRowEquiv q m).surjective i with ⟨⟨b, i'⟩, rfl⟩
        by_cases hab : a = b
        · subst hab; rw [fractalMatrix_succ_inr_same]
          refine ⟨fun hi ↦ Finset.mem_map.mpr ⟨i', hj'supp ▸ (mem_colSupp_iff.mpr hi), rfl⟩, ?_⟩
          intro hiR; rcases Finset.mem_map.mp hiR with ⟨i'', hi'', hiEq⟩
          rw [hrowEmb] at hiEq
          have := ((fractalRowEquiv q m).injective hiEq |> Prod.mk.inj).2
          subst this; exact mem_colSupp_iff.mp (hj'supp.symm ▸ hi'')
        · rw [fractalMatrix_succ_inr_ne q m hab]
          refine ⟨fun h ↦ by simp at h, fun hiR ↦ ?_⟩
          rcases Finset.mem_map.mp hiR with ⟨i'', _, hiEq⟩
          rw [hrowEmb] at hiEq
          exact (hab ((fractalRowEquiv q m).injective hiEq |> Prod.mk.inj).1).elim

/-- Every column of a fractal star matrix `M` is the leading column of some transfractal
`(R, C)` in `M`. -/
theorem exists_isTransfractal_isLeadingCol {q r n : ℕ} {M : StarMatrix q r n}
    (hM : IsFractalMatrix M) (j : Fin n) :
    ∃ (R : Finset (Fin r)) (C : Finset (Fin n)),
      IsTransfractal M R C ∧ IsLeadingCol M R C j := by
  rcases hM with ⟨m, eR, eC, hEq⟩
  obtain ⟨R', C', ⟨hsub', m', eR', eC', hEq'⟩, ⟨hjC', hjsupp'⟩⟩ :=
    fractalMatrix_exists_transfractal q m (eC j)
  let R : Finset (Fin r) := R'.map ⟨eR.symm, eR.symm.injective⟩
  let C : Finset (Fin n) := C'.map ⟨eC.symm, eC.symm.injective⟩
  have hsub : ∀ k ∈ C, colSupp M k ⊆ R := fun k hk i hi ↦ by
    simp only [C, Finset.mem_map, Function.Embedding.coeFn_mk] at hk
    rcases hk with ⟨k', hk', rfl⟩
    rw [mem_colSupp_iff, hEq, Equiv.apply_symm_apply] at hi
    exact Finset.mem_map.mpr ⟨eR i, hsub' k' hk' (mem_colSupp_iff.mpr hi), eR.symm_apply_apply i⟩
  let eR_tot : R ≃ Fin (q ^ m') :=
    { toFun := fun i ↦ eR' ⟨eR i.1, by
        rcases Finset.mem_map.mp i.2 with ⟨i', hi', hiEq⟩
        have hiEq' : eR.symm i' = i.1 := hiEq; rwa [← hiEq', Equiv.apply_symm_apply]⟩
      invFun := fun y ↦ ⟨eR.symm (eR'.symm y).1, Finset.mem_map.mpr ⟨_, (eR'.symm y).2, rfl⟩⟩
      left_inv := fun ⟨i, _⟩ ↦ by apply Subtype.ext; simp
      right_inv := fun y ↦ by simp }
  let eC_tot : C ≃ Fin (geomSum q m') :=
    { toFun := fun k ↦ eC' ⟨eC k.1, by
        rcases Finset.mem_map.mp k.2 with ⟨k', hk', hkEq⟩
        have hkEq' : eC.symm k' = k.1 := hkEq; rwa [← hkEq', Equiv.apply_symm_apply]⟩
      invFun := fun y ↦ ⟨eC.symm (eC'.symm y).1, Finset.mem_map.mpr ⟨_, (eC'.symm y).2, rfl⟩⟩
      left_inv := fun ⟨k, _⟩ ↦ by apply Subtype.ext; simp
      right_inv := fun y ↦ by simp }
  refine ⟨R, C, ⟨hsub, m', eR_tot, eC_tot, fun i k ↦ ?_⟩,
    Finset.mem_map.mpr ⟨eC j, hjC', eC.symm_apply_apply j⟩, ?_⟩
  · rw [hEq]; exact hEq' ⟨eR i.1, _⟩ ⟨eC k.1, _⟩
  · ext i; rw [mem_colSupp_iff, hEq]
    simp only [R, Finset.mem_map, Function.Embedding.coeFn_mk]
    refine ⟨fun hi ↦ ⟨eR i, hjsupp' ▸ (mem_colSupp_iff.mpr hi), eR.symm_apply_apply i⟩,
      fun ⟨i', hi', hiEq⟩ ↦ ?_⟩
    rw [← hiEq, Equiv.apply_symm_apply]; exact mem_colSupp_iff.mp (hjsupp'.symm ▸ hi')

end Transfractals

/-! ### Lemma 4 & Corollary 1: External Row Uniformity of Transfractals -/

section Lemma4AndCorollary1

/-- Counting lemma for the reduced $q$-row case: if `val : Fin q → Option (Fin q)` satisfies the
property that for every `π : Equiv.Perm (Fin q)` the count of `a : Fin q` with `val a = some b` and
`a + π b = c` is independent of `c : Fin q`, then `val` is a constant function
`Fin q → Option (Fin q)`. -/
private lemma const_of_forall_perm_card_add_const {q : ℕ} (hq : 2 ≤ q)
    (val : Fin q → Option (Fin q))
    (hconst : ∀ (π : Equiv.Perm (Fin q)) (c₁ c₂ : Fin q),
      (Finset.univ.filter fun a : Fin q ↦ ∃ b : Fin q, val a = some b ∧ a + π b = c₁).card =
        (Finset.univ.filter fun a : Fin q ↦ ∃ b : Fin q, val a = some b ∧ a + π b = c₂).card) :
    ∀ a₁ a₂ : Fin q, val a₁ = val a₂ := by
  have : NeZero q := ⟨by omega⟩
  let S_some := Finset.univ.filter fun a : Fin q ↦ (val a).isSome
  have hdvd : q ∣ S_some.card := by
    let c₀ : Fin q := ⟨0, by omega⟩
    let F := fun c : Fin q ↦ Finset.univ.filter fun a : Fin q ↦ ∃ b, val a = some b ∧ a + b = c
    have hpart : S_some = (Finset.univ : Finset (Fin q)).biUnion F := by
      ext a; simp only [S_some, F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun ha ↦ let ⟨b, hb⟩ := Option.isSome_iff_exists.mp ha; ⟨a + b, b, hb, rfl⟩,
        fun ⟨_, b, hb, _⟩ ↦ by simp [hb]⟩
    have hdisj : ((Finset.univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint F := by
      intro c₁ _ c₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, F, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rintro a ⟨b₁, hb₁, hc₁⟩ ⟨b₂, hb₂, hc₂⟩; rw [hb₁] at hb₂; cases hb₂
      exact hne (hc₁.symm.trans hc₂)
    refine ⟨(F c₀).card, ?_⟩
    rw [hpart, Finset.card_biUnion hdisj]
    have hsum : ∑ c : Fin q, (F c).card = ∑ _c : Fin q, (F c₀).card :=
      Finset.sum_congr rfl fun c _ ↦ hconst (Equiv.refl (Fin q)) c c₀
    rw [hsum]; simp
  have hle : S_some.card ≤ q := (Finset.card_filter_le _ _).trans_eq (by simp)
  rcases hdvd with ⟨k, hk⟩
  have hk_cases : k = 0 ∨ k = 1 := by
    by_cases hk0 : k = 0
    · exact Or.inl hk0
    · have : k ≤ 1 := Nat.le_of_mul_le_mul_left (by omega : q * k ≤ q * 1) (by omega); omega
  rcases hk_cases with rfl | rfl
  · rw [mul_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hk
    have hnone : ∀ a, val a = none := fun a ↦ by
      by_contra h
      exact hk a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, Option.isSome_iff_ne_none.mpr h⟩)
    intro a₁ a₂; rw [hnone a₁, hnone a₂]
  · rw [mul_one] at hk
    have hall : S_some = Finset.univ := Finset.eq_univ_of_card S_some (by simpa using hk)
    have hsome : ∀ a : Fin q, ∃ b : Fin q, val a = some b := fun a ↦ by
      have ha : a ∈ S_some := hall.symm ▸ Finset.mem_univ a
      exact Option.isSome_iff_exists.mp (Finset.mem_filter.mp ha).2
    choose b hb using hsome; intro a₁ a₂; by_contra hne
    have hbne : b a₁ ≠ b a₂ := fun h ↦ hne (by rw [hb a₁, hb a₂, h])
    have ha12 : a₁ ≠ a₂ := fun h ↦ hbne (by rw [h])
    let π₁ := Equiv.swap (b a₁) a₂; let c₀ := a₁ + a₂
    let π : Equiv.Perm (Fin q) :=
      if h : π₁ (b a₂) = a₁ then π₁ else π₁.trans (Equiv.swap (π₁ (b a₂)) a₁)
    have hπ1 : π (b a₁) = a₂ := by
      dsimp only [π]; split_ifs with h
      · simp [π₁]
      · have hne2 : π₁ (b a₁) ≠ π₁ (b a₂) := fun heq ↦ hbne (π₁.injective heq)
        have hπ1_1 : π₁ (b a₁) = a₂ := by simp [π₁]
        rw [Equiv.trans_apply, hπ1_1]
        exact Equiv.swap_apply_of_ne_of_ne (fun heq ↦ hne2 (hπ1_1.trans heq)) ha12.symm
    have hπ2 : π (b a₂) = a₁ := by
      dsimp only [π]; split_ifs with h
      · exact h
      · simp
    let G := fun c : Fin q ↦
      Finset.univ.filter fun a : Fin q ↦ ∃ x : Fin q, val a = some x ∧ a + π x = c
    have hge2 : 2 ≤ (G c₀).card := by
      have hsub : ({a₁, a₂} : Finset (Fin q)) ⊆ G c₀ := by
        intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with h1 | h2
        · subst h1; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b a, hb a, by rw [hπ1]⟩
        · subst h2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b a, hb a, by
            dsimp only [c₀]; rw [hπ2]; exact Fin.ext (by simp [Fin.add_def, Nat.add_comm])⟩
      calc 2 = ({a₁, a₂} : Finset (Fin q)).card := (Finset.card_pair ha12).symm
        _ ≤ (G c₀).card := Finset.card_le_card hsub
    have hsum_eq : ∑ c : Fin q, (G c).card = q := by
      have hpart : (Finset.univ : Finset (Fin q)) = (Finset.univ : Finset (Fin q)).biUnion G := by
        ext a; simp only [Finset.mem_univ, Finset.mem_biUnion, G, Finset.mem_filter, true_and,
          true_iff]; exact ⟨a + π (b a), b a, hb a, rfl⟩
      have hdisj : ((Finset.univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint G := by
        intro c₁ _ c₂ _ hne'
        simp only [Function.onFun, Finset.disjoint_left, G, Finset.mem_filter, Finset.mem_univ,
          true_and]
        rintro a ⟨x₁, hx₁, hc₁⟩ ⟨x₂, hx₂, hc₂⟩; rw [hx₁] at hx₂; cases hx₂
        exact hne' (hc₁.symm.trans hc₂)
      calc ∑ c : Fin q, (G c).card = ((Finset.univ : Finset (Fin q)).biUnion G).card :=
            (Finset.card_biUnion hdisj).symm
        _ = (Finset.univ : Finset (Fin q)).card := by rw [← hpart]
        _ = q := by simp
    have hsum_ge : 2 * q ≤ ∑ c : Fin q, (G c).card := by
      calc 2 * q = q * 2 := mul_comm 2 q
        _ ≤ q * (G c₀).card := Nat.mul_le_mul_left q hge2
        _ = ∑ _c : Fin q, (G c₀).card := by simp
        _ = ∑ c : Fin q, (G c).card := Finset.sum_congr rfl fun c _ ↦ by
            simpa [G] using hconst π c₀ c
    omega

private lemma rows_of_transfractal_aux {q r n d : ℕ} (hq : 2 ≤ q) {M : StarMatrix q r n}
    (hM : IsEquidimPartitionMatrix M d) :
    ∀ (m : ℕ) (R : Finset (Fin r)) (C : Finset (Fin n)),
      (∀ j ∈ C, colSupp M j ⊆ R) →
      ∀ (eR : R ≃ Fin (q ^ m)) (eC : C ≃ Fin (geomSum q m)),
        (∀ (i : R) (j : C), M i.1 j.1 = fractalMatrix q m (eR i) (eC j)) →
        ∀ r₁ ∈ R, ∀ r₂ ∈ R, ∀ s : Fin n, s ∉ C → M r₁ s = M r₂ s := by
  intro m; induction m with
  | zero =>
    intro R C _ eR _ _ r₁ hr₁ r₂ hr₂ _ _
    have hcard : R.card = 1 := by simpa using Fintype.card_congr eR
    rw [Finset.card_eq_one] at hcard; rcases hcard with ⟨r₀, rfl⟩
    rw [Finset.mem_singleton] at hr₁ hr₂; subst hr₁; subst hr₂; rfl
  | succ m ih =>
    intro R C hsub eR eC hEq r₁ hr₁ r₂ hr₂ s hsC
    obtain ⟨t, R', C', ⟨htC, htsupp⟩, hR'def, hR'disj, hR'uni, _, hC'uni, hsubT, _⟩ :=
      transfractal_cover_by_leadingCol_and_subtransfractals hsub eR eC hEq
    have hts : t ≠ s := fun h ↦ hsC (h ▸ htC)
    have hval_stripe : ∀ a : Fin q, ∀ i₁ ∈ R' a, ∀ i₂ ∈ R' a, M i₁ s = M i₂ s := by
      intro a i₁ hi₁ i₂ hi₂
      rcases hsubT a with ⟨⟨hsub_a, m_a, eRa, eCa, hEq_a⟩, hcardR_a, _⟩
      have hm_a : m_a = m := Nat.pow_right_injective hq <| by
        have h1 : (R' a).card = q ^ m_a := by simpa using Fintype.card_congr eRa
        exact h1.symm.trans hcardR_a
      subst hm_a
      have hsCa : s ∉ C' a := fun hs' ↦ hsC (Finset.mem_erase.mp
        (hC'uni ▸ Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hs'⟩)).2
      exact ih (R' a) (C' a) hsub_a eRa eCa hEq_a i₁ hi₁ i₂ hi₂ s hsCa
    have hR'ne : ∀ a : Fin q, (R' a).Nonempty := fun a ↦ by
      rw [← Finset.card_pos, (hsubT a).2.1]; exact pow_pos (by omega) m
    let rep : Fin q → Fin r := fun a ↦ (hR'ne a).choose
    let val : Fin q → Option (Fin q) := fun a ↦ M (rep a) s
    have hval_eq : ∀ a : Fin q, ∀ i ∈ R' a, M i s = val a :=
      fun a i hi ↦ hval_stripe a i hi (rep a) (hR'ne a).choose_spec
    have hval_const : ∀ a₁ a₂ : Fin q, val a₁ = val a₂ := by
      refine const_of_forall_perm_card_add_const hq val fun π c₁ c₂ ↦ ?_
      have hL3 := card_add_perm_const hM hts π c₁ c₂
      have hcard_eq : ∀ c : Fin q,
          ((colOverlap M t s).filter fun r ↦ ∃ a b, M r t = some a ∧ M r s = some b ∧
              a + π b = c).card =
            q ^ m * (Finset.univ.filter fun a : Fin q ↦
              ∃ b : Fin q, val a = some b ∧ a + π b = c).card := fun c ↦ by
        let A := Finset.univ.filter fun a : Fin q ↦ ∃ b : Fin q, val a = some b ∧ a + π b = c
        have hsub_ov : (colOverlap M t s).filter
            (fun r ↦ ∃ a b, M r t = some a ∧ M r s = some b ∧ a + π b = c) = A.biUnion R' := by
          ext i
          simp only [A, Finset.mem_filter, mem_colOverlap_iff, Finset.mem_biUnion, Finset.mem_univ,
            true_and]
          constructor
          · rintro ⟨⟨hit, _⟩, a, b, hMit, hMis, hsum⟩
            have hiRa : i ∈ R' a := by
              rw [hR'def a]; exact Finset.mem_filter.mpr ⟨htsupp ▸ mem_colSupp_iff.mpr hit, hMit⟩
            refine ⟨a, ⟨b, ?_, hsum⟩, hiRa⟩; rw [← hval_eq a i hiRa, hMis]
          · rintro ⟨a, ⟨b, hvalb, hsum⟩, hiRa⟩
            have hRa_eq : i ∈ R.filter fun j ↦ M j t = some a := by
              have hEqR := hR'def a; rw [← hEqR]; exact hiRa
            have hMit : M i t = some a := (Finset.mem_filter.mp hRa_eq).2
            have hMis : M i s = some b := (hval_eq a i hiRa).trans hvalb
            exact ⟨⟨by simp [hMit], by simp [hMis]⟩, a, b, hMit, hMis, hsum⟩
        rw [hsub_ov, Finset.card_biUnion
          (hR'disj.subset (Finset.coe_subset.mpr (Finset.subset_univ _)))]
        calc ∑ a ∈ A, (R' a).card = ∑ _a ∈ A, q ^ m := Finset.sum_congr rfl fun a _ ↦ (hsubT a).2.1
          _ = q ^ m * A.card := by simp [A, mul_comm]
      rw [hcard_eq c₁, hcard_eq c₂] at hL3
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) m) hL3
    rcases Finset.mem_biUnion.mp (hR'uni.symm ▸ hr₁) with ⟨a₁, _, ha₁⟩
    rcases Finset.mem_biUnion.mp (hR'uni.symm ▸ hr₂) with ⟨a₂, _, ha₂⟩
    rw [hval_eq a₁ r₁ ha₁, hval_eq a₂ r₂ ha₂, hval_const a₁ a₂]

/-- External row uniformity of transfractals: if `M` is an equidimension partition matrix over
$\mathbf{Z}_q^n$ ($q \ge 2$) and `(R, C)` is a transfractal submatrix of `M`, then any two rows
`r₁, r₂ ∈ R` agree on every column `s ∉ C` outside the transfractal. -/
theorem rows_of_transfractal {q r n d : ℕ} (hq : 2 ≤ q) {M : StarMatrix q r n}
    (hM : IsEquidimPartitionMatrix M d) {R : Finset (Fin r)} {C : Finset (Fin n)}
    (hT : IsTransfractal M R C) {r₁ r₂ : Fin r} (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R)
    {s : Fin n} (hs : s ∉ C) : M r₁ s = M r₂ s := by
  rcases hT with ⟨hsub, m, eR, eC, hEq⟩
  exact rows_of_transfractal_aux hq hM m R C hsub eR eC hEq r₁ hr₁ r₂ hr₂ s hs

/-- External column dichotomy for transfractals: let `M` be an equidimension partition matrix
($q \ge 2$), `(R, C)` a transfractal submatrix of `M`, `t ∈ C`, and `s ∉ C`. Then either `t` and
`s` do not overlap (`Disjoint (colSupp M t) (colSupp M s)`), or `t` is inserted into `s`
(`IsInsertedInto M t s`) and every row in `colSupp M t` contains the same fixed value
$a \in \mathbf{Z}_q$ in column `s`. -/
theorem disjoint_or_inserted_and_eq_of_transfractal {q r n d : ℕ} (hq : 2 ≤ q)
    {M : StarMatrix q r n} (hM : IsEquidimPartitionMatrix M d)
    {R : Finset (Fin r)} {C : Finset (Fin n)} (hT : IsTransfractal M R C)
    {t s : Fin n} (ht : t ∈ C) (hs : s ∉ C) :
    Disjoint (colSupp M t) (colSupp M s) ∨
      (IsInsertedInto M t s ∧ ∃ a : Fin q, ∀ i ∈ colSupp M t, M i s = some a) := by
  have hsub_t : colSupp M t ⊆ R := hT.1 t ht
  by_cases hne : (colSupp M t).Nonempty
  · rcases hne with ⟨i₀, hi₀⟩
    have hi₀R : i₀ ∈ R := hsub_t hi₀
    cases hM₀ : M i₀ s with
    | none =>
      left; rw [Finset.disjoint_left]; intro i hit his; rw [mem_colSupp_iff] at his
      have heq := rows_of_transfractal hq hM hT (hsub_t hit) hi₀R hs
      rw [heq, hM₀] at his; simp at his
    | some a =>
      right; refine ⟨fun i hit ↦ ?_, a, fun i hit ↦ ?_⟩
      · rw [mem_colSupp_iff]
        have heq := rows_of_transfractal hq hM hT (hsub_t hit) hi₀R hs
        rw [heq, hM₀]; simp
      · exact (rows_of_transfractal hq hM hT (hsub_t hit) hi₀R hs).trans hM₀
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; left; rw [hne]; exact Finset.disjoint_empty_left _

end Lemma4AndCorollary1

end Papers.arxiv_2411_04479
