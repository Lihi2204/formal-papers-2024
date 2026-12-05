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
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2411_04479.MainTheorems

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fractal Closure Under Bangs, Specializations, and Paper Benchmarks

This module completes the formalization of the remaining specializations, structural closure
statements, and explicit examples in Yuriy Tarannikov's preprint `arXiv:2411.04479`:

1. **Fractal invariance and expandability dichotomy (Abstract & Conclusion)**:
   - Every non-fractal A-primitive equidimension partition matrix ($q \ge 2$) expands strictly
     under at least one bang (`exists_bang_expand_of_not_isFractal`).
   - Every fractal star matrix ($q \ge 2$) preserves its column count under every bang
     (`bangKeepCard_eq_of_isFractal`) and remains a fractal star matrix under every bang
     (`bangMatrix_isFractal`).
2. **Exact special cases (Section 1 & Footnote 2)**:
   - $N_q^{\mathrm{coord}}(2) = q + 1$ (`nCoord_two_eq`).
   - Exact thresholds and extremal counts for $(q, m) \in \{(2, 4), (2, 5), (q, 3)\}$
     (`some_tight_values`) and the corresponding asymptotic formulas (`some_asymptotics`).
3. **Recursive cutting equivalence (Section 4 Observation 1)**:
   - Inserting all-`*` columns into `fractalMatrix q m` along a coordinate embedding `f`
     produces the exact unordered partition `cutPartition q n m f` from Section 3
     (`rowSet_insertStarCols_fractalMatrix_eq_cutPartition`).
4. **Worked matrix examples (Sections 2–5, Figures 1, 4, 5, 6)**:
   - Section 2 example subcube `(0, *, 1, 0, *)` in $\mathbf{Z}_2^5$ (`section2Example_card`).
   - Rivest's $8 \times 4$ non-fractal ABD (`rivestMatrix`, Fig. 1): A-primitive equidimension
     codimension-3 partition matrix, column sizes all $6 < 8$, non-fractal, expandable from $4$
     to $6$ columns under bang `(0, 0)`, matching the $8 \times 6$ matrix of Fig. 5.
   - Transfractal witness (`fig4Matrix`, Fig. 4) on rows `{4, 5, 6, 7}` and columns `{3, 4, 5}`.
   - Repeated bang (`fig5Matrix` to `fig6Matrix`, Fig. 6): expands from $6$ to $7$ columns and
     yields a fractal star matrix (`IsFractalMatrix fig6Matrix`).

## Main declarations

- `Papers.arxiv_2411_04479.exists_bang_expand_of_not_isFractal`,
  `Papers.arxiv_2411_04479.bangKeepCard_eq_of_isFractal`,
  `Papers.arxiv_2411_04479.bangMatrix_isFractal`.
- `Papers.arxiv_2411_04479.nCoord_two_eq`,
  `Papers.arxiv_2411_04479.some_tight_values`,
  `Papers.arxiv_2411_04479.some_asymptotics`.
- `Papers.arxiv_2411_04479.insertStarCols`,
  `Papers.arxiv_2411_04479.rowSet_insertStarCols_fractalMatrix_eq_cutPartition`.
- `Papers.arxiv_2411_04479.rivestMatrix`, `Papers.arxiv_2411_04479.fig4Matrix`,
  `Papers.arxiv_2411_04479.fig5Matrix`, `Papers.arxiv_2411_04479.fig6Matrix`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.04479`):
- Abstract & Conclusion: `exists_bang_expand_of_not_isFractal`, `bangMatrix_isFractal`.
- Section 1 & Footnote 2:
  `nCoord_two_eq`, `some_tight_values`, `some_asymptotics`.
- Section 4 Observation 1: `insertStarCols`, `rowSet_insertStarCols_fractalMatrix_eq_cutPartition`.
- Sections 2–5 examples (Figs. 1, 4, 5, 6): `section2Example_card`, `rivestMatrix`,
  `fig4Matrix`, `fig5Matrix`, `fig6Matrix`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_04479

/-! ### Fractal Closure Under Any Bang -/

section FractalClosure

/-- Any A-primitive equidimension partition matrix ($q \ge 2$) that is not fractal expands
strictly under at least one bang operation. -/
theorem exists_bang_expand_of_not_isFractal {q r n m : ℕ} (hq : 2 ≤ q)
    {M : StarMatrix q r n} (hM : IsEquidimPartitionMatrix M m)
    (hprim : IsAPrimitiveMatrix M) (hnot : ¬ IsFractalMatrix M) :
    ∃ (i : Fin n) (a : Fin q), n < bangKeepCard M hM i a := by
  by_contra hno
  push Not at hno
  exact hnot (nonExpandable_isFractal hq hM ⟨hprim, hno⟩)

/-- Every bang operation on a fractal star matrix ($q \ge 2$) preserves the number of columns. -/
theorem bangKeepCard_eq_of_isFractal {q r n m : ℕ} (hq : 2 ≤ q)
    {M : StarMatrix q r n} (hM : IsEquidimPartitionMatrix M m)
    (hfrac : IsFractalMatrix M) (s : Fin n) (a : Fin q) :
    bangKeepCard M hM s a = n := by
  classical
  have hle : bangKeepCard M hM s a ≤ n := (isFractal_isNonExpandable hq hM hfrac).2 s a
  apply le_antisymm hle
  obtain ⟨R, C, hT, hsL⟩ := exists_isTransfractal_isLeadingCol hfrac s
  obtain ⟨m_T, hR_card, hC_card⟩ := hT.card_eq
  have hm_T_pos : 1 ≤ m_T := by
    by_contra hm0
    have hm' : m_T = 0 := by omega
    have hcz : C.card = 0 := by simpa [hm'] using hC_card
    rw [Finset.card_eq_zero] at hcz
    exact Finset.notMem_empty s (hcz ▸ hsL.1)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m_T ≠ 0)
  rcases hT with ⟨hC_sub, m_T', eR, eC, hEq⟩
  have hm_eq : m_T' = l + 1 := Nat.pow_right_injective hq <| by
    have h1 : R.card = q ^ m_T' := by simpa using Fintype.card_congr eR
    exact h1.symm.trans hR_card
  subst hm_eq
  obtain ⟨t, R', C', htL, hR'def, _, hR'uni, hC'disj, hC'uni, hsubT, _⟩ :=
    transfractal_cover_by_leadingCol_and_subtransfractals hC_sub eR eC hEq
  have hT_full : IsTransfractal M R C := ⟨hC_sub, l + 1, eR, eC, hEq⟩
  have hts : t = s :=
    (existsUnique_isLeadingCol hq hT_full ⟨s, hsL.1⟩).unique htL hsL
  subst hts
  have hprim : IsAPrimitiveMatrix M := hfrac.isAPrimitiveMatrix (by omega)
  let dropCols := Finset.univ.filter fun j : Fin n ↦
    j ≠ t ∧ colSupp M j ⊆ Finset.univ.filter fun r' ↦
      ∃ b : Fin q, b ≠ a ∧ M r' t = some b
  let coverCols := (Finset.univ.filter fun b : Fin q ↦ b ≠ a).biUnion C'
  have hdrop_sub : dropCols ⊆ coverCols := by
    intro j hj
    rw [Finset.mem_filter] at hj
    have hjC : j ∈ C := by
      by_contra hjC
      rcases disjoint_or_inserted_and_eq_of_transfractal hq hM hT_full htL.1 hjC with
        hdisj | ⟨hins, _⟩
      · obtain ⟨r₀, hr₀⟩ := hprim j
        have hr₀_sub := hj.2.2 hr₀
        rw [Finset.mem_filter] at hr₀_sub
        rcases hr₀_sub.2 with ⟨b, _, hrb⟩
        have hr₀_t : r₀ ∈ colSupp M t := mem_colSupp_iff.mpr (by simp [hrb])
        exact Finset.disjoint_left.mp hdisj hr₀_t hr₀
      · have hR'a_ne : (R' a).Nonempty := by
          rw [← Finset.card_pos, (hsubT a).2.1]
          exact pow_pos (by omega) l
        rcases hR'a_ne with ⟨r₀, hr₀⟩
        rw [hR'def a, Finset.mem_filter] at hr₀
        have hr₀_t : r₀ ∈ colSupp M t := htL.2 ▸ hr₀.1
        have hr₀_j : r₀ ∈ colSupp M j := hins hr₀_t
        have hr₀_sub := hj.2.2 hr₀_j
        rw [Finset.mem_filter] at hr₀_sub
        rcases hr₀_sub.2 with ⟨b, hba, hrb⟩
        rw [hr₀.2] at hrb
        exact hba (Option.some.inj hrb).symm
    have hj_erase : j ∈ C.erase t := Finset.mem_erase.mpr ⟨hj.2.1, hjC⟩
    rw [← hC'uni, Finset.mem_biUnion] at hj_erase
    rcases hj_erase with ⟨b, _, hjCb⟩
    have hba : b ≠ a := by
      rintro rfl
      obtain ⟨r₀, hr₀⟩ := hprim j
      have hr₀_Rb : r₀ ∈ R' b := (hsubT b).1.1 j hjCb hr₀
      rw [hR'def b, Finset.mem_filter] at hr₀_Rb
      have hr₀_sub := hj.2.2 hr₀
      rw [Finset.mem_filter] at hr₀_sub
      rcases hr₀_sub.2 with ⟨b', hb'b, hrb'⟩
      rw [hr₀_Rb.2] at hrb'
      exact hb'b (Option.some.inj hrb').symm
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩, hjCb⟩
  have hcover_card : coverCols.card = q ^ l - 1 := by
    rw [Finset.card_biUnion (hC'disj.subset (Finset.coe_subset.mpr (Finset.subset_univ _)))]
    have hconst : ∀ b ∈ Finset.univ.filter (fun b : Fin q ↦ b ≠ a), (C' b).card = geomSum q l :=
      fun b _ ↦ (hsubT b).2.2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    exact mul_sub_one_mul_geomSum q l (by omega)
  have hdrop_le : dropCols.card ≤ q ^ l - 1 := hcover_card ▸ Finset.card_le_card hdrop_sub
  have hcol_div : colSize M t / q = q ^ l := by
    have hsz : colSize M t = q ^ (l + 1) := by
      rw [colSize_def, htL.2, hR_card]
    rw [hsz, pow_succ, Nat.mul_div_left _ (by omega)]
  have hpow_ge : 1 ≤ q ^ l := Nat.one_le_pow l q (by omega)
  have hn_ge : 1 ≤ n := Fin.pos t
  rw [bang_vanished_cols_subset hM t a]
  change (n - 1) - dropCols.card + colSize M t / q ≥ n
  rw [hcol_div]
  omega

/-- Every fractal star matrix ($q \ge 2$) remains a fractal star matrix under any bang
operation. -/
theorem bangMatrix_isFractal {q r n m : ℕ} (hq : 2 ≤ q)
    {M : StarMatrix q r n} (hM : IsEquidimPartitionMatrix M m)
    (hfrac : IsFractalMatrix M) (s : Fin n) (a : Fin q) :
    IsFractalMatrix (bangMatrix M hM s a) := by
  have hcard : bangKeepCard M hM s a = n := bangKeepCard_eq_of_isFractal hq hM hfrac s a
  rcases hfrac.isEquidimPartitionMatrix with ⟨m', hr', hn', _⟩
  have hm_eq : m = m' := by
    have h1 := hM.rows_eq_pow (by omega)
    rw [hr'] at h1
    exact Nat.pow_right_injective hq h1.symm
  subst hm_eq
  let eC : Fin (bangKeepCard M hM s a) ≃ Fin (geomSum q m) := finCongr (hcard.trans hn')
  let eR : Fin r ≃ Fin (q ^ m) := finCongr hr'
  let B := bangMatrix M hM s a
  let M_rel : StarMatrix q (q ^ m) (geomSum q m) := fun i j ↦ B (eR.symm i) (eC.symm j)
  have hM'eq : IsEquidimPartitionMatrix B m :=
    bangMatrix_isEquidimPartitionMatrix (by omega) hM s a
  have hprim' : IsAPrimitiveMatrix B := bangMatrix_isAPrimitiveMatrix hM s a
  have hM_rel_eq : IsEquidimPartitionMatrix M_rel m := by
    refine ⟨fun v ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨i', hi', huniq⟩ := hM'eq.1 (v ∘ eC)
      refine ⟨eR i', ?_, fun i hi ↦ ?_⟩
      · change v ∈ subcubeFinset (M_rel (eR i'))
        rw [mem_subcubeFinset_iff]
        intro j c hjc
        dsimp only [M_rel] at hjc
        rw [Equiv.symm_apply_apply] at hjc
        have hv := eq_of_mem_subcubeFinset_of_eq_some hi' hjc
        simpa using hv
      · have hi'' : (v ∘ eC) ∈ subcubeFinset (B (eR.symm i)) := by
          rw [mem_subcubeFinset_iff]
          intro k c hkc
          have hrel : M_rel i (eC k) = some c := by
            dsimp only [M_rel]
            rwa [Equiv.symm_apply_apply]
          exact eq_of_mem_subcubeFinset_of_eq_some hi hrel
        exact eR.symm.injective (huniq (eR.symm i) hi'')
    · change fixedCount ((B (eR.symm i)) ∘ eC.symm) = m
      rw [fixedCount_comp_equiv, hM'eq.2 (eR.symm i)]
  have hprim_rel : IsAPrimitiveMatrix M_rel := by
    intro j
    obtain ⟨i', hi'⟩ := hprim' (eC.symm j)
    rw [mem_colSupp_iff] at hi'
    refine ⟨eR i', mem_colSupp_iff.mpr ?_⟩
    simpa [M_rel] using hi'
  obtain ⟨M₀, hM₀_frac, hM₀_row⟩ := isFractal_of_aprimitive_on_geomSum hq
    hM_rel_eq.isSubcubePartition_rowSet
    ((isAPrimitiveMatrix_iff_isAPrimitivePartition_rowSet hq M_rel).mp hprim_rel)
  obtain ⟨σ, hσ⟩ := exists_rowPerm_of_rowSet_eq hq hM_rel_eq.1 hM₀_row
  have hM_rel_frac : IsFractalMatrix M_rel := by
    rw [hσ]
    exact isFractalMatrix_comp_rowPerm hM₀_frac σ
  rcases hM_rel_frac with ⟨m'', eR'', eC'', hEq''⟩
  refine ⟨m'', eR.trans eR'', eC.trans eC'', fun i j ↦ ?_⟩
  have h1 := hEq'' (eR i) (eC j)
  simpa [M_rel, B] using h1

end FractalClosure

/-! ### Section 1 & Footnote 2 Exact Specializations -/

section ExactSpecializations

/-- For $q \ge 2$, $N_q^{\mathrm{coord}}(2) = q + 1$. -/
theorem nCoord_two_eq {q : ℕ} (hq : 2 ≤ q) : nCoord q 2 = q + 1 := by
  rw [nCoord_eq_geomSum hq, geomSum_succ', geomSum_one]
  omega

/-- Exact tight values for $(q, m) \in \{(2, 4), (2, 5), (q, 3)\}$:
$N_2^{\mathrm{coord}}(4) = 15$, $N_2^{\mathrm{coord}}(5) = 31$,
$N_q^{\mathrm{coord}}(3) = q^2 + q + 1$, and the corresponding extremal counts equal $15!$, $31!$,
and $(q^2 + q + 1)!$. -/
theorem some_tight_values :
    nCoord 2 4 = 15 ∧
    nCoord 2 5 = 31 ∧
    (∀ {q : ℕ}, 2 ≤ q → nCoord q 3 = q ^ 2 + q + 1) ∧
    cCoordStar 2 15 4 = Nat.factorial 15 ∧
    cCoordStar 2 31 5 = Nat.factorial 31 ∧
    (∀ {q : ℕ}, 2 ≤ q → cCoordStar q (q ^ 2 + q + 1) 3 = Nat.factorial (q ^ 2 + q + 1)) := by
  have h4 := tight_values (q := 2) (m := 4) (by omega)
  have h5 := tight_values (q := 2) (m := 5) (by omega)
  norm_num at h4 h5
  refine ⟨h4.1, h5.1, ?_, h4.2, h5.2, ?_⟩
  · intro q hq
    rw [nCoord_eq_geomSum hq, geomSum_succ', geomSum_succ', geomSum_one]
    ring
  · intro q hq
    have h3 := tight_values (q := q) (m := 3) hq
    have hdiv : (q ^ 3 - 1) / (q - 1) = q ^ 2 + q + 1 := by
      rw [← geomSum_eq_div (m := 3) hq, geomSum_succ', geomSum_succ', geomSum_one]
      ring
    rw [hdiv] at h3
    exact h3.2

/-- Asymptotic specializations for $(q, m) \in \{(2, 4), (2, 5), (q, 3)\}$:
$c_2^{\mathrm{coord}}(n, 4) \sim n^{15}$, $c_2^{\mathrm{coord}}(n, 5) \sim n^{31}$, and
$c_q^{\mathrm{coord}}(n, 3) \sim n^{q^2 + q + 1}$ for $q \ge 2$. -/
theorem some_asymptotics :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ ↦ (cCoord 2 n 4 : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ 15) ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ ↦ (cCoord 2 n 5 : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ 31) ∧
    (∀ {q : ℕ}, 2 ≤ q →
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ ↦ (cCoord q n 3 : ℝ))
        (fun n : ℕ ↦ (n : ℝ) ^ (q ^ 2 + q + 1))) := by
  have h4 := th_asymp (q := 2) (m := 4) (by omega)
  have h5 := th_asymp (q := 2) (m := 5) (by omega)
  norm_num at h4 h5
  refine ⟨h4, h5, fun {q} hq ↦ ?_⟩
  have h3 := th_asymp (q := q) (m := 3) hq
  have hdiv : (q ^ 3 - 1) / (q - 1) = q ^ 2 + q + 1 := by
    rw [← geomSum_eq_div (m := 3) hq, geomSum_succ', geomSum_succ', geomSum_one]
    ring
  rwa [hdiv] at h3

end ExactSpecializations

/-! ### Section 4 Observation: Star-Column Insertion Equals Recursive Cutting -/

section CutInsertionLink

/-- Insert all-`*` columns into a star matrix `M` along a column embedding `e : Fin n ↪ Fin N`. -/
noncomputable def insertStarCols {q r n N : ℕ} (M : StarMatrix q r n) (e : Fin n ↪ Fin N) :
    StarMatrix q r N := by
  classical
  exact fun i j ↦ if h : ∃ k : Fin n, e k = j then M i (Classical.choose h) else none

lemma insertStarCols_apply {q r n N : ℕ} (M : StarMatrix q r n) (e : Fin n ↪ Fin N)
    (i : Fin r) (k : Fin n) : insertStarCols M e i (e k) = M i k := by
  classical
  dsimp only [insertStarCols]
  split_ifs with h
  · exact congrArg (M i) (e.injective (Classical.choose_spec h))
  · exact absurd ⟨k, rfl⟩ h

lemma insertStarCols_apply_not_mem_range {q r n N : ℕ} (M : StarMatrix q r n)
    (e : Fin n ↪ Fin N) (i : Fin r) {j : Fin N} (hj : j ∉ Set.range e) :
    insertStarCols M e i j = none := by
  classical
  have hnex : ¬ ∃ k : Fin n, e k = j := fun ⟨k, hk⟩ ↦ hj ⟨k, hk⟩
  dsimp only [insertStarCols]
  split_ifs
  rfl

/-- Inserting all-`*` columns into `fractalMatrix q m` along `f : Fin (geomSum q m) ↪ Fin n`
produces the exact unordered partition `cutPartition q n m f` from the recursive cutting
construction. -/
theorem rowSet_insertStarCols_fractalMatrix_eq_cutPartition (q n : ℕ) :
    ∀ (m : ℕ) (f : Fin (geomSum q m) ↪ Fin n),
      rowSet (insertStarCols (fractalMatrix q m) f) = cutPartition q n m f := by
  intro m
  induction m with
  | zero =>
    intro f
    rw [cutPartition_zero]
    ext S
    rw [mem_rowSet_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      ext v
      simp only [mem_subcubeFinset_iff, Finset.mem_univ, iff_true]
      intro j a hja
      have hj : j ∉ Set.range f := fun ⟨k, _⟩ ↦ Fin.elim0 (Fin.cast (geomSum_zero q) k)
      rw [insertStarCols_apply_not_mem_range _ f i hj] at hja
      cases hja
    · rintro rfl
      refine ⟨⟨0, by simp⟩, ?_⟩
      ext v
      simp only [mem_subcubeFinset_iff, Finset.mem_univ, iff_true]
      intro j a hja
      have hj : j ∉ Set.range f := fun ⟨k, _⟩ ↦ Fin.elim0 (Fin.cast (geomSum_zero q) k)
      rw [insertStarCols_apply_not_mem_range _ f ⟨0, by simp⟩ hj] at hja
      cases hja
  | succ m ih =>
    intro f
    set j₀ := f ⟨0, by rw [geomSum_succ']; omega⟩
    have hsub_eq : ∀ (a : Fin q) (i' : Fin (q ^ m)),
        subcubeFinset (insertStarCols (fractalMatrix q (m + 1)) f
          (fractalRowEquiv q m (a, i'))) =
        (subcubeFinset (insertStarCols (fractalMatrix q m) (branchSlice f a) i')).filter
          fun v ↦ v j₀ = a := by
      intro a i'
      ext v
      rw [Finset.mem_filter, mem_subcubeFinset_iff, mem_subcubeFinset_iff]
      constructor
      · intro hv
        refine ⟨fun j c hjc ↦ ?_, ?_⟩
        · by_cases hj : ∃ k' : Fin (geomSum q m), branchSlice f a k' = j
          · rcases hj with ⟨k', rfl⟩
            rw [insertStarCols_apply] at hjc
            have hk_eq : branchSlice f a k' = f (fractalColEquiv q m (Sum.inr (a, k'))) :=
              branchSlice_eq_apply f a k' (by rw [fractalColEquiv_inr]; ring)
            have h1 := hv (f (fractalColEquiv q m (Sum.inr (a, k')))) c (by
              rw [insertStarCols_apply, fractalMatrix_succ_inr_same]; exact hjc)
            rwa [hk_eq]
          · rw [insertStarCols_apply_not_mem_range _ _ i' (fun ⟨k', hk'⟩ ↦ hj ⟨k', hk'⟩)] at hjc
            cases hjc
        · have h0_eq : j₀ = f (fractalColEquiv q m (Sum.inl ())) :=
            congrArg f (Fin.ext (fractalColEquiv_inl ()).symm)
          rw [h0_eq]
          exact hv _ a (by rw [insertStarCols_apply, fractalMatrix_succ_inl])
      · rintro ⟨hv, hvj₀⟩ j c hjc
        by_cases hj : ∃ k : Fin (geomSum q (m + 1)), f k = j
        · rcases hj with ⟨k, rfl⟩
          rw [insertStarCols_apply] at hjc
          rcases (fractalColEquiv q m).surjective k with ⟨x, rfl⟩
          cases x with
          | inl u =>
            have hu : u = () := Subsingleton.elim u ()
            subst hu
            rw [fractalMatrix_succ_inl] at hjc
            have h0_eq : f (fractalColEquiv q m (Sum.inl ())) = j₀ :=
              congrArg f (Fin.ext (fractalColEquiv_inl ()))
            rw [h0_eq, hvj₀, Option.some.inj hjc]
          | inr pC =>
            rcases pC with ⟨b, k'⟩
            by_cases hba : b = a
            · subst hba
              rw [fractalMatrix_succ_inr_same] at hjc
              have hk_eq : f (fractalColEquiv q m (Sum.inr (b, k'))) = branchSlice f b k' :=
                (branchSlice_eq_apply f b k' (by rw [fractalColEquiv_inr]; ring)).symm
              rw [hk_eq]
              exact hv (branchSlice f b k') c (by rw [insertStarCols_apply]; exact hjc)
            · rw [fractalMatrix_succ_inr_ne q m hba] at hjc
              cases hjc
        · rw [insertStarCols_apply_not_mem_range _ f _ (fun ⟨k, hk⟩ ↦ hj ⟨k, hk⟩)] at hjc
          cases hjc
    ext S
    rw [mem_rowSet_iff, cutPartition_succ, Finset.mem_biUnion]
    constructor
    · rintro ⟨i, rfl⟩
      rcases (fractalRowEquiv q m).surjective i with ⟨⟨a, i'⟩, rfl⟩
      refine ⟨a, Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
      refine ⟨subcubeFinset (insertStarCols (fractalMatrix q m) (branchSlice f a) i'), ?_,
        (hsub_eq a i').symm⟩
      rw [← ih (branchSlice f a), mem_rowSet_iff]
      exact ⟨i', rfl⟩
    · rintro ⟨a, _, hSa⟩
      rw [Finset.mem_image] at hSa
      rcases hSa with ⟨T, hT, rfl⟩
      rw [← ih (branchSlice f a), mem_rowSet_iff] at hT
      rcases hT with ⟨i', rfl⟩
      exact ⟨fractalRowEquiv q m (a, i'), hsub_eq a i'⟩

end CutInsertionLink

/-! ### Worked Matrix Benchmarks from the Paper (Sections 2–5, Figs. 1, 4, 5, 6) -/

section ConcreteBenchmarks

private lemma isEquidimPartitionMatrix_of_pairwise_disjoint {q r n m : ℕ} (hq : 1 ≤ q)
    {M : StarMatrix q r n} (hmn : m ≤ n) (hr : r = q ^ m)
    (hfix : ∀ i : Fin r, fixedCount (M i) = m)
    (hsep : ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ →
      ∃ j : Fin n, ∃ a b : Fin q, M i₁ j = some a ∧ M i₂ j = some b ∧ a ≠ b) :
    IsEquidimPartitionMatrix M m := by
  refine ⟨?_, hfix⟩
  have hdisj : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
      fun i ↦ subcubeFinset (M i) := fun i₁ _ i₂ _ hne ↦
    (disjoint_subcubeFinset_iff hq (M i₁) (M i₂)).mpr (hsep i₁ i₂ hne)
  let U : Finset (Fin n → Fin q) := (Finset.univ : Finset (Fin r)).biUnion
    fun i ↦ subcubeFinset (M i)
  have hU_card : U.card = q ^ n := by
    calc U.card = ∑ i : Fin r, (subcubeFinset (M i)).card := Finset.card_biUnion hdisj
      _ = ∑ i : Fin r, q ^ (n - fixedCount (M i)) :=
          Finset.sum_congr rfl fun i _ ↦ card_subcubeFinset (M i)
      _ = ∑ _i : Fin r, q ^ (n - m) := Finset.sum_congr rfl fun i _ ↦ by rw [hfix i]
      _ = r * q ^ (n - m) := by simp
      _ = q ^ m * q ^ (n - m) := by rw [hr]
      _ = q ^ (m + (n - m)) := (pow_add q m (n - m)).symm
      _ = q ^ n := by rw [Nat.add_sub_of_le hmn]
  have hU_univ : U = Finset.univ := Finset.eq_univ_of_card U (by simpa using hU_card)
  intro v
  have hvU : v ∈ U := hU_univ ▸ Finset.mem_univ v
  rw [Finset.mem_biUnion] at hvU
  rcases hvU with ⟨i, _, hi⟩
  refine ⟨i, hi, fun i' hi' ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj (Finset.mem_univ i') (Finset.mem_univ i) hne) hi' hi

/-- Explicit subcube pattern `(0, *, 1, 0, *)` in $\mathbf{Z}_2^5$ contains $4$ vectors. -/
lemma section2Example_card :
    (subcubeFinset (![some 0, none, some 1, some 0, none] : StarPattern 2 5)).card = 4 := by
  decide

/-- Rivest's $8 \times 4$ associative block design star matrix over $\mathbf{Z}_2$,
where every column contains stars (`colSize = 6 < 8`). -/
def rivestMatrix : StarMatrix 2 8 4 :=
  ![ ![some 0, some 0, none, some 0],
     ![some 1, some 0, some 0, none],
     ![none, some 1, some 0, some 0],
     ![some 1, none, some 1, some 0],
     ![some 1, some 1, none, some 1],
     ![some 0, some 1, some 1, none],
     ![none, some 0, some 1, some 1],
     ![some 0, none, some 0, some 1] ]

lemma rivestMatrix_isEquidimPartitionMatrix : IsEquidimPartitionMatrix rivestMatrix 3 :=
  isEquidimPartitionMatrix_of_pairwise_disjoint (by omega) (by omega) rfl
    (by decide) (by decide)

lemma rivestMatrix_isPartitionMatrix : IsPartitionMatrix rivestMatrix :=
  rivestMatrix_isEquidimPartitionMatrix.isPartitionMatrix

lemma rivestMatrix_isAPrimitiveMatrix : IsAPrimitiveMatrix rivestMatrix := by
  intro j
  rw [← Finset.card_pos]
  fin_cases j <;> decide

lemma rivestMatrix_colSize (j : Fin 4) : colSize rivestMatrix j = 6 := by
  fin_cases j <;> decide

lemma rivestMatrix_not_isFractal : ¬ IsFractalMatrix rivestMatrix := by
  rintro ⟨m, eR, eC, _⟩
  have h1 : 8 = 2 ^ m := by simpa using Fintype.card_congr eR
  have h2 : 4 = geomSum 2 m := by simpa using Fintype.card_congr eC
  have hm : m = 3 := by
    by_contra hne
    have hlt : m < 3 ∨ 3 < m := lt_or_gt_of_ne hne
    rcases hlt with h | h
    · have : 2 ^ m < 2 ^ 3 := Nat.pow_lt_pow_right (by omega) h; omega
    · have : 2 ^ 3 < 2 ^ m := Nat.pow_lt_pow_right (by omega) h; omega
  subst hm
  have h3 : geomSum 2 3 = 7 := by
    rw [geomSum_succ', geomSum_succ', geomSum_one]
  omega

/-- Banging Rivest's $8 \times 4$ matrix at column `0` with `0` increases column count to `6`. -/
lemma rivestMatrix_bang_zero_zero_card :
    bangKeepCard rivestMatrix rivestMatrix_isEquidimPartitionMatrix 0 0 = 6 := by
  rw [bang_vanished_cols_subset]
  decide

lemma rivestMatrix_expandable :
    ¬ IsNonExpandable rivestMatrix rivestMatrix_isEquidimPartitionMatrix := by
  intro hne
  have hle := hne.2 0 0
  rw [rivestMatrix_bang_zero_zero_card] at hle
  omega

/-- An $8 \times 6$ star matrix over $\mathbf{Z}_2$, featuring a size-$4$ transfractal
in rows `{4, 5, 6, 7}` and columns `{3, 4, 5}` with leading column `3`. -/
def fig4Matrix : StarMatrix 2 8 6 :=
  ![ ![some 0, some 0, some 0, none, none, none],
     ![some 0, some 0, some 1, none, none, none],
     ![some 0, some 1, some 0, none, none, none],
     ![some 0, some 1, some 1, none, none, none],
     ![some 1, none, none, some 0, some 0, none],
     ![some 1, none, none, some 0, some 1, none],
     ![some 1, none, none, some 1, none, some 0],
     ![some 1, none, none, some 1, none, some 1] ]

private def fig4RowEquiv : ({4, 5, 6, 7} : Finset (Fin 8)) ≃ Fin (2 ^ 2) where
  toFun i := ⟨i.1.1 - 4, by
    rcases i with ⟨x, hx⟩
    fin_cases x <;> simp at hx ⊢⟩
  invFun y := ⟨⟨y.1 + 4, by omega⟩, by fin_cases y <;> decide⟩
  left_inv i := by
    rcases i with ⟨x, hx⟩
    fin_cases x <;> simp at hx ⊢
  right_inv y := by
    fin_cases y <;> rfl

private lemma geomSum_two_two : geomSum 2 2 = 3 := by
  rw [geomSum_succ', geomSum_one]

private def fig4ColEquiv3 : ({3, 4, 5} : Finset (Fin 6)) ≃ Fin 3 where
  toFun j := ⟨j.1.1 - 3, by
    rcases j with ⟨y, hy⟩
    fin_cases y <;> simp at hy ⊢⟩
  invFun k := ⟨⟨k.1 + 3, by omega⟩, by fin_cases k <;> decide⟩
  left_inv j := by
    rcases j with ⟨y, hy⟩
    fin_cases y <;> simp at hy ⊢
  right_inv k := by
    fin_cases k <;> rfl

lemma fig4Matrix_isEquidimPartitionMatrix : IsEquidimPartitionMatrix fig4Matrix 3 :=
  isEquidimPartitionMatrix_of_pairwise_disjoint (by omega) (by omega) rfl
    (by decide) (by decide)

lemma fig4Matrix_isPartitionMatrix : IsPartitionMatrix fig4Matrix :=
  fig4Matrix_isEquidimPartitionMatrix.isPartitionMatrix

lemma fig4Matrix_isAPrimitiveMatrix : IsAPrimitiveMatrix fig4Matrix := by
  intro j
  rw [← Finset.card_pos]
  fin_cases j <;> decide

lemma fig4Matrix_transfractal :
    IsTransfractal fig4Matrix ({4, 5, 6, 7} : Finset (Fin 8)) ({3, 4, 5} : Finset (Fin 6)) ∧
      IsLeadingCol fig4Matrix ({4, 5, 6, 7} : Finset (Fin 8)) ({3, 4, 5} : Finset (Fin 6)) 3 := by
  refine ⟨⟨by decide, 2, fig4RowEquiv, fig4ColEquiv3.trans (finCongr geomSum_two_two.symm),
    fun i j ↦ ?_⟩, ⟨by decide, by decide⟩⟩
  rw [fractalMatrix_two_two]
  rcases i with ⟨x, hx⟩
  rcases j with ⟨y, hy⟩
  fin_cases x <;> simp at hx <;> fin_cases y <;> simp at hy <;> rfl

/-- An $8 \times 6$ star matrix over $\mathbf{Z}_2$ obtained by banging Rivest's $8 \times 4$
matrix at column `0` with symbol `0`. -/
def fig5Matrix : StarMatrix 2 8 6 :=
  ![ ![some 0, none, some 0, some 0, none, none],
     ![some 0, none, some 0, some 1, none, none],
     ![some 1, some 0, some 0, none, none, none],
     ![some 1, some 1, none, none, some 0, none],
     ![some 1, some 1, none, none, some 1, none],
     ![some 0, some 1, some 1, none, none, none],
     ![none, some 0, some 1, none, none, some 0],
     ![none, some 0, some 1, none, none, some 1] ]

lemma fig5Matrix_isEquidimPartitionMatrix : IsEquidimPartitionMatrix fig5Matrix 3 :=
  isEquidimPartitionMatrix_of_pairwise_disjoint (by omega) (by omega) rfl
    (by decide) (by decide)

lemma fig5Matrix_isPartitionMatrix : IsPartitionMatrix fig5Matrix :=
  fig5Matrix_isEquidimPartitionMatrix.isPartitionMatrix

lemma fig5Matrix_isAPrimitiveMatrix : IsAPrimitiveMatrix fig5Matrix := by
  intro j
  rw [← Finset.card_pos]
  fin_cases j <;> decide

/-- Banging `fig5Matrix` ($8 \times 6$) at column `0` with `0` increases column count to `7`. -/
lemma fig5Matrix_bang_zero_zero_card :
    bangKeepCard fig5Matrix fig5Matrix_isEquidimPartitionMatrix 0 0 = 7 := by
  rw [bang_vanished_cols_subset]
  decide

/-- An $8 \times 7$ fractal star matrix over $\mathbf{Z}_2$ obtained by a second bang at column
`0` with symbol `0`. -/
def fig6Matrix : StarMatrix 2 8 7 :=
  ![ ![none, some 0, some 0, none, some 0, none, none],
     ![none, some 0, some 0, none, some 1, none, none],
     ![none, some 0, some 1, none, none, some 0, none],
     ![none, some 0, some 1, none, none, some 1, none],
     ![some 1, some 1, none, none, none, none, some 0],
     ![some 1, some 1, none, none, none, none, some 1],
     ![some 0, some 1, none, some 0, none, none, none],
     ![some 0, some 1, none, some 1, none, none, none] ]

private def fig6RowPerm : Equiv.Perm (Fin 8) where
  toFun := ![0, 1, 2, 3, 6, 7, 4, 5]
  invFun := ![0, 1, 2, 3, 6, 7, 4, 5]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def fig6ColTau : Equiv.Perm (Fin 7) where
  toFun := ![4, 0, 1, 5, 2, 3, 6]
  invFun := ![1, 2, 4, 5, 0, 3, 6]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma geomSum_two_three : geomSum 2 3 = 7 := by
  rw [geomSum_succ', geomSum_succ', geomSum_one]

private def fig6ColPerm : Fin 7 ≃ Fin (geomSum 2 3) :=
  fig6ColTau.trans (finCongr geomSum_two_three.symm)

lemma fig6Matrix_isFractalMatrix : IsFractalMatrix fig6Matrix := by
  refine ⟨3, fig6RowPerm.trans (finCongr (by norm_num)), fig6ColPerm, fun i j ↦ ?_⟩
  rw [fractalMatrix_two_three]
  fin_cases i <;> fin_cases j <;> decide

end ConcreteBenchmarks

end Papers.arxiv_2411_04479
