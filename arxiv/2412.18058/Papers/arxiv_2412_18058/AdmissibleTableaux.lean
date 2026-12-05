module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martha Du Preez, William Q. Erickson,
   Jonathan Feigert, Markus Hunziker, Jonathan Meddaugh, Mitchell Minyard, Mark R. Sepanski,
   Kyle Rosengartner, "Robinson-Schensted shapes arising from cycle decompositions",
   arXiv:2412.18058 (v1), https://arxiv.org/abs/2412.18058. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18058.Defs

/-!
# Characterization of Admissible Tableaux via Inverse Robinson--Schensted

This module proves Proposition 3.2 and Corollary 3.3 of `arXiv:2412.18058v1` under standard Lean
axioms: a
standard Young tableau `Q` of shape `λ` is admissible (`IsAdmissible Q`) if and only if for every
standard Young tableau `P` of shape `λ`, `P` is obtained from `colReverse Q.toTableau`
($Q^\uparrow$) by relabeling with `(TauCeti.rsk n).symm ⟨lam, P, Q⟩`. Consequently, whenever `Q` is
admissible and `σ · Q^\uparrow` is standard (`P`), `TauCeti.rsk n σ = ⟨lam, P, Q⟩` and
`rskShape σ = lam`.

## Main declarations

- `Papers.arxiv_2412_18058.isAdmissible_iff_forall_robinsonSchensted`: word-level
  Robinson--Schensted characterization of `IsAdmissible`.
- `Papers.arxiv_2412_18058.isAdmissible_iff_forall_rsk_symm`: Proposition 3.2 on
  `YoungDiagram.ofPartition lam` and `(TauCeti.rsk n).symm`.
- `Papers.arxiv_2412_18058.isAdmissible_iff_forall_rsk_symm_shapePartition`: `YoungDiagram`-level
  formulation via `TauCeti.shapePartition`.
- `Papers.arxiv_2412_18058.IsAdmissible.rsk_eq_of_relabelOfCard`,
  `Papers.arxiv_2412_18058.IsAdmissible.rsk_fst_eq_of_relabelOfCard`,
  `Papers.arxiv_2412_18058.IsAdmissible.rskShape_eq_of_relabelOfCard`: Corollary 3.3.

## Source correspondence

Formalizes Section 3 (`main.tex:524-590`) of `arXiv:2412.18058v1`:

- `\label{prop:MM}` (`main.tex:524-582`): `isAdmissible_iff_forall_rsk_symm`,
  `isAdmissible_iff_forall_rsk_symm_shapePartition`,
  `isAdmissible_iff_forall_robinsonSchensted`.
- `\label{corollary:MM column-canonical}` (`main.tex:584-590`):
  `IsAdmissible.rsk_eq_of_relabelOfCard`, `IsAdmissible.rsk_fst_eq_of_relabelOfCard`,
  `IsAdmissible.rskShape_eq_of_relabelOfCard`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_18058

open TauCeti

section InverseRSK

variable {μ : YoungDiagram}

private theorem apply_mk_eq (T : StandardYoungTableau μ) {i₁ j₁ i₂ j₂ : ℕ}
    {h₁ : (i₁, j₁) ∈ μ} {h₂ : (i₂, j₂) ∈ μ} (hi : i₁ = i₂) (hj : j₁ = j₂) :
    T ⟨(i₁, j₁), h₁⟩ = T ⟨(i₂, j₂), h₂⟩ := congrArg T (Subtype.ext (Prod.ext hi hj))

private theorem apply_rowIndex_colIndex (Q : StandardYoungTableau μ) (x : Fin μ.card) :
    Q ⟨(YoungTableau.rowIndex Q.toTableau x, YoungTableau.colIndex Q.toTableau x),
      YoungTableau.rowIndex_colIndex_mem Q.toTableau x⟩ = x := by
  have hc : (⟨(YoungTableau.rowIndex Q.toTableau x, YoungTableau.colIndex Q.toTableau x),
      YoungTableau.rowIndex_colIndex_mem Q.toTableau x⟩ : ↥μ.cells) = Q.toTableau.symm x :=
    Subtype.ext (Prod.ext (YoungTableau.rowIndex_def Q.toTableau x)
      (YoungTableau.colIndex_def Q.toTableau x))
  rw [← StandardYoungTableau.toTableau_apply, hc, Equiv.apply_symm_apply]

private theorem lt_card_filter_range_iff {N : ℕ} {p : ℕ → Prop} [DecidablePred p]
    (hdown : ∀ ⦃a b : ℕ⦄, a < b → b < N → p b → p a) {k : ℕ} :
    k < ((Finset.range N).filter p).card ↔ k < N ∧ p k := by
  have heq : (Finset.range N).filter p = Finset.range ((Finset.range N).filter p).card := by
    refine Finset.eq_of_subset_of_card_le (fun b hb ↦ ?_) (by rw [Finset.card_range])
    have hbN : b < N := Finset.mem_range.mp (Finset.mem_of_mem_filter b hb)
    have hpb : p b := (Finset.mem_filter.mp hb).2
    have hsub : Finset.range (b + 1) ⊆ (Finset.range N).filter p := fun a ha ↦ by
      have hab : a ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hab.trans_lt hbN),
        hab.eq_or_lt.elim (fun h ↦ h ▸ hpb) (fun hlt ↦ hdown hlt hbN hpb)⟩
    have hcard := Finset.card_le_card hsub; rw [Finset.card_range] at hcard
    exact Finset.mem_range.mpr hcard
  rw [← Finset.mem_range, ← heq, Finset.mem_filter, Finset.mem_range]

private def prefixColLen {μ : YoungDiagram} (Q : StandardYoungTableau μ) (m j : ℕ) : ℕ :=
  ((Finset.range (μ.colLen j)).filter fun r ↦
    if hr : r < μ.colLen j then (Q ⟨(r, j), YoungDiagram.mem_iff_lt_colLen.mpr hr⟩).val < m
    else False).card

private abbrev prefixRowLen (Q : StandardYoungTableau μ) (m t : ℕ) : ℕ :=
  prefixColLen Q.transpose m t

private theorem lt_prefixColLen_iff {μ : YoungDiagram} (Q : StandardYoungTableau μ) (m j r : ℕ) :
    r < prefixColLen Q m j ↔
      ∃ hr : r < μ.colLen j, (Q ⟨(r, j), YoungDiagram.mem_iff_lt_colLen.mpr hr⟩).val < m := by
  rw [prefixColLen, lt_card_filter_range_iff]
  · exact ⟨fun ⟨hr, h⟩ ↦ ⟨hr, by simpa [hr] using h⟩, fun ⟨hr, h⟩ ↦ ⟨hr, by simpa [hr] using h⟩⟩
  · intro a b hab hbN hpb
    simp only [hbN, ↓reduceDIte] at hpb; simp only [hab.trans hbN, ↓reduceDIte]
    exact (Fin.lt_def.mp (Q.col_strict hab (YoungDiagram.mem_iff_lt_colLen.mpr hbN))).trans hpb

private theorem lt_prefixColLen_iff_lt_prefixRowLen (Q : StandardYoungTableau μ) (m t j : ℕ) :
    t < prefixColLen Q m j ↔ j < prefixRowLen Q m t := by
  rw [lt_prefixColLen_iff, prefixRowLen, lt_prefixColLen_iff]
  simp only [YoungDiagram.colLen_transpose, StandardYoungTableau.transpose_apply_val,
    Prod.swap_prod_mk]
  exact ⟨fun ⟨ht, h⟩ ↦ ⟨YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr ht),
      h⟩,
    fun ⟨hj, h⟩ ↦ ⟨YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hj), h⟩⟩

private theorem prefixColLen_le_colLen {μ : YoungDiagram} (Q : StandardYoungTableau μ) (m j : ℕ) :
    prefixColLen Q m j ≤ μ.colLen j := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

private theorem prefixColLen_zero {μ : YoungDiagram} (Q : StandardYoungTableau μ) (j : ℕ) :
    prefixColLen Q 0 j = 0 :=
  Nat.eq_zero_of_not_pos fun h ↦ by obtain ⟨_, hlt⟩ := (lt_prefixColLen_iff Q 0 j 0).mp h; omega

private theorem prefixColLen_card {μ : YoungDiagram} (Q : StandardYoungTableau μ) (j : ℕ) :
    prefixColLen Q μ.card j = μ.colLen j := by
  refine le_antisymm (prefixColLen_le_colLen Q μ.card j) ?_
  by_contra hlt; push Not at hlt
  exact Nat.lt_irrefl _ ((lt_prefixColLen_iff Q μ.card j _).mpr ⟨hlt, (Q _).isLt⟩)

private theorem prefixRowLen_card (Q : StandardYoungTableau μ) (t : ℕ) :
    prefixRowLen Q μ.card t = μ.rowLen t := by
  rw [prefixRowLen, ← YoungDiagram.card_transpose μ, prefixColLen_card,
    YoungDiagram.colLen_transpose]

private theorem prefixColLen_eq_rowIndex {μ : YoungDiagram} (Q : StandardYoungTableau μ)
    (x : Fin μ.card) :
    prefixColLen Q x.val (YoungTableau.colIndex Q.toTableau x) =
      YoungTableau.rowIndex Q.toTableau x := by
  set r := YoungTableau.rowIndex Q.toTableau x
  set k := YoungTableau.colIndex Q.toTableau x
  have hmem : (r, k) ∈ μ := YoungTableau.rowIndex_colIndex_mem Q.toTableau x
  have hrk : r < μ.colLen k := YoungDiagram.mem_iff_lt_colLen.mp hmem
  have hQx : Q ⟨(r, k), hmem⟩ = x := apply_rowIndex_colIndex Q x
  refine le_antisymm ?_ ?_
  · by_contra hgt; push Not at hgt
    obtain ⟨_, hlt⟩ := (lt_prefixColLen_iff Q x.val k r).mp hgt; rw [hQx] at hlt; omega
  · rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · omega
    · refine le_trans (by omega : r ≤ (r - 1) + 1) (Nat.succ_le_of_lt
        ((lt_prefixColLen_iff Q x.val k (r - 1)).mpr ⟨by omega, ?_⟩))
      have hlt := Q.col_strict (by omega : r - 1 < r) hmem; rwa [hQx, Fin.lt_def] at hlt

private theorem prefixRowLen_eq_colIndex (Q : StandardYoungTableau μ) (x : Fin μ.card) :
    prefixRowLen Q x.val (YoungTableau.rowIndex Q.toTableau x) =
      YoungTableau.colIndex Q.toTableau x := by
  let x' : Fin μ.transpose.card := Fin.cast (YoungDiagram.card_transpose μ).symm x
  simpa [prefixRowLen, x'] using prefixColLen_eq_rowIndex Q.transpose x'

private theorem prefixColLen_succ {μ : YoungDiagram} (Q : StandardYoungTableau μ)
    (x : Fin μ.card) (j : ℕ) :
    prefixColLen Q (x.val + 1) j =
      prefixColLen Q x.val j + if j = YoungTableau.colIndex Q.toTableau x then 1 else 0 := by
  set r := YoungTableau.rowIndex Q.toTableau x
  set k := YoungTableau.colIndex Q.toTableau x
  have hmem : (r, k) ∈ μ := YoungTableau.rowIndex_colIndex_mem Q.toTableau x
  have hrk : r < μ.colLen k := YoungDiagram.mem_iff_lt_colLen.mp hmem
  have hQx : Q ⟨(r, k), hmem⟩ = x := apply_rowIndex_colIndex Q x
  by_cases hjk : j = k
  · subst hjk; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, prefixColLen_eq_rowIndex Q x]
    change prefixColLen Q (x.val + 1) k = r + 1; refine le_antisymm ?_ ?_
    · by_contra hgt; push Not at hgt
      obtain ⟨hr1, hlt⟩ := (lt_prefixColLen_iff Q (x.val + 1) k (r + 1)).mp hgt
      have hgt' : x < Q ⟨(r + 1, k), YoungDiagram.mem_iff_lt_colLen.mpr hr1⟩ :=
        hQx ▸ Q.col_strict (by omega : r < r + 1) (YoungDiagram.mem_iff_lt_colLen.mpr hr1)
      exact absurd (Fin.lt_def.mp hgt') (by omega)
    · exact Nat.succ_le_of_lt ((lt_prefixColLen_iff Q (x.val + 1) k r).mpr
        ⟨hrk, by rw [hQx]; omega⟩)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk, Nat.add_zero]; refine le_antisymm ?_ ?_
    · by_contra hgt; push Not at hgt
      obtain ⟨hr', hlt⟩ := (lt_prefixColLen_iff Q (x.val + 1) j (prefixColLen Q x.val j)).mp hgt
      have hge : ¬ (Q ⟨(prefixColLen Q x.val j, j),
          YoungDiagram.mem_iff_lt_colLen.mpr hr'⟩).val < x.val :=
        fun h ↦ Nat.lt_irrefl _ ((lt_prefixColLen_iff Q x.val j _).mpr ⟨hr', h⟩)
      have heq : Q ⟨(prefixColLen Q x.val j, j), YoungDiagram.mem_iff_lt_colLen.mpr hr'⟩ = x :=
        Fin.ext (by omega)
      exact hjk (congrArg (fun c : ↥μ.cells ↦ c.1.2) (Q.injective (heq.trans hQx.symm)))
    · rcases Nat.eq_zero_or_pos (prefixColLen Q x.val j) with h0 | hpos
      · omega
      · obtain ⟨hr', hlt⟩ := (lt_prefixColLen_iff Q x.val j (prefixColLen Q x.val j - 1)).mp
          (by omega)
        have := (lt_prefixColLen_iff Q (x.val + 1) j (prefixColLen Q x.val j - 1)).mpr
          ⟨hr', by omega⟩
        omega

private theorem prefixRowLen_succ (Q : StandardYoungTableau μ) (x : Fin μ.card) (t : ℕ) :
    prefixRowLen Q (x.val + 1) t =
      prefixRowLen Q x.val t + if t = YoungTableau.rowIndex Q.toTableau x then 1 else 0 := by
  let x' : Fin μ.transpose.card := Fin.cast (YoungDiagram.card_transpose μ).symm x
  simpa [prefixRowLen, x'] using prefixColLen_succ Q.transpose x' t

private def prefixRows (P Q : StandardYoungTableau μ) (m : ℕ) : List (List (Fin μ.card)) :=
  List.ofFn fun t : Fin (prefixColLen Q m 0) ↦
    List.ofFn fun j : Fin (prefixRowLen Q m t.val) ↦
      P ⟨(μ.colLen j.val - prefixColLen Q m j.val + t.val, j.val),
        YoungDiagram.mem_iff_lt_colLen.mpr (by
          have htj := (lt_prefixColLen_iff_lt_prefixRowLen Q m t.val j.val).mpr j.isLt
          have hle := prefixColLen_le_colLen Q m j.val; omega)⟩

@[simp]
private theorem length_prefixRows (P Q : StandardYoungTableau μ) (m : ℕ) :
    (prefixRows P Q m).length = prefixColLen Q m 0 := by unfold prefixRows; simp

@[simp]
private theorem length_getElem_prefixRows (P Q : StandardYoungTableau μ) (m t : ℕ)
    (ht : t < (prefixRows P Q m).length) :
    ((prefixRows P Q m)[t]'ht).length = prefixRowLen Q m t := by
  revert ht; unfold prefixRows; intro ht; simp

private theorem getElem_getElem_prefixRows (P Q : StandardYoungTableau μ) (m t j : ℕ)
    (ht : t < (prefixRows P Q m).length) (hj : j < ((prefixRows P Q m)[t]'ht).length) :
    ((prefixRows P Q m)[t]'ht)[j]'hj =
      P ⟨(μ.colLen j - prefixColLen Q m j + t, j), YoungDiagram.mem_iff_lt_colLen.mpr (by
        have hj' : j < prefixRowLen Q m t := by rwa [length_getElem_prefixRows] at hj
        have htj := (lt_prefixColLen_iff_lt_prefixRowLen Q m t j).mpr hj'
        have hle := prefixColLen_le_colLen Q m j; omega)⟩ := by
  revert hj ht; unfold prefixRows; intro ht hj; simp

private theorem prefixRows_zero (P Q : StandardYoungTableau μ) : prefixRows P Q 0 = [] :=
  List.eq_nil_of_length_eq_zero (by rw [length_prefixRows, prefixColLen_zero])

private theorem prefixRows_card (P Q : StandardYoungTableau μ) :
    prefixRows P Q μ.card = P.toRows := by
  refine List.ext_getElem (by simp [prefixColLen_card]) fun t ht₁ ht₂ ↦ ?_
  refine List.ext_getElem (by simp [prefixRowLen_card]) fun j hj₁ hj₂ ↦ ?_
  have hL := getElem_getElem_prefixRows P Q μ.card t j ht₁ hj₁
  have hj : j < μ.rowLen t := by
    simpa only [StandardYoungTableau.getElem_toRows, List.length_ofFn] using hj₂
  have hR : (P.toRows[t]'ht₂)[j]'hj₂ = P ⟨(t, j), YoungDiagram.mem_iff_lt_rowLen.mpr hj⟩ := by
    simp [StandardYoungTableau.getElem_toRows]
  have hcol := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hj)
  rw [hL, hR]; exact apply_mk_eq P (by rw [prefixColLen_card]; omega) rfl

private def IsLocalAdmissibleAt (Q : StandardYoungTableau μ) (x : Fin μ.card) : Prop :=
  ∀ ⦃i j₁ j₂ : ℕ⦄ (hj : j₁ < j₂) (hcell : (i, j₂) ∈ μ),
    colReverse Q.toTableau ⟨(i, j₂), hcell⟩ = x →
    colReverse Q.toTableau ⟨(i, j₁), μ.up_left_mem le_rfl hj.le hcell⟩ < x

private theorem colReverse_at_rowIndex_colIndex (Q : StandardYoungTableau μ) (x : Fin μ.card) :
    colReverse Q.toTableau
      ⟨(μ.colLen (YoungTableau.colIndex Q.toTableau x) - 1 -
          YoungTableau.rowIndex Q.toTableau x, YoungTableau.colIndex Q.toTableau x),
        YoungDiagram.mem_iff_lt_colLen.mpr (by
          have := YoungDiagram.mem_iff_lt_colLen.mp
            (YoungTableau.rowIndex_colIndex_mem Q.toTableau x); omega)⟩ = x := by
  simp only [colReverse_apply, colReverseCellsEquiv_apply, StandardYoungTableau.toTableau_apply]
  have hrk := YoungDiagram.mem_iff_lt_colLen.mp (YoungTableau.rowIndex_colIndex_mem Q.toTableau x)
  exact (apply_mk_eq Q (by omega) rfl).trans (apply_rowIndex_colIndex Q x)

private theorem colLen_sub_prefixColLen_le {Q : StandardYoungTableau μ} {x : Fin μ.card}
    (hadm : IsLocalAdmissibleAt Q x) {j : ℕ} (hjk : j < YoungTableau.colIndex Q.toTableau x) :
    μ.colLen j - prefixColLen Q x.val j ≤
      μ.colLen (YoungTableau.colIndex Q.toTableau x) - 1 -
        YoungTableau.rowIndex Q.toTableau x := by
  set r := YoungTableau.rowIndex Q.toTableau x
  set k := YoungTableau.colIndex Q.toTableau x
  have hrk : r < μ.colLen k :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungTableau.rowIndex_colIndex_mem Q.toTableau x)
  have hk_le_j : μ.colLen k ≤ μ.colLen j := μ.colLen_anti j k hjk.le
  have hlt := hadm hjk _ (colReverse_at_rowIndex_colIndex Q x)
  simp only [colReverse_apply, colReverseCellsEquiv_apply,
    StandardYoungTableau.toTableau_apply, Fin.lt_def] at hlt
  have hlt_col : μ.colLen j - 1 - (μ.colLen k - 1 - r) < prefixColLen Q x.val j :=
    (lt_prefixColLen_iff Q x.val j _).mpr ⟨by omega, hlt⟩
  omega

private theorem prefixRow_entry_le {P Q : StandardYoungTableau μ} {x : Fin μ.card}
    (hadm : IsLocalAdmissibleAt Q x) {s j : ℕ} (hs : s ≤ YoungTableau.rowIndex Q.toTableau x)
    (hs0 : s < (prefixRows P Q x.val).length)
    (hj0 : j < ((prefixRows P Q x.val)[s]'hs0).length)
    (hjk : j < YoungTableau.colIndex Q.toTableau x) :
    ((prefixRows P Q x.val)[s]'hs0)[j]'hj0 ≤
      P ⟨(μ.colLen (YoungTableau.colIndex Q.toTableau x) - 1 -
          YoungTableau.rowIndex Q.toTableau x + s, YoungTableau.colIndex Q.toTableau x),
        YoungDiagram.mem_iff_lt_colLen.mpr (by
          have := YoungDiagram.mem_iff_lt_colLen.mp
            (YoungTableau.rowIndex_colIndex_mem Q.toTableau x); omega)⟩ := by
  rw [getElem_getElem_prefixRows P Q x.val s j hs0 hj0]
  have hcol_le := colLen_sub_prefixColLen_le hadm hjk
  have hrk := YoungDiagram.mem_iff_lt_colLen.mp (YoungTableau.rowIndex_colIndex_mem Q.toTableau x)
  set i_m := μ.colLen (YoungTableau.colIndex Q.toTableau x) - 1 -
    YoungTableau.rowIndex Q.toTableau x
  have hcur : (i_m + s, YoungTableau.colIndex Q.toTableau x) ∈ μ :=
    YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have hle_col : P ⟨(μ.colLen j - prefixColLen Q x.val j + s, j),
      YoungDiagram.mem_iff_lt_colLen.mpr (by have := μ.colLen_anti j _ hjk.le; omega)⟩ ≤
      P ⟨(i_m + s, j), μ.up_left_mem le_rfl hjk.le hcur⟩ :=
    (Nat.add_le_add_right hcol_le s).eq_or_lt.elim
      (fun heq ↦ le_of_eq (apply_mk_eq P heq rfl))
      (fun hlt ↦ (P.col_strict hlt (μ.up_left_mem le_rfl hjk.le hcur)).le)
  exact hle_col.trans (P.row_strict hjk hcur).le

private theorem rowBump_prefixRow_of_lt {P Q : StandardYoungTableau μ} {x : Fin μ.card}
    (hadm : IsLocalAdmissibleAt Q x) {s : ℕ} (hs : s < YoungTableau.rowIndex Q.toTableau x)
    (hs0 : s < (prefixRows P Q x.val).length) (hs1 : s < (prefixRows P Q (x.val + 1)).length) :
    rowBump (P ⟨(μ.colLen (YoungTableau.colIndex Q.toTableau x) - 1 -
        YoungTableau.rowIndex Q.toTableau x + s, YoungTableau.colIndex Q.toTableau x),
        YoungDiagram.mem_iff_lt_colLen.mpr (by
          have := YoungDiagram.mem_iff_lt_colLen.mp
            (YoungTableau.rowIndex_colIndex_mem Q.toTableau x); omega)⟩)
      ((prefixRows P Q x.val)[s]'hs0) =
      ((prefixRows P Q (x.val + 1))[s]'hs1,
        some (P ⟨(μ.colLen (YoungTableau.colIndex Q.toTableau x) - 1 -
          YoungTableau.rowIndex Q.toTableau x + s + 1, YoungTableau.colIndex Q.toTableau x),
          YoungDiagram.mem_iff_lt_colLen.mpr (by
            have := YoungDiagram.mem_iff_lt_colLen.mp
              (YoungTableau.rowIndex_colIndex_mem Q.toTableau x); omega)⟩)) := by
  set r := YoungTableau.rowIndex Q.toTableau x
  set k := YoungTableau.colIndex Q.toTableau x
  set i_m := μ.colLen k - 1 - r
  have hrk : r < μ.colLen k :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungTableau.rowIndex_colIndex_mem Q.toTableau x)
  have hnxt : (i_m + s + 1, k) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have hk_len : k < prefixRowLen Q x.val s := by
    rw [← lt_prefixColLen_iff_lt_prefixRowLen, prefixColLen_eq_rowIndex]; exact hs
  have hrow_len_eq : prefixRowLen Q (x.val + 1) s = prefixRowLen Q x.val s := by
    rw [prefixRowLen_succ Q x s, ite_eq_right_iff.mpr fun h ↦ by omega, Nat.add_zero]
  set row0 := (prefixRows P Q x.val)[s]'hs0
  set row1 := (prefixRows P Q (x.val + 1))[s]'hs1
  have hlen0 : row0.length = prefixRowLen Q x.val s := length_getElem_prefixRows P Q x.val s hs0
  have hlen1 : row1.length = prefixRowLen Q x.val s :=
    (length_getElem_prefixRows P Q (x.val + 1) s hs1).trans hrow_len_eq
  refine (rowBump_eq_some_iff _ (P ⟨(i_m + s + 1, k), hnxt⟩) _ _).mpr
    ⟨row0.take k, row0.drop (k + 1), ?_, ?_, ?_, ?_⟩
  · refine (List.take_append_drop k row0).symm.trans ?_
    rw [List.drop_eq_getElem_cons (by omega)]
    refine congrArg (row0.take k ++ · :: row0.drop (k + 1)) ?_
    rw [getElem_getElem_prefixRows]
    have h0 : prefixColLen Q x.val k = r := prefixColLen_eq_rowIndex Q x
    exact apply_mk_eq P (by rw [h0]; omega) rfl
  · refine List.ext_getElem (by simp [hlen0, hlen1]; omega) fun j hj₁ hj₂ ↦ ?_
    have hlen_take : (row0.take k).length = k := by simp [hlen0]; omega
    by_cases hjk : j < k
    · rw [List.getElem_append_left (by omega), List.getElem_take,
        getElem_getElem_prefixRows, getElem_getElem_prefixRows]
      exact apply_mk_eq P (by
        rw [prefixColLen_succ Q x j, ite_eq_right_iff.mpr fun h ↦ by omega, Nat.add_zero]) rfl
    · rw [List.getElem_append_right (by omega)]
      by_cases hjeq : j = k
      · subst hjeq; simp only [hlen_take, Nat.sub_self, List.getElem_cons_zero]
        rw [getElem_getElem_prefixRows]
        have h0 : prefixColLen Q x.val k = r := prefixColLen_eq_rowIndex Q x
        exact apply_mk_eq P (by
          rw [prefixColLen_succ Q x k, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, h0]
          change _ = i_m + s; omega) rfl
      · simp only [hlen_take, List.getElem_cons, show j - k ≠ 0 by omega, ↓reduceDIte,
          List.getElem_drop, show k + 1 + (j - k - 1) = j by omega]
        rw [getElem_getElem_prefixRows, getElem_getElem_prefixRows]
        exact apply_mk_eq P (by
          rw [prefixColLen_succ Q x j, ite_eq_right_iff.mpr fun h ↦ absurd h hjeq,
            Nat.add_zero]) rfl
  · intro z hz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    have hjk : j < k := by simp [hlen0] at hj; omega
    have hj0 : j < row0.length := by rw [hlen0]; exact hjk.trans hk_len
    rw [List.getElem_take]; exact prefixRow_entry_le hadm hs.le hs0 hj0 hjk
  · exact P.col_strict (Nat.lt_succ_self (i_m + s)) hnxt

private theorem rowInsert_prefixRows_step {P Q : StandardYoungTableau μ}
    {ρ : Equiv.Perm (Fin μ.card)}
    (hP : P.toTableau = YoungTableau.relabel ρ (colReverse Q.toTableau))
    (x : Fin μ.card) (hadm : IsLocalAdmissibleAt Q x) :
    rowInsert (ρ x) (prefixRows P Q x.val) = prefixRows P Q (x.val + 1) ∧
      rowInsertIndex (ρ x) (prefixRows P Q x.val) = YoungTableau.rowIndex Q.toTableau x := by
  set r := YoungTableau.rowIndex Q.toTableau x
  set k := YoungTableau.colIndex Q.toTableau x
  set i_m := μ.colLen k - 1 - r
  have hrk : r < μ.colLen k :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungTableau.rowIndex_colIndex_mem Q.toTableau x)
  have hρx : ρ x = P ⟨(i_m, k), YoungDiagram.mem_iff_lt_colLen.mpr (by omega)⟩ := by
    rw [← StandardYoungTableau.toTableau_apply, hP, YoungTableau.relabel_apply,
      colReverse_at_rowIndex_colIndex Q x]
  have hr_le_len0 : r ≤ (prefixRows P Q x.val).length := by
    rw [length_prefixRows]; rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · have h0 : prefixColLen Q x.val k = r := prefixColLen_eq_rowIndex Q x; rw [hk0] at h0; omega
    · exact le_of_lt ((lt_prefixColLen_iff_lt_prefixRowLen Q x.val r 0).mpr
        (by rw [prefixRowLen_eq_colIndex Q x]; exact hkpos))
  have hdrop : ∀ u : ℕ, (hu : u ≤ r) →
      rowInsert (P ⟨(i_m + (r - u), k), YoungDiagram.mem_iff_lt_colLen.mpr (by omega)⟩)
          ((prefixRows P Q x.val).drop (r - u)) = (prefixRows P Q (x.val + 1)).drop (r - u) ∧
        rowInsertIndex (P ⟨(i_m + (r - u), k), YoungDiagram.mem_iff_lt_colLen.mpr (by omega)⟩)
          ((prefixRows P Q x.val).drop (r - u)) = u := by
    intro u hu
    induction u with
    | zero =>
      dsimp only [Nat.sub_zero]
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · have hlen0 : (prefixRows P Q x.val).length = r := by
          rw [length_prefixRows, ← hk0]; exact prefixColLen_eq_rowIndex Q x
        have hlen1 : (prefixRows P Q (x.val + 1)).length = r + 1 := by
          rw [length_prefixRows, ← hk0, prefixColLen_succ Q x k,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h, prefixColLen_eq_rowIndex Q x]
        rw [List.drop_of_length_le (by omega), rowInsert_nil, rowInsertIndex_nil]
        refine ⟨?_, rfl⟩
        rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega)]
        have hrowlen1 : prefixRowLen Q (x.val + 1) r = 1 := by
          have h0 : prefixRowLen Q x.val r = k := prefixRowLen_eq_colIndex Q x
          rw [prefixRowLen_succ Q x r, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, h0, hk0]
        refine congrArg (· :: []) (List.ext_getElem (by simp [hrowlen1]) fun j hj₁ _ ↦ ?_)
        obtain rfl : j = 0 := by simp at hj₁; omega
        rw [List.getElem_singleton, getElem_getElem_prefixRows]
        have h0 : prefixColLen Q x.val k = r := prefixColLen_eq_rowIndex Q x
        exact apply_mk_eq P (by
          rw [← hk0, prefixColLen_succ Q x k, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, h0]
          omega) hk0
      · have hr_lt0 : r < (prefixRows P Q x.val).length := by
          rw [length_prefixRows]; exact (lt_prefixColLen_iff_lt_prefixRowLen Q x.val r 0).mpr
            (by rw [prefixRowLen_eq_colIndex Q x]; exact hkpos)
        have hlen_eq : (prefixRows P Q (x.val + 1)).length = (prefixRows P Q x.val).length := by
          rw [length_prefixRows, length_prefixRows, prefixColLen_succ Q x 0,
            ite_eq_right_iff.mpr fun h ↦ by omega, Nat.add_zero]
        have hr_lt1 : r < (prefixRows P Q (x.val + 1)).length := hlen_eq ▸ hr_lt0
        rw [List.drop_eq_getElem_cons hr_lt0, List.drop_eq_getElem_cons hr_lt1]
        have hforall_le : ∀ z ∈ (prefixRows P Q x.val)[r]'hr_lt0,
            z ≤ P ⟨(i_m + r, k), YoungDiagram.mem_iff_lt_colLen.mpr (by omega)⟩ := fun z hz ↦ by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
          exact prefixRow_entry_le hadm le_rfl hr_lt0 hj
            (by rwa [length_getElem_prefixRows, prefixRowLen_eq_colIndex Q x] at hj)
        have hnone := (rowBump_snd_eq_none_iff _ _).mpr hforall_le
        rw [rowInsert_cons_of_eq_none _ hnone, rowInsertIndex_cons_of_eq_none _ hnone,
          congrArg Prod.fst (rowBump_of_forall_le _ _ hforall_le)]
        refine ⟨congrArg₂ List.cons ?_ ?_, rfl⟩
        · have hrow_r0 : prefixRowLen Q x.val r = k := prefixRowLen_eq_colIndex Q x
          have hrow_r1 : prefixRowLen Q (x.val + 1) r = k + 1 := by
            rw [prefixRowLen_succ Q x r, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hrow_r0]
          refine List.ext_getElem (by simp [hrow_r0, hrow_r1]) fun j _ hj₂ ↦ ?_
          have hj_bound : j < k + 1 := by rwa [length_getElem_prefixRows, hrow_r1] at hj₂
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj_bound with hjk | rfl
          · rw [List.getElem_append_left (by rw [length_getElem_prefixRows, hrow_r0]; exact hjk),
              getElem_getElem_prefixRows, getElem_getElem_prefixRows]
            exact apply_mk_eq P (by
              rw [prefixColLen_succ Q x j, ite_eq_right_iff.mpr fun h ↦ by omega]; omega) rfl
          · rw [List.getElem_append_right (by simp [hrow_r0])]
            simp only [length_getElem_prefixRows, hrow_r0, Nat.sub_self, List.getElem_singleton]
            rw [getElem_getElem_prefixRows]
            have h0 : prefixColLen Q x.val k = r := prefixColLen_eq_rowIndex Q x
            exact apply_mk_eq P (by
              rw [prefixColLen_succ Q x k, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, h0]
              omega) rfl
        · refine List.ext_getElem (by simp [hlen_eq]) fun d hd₁ hd₂ ↦ ?_
          rw [List.getElem_drop, List.getElem_drop]
          have hrow_t :
              prefixRowLen Q (x.val + 1) (r + 1 + d) = prefixRowLen Q x.val (r + 1 + d) := by
            rw [prefixRowLen_succ Q x (r + 1 + d),
              ite_eq_right_iff.mpr fun h ↦ by omega, Nat.add_zero]
          have hrow_le_k : prefixRowLen Q x.val (r + 1 + d) ≤ k := by
            by_contra hgt; push Not at hgt
            have htk := (lt_prefixColLen_iff_lt_prefixRowLen Q x.val (r + 1 + d) k).mpr hgt
            rw [prefixColLen_eq_rowIndex Q x] at htk; omega
          refine List.ext_getElem (by rw [length_getElem_prefixRows, length_getElem_prefixRows,
            hrow_t]) fun j hj₁ _ ↦ ?_
          have hjk : j < k := lt_of_lt_of_le (by simpa using hj₁) hrow_le_k
          rw [getElem_getElem_prefixRows, getElem_getElem_prefixRows]
          exact apply_mk_eq P (by
            rw [prefixColLen_succ Q x j, ite_eq_right_iff.mpr fun h ↦ by omega]; omega) rfl
    | succ u ih =>
      obtain ⟨ih₁, ih₂⟩ := ih (by omega)
      set s := r - (u + 1)
      have hs_lt_r : s < r := by omega
      have hs_succ : r - u = s + 1 := by omega
      have hs0 : s < (prefixRows P Q x.val).length := lt_of_lt_of_le hs_lt_r hr_le_len0
      have hs1 : s < (prefixRows P Q (x.val + 1)).length := by
        rw [length_prefixRows] at hs0 ⊢; rw [prefixColLen_succ]; omega
      have hbump := rowBump_prefixRow_of_lt (P := P) hadm hs_lt_r hs0 hs1
      have him_s : (i_m + s, k) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
      have hsome : (rowBump (P ⟨(i_m + s, k), him_s⟩) ((prefixRows P Q x.val)[s]'hs0)).2 =
          some (P ⟨(i_m + (s + 1), k), YoungDiagram.mem_iff_lt_colLen.mpr (by omega)⟩) := by
        simpa only [Nat.add_assoc] using congrArg Prod.snd hbump
      rw [List.drop_eq_getElem_cons hs0, List.drop_eq_getElem_cons hs1,
        rowInsert_cons_of_eq_some _ hsome, rowInsertIndex_cons_of_eq_some _ hsome,
        congrArg Prod.fst hbump]
      simp only [hs_succ] at ih₁ ih₂; exact ⟨congrArg _ ih₁, by rw [ih₂]⟩
  obtain ⟨hins, hidx⟩ := hdrop r le_rfl
  simp only [Nat.sub_self, List.drop_zero, Nat.add_zero] at hins hidx
  rw [hρx]; exact ⟨hins, hidx⟩

private theorem robinsonSchensted_take_of_local_admissible {P Q : StandardYoungTableau μ}
    {ρ : Equiv.Perm (Fin μ.card)}
    (hP : P.toTableau = YoungTableau.relabel ρ (colReverse Q.toTableau))
    {M : ℕ} (hM : M ≤ μ.card) (hAdm : ∀ ⦃x : Fin μ.card⦄, x.val < M → IsLocalAdmissibleAt Q x) :
    robinsonSchensted ((List.ofFn ρ).take M) = (prefixRows P Q M, Q.rowWord.take M) := by
  induction M with
  | zero => simp [prefixRows_zero]
  | succ m ih =>
    have hm : m < μ.card := Nat.lt_of_succ_le hM
    have ihm := ih (Nat.le_of_succ_le hM) fun x hx ↦ hAdm (Nat.lt_succ_of_lt hx)
    have htake_ρ : (List.ofFn ρ).take (m + 1) = (List.ofFn ρ).take m ++ [ρ ⟨m, hm⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hm]), Option.toList_some,
        List.getElem_ofFn]
    have htake_Q : Q.rowWord.take (m + 1) =
        Q.rowWord.take m ++ [YoungTableau.rowIndex Q.toTableau ⟨m, hm⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hm]), Option.toList_some,
        StandardYoungTableau.getElem_rowWord]
    obtain ⟨hins, hidx⟩ := rowInsert_prefixRows_step hP ⟨m, hm⟩ (hAdm (Nat.lt_succ_self m))
    rw [htake_ρ, htake_Q, robinsonSchensted_append_singleton, ihm, hins, hidx]

private theorem length_getD_rowInsertIndex_le_of_lt_getElem {α : Type*} [LinearOrder α]
    {row : List α} {rest : List (List α)} (hrows : (row :: rest).IsTableauRows)
    {x : α} {c : ℕ} (hc : c < row.length) (hx : x < row[c]) :
    ((row :: rest).getD (rowInsertIndex x (row :: rest)) []).length ≤ c := by
  induction rest generalizing row x c with
  | nil =>
    obtain ⟨y, hsome⟩ := Option.ne_none_iff_exists'.mp fun hnone ↦
      not_lt_of_ge ((rowBump_snd_eq_none_iff x row).mp hnone _ (List.getElem_mem hc)) hx
    rw [rowInsertIndex_cons_of_eq_some [] hsome, rowInsertIndex_nil]; simp
  | cons lower rest' ih =>
    obtain ⟨-, -, habove, hrest⟩ := List.isTableauRows_cons.mp hrows
    obtain ⟨y, hsome⟩ := Option.ne_none_iff_exists'.mp fun hnone ↦
      not_lt_of_ge ((rowBump_snd_eq_none_iff x row).mp hnone _ (List.getElem_mem hc)) hx
    obtain ⟨c', hc', -, hrow_c', hpre, -⟩ := exists_set_of_rowBump_snd_eq_some hsome
    have hc'_le_c : c' ≤ c := by by_contra hgt; exact not_lt_of_ge (hpre c (by omega)) hx
    rw [rowInsertIndex_cons_of_eq_some (lower :: rest') hsome]
    change ((lower :: rest').getD (rowInsertIndex y (lower :: rest')) []).length ≤ c
    by_cases hclow : c' < lower.length
    · exact (ih hrest hclow (hrow_c' ▸ habove.getElem_lt c' hc' hclow)).trans hc'_le_c
    · have hanti : Antitone fun i ↦ ((lower :: rest').getD i []).length :=
        antitone_nat_of_succ_le hrest.length_getD_succ_le
      have hle0 := hanti (Nat.zero_le (rowInsertIndex y (lower :: rest')))
      dsimp only at hle0; rw [List.getD_cons_zero] at hle0; omega

private theorem exists_not_robinsonSchensted_of_not_isAdmissible {Q : StandardYoungTableau μ}
    (hQ : ¬ IsAdmissible Q) :
    (robinsonSchensted (List.ofFn (YoungTableau.relabelPerm (colReverse Q.toTableau)
        (StandardYoungTableau.rowSuperstandard μ).toTableau))).2 ≠ Q.rowWord := by
  classical
  let Bad : ℕ → Prop := fun n ↦
    ∃ hn : n < μ.card, ∃ (i j₁ j₂ : ℕ) (hj : j₁ < j₂) (hcell : (i, j₂) ∈ μ),
      colReverse Q.toTableau ⟨(i, j₂), hcell⟩ = ⟨n, hn⟩ ∧
        ¬ colReverse Q.toTableau ⟨(i, j₁), μ.up_left_mem le_rfl hj.le hcell⟩ < ⟨n, hn⟩
  have hexBad : ∃ n, Bad n := by
    rw [isAdmissible_iff] at hQ; push Not at hQ
    obtain ⟨i, j₁, j₂, hj, hcell, hle⟩ := hQ
    let x := colReverse Q.toTableau ⟨(i, j₂), hcell⟩
    exact ⟨x.val, x.isLt, i, j₁, j₂, hj, hcell, rfl, not_lt.mpr hle⟩
  obtain ⟨hm₀_lt, i_m, j₁, j₂, hj₁₂, hcell_j₂, hQ_j₂, hnotlt_j₁⟩ := Nat.find_spec hexBad
  set m : Fin μ.card := ⟨Nat.find hexBad, hm₀_lt⟩
  have hAdm : ∀ ⦃x : Fin μ.card⦄, x.val < m.val → IsLocalAdmissibleAt Q x :=
    fun x hx i a b hab hcell hQx ↦ by
      by_contra hcon; exact Nat.find_min hexBad hx ⟨x.isLt, i, a, b, hab, hcell, hQx, hcon⟩
  obtain ⟨j, rfl⟩ : ∃ j, j₂ = j + 1 := ⟨j₂ - 1, by omega⟩
  have hm_lt_adj : m < colReverse Q.toTableau
      ⟨(i_m, j), μ.up_left_mem le_rfl (Nat.le_succ j) hcell_j₂⟩ := by
    have hne : colReverse Q.toTableau
        ⟨(i_m, j), μ.up_left_mem le_rfl (Nat.le_succ j) hcell_j₂⟩ ≠ m := fun heq ↦ by
      have hinj := (colReverse Q.toTableau).injective (heq.trans hQ_j₂.symm)
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at hinj; omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj₁₂ with hj₁j | rfl
    · by_contra hle; push Not at hle
      have hlt_m := lt_of_le_of_ne hle hne
      exact hnotlt_j₁ ((hAdm (Fin.lt_def.mp hlt_m) hj₁j
        (μ.up_left_mem le_rfl (Nat.le_succ j) hcell_j₂) rfl).trans hlt_m)
    · exact lt_of_le_of_ne (not_lt.mp hnotlt_j₁) hne.symm
  have hcol_m : YoungTableau.colIndex Q.toTableau m = j + 1 := by
    rw [← colIndex_colReverse, ← hQ_j₂, YoungTableau.colIndex_apply]
  set r_m := YoungTableau.rowIndex Q.toTableau m
  have h0_j1 : (0, j + 1) ∈ μ := μ.up_left_mem (Nat.zero_le i_m) le_rfl hcell_j₂
  have h0_j : (0, j) ∈ μ := μ.up_left_mem le_rfl (Nat.le_succ j) h0_j1
  have hQ0j_lt_m : (Q ⟨(0, j), h0_j⟩).val < m.val := by
    have hrow0 : Q ⟨(0, j), h0_j⟩ < Q ⟨(0, j + 1), h0_j1⟩ := Q.row_strict (Nat.lt_succ_self j) h0_j1
    have hQm := apply_rowIndex_colIndex Q m
    have hcol0 : Q ⟨(0, j + 1), h0_j1⟩ ≤ m := by
      rw [← hQm]
      rcases Nat.eq_zero_or_pos r_m with hr0 | hrpos
      · exact le_of_eq (apply_mk_eq Q hr0.symm hcol_m.symm)
      · exact (le_of_eq (apply_mk_eq Q rfl hcol_m.symm)).trans
          (Q.col_strict hrpos (YoungTableau.rowIndex_colIndex_mem Q.toTableau m)).le
    exact Fin.lt_def.mp (hrow0.trans_le hcol0)
  have hd_pos : 0 < prefixColLen Q m.val j :=
    (lt_prefixColLen_iff Q m.val j 0).mpr ⟨YoungDiagram.mem_iff_lt_colLen.mp h0_j, hQ0j_lt_m⟩
  set i_top := μ.colLen j - prefixColLen Q m.val j
  have hitop_lt : i_top < μ.colLen j := by have := prefixColLen_le_colLen Q m.val j; omega
  have him_lt_itop : i_m < i_top := by
    have hQrev_itop : (colReverse Q.toTableau
        ⟨(i_top, j), YoungDiagram.mem_iff_lt_colLen.mpr hitop_lt⟩).val < m.val := by
      simp only [colReverse_apply, colReverseCellsEquiv_apply, StandardYoungTableau.toTableau_apply]
      have hsub : μ.colLen j - 1 - i_top = prefixColLen Q m.val j - 1 := by
        have := prefixColLen_le_colLen Q m.val j; omega
      obtain ⟨_, hlt'⟩ := (lt_prefixColLen_iff Q m.val j (prefixColLen Q m.val j - 1)).mp (by omega)
      rwa [apply_mk_eq Q hsub rfl]
    have hlt_rev := (Fin.lt_def.mpr hQrev_itop).trans hm_lt_adj
    by_contra hge; push Not at hge
    rcases hge.eq_or_lt with rfl | hgt
    · exact lt_irrefl _ hlt_rev
    · exact asymm hlt_rev (colReverse_col_anti Q hgt
        (μ.up_left_mem le_rfl (Nat.le_succ j) hcell_j₂))
  set P := StandardYoungTableau.rowSuperstandard μ
  set ρ := YoungTableau.relabelPerm (colReverse Q.toTableau) P.toTableau
  have hP : P.toTableau = YoungTableau.relabel ρ (colReverse Q.toTableau) :=
    (YoungTableau.relabel_relabelPerm _ _).symm
  have hRS_m := robinsonSchensted_take_of_local_admissible hP (Nat.le_of_lt m.isLt) hAdm
  set P_m := (robinsonSchensted ((List.ofFn ρ).take m.val)).1
  have hPm_eq : P_m = prefixRows P Q m.val := congrArg Prod.fst hRS_m
  have hj_lt_row0 : j < prefixRowLen Q m.val 0 :=
    (lt_prefixColLen_iff_lt_prefixRowLen Q m.val 0 j).mp hd_pos
  have h0_lt_col0 : 0 < prefixColLen Q m.val 0 :=
    (lt_prefixColLen_iff_lt_prefixRowLen Q m.val 0 0).mpr (lt_of_le_of_lt (Nat.zero_le j)
      hj_lt_row0)
  have hPm_len : 0 < P_m.length := by rw [hPm_eq, length_prefixRows]; exact h0_lt_col0
  have hPm_cons : P_m = P_m[0] :: P_m.drop 1 :=
    List.drop_zero.symm.trans (List.drop_eq_getElem_cons hPm_len)
  have hrow0_eq :
      P_m[0] = (prefixRows P Q m.val)[0]'(by rw [length_prefixRows]; exact h0_lt_col0) := by
    simp only [hPm_eq]
  have hj_row0 : j < P_m[0].length := by rw [hrow0_eq, length_getElem_prefixRows]; exact hj_lt_row0
  have hρm : (List.ofFn ρ)[m.val]'(by simp) = P ⟨(i_m, j + 1), hcell_j₂⟩ := by
    rw [List.getElem_ofFn, show (⟨m.val, _⟩ : Fin μ.card) = m from rfl,
      ← StandardYoungTableau.toTableau_apply, hP, YoungTableau.relabel_apply, ← hQ_j₂]
  have hx_lt_row0j : P ⟨(i_m, j + 1), hcell_j₂⟩ < P_m[0][j] := by
    have helem : P_m[0][j] = P ⟨(i_top, j), YoungDiagram.mem_iff_lt_colLen.mpr hitop_lt⟩ := by
      simp only [hrow0_eq]; rw [getElem_getElem_prefixRows]
      exact apply_mk_eq P (by simp [i_top]) rfl
    rw [helem, Fin.lt_def, StandardYoungTableau.rowSuperstandard_apply_val,
      StandardYoungTableau.rowSuperstandard_apply_val]
    exact YoungDiagram.readingIndex_lt_readingIndex_of_fst_lt hcell_j₂ him_lt_itop
  have hcol_le_j : (P_m.getD (rowInsertIndex (P ⟨(i_m, j + 1), hcell_j₂⟩) P_m) []).length ≤ j := by
    have htab0 : (P_m[0] :: P_m.drop 1).IsTableauRows :=
      hPm_cons ▸ isTableauRows_robinsonSchensted_fst _
    have := length_getD_rowInsertIndex_le_of_lt_getElem htab0 hj_row0 hx_lt_row0j
    rwa [← hPm_cons] at this
  have hrm_len : (P_m.getD r_m []).length = j + 1 := by
    have hrm_lt_col0 : r_m < prefixColLen Q m.val 0 := by
      rw [lt_prefixColLen_iff_lt_prefixRowLen, prefixRowLen_eq_colIndex Q m, hcol_m]
      exact Nat.succ_pos j
    rw [hPm_eq, List.getD_eq_getElem _ _ (by rw [length_prefixRows]; exact hrm_lt_col0),
      length_getElem_prefixRows, prefixRowLen_eq_colIndex Q m, hcol_m]
  intro heq_word
  have hget := getElem_robinsonSchensted_snd (List.ofFn ρ) m.val (by simp)
  have hword_m : (robinsonSchensted (List.ofFn ρ)).2[m.val]'(by simp) = r_m := by
    have hopt := congrArg (fun l ↦ l[m.val]?) heq_word
    rwa [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
      Option.some.injEq, StandardYoungTableau.getElem_rowWord] at hopt
  rw [hword_m, hρm] at hget
  change r_m = rowInsertIndex (P ⟨(i_m, j + 1), hcell_j₂⟩) P_m at hget
  rw [← hget, hrm_len] at hcol_le_j; omega

private theorem rsk_eq_iff_robinsonSchensted {n : ℕ} {lam : n.Partition}
    (P Q : StandardYoungTableau (YoungDiagram.ofPartition lam)) (σ : Equiv.Perm (Fin n)) :
    TauCeti.rsk n σ = ⟨lam, P, Q⟩ ↔
      (robinsonSchensted (List.ofFn σ)).1.map (List.map Fin.val) =
          P.toRows.map (List.map Fin.val) ∧
        (robinsonSchensted (List.ofFn σ)).2 = Q.rowWord := by
  refine ⟨fun h ↦ ?_, fun ⟨hins, hrec⟩ ↦ ?_⟩
  · rw [← Equiv.Perm.map_val_toRows_rsk_apply σ, ← Equiv.Perm.rowWord_rsk_apply σ, h]
    exact ⟨rfl, rfl⟩
  · rcases hr : TauCeti.rsk n σ with ⟨ν, R, S⟩
    have hR := (hr ▸ Equiv.Perm.map_val_toRows_rsk_apply σ).trans hins
    have hS := (hr ▸ Equiv.Perm.rowWord_rsk_apply σ).trans hrec
    have hrowLens : (YoungDiagram.ofPartition ν).rowLens =
        (YoungDiagram.ofPartition lam).rowLens := by
      simpa only [List.map_map, Function.comp_def, List.length_map,
        StandardYoungTableau.map_length_toRows] using congrArg (List.map List.length) hR
    obtain rfl : ν = lam := YoungDiagram.ofPartition_injective
      (YoungDiagram.equivListRowLens.injective (Subtype.ext hrowLens))
    obtain rfl : R = P := StandardYoungTableau.toRows_injective
      ((List.map_injective_iff.mpr (List.map_injective_iff.mpr Fin.val_injective)) hR)
    obtain rfl : S = Q := StandardYoungTableau.rowWord_injective hS
    rfl

private theorem robinsonSchensted_of_isAdmissible_of_relabelOfCard {n : ℕ}
    (hcard : μ.card = n) {P Q : StandardYoungTableau μ} (hQ : IsAdmissible Q)
    {σ : Equiv.Perm (Fin n)}
    (hP : P.toTableau = relabelOfCard hcard σ (colReverse Q.toTableau)) :
    (robinsonSchensted (List.ofFn σ)).1.map (List.map Fin.val) =
        P.toRows.map (List.map Fin.val) ∧
      (robinsonSchensted (List.ofFn σ)).2 = Q.rowWord := by
  subst hcard; rw [relabelOfCard_rfl] at hP
  have hRS := robinsonSchensted_take_of_local_admissible hP le_rfl
    (fun _ _ _ _ _ hj hcell hQx ↦ hQx ▸ ((isAdmissible_def Q).mp hQ hj hcell))
  rw [List.take_of_length_le (by simp), prefixRows_card, List.take_of_length_le (by simp)] at hRS
  exact ⟨congrArg (List.map (List.map Fin.val)) (congrArg Prod.fst hRS), congrArg Prod.snd hRS⟩

private theorem exists_not_robinsonSchensted_of_not_isAdmissible_of_card {n : ℕ}
    (hcard : μ.card = n) {Q : StandardYoungTableau μ} (hQ : ¬ IsAdmissible Q) :
    ∃ P : StandardYoungTableau μ, ∀ σ : Equiv.Perm (Fin n),
      P.toTableau = relabelOfCard hcard σ (colReverse Q.toTableau) →
        (robinsonSchensted (List.ofFn σ)).2 ≠ Q.rowWord := by
  subst hcard; refine ⟨StandardYoungTableau.rowSuperstandard μ, fun σ hP ↦ ?_⟩
  obtain rfl : σ =
      YoungTableau.relabelPerm (colReverse Q.toTableau)
        (StandardYoungTableau.rowSuperstandard μ).toTableau :=
    relabelOfCard_left_injective rfl (colReverse Q.toTableau) (hP.symm.trans (by simp))
  exact exists_not_robinsonSchensted_of_not_isAdmissible hQ

/-- Word-level Robinson--Schensted characterization of admissibility on an arbitrary Young diagram
`μ`: `Q` is admissible if and only if for every standard Young tableau `P` of shape `μ`, applying
`TauCeti.robinsonSchensted` to `List.ofFn (relabelPerm (colReverse Q.toTableau) P.toTableau)` yields
`(P.toRows, Q.rowWord)`. -/
theorem isAdmissible_iff_forall_robinsonSchensted (Q : StandardYoungTableau μ) :
    IsAdmissible Q ↔
      ∀ P : StandardYoungTableau μ,
        robinsonSchensted
            (List.ofFn (YoungTableau.relabelPerm (colReverse Q.toTableau) P.toTableau)) =
          (P.toRows, Q.rowWord) := by
  refine ⟨fun hQ P ↦ ?_, fun h ↦ ?_⟩
  · have hP : P.toTableau = relabelOfCard rfl
        (YoungTableau.relabelPerm (colReverse Q.toTableau) P.toTableau) (colReverse Q.toTableau) :=
      by simp
    obtain ⟨hins, hrec⟩ := robinsonSchensted_of_isAdmissible_of_relabelOfCard rfl hQ hP
    exact Prod.ext
      ((List.map_injective_iff.mpr (List.map_injective_iff.mpr Fin.val_injective)) hins) hrec
  · by_contra hnot
    exact exists_not_robinsonSchensted_of_not_isAdmissible hnot
      (congrArg Prod.snd (h (StandardYoungTableau.rowSuperstandard μ)))

/-- Characterization of admissible standard Young tableaux of shape `YoungDiagram.ofPartition lam`
via the inverse Robinson--Schensted bijection `(TauCeti.rsk n).symm`: `Q` is admissible if and only
if for every standard Young tableau `P` of the same shape, `P` is obtained from
`colReverse Q.toTableau` ($Q^\uparrow$) by relabeling with `(TauCeti.rsk n).symm ⟨lam, P, Q⟩`. -/
theorem isAdmissible_iff_forall_rsk_symm {n : ℕ} {lam : n.Partition}
    (Q : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    IsAdmissible Q ↔
      ∀ P : StandardYoungTableau (YoungDiagram.ofPartition lam),
        P.toTableau =
          relabelOfCard (YoungDiagram.card_ofPartition lam)
            ((TauCeti.rsk n).symm ⟨lam, P, Q⟩) (colReverse Q.toTableau) := by
  have hcard : (YoungDiagram.ofPartition lam).card = n := YoungDiagram.card_ofPartition lam
  refine ⟨fun hQ P ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨ρ, hρ, -⟩ :=
      existsUnique_relabelOfCard_eq hcard (colReverse Q.toTableau) P.toTableau
    have hrsk := (rsk_eq_iff_robinsonSchensted P Q ρ).mpr
      (robinsonSchensted_of_isAdmissible_of_relabelOfCard hcard hQ hρ.symm)
    rw [(Equiv.symm_apply_eq (TauCeti.rsk n)).mpr hrsk.symm, hρ]
  · by_contra hnot
    obtain ⟨P, hPbad⟩ := exists_not_robinsonSchensted_of_not_isAdmissible_of_card hcard hnot
    let σ := (TauCeti.rsk n).symm ⟨lam, P, Q⟩
    exact hPbad σ (h P)
      (((rsk_eq_iff_robinsonSchensted P Q σ).mp (Equiv.apply_symm_apply (TauCeti.rsk n) _)).2)

/-- `YoungDiagram`-level inverse Robinson--Schensted characterization of admissibility via
`TauCeti.shapePartition μ` and `TauCeti.rsk μ.card`. -/
theorem isAdmissible_iff_forall_rsk_symm_shapePartition (Q : StandardYoungTableau μ) :
    IsAdmissible Q ↔
      ∀ P : StandardYoungTableau μ,
        P.toTableau =
          relabelOfCard (ofPartition_shapePartition μ ▸ rfl)
            ((TauCeti.rsk μ.card).symm
              ⟨shapePartition μ,
                (ofPartition_shapePartition μ).symm ▸ P,
                (ofPartition_shapePartition μ).symm ▸ Q⟩)
            (colReverse Q.toTableau) := by
  have hgen : ∀ {n : ℕ} (lam : n.Partition) (ν : YoungDiagram)
      (hν : YoungDiagram.ofPartition lam = ν) (Q' : StandardYoungTableau ν),
      IsAdmissible Q' ↔
        ∀ P' : StandardYoungTableau ν,
          P'.toTableau =
            relabelOfCard (hν ▸ YoungDiagram.card_ofPartition lam)
              ((TauCeti.rsk n).symm ⟨lam, hν.symm ▸ P', hν.symm ▸ Q'⟩)
              (colReverse Q'.toTableau) := by
    intro n lam ν hν Q'; subst hν; exact isAdmissible_iff_forall_rsk_symm Q'
  exact hgen (shapePartition μ) μ (ofPartition_shapePartition μ) Q

/-- If `Q` is an admissible standard Young tableau of shape `YoungDiagram.ofPartition lam` and
relabeling `colReverse Q.toTableau` ($Q^\uparrow$) by `σ : Equiv.Perm (Fin n)` yields a standard
Young tableau `P`, then `TauCeti.rsk n σ = ⟨lam, P, Q⟩`. -/
theorem IsAdmissible.rsk_eq_of_relabelOfCard {n : ℕ} {lam : n.Partition}
    {P Q : StandardYoungTableau (YoungDiagram.ofPartition lam)} (hQ : IsAdmissible Q)
    {σ : Equiv.Perm (Fin n)}
    (hP : P.toTableau =
      relabelOfCard (YoungDiagram.card_ofPartition lam) σ (colReverse Q.toTableau)) :
    TauCeti.rsk n σ = ⟨lam, P, Q⟩ := by
  have hσ : σ = (TauCeti.rsk n).symm ⟨lam, P, Q⟩ :=
    relabelOfCard_left_injective (YoungDiagram.card_ofPartition lam)
      (colReverse Q.toTableau) (hP.symm.trans ((isAdmissible_iff_forall_rsk_symm Q).mp hQ P))
  rw [hσ, Equiv.apply_symm_apply]

/-- Under the hypotheses of `IsAdmissible.rsk_eq_of_relabelOfCard`, the Robinson--Schensted shape
`(TauCeti.rsk n σ).1` of `σ` equals `lam`. -/
theorem IsAdmissible.rsk_fst_eq_of_relabelOfCard {n : ℕ} {lam : n.Partition}
    {P Q : StandardYoungTableau (YoungDiagram.ofPartition lam)} (hQ : IsAdmissible Q)
    {σ : Equiv.Perm (Fin n)}
    (hP : P.toTableau =
      relabelOfCard (YoungDiagram.card_ofPartition lam) σ (colReverse Q.toTableau)) :
    (TauCeti.rsk n σ).1 = lam := by
  rw [hQ.rsk_eq_of_relabelOfCard hP]

/-- Under the hypotheses of `IsAdmissible.rsk_eq_of_relabelOfCard`, `rskShape σ = lam`. -/
theorem IsAdmissible.rskShape_eq_of_relabelOfCard {n : ℕ} {lam : n.Partition}
    {P Q : StandardYoungTableau (YoungDiagram.ofPartition lam)} (hQ : IsAdmissible Q)
    {σ : Equiv.Perm (Fin n)}
    (hP : P.toTableau =
      relabelOfCard (YoungDiagram.card_ofPartition lam) σ (colReverse Q.toTableau)) :
    rskShape σ = lam := by
  rw [rskShape_apply, hQ.rsk_fst_eq_of_relabelOfCard hP]

end InverseRSK

end Papers.arxiv_2412_18058
