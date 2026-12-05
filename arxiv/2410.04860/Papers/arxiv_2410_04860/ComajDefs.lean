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

public import Papers.arxiv_2410_04860.TripleBijection

/-!
# Set-Valued Descents and Comajor Index

This module defines the set-valued descent set, skew-block decomposition, and comajor index for
`SetValuedLinearExtension`, and establishes the closed formula for $\mathrm{comaj}^{+k}(S)$ under
`SetValuedLinearExtension.tripleEquiv`:
1. `Papers.arxiv_2410_04860.linExtComaj`: the ordinary comajor index of a linear extension with
   respect to a labeling.
2. `Papers.arxiv_2410_04860.SetValuedLinearExtension.descentSet`, `blockDescentSet`, and
   `descentSet_eq_biUnion_blockDescentSet_union_extraEntries`: equivalence between the direct
   non-extra descent characterization and the skew-block union $\bigcup_{i=0}^{k} \mathrm{Des}(S_i)
   \cup \mathrm{extraEntries}(S)$.
3. `Papers.arxiv_2410_04860.SetValuedLinearExtension.comaj`, `comaj_zero_eq_linExtComaj`, and
   `comaj_tripleEquiv_symm`: closed formula showing $\mathrm{comaj}^{+k}(S)$ depends only on
   `X.linExt` and `X.thresholds` (and not on `X.cells`).

## Main declarations

- `Papers.arxiv_2410_04860.linExtComaj`, `Papers.arxiv_2410_04860.linExtComaj_def`.
- `Papers.arxiv_2410_04860.SetValuedLinearExtension.descentSet`,
  `Papers.arxiv_2410_04860.SetValuedLinearExtension.descentSet_def`,
  `Papers.arxiv_2410_04860.SetValuedLinearExtension.mem_descentSet_iff`,
  `Papers.arxiv_2410_04860.SetValuedLinearExtension.extraEntries_subset_descentSet`.
- `Papers.arxiv_2410_04860.SetValuedLinearExtension.blockLower`,
  `Papers.arxiv_2410_04860.SetValuedLinearExtension.blockUpper`,
  `Papers.arxiv_2410_04860.SetValuedLinearExtension.blockDescentSet`,
  `SetValuedLinearExtension.descentSet_eq_biUnion_blockDescentSet_union_extraEntries`,
  `Papers.arxiv_2410_04860.SetValuedLinearExtension.strictBlockLower`,
  `Papers.arxiv_2410_04860.SetValuedLinearExtension.strictBlockDescentSet`,
  `SetValuedLinearExtension.descentSet_sdiff_extraEntries_eq_biUnion_strictBlockDescentSet`.
- `Papers.arxiv_2410_04860.SetValuedLinearExtension.comaj`,
  `Papers.arxiv_2410_04860.SetValuedLinearExtension.comaj_def`,
  `Papers.arxiv_2410_04860.SetValuedLinearExtension.comaj_zero_eq_linExtComaj`,
  `Papers.arxiv_2410_04860.SetValuedLinearExtension.comaj_tripleEquiv_symm`,
  `Papers.arxiv_2410_04860.SetValuedLinearExtension.comaj_tripleEquiv_symm_card`,
  `Papers.arxiv_2410_04860.SetValuedLinearExtension.comaj_eq_of_tripleEquiv`.

## Source correspondence

Anchored to `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860`, lines 168–173 and 819–835).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_04860

open Order

/-- The comajor index $\mathrm{comaj}(T) = \sum_{j \in \mathrm{Des}(\omega \circ T)} (n - 1 - j)$
of a bijection $T : \mathrm{Fin}\,n \simeq P$ with respect to a labeling
$\omega : P \simeq \mathrm{Fin}\,n$. -/
def linExtComaj {P : Type*} {n : ℕ} (ω : P ≃ Fin n) (T : Fin n ≃ P) : ℕ :=
  ∑ j ∈ Equiv.Perm.descentSet (T.trans ω), (n - 1 - j.val)

/-- Definitional characterization of `linExtComaj`. -/
theorem linExtComaj_def {P : Type*} {n : ℕ} (ω : P ≃ Fin n) (T : Fin n ≃ P) :
    linExtComaj ω T = ∑ j ∈ Equiv.Perm.descentSet (T.trans ω), (n - 1 - j.val) :=
  (rfl)

namespace SetValuedLinearExtension

section DescentsAndComaj

variable {P : Type*} [PartialOrder P] [Fintype P] {k : ℕ}

/-- The set-valued descent set $\mathrm{Des}^{+k}(S)$ of $S$ with respect to a labeling
$\omega : P \simeq \mathrm{Fin}\,|P|$, consisting of all extra entries together with all non-extra
indices $j$ whose successor $j + 1$ is also non-extra and satisfies
$\omega(S^{-1}(j + 1)) < \omega(S^{-1}(j))$. -/
noncomputable def descentSet (ω : P ≃ Fin (Fintype.card P))
    (S : SetValuedLinearExtension P k) : Finset (Fin (Fintype.card P + k)) := by
  classical
  exact Finset.univ.filter fun j : Fin (Fintype.card P + k) ↦
    j ∈ S.extraEntries ∨
      ∃ h : j.val + 1 < Fintype.card P + k,
        j ∉ S.extraEntries ∧ ⟨j.val + 1, h⟩ ∉ S.extraEntries ∧
          ω (S.cellOf ⟨j.val + 1, h⟩) < ω (S.cellOf j)

/-- Definitional characterization of `SetValuedLinearExtension.descentSet`. -/
theorem descentSet_def (ω : P ≃ Fin (Fintype.card P)) (S : SetValuedLinearExtension P k) :
    S.descentSet ω =
      @Finset.filter (Fin (Fintype.card P + k))
        (fun j ↦
          j ∈ S.extraEntries ∨
            ∃ h : j.val + 1 < Fintype.card P + k,
              j ∉ S.extraEntries ∧ ⟨j.val + 1, h⟩ ∉ S.extraEntries ∧
                ω (S.cellOf ⟨j.val + 1, h⟩) < ω (S.cellOf j))
        (Classical.decPred _) Finset.univ := by
  classical
  ext j
  simp [descentSet]

/-- Membership characterization for `SetValuedLinearExtension.descentSet`. -/
theorem mem_descentSet_iff {ω : P ≃ Fin (Fintype.card P)} {S : SetValuedLinearExtension P k}
    {j : Fin (Fintype.card P + k)} :
    j ∈ S.descentSet ω ↔
      j ∈ S.extraEntries ∨
        ∃ h : j.val + 1 < Fintype.card P + k,
          j ∉ S.extraEntries ∧ ⟨j.val + 1, h⟩ ∉ S.extraEntries ∧
            ω (S.cellOf ⟨j.val + 1, h⟩) < ω (S.cellOf j) := by
  classical
  simp [descentSet]

/-- Every extra entry of $S$ belongs to `S.descentSet ω`. -/
theorem extraEntries_subset_descentSet (ω : P ≃ Fin (Fintype.card P))
    (S : SetValuedLinearExtension P k) :
    S.extraEntries ⊆ S.descentSet ω :=
  fun _ hj ↦ mem_descentSet_iff.mpr (Or.inl hj)

/-- Lower endpoint $d_{i-1}$ (0-indexed, with $d_0 = 0$) of the $i$-th skew block of $S$ for
$i \in \mathrm{Fin}(k + 1)$. -/
def blockLower (S : SetValuedLinearExtension P k) (i : Fin (k + 1)) : ℕ :=
  if h : i.val = 0 then 0
  else (S.extraEntries.orderEmbOfFin S.card_extraEntries ⟨i.val - 1, by omega⟩).val

/-- Definitional characterization of `SetValuedLinearExtension.blockLower`. -/
theorem blockLower_def (S : SetValuedLinearExtension P k) (i : Fin (k + 1)) :
    S.blockLower i =
      if h : i.val = 0 then 0
      else (S.extraEntries.orderEmbOfFin S.card_extraEntries ⟨i.val - 1, by omega⟩).val :=
  (rfl)

@[simp]
theorem blockLower_zero (S : SetValuedLinearExtension P k) :
    S.blockLower 0 = 0 :=
  (rfl)

@[simp]
theorem blockLower_succ (S : SetValuedLinearExtension P k) (i : Fin k) :
    S.blockLower i.succ = (S.extraEntries.orderEmbOfFin S.card_extraEntries i).val := by
  simp [blockLower]

/-- Exclusive upper endpoint $d_i$ (0-indexed, with $d_{k+1} = |P| + k$) of the $i$-th skew block
of $S$ for $i \in \mathrm{Fin}(k + 1)$. -/
def blockUpper (S : SetValuedLinearExtension P k) (i : Fin (k + 1)) : ℕ :=
  if h : i.val < k then (S.extraEntries.orderEmbOfFin S.card_extraEntries ⟨i.val, h⟩).val
  else Fintype.card P + k

/-- Definitional characterization of `SetValuedLinearExtension.blockUpper`. -/
theorem blockUpper_def (S : SetValuedLinearExtension P k) (i : Fin (k + 1)) :
    S.blockUpper i =
      if h : i.val < k then (S.extraEntries.orderEmbOfFin S.card_extraEntries ⟨i.val, h⟩).val
      else Fintype.card P + k :=
  (rfl)

@[simp]
theorem blockUpper_castSucc (S : SetValuedLinearExtension P k) (i : Fin k) :
    S.blockUpper i.castSucc = (S.extraEntries.orderEmbOfFin S.card_extraEntries i).val := by
  simp [blockUpper]

@[simp]
theorem blockUpper_last (S : SetValuedLinearExtension P k) :
    S.blockUpper (Fin.last k) = Fintype.card P + k := by
  simp [blockUpper]

/-- The descent set $\mathrm{Des}(S_i)$ of the $i$-th skew block $[d_{i-1}, d_i)$ of $S$,
consisting of entries $j$ with both $j$ and $j + 1$ in $[d_{i-1}, d_i)$ such that
$\omega(S^{-1}(j + 1)) < \omega(S^{-1}(j))$. -/
noncomputable def blockDescentSet (ω : P ≃ Fin (Fintype.card P))
    (S : SetValuedLinearExtension P k) (i : Fin (k + 1)) :
    Finset (Fin (Fintype.card P + k)) := by
  classical
  exact Finset.univ.filter fun j : Fin (Fintype.card P + k) ↦
    ∃ h : j.val + 1 < Fintype.card P + k,
      S.blockLower i ≤ j.val ∧ j.val + 1 < S.blockUpper i ∧
        ω (S.cellOf ⟨j.val + 1, h⟩) < ω (S.cellOf j)

/-- Membership characterization for `SetValuedLinearExtension.blockDescentSet`. -/
@[simp, grind =]
theorem mem_blockDescentSet_iff {ω : P ≃ Fin (Fintype.card P)}
    {S : SetValuedLinearExtension P k} {i : Fin (k + 1)} {j : Fin (Fintype.card P + k)} :
    j ∈ S.blockDescentSet ω i ↔
      ∃ h : j.val + 1 < Fintype.card P + k,
        S.blockLower i ≤ j.val ∧ j.val + 1 < S.blockUpper i ∧
          ω (S.cellOf ⟨j.val + 1, h⟩) < ω (S.cellOf j) := by
  classical
  simp [blockDescentSet]

/-- Equivalence with the skew-block union definition of set-valued descents:
$\mathrm{Des}^{+k}(S) = \bigcup_{i=0}^{k} \mathrm{Des}(S_i) \cup \mathrm{extraEntries}(S)$. -/
theorem descentSet_eq_biUnion_blockDescentSet_union_extraEntries
    (ω : P ≃ Fin (Fintype.card P)) (S : SetValuedLinearExtension P k) :
    S.descentSet ω =
      (Finset.univ.biUnion fun i : Fin (k + 1) ↦ S.blockDescentSet ω i) ∪ S.extraEntries := by
  ext j
  rw [mem_descentSet_iff, Finset.mem_union, Finset.mem_biUnion]
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · rcases hj with hjE | ⟨h, hjNotE, hj1NotE, hωlt⟩
    · exact Or.inr hjE
    · refine Or.inl ?_
      let c : ℕ := (S.extraEntries.filter (· < j)).card
      have hc_le : c ≤ k := (Finset.card_filter_le _ _).trans_eq S.card_extraEntries
      refine ⟨⟨c, Nat.lt_succ_of_le hc_le⟩, Finset.mem_univ _,
        mem_blockDescentSet_iff.mpr ⟨h, ?_, ?_, hωlt⟩⟩
      · simp only [blockLower]
        split_ifs with hc0
        · exact Nat.zero_le _
        · have hlt_c : (⟨c - 1, by omega⟩ : Fin k).val < c := by dsimp only; omega
          have hd_lt : S.extraEntries.orderEmbOfFin S.card_extraEntries ⟨c - 1, by omega⟩ < j :=
            (orderEmbOfFin_lt_iff_lt_card_filter S.extraEntries S.card_extraEntries
              ⟨c - 1, by omega⟩ j).mpr hlt_c
          exact hd_lt.le
      · simp only [blockUpper]
        split_ifs with hck
        · have hge_j : j ≤ S.extraEntries.orderEmbOfFin S.card_extraEntries ⟨c, hck⟩ := by
            by_contra hlt
            have hlt' : c < c :=
              (orderEmbOfFin_lt_iff_lt_card_filter S.extraEntries S.card_extraEntries
                ⟨c, hck⟩ j).mp (lt_of_not_ge hlt)
            omega
          have hne_j : j ≠ S.extraEntries.orderEmbOfFin S.card_extraEntries ⟨c, hck⟩ :=
            fun heq ↦ hjNotE (heq.symm ▸
              Finset.orderEmbOfFin_mem S.extraEntries S.card_extraEntries ⟨c, hck⟩)
          have hlt_j : j.val <
              (S.extraEntries.orderEmbOfFin S.card_extraEntries ⟨c, hck⟩).val :=
            Fin.lt_def.mp (lt_of_le_of_ne hge_j hne_j)
          have hne_j1 : S.extraEntries.orderEmbOfFin S.card_extraEntries ⟨c, hck⟩ ≠
              ⟨j.val + 1, h⟩ := fun heq ↦
            hj1NotE (heq ▸ Finset.orderEmbOfFin_mem S.extraEntries S.card_extraEntries ⟨c, hck⟩)
          have hne_val : (S.extraEntries.orderEmbOfFin S.card_extraEntries ⟨c, hck⟩).val ≠
              j.val + 1 := fun hv ↦ hne_j1 (Fin.ext hv)
          omega
        · exact h
  · rcases hj with ⟨i, -, hi⟩ | hjE
    · rcases mem_blockDescentSet_iff.mp hi with ⟨h, hlo, hhi, hωlt⟩
      by_cases hjE : j ∈ S.extraEntries
      · exact Or.inl hjE
      · refine Or.inr ⟨h, hjE, ?_, hωlt⟩
        intro hj1E
        let r : Fin k := (S.extraEntries.orderIsoOfFin S.card_extraEntries).symm
          ⟨⟨j.val + 1, h⟩, hj1E⟩
        have hr_eq : S.extraEntries.orderEmbOfFin S.card_extraEntries r = ⟨j.val + 1, h⟩ :=
          congrArg Subtype.val
            ((S.extraEntries.orderIsoOfFin S.card_extraEntries).apply_symm_apply _)
        have hr_val : (S.extraEntries.orderEmbOfFin S.card_extraEntries r).val = j.val + 1 :=
          congrArg Fin.val hr_eq
        by_cases hir : i.val ≤ r.val
        · have hik : i.val < k := lt_of_le_of_lt hir r.isLt
          simp only [blockUpper, hik, ↓reduceDIte] at hhi
          have hmono : (S.extraEntries.orderEmbOfFin S.card_extraEntries ⟨i.val, hik⟩).val ≤
              (S.extraEntries.orderEmbOfFin S.card_extraEntries r).val :=
            Fin.le_def.mp
              ((S.extraEntries.orderEmbOfFin S.card_extraEntries).monotone (Fin.le_def.mpr hir))
          omega
        · have hri : r.val ≤ i.val - 1 := by omega
          have hi0 : ¬ i.val = 0 := by omega
          simp only [blockLower, hi0, ↓reduceDIte] at hlo
          have hmono : (S.extraEntries.orderEmbOfFin S.card_extraEntries r).val ≤
              (S.extraEntries.orderEmbOfFin S.card_extraEntries ⟨i.val - 1, by omega⟩).val :=
            Fin.le_def.mp
              ((S.extraEntries.orderEmbOfFin S.card_extraEntries).monotone (Fin.le_def.mpr hri))
          omega
    · exact Or.inl hjE

/-- Strict lower endpoint $d_{i-1} + 1$ (0-indexed, with $0$ at $i = 0$) of the $i$-th non-extra
skew block $(d_{i-1}, d_i)$ of $S$. -/
def strictBlockLower (S : SetValuedLinearExtension P k) (i : Fin (k + 1)) : ℕ :=
  if h : i.val = 0 then 0
  else (S.extraEntries.orderEmbOfFin S.card_extraEntries ⟨i.val - 1, by omega⟩).val + 1

/-- Definitional characterization of `SetValuedLinearExtension.strictBlockLower`. -/
theorem strictBlockLower_def (S : SetValuedLinearExtension P k) (i : Fin (k + 1)) :
    S.strictBlockLower i =
      if h : i.val = 0 then 0
      else (S.extraEntries.orderEmbOfFin S.card_extraEntries ⟨i.val - 1, by omega⟩).val + 1 :=
  (rfl)

@[simp]
theorem strictBlockLower_zero (S : SetValuedLinearExtension P k) :
    S.strictBlockLower 0 = 0 :=
  (rfl)

@[simp]
theorem strictBlockLower_succ (S : SetValuedLinearExtension P k) (i : Fin k) :
    S.strictBlockLower i.succ =
      (S.extraEntries.orderEmbOfFin S.card_extraEntries i).val + 1 := by
  simp [strictBlockLower]

/-- Non-extra descent set of the $i$-th skew block $(d_{i-1}, d_i)$ of $S$, consisting of entries
$j$ with `S.strictBlockLower i ≤ j.val` and `j.val + 1 < S.blockUpper i` such that
$\omega(S^{-1}(j + 1)) < \omega(S^{-1}(j))$. -/
noncomputable def strictBlockDescentSet (ω : P ≃ Fin (Fintype.card P))
    (S : SetValuedLinearExtension P k) (i : Fin (k + 1)) :
    Finset (Fin (Fintype.card P + k)) := by
  classical
  exact Finset.univ.filter fun j : Fin (Fintype.card P + k) ↦
    ∃ h : j.val + 1 < Fintype.card P + k,
      S.strictBlockLower i ≤ j.val ∧ j.val + 1 < S.blockUpper i ∧
        ω (S.cellOf ⟨j.val + 1, h⟩) < ω (S.cellOf j)

/-- Membership characterization for `SetValuedLinearExtension.strictBlockDescentSet`. -/
@[simp, grind =]
theorem mem_strictBlockDescentSet_iff {ω : P ≃ Fin (Fintype.card P)}
    {S : SetValuedLinearExtension P k} {i : Fin (k + 1)} {j : Fin (Fintype.card P + k)} :
    j ∈ S.strictBlockDescentSet ω i ↔
      ∃ h : j.val + 1 < Fintype.card P + k,
        S.strictBlockLower i ≤ j.val ∧ j.val + 1 < S.blockUpper i ∧
          ω (S.cellOf ⟨j.val + 1, h⟩) < ω (S.cellOf j) := by
  classical
  simp [strictBlockDescentSet]

/-- Every `strictBlockDescentSet` is disjoint from `S.extraEntries`. -/
theorem disjoint_strictBlockDescentSet_extraEntries
    (ω : P ≃ Fin (Fintype.card P)) (S : SetValuedLinearExtension P k) (i : Fin (k + 1)) :
    Disjoint (S.strictBlockDescentSet ω i) S.extraEntries := by
  refine Finset.disjoint_left.mpr fun j hj hjE ↦ ?_
  rcases mem_strictBlockDescentSet_iff.mp hj with ⟨_, hlo, hhi, _⟩
  let r : Fin k := (S.extraEntries.orderIsoOfFin S.card_extraEntries).symm ⟨j, hjE⟩
  have hr_val : (S.extraEntries.orderEmbOfFin S.card_extraEntries r).val = j.val :=
    congrArg Subtype.val
      ((S.extraEntries.orderIsoOfFin S.card_extraEntries).apply_symm_apply ⟨j, hjE⟩) |>
      congrArg Fin.val
  by_cases hir : i.val ≤ r.val
  · have hik : i.val < k := lt_of_le_of_lt hir r.isLt
    simp only [blockUpper, hik, ↓reduceDIte] at hhi
    have hmono : (S.extraEntries.orderEmbOfFin S.card_extraEntries ⟨i.val, hik⟩).val ≤
        (S.extraEntries.orderEmbOfFin S.card_extraEntries r).val :=
      Fin.le_def.mp
        ((S.extraEntries.orderEmbOfFin S.card_extraEntries).monotone (Fin.le_def.mpr hir))
    omega
  · have hri : r.val ≤ i.val - 1 := by omega
    have hi0 : ¬ i.val = 0 := by omega
    simp only [strictBlockLower, hi0, ↓reduceDIte] at hlo
    have hmono : (S.extraEntries.orderEmbOfFin S.card_extraEntries r).val ≤
        (S.extraEntries.orderEmbOfFin S.card_extraEntries ⟨i.val - 1, by omega⟩).val :=
      Fin.le_def.mp
        ((S.extraEntries.orderEmbOfFin S.card_extraEntries).monotone (Fin.le_def.mpr hri))
    omega

/-- Distinct skew blocks have disjoint `strictBlockDescentSet`s. -/
theorem pairwise_disjoint_strictBlockDescentSet
    (ω : P ≃ Fin (Fintype.card P)) (S : SetValuedLinearExtension P k)
    {i₁ i₂ : Fin (k + 1)} (hne : i₁ ≠ i₂) :
    Disjoint (S.strictBlockDescentSet ω i₁) (S.strictBlockDescentSet ω i₂) := by
  refine Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ ?_
  rcases mem_strictBlockDescentSet_iff.mp hj₁ with ⟨_, hlo₁, hhi₁, _⟩
  rcases mem_strictBlockDescentSet_iff.mp hj₂ with ⟨_, hlo₂, hhi₂, _⟩
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have hik : i₁.val < k := lt_of_lt_of_le hlt (Nat.le_of_lt_succ i₂.isLt)
    have hi2 : ¬ i₂.val = 0 := by
      have : i₁.val < i₂.val := hlt
      omega
    simp only [blockUpper, hik, ↓reduceDIte] at hhi₁
    simp only [strictBlockLower, hi2, ↓reduceDIte] at hlo₂
    have hle : i₁.val ≤ i₂.val - 1 := by
      have : i₁.val < i₂.val := hlt
      omega
    have hmono : (S.extraEntries.orderEmbOfFin S.card_extraEntries ⟨i₁.val, hik⟩).val ≤
        (S.extraEntries.orderEmbOfFin S.card_extraEntries ⟨i₂.val - 1, by omega⟩).val :=
      Fin.le_def.mp
        ((S.extraEntries.orderEmbOfFin S.card_extraEntries).monotone (Fin.le_def.mpr hle))
    omega
  · exact hne rfl
  · have hik : i₂.val < k := lt_of_lt_of_le hgt (Nat.le_of_lt_succ i₁.isLt)
    have hi1 : ¬ i₁.val = 0 := by
      have : i₂.val < i₁.val := hgt
      omega
    simp only [blockUpper, hik, ↓reduceDIte] at hhi₂
    simp only [strictBlockLower, hi1, ↓reduceDIte] at hlo₁
    have hle : i₂.val ≤ i₁.val - 1 := by
      have : i₂.val < i₁.val := hgt
      omega
    have hmono : (S.extraEntries.orderEmbOfFin S.card_extraEntries ⟨i₂.val, hik⟩).val ≤
        (S.extraEntries.orderEmbOfFin S.card_extraEntries ⟨i₁.val - 1, by omega⟩).val :=
      Fin.le_def.mp
        ((S.extraEntries.orderEmbOfFin S.card_extraEntries).monotone (Fin.le_def.mpr hle))
    omega

/-- The non-extra descents `S.descentSet ω \ S.extraEntries` partition into the pairwise disjoint
union of `S.strictBlockDescentSet ω i` over `i : Fin (k + 1)`. -/
theorem descentSet_sdiff_extraEntries_eq_biUnion_strictBlockDescentSet
    (ω : P ≃ Fin (Fintype.card P)) (S : SetValuedLinearExtension P k) :
    S.descentSet ω \ S.extraEntries =
      Finset.univ.biUnion fun i : Fin (k + 1) ↦ S.strictBlockDescentSet ω i := by
  ext j
  rw [Finset.mem_sdiff, Finset.mem_biUnion,
    descentSet_eq_biUnion_blockDescentSet_union_extraEntries, Finset.mem_union,
    Finset.mem_biUnion]
  refine ⟨fun ⟨hj, hjNotE⟩ ↦ ?_, fun ⟨i, _, hi⟩ ↦ ?_⟩
  · rcases hj with ⟨i, hiU, hiB⟩ | hjE
    · rcases mem_blockDescentSet_iff.mp hiB with ⟨h, hlo, hhi, hωlt⟩
      refine ⟨i, hiU, mem_strictBlockDescentSet_iff.mpr ⟨h, ?_, hhi, hωlt⟩⟩
      simp only [blockLower] at hlo
      simp only [strictBlockLower]
      split_ifs with hi0
      · exact Nat.zero_le _
      · simp only [hi0, ↓reduceDIte] at hlo
        have hne : j ≠ S.extraEntries.orderEmbOfFin S.card_extraEntries ⟨i.val - 1, by omega⟩ :=
          fun heq ↦ hjNotE (heq ▸ Finset.orderEmbOfFin_mem S.extraEntries S.card_extraEntries _)
        have hne_val : j.val ≠
            (S.extraEntries.orderEmbOfFin S.card_extraEntries ⟨i.val - 1, by omega⟩).val :=
          fun hv ↦ hne (Fin.ext hv)
        omega
    · exact False.elim (hjNotE hjE)
  · have hjNotE : j ∉ S.extraEntries :=
      Finset.disjoint_left.mp (S.disjoint_strictBlockDescentSet_extraEntries ω i) hi
    rcases mem_strictBlockDescentSet_iff.mp hi with ⟨h, hlo, hhi, hωlt⟩
    refine ⟨Or.inl ⟨i, Finset.mem_univ i, mem_blockDescentSet_iff.mpr ⟨h, ?_, hhi, hωlt⟩⟩, hjNotE⟩
    simp only [strictBlockLower] at hlo
    simp only [blockLower]
    split_ifs with hi0
    · exact Nat.zero_le _
    · simp only [hi0, ↓reduceDIte] at hlo
      omega

/-- The set-valued comajor index
$\mathrm{comaj}^{+k}(S) = \sum_{j \in \mathrm{Des}^{+k}(S)} (|P| + k - 1 - j)$ of $S$ with
respect to a labeling $\omega : P \simeq \mathrm{Fin}\,|P|$. -/
noncomputable def comaj (ω : P ≃ Fin (Fintype.card P)) (S : SetValuedLinearExtension P k) : ℕ :=
  ∑ j ∈ S.descentSet ω, (Fintype.card P + k - 1 - j.val)

/-- Definitional characterization of `SetValuedLinearExtension.comaj`. -/
theorem comaj_def (ω : P ≃ Fin (Fintype.card P)) (S : SetValuedLinearExtension P k) :
    S.comaj ω = ∑ j ∈ S.descentSet ω, (Fintype.card P + k - 1 - j.val) :=
  (rfl)

/-- At $k = 0$, the set-valued comajor index `S.comaj ω` coincides with the ordinary
linear-extension comajor index `linExtComaj ω (equivLinearExtensionZero P S).1`. -/
theorem comaj_zero_eq_linExtComaj (ω : P ≃ Fin (Fintype.card P))
    (S : SetValuedLinearExtension P 0) :
    S.comaj ω = linExtComaj ω (equivLinearExtensionZero P S).1 := by
  have hE : S.extraEntries = ∅ := Finset.card_eq_zero.mp S.card_extraEntries
  rw [comaj_def, linExtComaj_def]
  refine Finset.sum_bij (fun j _ ↦ finCongr (Nat.add_zero (Fintype.card P)) j) ?_ ?_ ?_ ?_
  · intro j hj
    rcases mem_descentSet_iff.mp hj with hjE | ⟨h, -, -, hωlt⟩
    · rw [hE] at hjE
      exact False.elim (Finset.notMem_empty j hjE)
    · rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff]
      refine ⟨by simpa using h, ?_⟩
      change ω ((equivLinearExtensionZero P S).1
          ⟨(finCongr (Nat.add_zero (Fintype.card P)) j).val + 1, by simpa using h⟩) <
        ω ((equivLinearExtensionZero P S).1 (finCongr (Nat.add_zero (Fintype.card P)) j))
      rw [coe_equivLinearExtensionZero_apply, coe_equivLinearExtensionZero_apply]
      have hj1 : finCongr (Nat.add_zero (Fintype.card P)).symm
          ⟨(finCongr (Nat.add_zero (Fintype.card P)) j).val + 1, by simpa using h⟩ =
          ⟨j.val + 1, h⟩ := by
        ext; simp
      have hj0 : finCongr (Nat.add_zero (Fintype.card P)).symm
          (finCongr (Nat.add_zero (Fintype.card P)) j) = j := by
        ext; simp
      rw [hj1, hj0]
      exact hωlt
  · intro j₁ _ j₂ _ heq
    exact (finCongr (Nat.add_zero (Fintype.card P))).injective heq
  · intro i hi
    rcases (Equiv.Perm.isDescentAt_iff _ i).mp ((Equiv.Perm.mem_descentSet_iff _ i).mp hi) with
      ⟨hi_lt, hωlt⟩
    refine ⟨finCongr (Nat.add_zero (Fintype.card P)).symm i, mem_descentSet_iff.mpr (Or.inr ?_),
      by simp⟩
    refine ⟨by simpa using hi_lt, by simp [hE], by simp [hE], ?_⟩
    have hi1 : (⟨(finCongr (Nat.add_zero (Fintype.card P)).symm i).val + 1,
        by simpa using hi_lt⟩ : Fin (Fintype.card P + 0)) =
        finCongr (Nat.add_zero (Fintype.card P)).symm ⟨i.val + 1, hi_lt⟩ := by
      ext; simp
    rw [hi1]
    simpa only [Equiv.trans_apply, coe_equivLinearExtensionZero_apply] using hωlt
  · intro j _
    simp

private lemma sum_fin_rev_val (k : ℕ) :
    ∑ i : Fin k, (k - 1 - i.val) = k.choose 2 := by
  have hrev : ∑ i : Fin k, (k - 1 - i.val) = ∑ i : Fin k, i.val := by
    rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin k ↦ i.val)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    have hi : i.val < k := i.isLt
    omega
  rw [hrev, Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ m) k, Finset.sum_range_id,
    Nat.choose_two_right]

/-- Closed formula for the set-valued comajor index under `tripleEquiv`: for any triple
`X : SetValuedLinTriple P n k` and any labeling `ω : P ≃ Fin n`, the comajor index of
`(tripleEquiv hcard k).symm X` depends only on `X.linExt` and `X.thresholds` (independent of
`X.cells`), given explicitly by
$\binom{k}{2} + \sum_{i} (n - t_i) + \sum_{v \in D : \forall i,\, t_i \ne v + 1}
((n - 1 - v) + \#\{i \mid v + 1 \le t_i\})$. -/
theorem comaj_tripleEquiv_symm {n k : ℕ}
    (ω : P ≃ Fin n) (X : SetValuedLinTriple P n k) :
    let hcard : Fintype.card P = n := (Fintype.card_congr ω).trans (Fintype.card_fin n)
    ((tripleEquiv hcard k).symm X).comaj (ω.trans (finCongr hcard.symm)) =
      k.choose 2 + (∑ i : Fin k, (n - X.thresholds i)) +
        ∑ v ∈ (Equiv.Perm.descentSet (X.linExt.trans ω)).filter
            (fun v : Fin n ↦ ∀ i : Fin k, X.thresholds i ≠ v.val + 1),
          ((n - 1 - v.val) +
            (Finset.univ.filter fun i : Fin k ↦ v.val + 1 ≤ X.thresholds i).card) := by
  intro hcard
  let S := (tripleEquiv hcard k).symm X
  let ω' : P ≃ Fin (Fintype.card P) := ω.trans (finCongr hcard.symm)
  have hsplit : S.descentSet ω' = S.extraEntries ∪ (S.descentSet ω' \ S.extraEntries) :=
    (Finset.union_sdiff_of_subset (S.extraEntries_subset_descentSet ω')).symm
  rw [comaj_def, hsplit, Finset.sum_union Finset.disjoint_sdiff]
  have hextra_sum :
      ∑ j ∈ S.extraEntries, (Fintype.card P + k - 1 - j.val) =
        k.choose 2 + ∑ i : Fin k, (n - X.thresholds i) := by
    let d : Fin k → Fin (Fintype.card P + k) := fun i ↦
      ⟨X.thresholds i + i.val, by
        have h1 := X.thresholds_le i
        have h2 := i.isLt
        omega⟩
    have hd_inj : Function.Injective d := fun i₁ i₂ heq ↦ by
      have hval := congrArg Fin.val heq
      dsimp only [d] at hval
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · have hm := X.thresholds_mono hlt.le
        have hlt' : i₁.val < i₂.val := hlt
        omega
      · rfl
      · have hm := X.thresholds_mono hgt.le
        have hgt' : i₂.val < i₁.val := hgt
        omega
    rw [extraEntries_tripleEquiv_symm hcard X, Finset.sum_image (fun i _ j _ h ↦ hd_inj h)]
    have hterm : ∀ i : Fin k,
        Fintype.card P + k - 1 - (X.thresholds i + i.val) =
          (k - 1 - i.val) + (n - X.thresholds i) := fun i ↦ by
      have h1 := X.thresholds_le i
      have h2 := i.isLt
      omega
    have hsum_term :
        (∑ i : Fin k, (Fintype.card P + k - 1 - (X.thresholds i + i.val))) =
          ∑ i : Fin k, ((k - 1 - i.val) + (n - X.thresholds i)) :=
      Finset.sum_congr rfl fun i _ ↦ hterm i
    rw [hsum_term, Finset.sum_add_distrib, sum_fin_rev_val]
  have hnonextra_sum :
      ∑ j ∈ S.descentSet ω' \ S.extraEntries, (Fintype.card P + k - 1 - j.val) =
        ∑ v ∈ (Equiv.Perm.descentSet (X.linExt.trans ω)).filter
            (fun v : Fin n ↦ ∀ i : Fin k, X.thresholds i ≠ v.val + 1),
          ((n - 1 - v.val) +
            (Finset.univ.filter fun i : Fin k ↦ v.val + 1 ≤ X.thresholds i).card) := by
    symm
    refine Finset.sum_bij (fun v _ ↦ S.minEntry (X.linExt v)) ?_ ?_ ?_ ?_
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvD, hvThr⟩
      rcases (Equiv.Perm.isDescentAt_iff _ v).mp
        ((Equiv.Perm.mem_descentSet_iff _ v).mp hvD) with ⟨hv_lt, hω_lt⟩
      let v1 : Fin n := ⟨v.val + 1, hv_lt⟩
      let j := S.minEntry (X.linExt v)
      let j1 := S.minEntry (X.linExt v1)
      have hj_val := minEntry_tripleEquiv_symm hcard X (X.linExt v)
      have hj1_val := minEntry_tripleEquiv_symm hcard X (X.linExt v1)
      simp only [Equiv.symm_apply_apply] at hj_val hj1_val
      have hfilt_eq :
          (Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ v1.val) =
            Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ v.val := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, v1]
        exact ⟨fun hle ↦ Nat.le_of_lt_succ (lt_of_le_of_ne hle (hvThr i)),
          fun hle ↦ hle.trans (Nat.le_succ v.val)⟩
      have hj1_succ : j1.val = j.val + 1 := by
        change (S.minEntry (X.linExt v1)).val = (S.minEntry (X.linExt v)).val + 1
        rw [hj1_val, hj_val, hfilt_eq]
        change v.val + 1 + _ = v.val + _ + 1
        omega
      have hj_lt : j.val + 1 < Fintype.card P + k := hj1_succ ▸ j1.isLt
      have hj1_fin : (⟨j.val + 1, hj_lt⟩ : Fin (Fintype.card P + k)) = j1 :=
        Fin.ext hj1_succ.symm
      refine Finset.mem_sdiff.mpr ⟨mem_descentSet_iff.mpr (Or.inr ⟨hj_lt, ?_, ?_, ?_⟩),
        S.minEntry_notMem_extraEntries (X.linExt v)⟩
      · exact S.minEntry_notMem_extraEntries (X.linExt v)
      · rw [hj1_fin]
        exact S.minEntry_notMem_extraEntries (X.linExt v1)
      · rw [hj1_fin]
        change ω' (S.cellOf (S.minEntry (X.linExt v1))) <
          ω' (S.cellOf (S.minEntry (X.linExt v)))
        rw [cellOf_minEntry, cellOf_minEntry]
        exact Fin.lt_def.mpr (Fin.lt_def.mp hω_lt)
    · intro v₁ _ v₂ _ heq
      exact X.linExt.injective (S.minEntry_injective heq)
    · intro j hj
      rcases Finset.mem_sdiff.mp hj with ⟨hjDes, hjNotE⟩
      rcases mem_descentSet_iff.mp hjDes with hjE | ⟨hj_lt, -, hj1NotE, hω_lt⟩
      · exact False.elim (hjNotE hjE)
      · have hj_min : j = S.minEntry (S.cellOf j) :=
          not_ne_iff.mp (mem_extraEntries_iff.not.mp hjNotE)
        have hj1_min : (⟨j.val + 1, hj_lt⟩ : Fin (Fintype.card P + k)) =
            S.minEntry (S.cellOf ⟨j.val + 1, hj_lt⟩) :=
          not_ne_iff.mp (mem_extraEntries_iff.not.mp hj1NotE)
        let v : Fin n := X.linExt.symm (S.cellOf j)
        let w : Fin n := X.linExt.symm (S.cellOf ⟨j.val + 1, hj_lt⟩)
        have hv_min : S.minEntry (X.linExt v) = j := by
          simp only [v, Equiv.apply_symm_apply]
          exact hj_min.symm
        have hw_min : S.minEntry (X.linExt w) = ⟨j.val + 1, hj_lt⟩ := by
          simp only [w, Equiv.apply_symm_apply]
          exact hj1_min.symm
        have hv_val : (S.minEntry (X.linExt v)).val =
            v.val + (Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ v.val).card := by
          have h := minEntry_tripleEquiv_symm hcard X (X.linExt v)
          simpa only [Equiv.symm_apply_apply] using h
        have hw_val : (S.minEntry (X.linExt w)).val =
            w.val + (Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ w.val).card := by
          have h := minEntry_tripleEquiv_symm hcard X (X.linExt w)
          simpa only [Equiv.symm_apply_apply] using h
        have hj_eq_v : j.val =
            v.val + (Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ v.val).card := by
          rw [← hv_val, hv_min]
        have hj1_eq_w : j.val + 1 =
            w.val + (Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ w.val).card := by
          have h := congrArg Fin.val hw_min
          change (S.minEntry (X.linExt w)).val = j.val + 1 at h
          omega
        have hvw : v.val < w.val := by
          by_contra hge
          have hwv : w.val ≤ v.val := le_of_not_gt hge
          have hsub : (Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ w.val) ⊆
              Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ v.val :=
            fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i,
              (Finset.mem_filter.mp hi).2.trans hwv⟩
          have hle := Finset.card_le_card hsub
          omega
        have hv_lt_n : v.val + 1 < n := lt_of_le_of_lt hvw w.isLt
        have hsub_vw : (Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ v.val) ⊆
            Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ w.val :=
          fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i,
            (Finset.mem_filter.mp hi).2.trans hvw.le⟩
        have hcard_vw := Finset.card_le_card hsub_vw
        have hw_eq : w.val = v.val + 1 := by omega
        have hcard_eq :
            (Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ w.val).card =
              (Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ v.val).card := by omega
        have hfilt_eq := Finset.eq_of_subset_of_card_le hsub_vw hcard_eq.le
        have hv_thr : ∀ i : Fin k, X.thresholds i ≠ v.val + 1 := by
          intro i hi_eq
          have hi_w : i ∈ Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ w.val :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
          rw [← hfilt_eq] at hi_w
          have hi_v := (Finset.mem_filter.mp hi_w).2
          omega
        have hw_fin : (⟨v.val + 1, hv_lt_n⟩ : Fin n) = w := Fin.ext hw_eq.symm
        have hvD : v ∈ Equiv.Perm.descentSet (X.linExt.trans ω) := by
          rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff]
          refine ⟨hv_lt_n, ?_⟩
          rw [hw_fin]
          change ω (X.linExt w) < ω (X.linExt v)
          simp only [v, w, Equiv.apply_symm_apply]
          exact Fin.lt_def.mpr (Fin.lt_def.mp hω_lt)
        exact ⟨v, Finset.mem_filter.mpr ⟨hvD, hv_thr⟩, hv_min⟩
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvD, hvThr⟩
      have hj_val := minEntry_tripleEquiv_symm hcard X (X.linExt v)
      simp only [Equiv.symm_apply_apply] at hj_val
      have hcompl :
          (Finset.univ.filter fun i : Fin k ↦ X.thresholds i ≤ v.val).card +
            (Finset.univ.filter fun i : Fin k ↦ v.val + 1 ≤ X.thresholds i).card = k := by
        have hnot : (Finset.univ.filter fun i : Fin k ↦ v.val + 1 ≤ X.thresholds i) =
            Finset.univ.filter fun i : Fin k ↦ ¬ X.thresholds i ≤ v.val := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        rw [hnot, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
      change (n - 1 - v.val) +
          (Finset.univ.filter fun i : Fin k ↦ v.val + 1 ≤ X.thresholds i).card =
        Fintype.card P + k - 1 - (S.minEntry (X.linExt v)).val
      rw [hj_val]
      omega
  rw [hextra_sum, hnonextra_sum]

/-- Specialization of `comaj_tripleEquiv_symm` at `n = Fintype.card P`. -/
theorem comaj_tripleEquiv_symm_card {k : ℕ}
    (ω : P ≃ Fin (Fintype.card P)) (X : SetValuedLinTriple P (Fintype.card P) k) :
    ((tripleEquiv rfl k).symm X).comaj ω =
      k.choose 2 + (∑ i : Fin k, (Fintype.card P - X.thresholds i)) +
        ∑ v ∈ (Equiv.Perm.descentSet (X.linExt.trans ω)).filter
            (fun v : Fin (Fintype.card P) ↦ ∀ i : Fin k, X.thresholds i ≠ v.val + 1),
          ((Fintype.card P - 1 - v.val) +
            (Finset.univ.filter fun i : Fin k ↦ v.val + 1 ≤ X.thresholds i).card) := by
  simpa using comaj_tripleEquiv_symm ω X

/-- If two set-valued linear extensions $S_1, S_2$ have the same underlying linear extension and
threshold tuple under `tripleEquiv`, then they have the same set-valued comajor index. -/
theorem comaj_eq_of_tripleEquiv {n k : ℕ}
    (hcard : Fintype.card P = n) (ω : P ≃ Fin (Fintype.card P))
    {S₁ S₂ : SetValuedLinearExtension P k}
    (hlin : (tripleEquiv hcard k S₁).linExt = (tripleEquiv hcard k S₂).linExt)
    (hthr : (tripleEquiv hcard k S₁).thresholds = (tripleEquiv hcard k S₂).thresholds) :
    S₁.comaj ω = S₂.comaj ω := by
  let ωn : P ≃ Fin n := ω.trans (finCongr hcard)
  have hω : ωn.trans (finCongr hcard.symm) = ω := by
    ext p
    simp [ωn]
  have h1 := comaj_tripleEquiv_symm ωn (tripleEquiv hcard k S₁)
  have h2 := comaj_tripleEquiv_symm ωn (tripleEquiv hcard k S₂)
  dsimp only at h1 h2
  rw [Equiv.symm_apply_apply, hω] at h1 h2
  rw [h1, h2, hlin, hthr]

end DescentsAndComaj

end SetValuedLinearExtension

end Papers.arxiv_2410_04860
