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

public import Papers.arxiv_2410_04860.ComajDefs
public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.Combinatorics.Young.StandardTableau.Basic
public import TauCeti.Combinatorics.Young.StandardTableau.Corner
public import TauCeti.Combinatorics.Young.StandardTableau.Order
public import TauCeti.Combinatorics.Young.StandardTableau.Reading
public import TauCeti.Combinatorics.Young.StandardTableau.Skew

/-!
# Set-Valued Standard Young Tableaux and Two-Row Shapes

This module specializes `SetValuedLinearExtension` to straight and skew Young diagrams
(`arXiv:2410.04860`):
1. `Papers.arxiv_2410_04860.SetValuedSYT μ k` and
   `Papers.arxiv_2410_04860.SkewSetValuedSYT inner outer k`: straight and skew set-valued
   standard Young tableaux as `SetValuedLinearExtension` over cell posets `↥μ.cells` and
   `↥(outer.cells \ inner.cells)`, together with `equivBot` (`SkewSetValuedSYT ⊥ μ k ≃
   SetValuedSYT μ k`), `equivStandardZero` (`SetValuedSYT μ 0 ≃ StandardYoungTableau μ`), and
   `equivSkewStandardZero` (`SkewSetValuedSYT inner outer 0 ≃ SkewStandardYoungTableau inner
   outer`).
2. Two-row shapes `twoRow a b` and `twoRowRect a`, with exact row lengths, column lengths, cell
   membership, and cardinality lemmas.
3. Row-major natural labeling `rowMajorLabeling μ` (reading order), its naturality
   `isNaturalLabeling_rowMajorLabeling`, tableau-specific `descentSet` and `comaj`, and initial
   subshapes `initialSubshape`.

## Main declarations

- `Papers.arxiv_2410_04860.rowMajorLabeling`,
  `Papers.arxiv_2410_04860.isNaturalLabeling_rowMajorLabeling`,
  `Papers.arxiv_2410_04860.twoRow`, `Papers.arxiv_2410_04860.twoRowRect`.
- `Papers.arxiv_2410_04860.SetValuedSYT`, `Papers.arxiv_2410_04860.SkewSetValuedSYT`,
  `Papers.arxiv_2410_04860.SetValuedSYT.card_cells_eq` (`card_cells_eq`),
  `Papers.arxiv_2410_04860.SetValuedSYT.linearExtensionToStandard`,
  `Papers.arxiv_2410_04860.SetValuedSYT.equivStandardZero`,
  `Papers.arxiv_2410_04860.SkewSetValuedSYT.equivBot`,
  `Papers.arxiv_2410_04860.SkewSetValuedSYT.equivSkewStandardZero`.
- `Papers.arxiv_2410_04860.SetValuedSYT.descentSet`,
  `Papers.arxiv_2410_04860.SetValuedSYT.comaj`,
  `Papers.arxiv_2410_04860.SetValuedSYT.comaj_zero_eq_standard`,
  `Papers.arxiv_2410_04860.initialSubshape`,
  `Papers.arxiv_2410_04860.TwoRowRectUnrestrictedIndex`.

## Source correspondence

Anchored to `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860`,
lines 90–101, 168–173, and 803–817).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_04860

open Order TauCeti

/-! ### Row-major natural labeling and two-row Young diagrams -/

/-- The row-major natural labeling $\omega_\mu : \mu \simeq \mathrm{Fin}\,|\mu|$ of a Young
diagram, mapping each cell $c \in \mu$ to its reading index in row-major order. -/
noncomputable def rowMajorLabeling (μ : YoungDiagram) : ↥μ.cells ≃ Fin μ.card :=
  (StandardYoungTableau.rowSuperstandard μ).toTableau

/-- Definitional characterization of `rowMajorLabeling`. -/
theorem rowMajorLabeling_def (μ : YoungDiagram) :
    rowMajorLabeling μ = (StandardYoungTableau.rowSuperstandard μ).toTableau :=
  (rfl)

@[simp]
theorem rowMajorLabeling_apply (μ : YoungDiagram) (c : ↥μ.cells) :
    rowMajorLabeling μ c = StandardYoungTableau.rowSuperstandard μ c :=
  (rfl)

/-- Numerical reading-index value of `rowMajorLabeling μ c`. -/
theorem rowMajorLabeling_apply_val (μ : YoungDiagram) (c : ↥μ.cells) :
    (rowMajorLabeling μ c).val = YoungDiagram.readingIndex μ c.1 :=
  StandardYoungTableau.rowSuperstandard_apply_val μ c

/-- `rowMajorLabeling μ` is a natural labeling of the cell poset `↥μ.cells`. -/
theorem isNaturalLabeling_rowMajorLabeling (μ : YoungDiagram) :
    IsNaturalLabeling (rowMajorLabeling μ) := by
  intro c d hcd
  rcases eq_or_ne c d with rfl | hne
  · exact False.elim (lt_irrefl _ hcd)
  · have hle : c.1 ≤ d.1 := Subtype.coe_le_coe.mpr hcd.le
    rcases lt_or_eq_of_le (show c.1.1 ≤ d.1.1 from hle.1) with hfst | hfst
    · exact Fin.lt_def.mpr (by
        simpa [rowMajorLabeling] using
          YoungDiagram.readingIndex_lt_readingIndex_of_fst_lt c.2 hfst)
    · have hsnd : c.1.2 < d.1.2 := by
        rcases lt_or_eq_of_le (show c.1.2 ≤ d.1.2 from hle.2) with h | h
        · exact h
        · exact False.elim (hne (Subtype.ext (Prod.ext hfst h)))
      exact Fin.lt_def.mpr (by
        simpa [rowMajorLabeling] using
          YoungDiagram.readingIndex_lt_readingIndex_of_snd_lt hfst hsnd)

/-- The two-row Young diagram $(a, b)$ when $b \le a$, represented via
`YoungDiagram.ofRowLensFin ![a, b]`. -/
def twoRow (a b : ℕ) (h : b ≤ a) : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![a, b] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all)

/-- Definitional characterization of `twoRow`. -/
theorem twoRow_def (a b : ℕ) (h : b ≤ a) :
    twoRow a b h = YoungDiagram.ofRowLensFin ![a, b] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all) :=
  (rfl)

/-- The first row of `twoRow a b h` has length $a$. -/
@[simp]
theorem rowLen_twoRow_zero (a b : ℕ) (h : b ≤ a) :
    (twoRow a b h).rowLen 0 = a := by
  simpa [twoRow] using YoungDiagram.rowLen_ofRowLensFin ![a, b] _ (0 : Fin 2)

/-- The second row of `twoRow a b h` has length $b$. -/
@[simp]
theorem rowLen_twoRow_one (a b : ℕ) (h : b ≤ a) :
    (twoRow a b h).rowLen 1 = b := by
  simpa [twoRow] using YoungDiagram.rowLen_ofRowLensFin ![a, b] _ (1 : Fin 2)

/-- Rows of `twoRow a b h` with index $\ge 2$ are empty. -/
@[simp]
theorem rowLen_twoRow_of_two_le (a b : ℕ) (h : b ≤ a) {i : ℕ} (hi : 2 ≤ i) :
    (twoRow a b h).rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le ![a, b] _ hi

/-- Cell membership in `twoRow a b h`. -/
@[simp, grind =]
theorem mem_twoRow_iff {a b : ℕ} (h : b ≤ a) {c : ℕ × ℕ} :
    c ∈ twoRow a b h ↔ (c.1 = 0 ∧ c.2 < a) ∨ (c.1 = 1 ∧ c.2 < b) := by
  rw [YoungDiagram.mem_iff_lt_rowLen]
  rcases c with ⟨i, j⟩
  rcases Nat.lt_trichotomy i 1 with hi0 | rfl | hi2
  · have : i = 0 := by omega
    subst this
    simp [rowLen_twoRow_zero]
  · simp [rowLen_twoRow_one]
  · have hi_ge : 2 ≤ i := by omega
    rw [rowLen_twoRow_of_two_le a b h hi_ge]
    constructor
    · intro hlt; omega
    · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> omega

/-- Cardinality of `twoRow a b h` is $a + b$. -/
@[simp]
theorem card_twoRow (a b : ℕ) (h : b ≤ a) :
    (twoRow a b h).card = a + b := by
  rw [twoRow_def, YoungDiagram.card_ofRowLensFin, Fin.sum_univ_two]
  rfl

/-- Column height of `twoRow a b h` is at most $2$. -/
theorem colLen_zero_twoRow_le (a b : ℕ) (h : b ≤ a) :
    (twoRow a b h).colLen 0 ≤ 2 :=
  YoungDiagram.colLen_zero_ofRowLensFin_le ![a, b] _

/-- Column $0$ length of `twoRow a b h` when $0 < b$ is $2$. -/
@[simp]
theorem colLen_zero_twoRow_of_pos {a b : ℕ} (h : b ≤ a) (hb : 0 < b) :
    (twoRow a b h).colLen 0 = 2 := by
  have hle : (twoRow a b h).colLen 0 ≤ 2 := colLen_zero_twoRow_le a b h
  have hgt : 1 < (twoRow a b h).colLen 0 :=
    YoungDiagram.mem_iff_lt_colLen.mp ((mem_twoRow_iff h).mpr (Or.inr ⟨rfl, hb⟩))
  omega

/-- The empty $2 \times 0$ diagram `twoRow 0 0 le_rfl` equals $\bot$. -/
@[simp]
theorem twoRow_zero_zero : twoRow 0 0 le_rfl = ⊥ := by
  ext ⟨i, j⟩
  simp

/-- The rectangular $2 \times a$ Young diagram $(a, a)$. -/
abbrev twoRowRect (a : ℕ) : YoungDiagram :=
  twoRow a a le_rfl

/-- Cardinality of `twoRowRect a` is $2a$. -/
theorem card_twoRowRect (a : ℕ) : (twoRowRect a).card = 2 * a := by
  rw [twoRowRect, card_twoRow]
  omega

/-! ### Straight and skew set-valued standard Young tableaux -/

/-- A straight set-valued standard Young tableau of shape $\mu$ with $k$ extra entries:
a set-valued linear extension of the cell poset $\mu$ with $k$ extra entries. -/
abbrev SetValuedSYT (μ : YoungDiagram) (k : ℕ) : Type :=
  SetValuedLinearExtension ↥μ.cells k

/-- A skew set-valued standard Young tableau of skew shape $\nu / \mu$ with $k$ extra entries:
a set-valued linear extension of the skew cell poset $\nu \setminus \mu$ with $k$ extra entries. -/
abbrev SkewSetValuedSYT (inner outer : YoungDiagram) (k : ℕ) : Type :=
  SetValuedLinearExtension ↥(outer.cells \ inner.cells) k

namespace SetValuedSYT

/-- The `Fintype` cardinality of the cell subtype `↥μ.cells` equals `μ.card`. -/
lemma card_cells_eq (μ : YoungDiagram) : Fintype.card ↥μ.cells = μ.card := by
  rw [Fintype.card_coe, YoungDiagram.card]

/-- For $0 < k$, there are no set-valued standard Young tableaux of empty shape $\bot$. -/
theorem isEmpty_bot {k : ℕ} (hk : 0 < k) : IsEmpty (SetValuedSYT ⊥ k) := by
  have : IsEmpty ↥(⊥ : YoungDiagram).cells := ⟨fun ⟨_, hp⟩ ↦ by simp at hp⟩
  exact SetValuedLinearExtension.isEmpty_of_isEmpty hk

/-- For $0 < k$, there are no set-valued standard Young tableaux of shape `twoRowRect 0`. -/
theorem isEmpty_twoRowRect_zero {k : ℕ} (hk : 0 < k) :
    IsEmpty (SetValuedSYT (twoRowRect 0) k) := by
  rw [twoRowRect, twoRow_zero_zero]
  exact isEmpty_bot hk

/-- Coordinatewise characterization of strict inequality in the cell poset `↥μ.cells`. -/
lemma cell_lt_iff_ne_and_le {μ : YoungDiagram} {c d : ↥μ.cells} :
    c < d ↔ c ≠ d ∧ c.1.1 ≤ d.1.1 ∧ c.1.2 ≤ d.1.2 := by
  rw [lt_iff_le_and_ne]
  exact ⟨fun ⟨hle, hne⟩ ↦ ⟨hne, hle.1, hle.2⟩, fun ⟨hne, h1, h2⟩ ↦ ⟨⟨h1, h2⟩, hne⟩⟩

/-- Every standard Young tableau induces a linear extension of the cell poset `↥μ.cells`. -/
lemma standard_to_isLinearExtension {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    ((finCongr (card_cells_eq μ)).trans T.toTableau.symm).IsLinearExtension := by
  refine Equiv.isLinearExtension_iff_strictMono_symm.mpr fun c d hcd ↦ ?_
  change T.toTableau c < T.toTableau d
  rcases cell_lt_iff_ne_and_le.mp hcd with ⟨hne, h1, h2⟩
  rcases lt_or_eq_of_le h1 with h1' | h1'
  · have hc2 : (c.1.1, d.1.2) ∈ μ := μ.up_left_mem h1'.le le_rfl d.2
    have hrow : T.toTableau c ≤ T.toTableau ⟨(c.1.1, d.1.2), hc2⟩ := by
      rcases lt_or_eq_of_le h2 with h2' | h2'
      · exact (T.row_strict h2' hc2).le
      · exact le_of_eq (congrArg T.toTableau (Subtype.ext (Prod.ext rfl h2')))
    exact hrow.trans_lt (T.col_strict h1' d.2)
  · have h2' : c.1.2 < d.1.2 := lt_of_le_of_ne h2 fun h ↦
      hne (Subtype.ext (Prod.ext h1' h))
    have hc_eq : c = ⟨(d.1.1, c.1.2), μ.up_left_mem le_rfl h2'.le d.2⟩ :=
      Subtype.ext (Prod.ext h1' rfl)
    rw [hc_eq]
    exact T.row_strict h2' d.2

/-- Convert a linear extension of `↥μ.cells` into a `StandardYoungTableau μ`. -/
def linearExtensionToStandard {μ : YoungDiagram}
    (T : Fin (Fintype.card ↥μ.cells) ≃ ↥μ.cells) (hT : T.IsLinearExtension) :
    StandardYoungTableau μ where
  toTableau := T.symm.trans (finCongr (card_cells_eq μ))
  row_strict' := fun {i j₁ j₂} hj hcell ↦ by
    have h1 : (i, j₁) ∈ μ := μ.up_left_mem le_rfl hj.le hcell
    have hlt : (⟨(i, j₁), h1⟩ : ↥μ.cells) < ⟨(i, j₂), hcell⟩ :=
      cell_lt_iff_ne_and_le.mpr ⟨fun h ↦ hj.ne (congrArg (fun x ↦ x.1.2) h), le_rfl, hj.le⟩
    have hsym := hT.symm_lt_of_lt hlt
    exact Fin.lt_def.mpr (by
      simpa only [Equiv.trans_apply, finCongr_apply, Fin.val_cast] using Fin.lt_def.mp hsym)
  col_strict' := fun {i₁ i₂ j} hi hcell ↦ by
    have h1 : (i₁, j) ∈ μ := μ.up_left_mem hi.le le_rfl hcell
    have hlt : (⟨(i₁, j), h1⟩ : ↥μ.cells) < ⟨(i₂, j), hcell⟩ :=
      cell_lt_iff_ne_and_le.mpr ⟨fun h ↦ hi.ne (congrArg (fun x ↦ x.1.1) h), hi.le, le_rfl⟩
    have hsym := hT.symm_lt_of_lt hlt
    exact Fin.lt_def.mpr (by
      simpa only [Equiv.trans_apply, finCongr_apply, Fin.val_cast] using Fin.lt_def.mp hsym)

@[simp]
theorem toTableau_linearExtensionToStandard {μ : YoungDiagram}
    (T : Fin (Fintype.card ↥μ.cells) ≃ ↥μ.cells) (hT : T.IsLinearExtension) :
    (linearExtensionToStandard T hT).toTableau =
      T.symm.trans (finCongr (card_cells_eq μ)) :=
  (rfl)

@[simp]
theorem linearExtensionToStandard_apply {μ : YoungDiagram}
    (T : Fin (Fintype.card ↥μ.cells) ≃ ↥μ.cells) (hT : T.IsLinearExtension) (c : ↥μ.cells) :
    linearExtensionToStandard T hT c = finCongr (card_cells_eq μ) (T.symm c) :=
  (rfl)

/-- Canonical bijection between `SetValuedSYT μ 0` and `StandardYoungTableau μ`. -/
noncomputable def equivStandardZero (μ : YoungDiagram) :
    SetValuedSYT μ 0 ≃ StandardYoungTableau μ where
  toFun S :=
    let T := SetValuedLinearExtension.equivLinearExtensionZero ↥μ.cells S
    linearExtensionToStandard T.1 T.2
  invFun T :=
    (SetValuedLinearExtension.equivLinearExtensionZero ↥μ.cells).symm
      ⟨(finCongr (card_cells_eq μ)).trans T.toTableau.symm, standard_to_isLinearExtension T⟩
  left_inv S := by
    let e0 := SetValuedLinearExtension.equivLinearExtensionZero ↥μ.cells
    have hEq : (⟨(finCongr (card_cells_eq μ)).trans (linearExtensionToStandard (e0 S).1
        (e0 S).2).toTableau.symm,
        standard_to_isLinearExtension (linearExtensionToStandard (e0 S).1 (e0 S).2)⟩ :
        {T : Fin (Fintype.card ↥μ.cells) ≃ ↥μ.cells // T.IsLinearExtension}) = e0 S := by
      refine Subtype.ext (Equiv.ext fun i ↦ ?_)
      simp
    change e0.symm ⟨_, _⟩ = S
    rw [hEq]
    exact e0.left_inv S
  right_inv T := by
    let e0 := SetValuedLinearExtension.equivLinearExtensionZero ↥μ.cells
    let P : {T : Fin (Fintype.card ↥μ.cells) ≃ ↥μ.cells // T.IsLinearExtension} :=
      ⟨(finCongr (card_cells_eq μ)).trans T.toTableau.symm, standard_to_isLinearExtension T⟩
    have hR : (e0 (e0.symm P)).1 = P.1 := congrArg Subtype.val (e0.right_inv P)
    ext c
    change (finCongr (card_cells_eq μ) ((e0 (e0.symm P)).1.symm c)).val = (T.toTableau c).val
    rw [hR]
    change (finCongr (card_cells_eq μ)
      (((finCongr (card_cells_eq μ)).trans T.toTableau.symm).symm c)).val = (T.toTableau c).val
    rw [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]

/-- `SetValuedSYT.equivStandardZero` identifies the cell holding entry $x$ with the unique cell
carrying label $x$ in the standard Young tableau. -/
@[simp]
theorem equivStandardZero_apply_val {μ : YoungDiagram} (S : SetValuedSYT μ 0) (c : ↥μ.cells) :
    (equivStandardZero μ S c).val =
      ((SetValuedLinearExtension.equivLinearExtensionZero ↥μ.cells S).1.symm c).val := by
  change (finCongr (card_cells_eq μ)
    ((SetValuedLinearExtension.equivLinearExtensionZero ↥μ.cells S).1.symm c)).val = _
  rw [finCongr_apply, Fin.val_cast]

/-- Set-valued descent set of `S : SetValuedSYT μ k` with respect to the row-major natural
labeling of $\mu$. -/
noncomputable def descentSet {μ : YoungDiagram} {k : ℕ} (S : SetValuedSYT μ k) :
    Finset (Fin (Fintype.card ↥μ.cells + k)) :=
  SetValuedLinearExtension.descentSet
    ((rowMajorLabeling μ).trans (finCongr (card_cells_eq μ).symm)) S

/-- Definitional characterization of `SetValuedSYT.descentSet`. -/
theorem descentSet_def {μ : YoungDiagram} {k : ℕ} (S : SetValuedSYT μ k) :
    SetValuedSYT.descentSet S =
      SetValuedLinearExtension.descentSet
        ((rowMajorLabeling μ).trans (finCongr (card_cells_eq μ).symm)) S :=
  (rfl)

/-- Membership characterization for `SetValuedSYT.descentSet`. -/
@[simp, grind =]
theorem mem_descentSet_iff {μ : YoungDiagram} {k : ℕ} {S : SetValuedSYT μ k}
    {j : Fin (Fintype.card ↥μ.cells + k)} :
    j ∈ SetValuedSYT.descentSet S ↔
      j ∈ S.extraEntries ∨
        ∃ h : j.val + 1 < Fintype.card ↥μ.cells + k,
          j ∉ S.extraEntries ∧ ⟨j.val + 1, h⟩ ∉ S.extraEntries ∧
            rowMajorLabeling μ (S.cellOf ⟨j.val + 1, h⟩) <
              rowMajorLabeling μ (S.cellOf j) := by
  rw [descentSet_def, SetValuedLinearExtension.mem_descentSet_iff]
  simp only [Equiv.trans_apply, Fin.lt_def, finCongr_apply, Fin.val_cast]

/-- Set-valued comajor index of `S : SetValuedSYT μ k` with respect to the row-major natural
labeling of $\mu$. -/
noncomputable def comaj {μ : YoungDiagram} {k : ℕ} (S : SetValuedSYT μ k) : ℕ :=
  SetValuedLinearExtension.comaj
    ((rowMajorLabeling μ).trans (finCongr (card_cells_eq μ).symm)) S

/-- Definitional characterization of `SetValuedSYT.comaj`. -/
theorem comaj_def {μ : YoungDiagram} {k : ℕ} (S : SetValuedSYT μ k) :
    SetValuedSYT.comaj S =
      SetValuedLinearExtension.comaj
        ((rowMajorLabeling μ).trans (finCongr (card_cells_eq μ).symm)) S :=
  (rfl)

/-- At $k = 0$, `SetValuedSYT.comaj S` equals the row-major `linExtComaj` of the corresponding
standard Young tableau `(equivStandardZero μ S).toTableau.symm`. -/
theorem comaj_zero_eq_standard {μ : YoungDiagram} (S : SetValuedSYT μ 0) :
    SetValuedSYT.comaj S =
      linExtComaj (rowMajorLabeling μ) ((equivStandardZero μ S).toTableau.symm) := by
  rw [comaj_def, SetValuedLinearExtension.comaj_zero_eq_linExtComaj,
    linExtComaj_def, linExtComaj_def]
  let e0 := finCongr (card_cells_eq μ)
  let σ : Equiv.Perm (Fin μ.card) :=
    (equivStandardZero μ S).toTableau.symm.trans (rowMajorLabeling μ)
  have he : ((SetValuedLinearExtension.equivLinearExtensionZero ↥μ.cells S).1.trans
      ((rowMajorLabeling μ).trans e0.symm) :
      Equiv.Perm (Fin (Fintype.card ↥μ.cells))) =
      (e0.trans σ).trans e0.symm := by
    ext i
    change ((rowMajorLabeling μ)
      ((SetValuedLinearExtension.equivLinearExtensionZero ↥μ.cells S).1 i)).val =
      ((rowMajorLabeling μ)
        (((SetValuedLinearExtension.equivLinearExtensionZero ↥μ.cells S).1.symm.trans e0).symm
          (e0 i))).val
    rw [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  have he' :
      ((SetValuedLinearExtension.equivLinearExtensionZero ↥μ.cells S).1.trans
          ((rowMajorLabeling μ).trans (finCongr (card_cells_eq μ).symm)) :
          Equiv.Perm (Fin (Fintype.card ↥μ.cells))) =
        (e0.trans σ).trans e0.symm := he
  rw [he']
  refine Finset.sum_bij (fun j _ ↦ e0 j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff] at hj ⊢
    rcases hj with ⟨hj1, hjlt⟩
    refine ⟨by simpa [e0] using hj1, ?_⟩
    have hlt : σ ⟨(e0 j).val + 1, by simpa [e0] using hj1⟩ < σ (e0 j) := by
      change ((e0.trans σ).trans e0.symm) ⟨j.val + 1, hj1⟩ <
        ((e0.trans σ).trans e0.symm) j at hjlt
      simp only [Equiv.trans_apply, Fin.lt_def] at hjlt ⊢
      have hsucc : e0 ⟨j.val + 1, hj1⟩ = ⟨(e0 j).val + 1, by simpa [e0] using hj1⟩ := by
        ext; simp [e0]
      change (e0.symm (σ (e0 ⟨j.val + 1, hj1⟩))).val < (e0.symm (σ (e0 j))).val at hjlt
      rw [hsucc] at hjlt
      simpa only [e0, finCongr_symm, finCongr_apply, Fin.val_cast] using hjlt
    exact hlt
  · intro j₁ _ j₂ _ h
    exact e0.injective h
  · intro i hi
    rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff] at hi
    rcases hi with ⟨hi1, hilt⟩
    refine ⟨e0.symm i, ?_, e0.apply_symm_apply i⟩
    rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff]
    refine ⟨by simpa [e0] using hi1, ?_⟩
    change ((e0.trans σ).trans e0.symm) ⟨(e0.symm i).val + 1, by simpa [e0] using hi1⟩ <
      ((e0.trans σ).trans e0.symm) (e0.symm i)
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Fin.lt_def]
    have hsucc : e0 ⟨(e0.symm i).val + 1, by simpa [e0] using hi1⟩ = ⟨i.val + 1, hi1⟩ := by
      ext; simp [e0]
    rw [hsucc]
    change (e0.symm (σ ⟨i.val + 1, hi1⟩)).val < (e0.symm (σ i)).val
    simpa only [e0, finCongr_symm, finCongr_apply, Fin.val_cast] using Fin.lt_def.mp hilt
  · intro j _
    simp [e0]

end SetValuedSYT

namespace SkewSetValuedSYT

private def botCellsOrderIso (μ : YoungDiagram) :
    ↥(μ.cells \ (⊥ : YoungDiagram).cells) ≃o ↥μ.cells where
  toEquiv :=
    { toFun := fun c ↦ ⟨c.1, (Finset.mem_sdiff.mp c.2).1⟩
      invFun := fun c ↦ ⟨c.1, Finset.mem_sdiff.mpr ⟨c.2, by simp⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := Iff.rfl

/-- Canonical bijection `SkewSetValuedSYT ⊥ μ k ≃ SetValuedSYT μ k`. -/
def equivBot (μ : YoungDiagram) (k : ℕ) :
    SkewSetValuedSYT ⊥ μ k ≃ SetValuedSYT μ k :=
  SetValuedLinearExtension.orderIsoEquiv (botCellsOrderIso μ) k

private lemma card_sdiff_eq {inner outer : YoungDiagram} (hle : inner ≤ outer) :
    Fintype.card ↥(outer.cells \ inner.cells) = outer.card - inner.card := by
  rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.coe_subset.mp hle),
    YoungDiagram.card, YoungDiagram.card]

private lemma skew_to_isLinearExtension {inner outer : YoungDiagram} (hle : inner ≤ outer)
    (T : SkewStandardYoungTableau inner outer) :
    ((finCongr (card_sdiff_eq hle)).trans T.labeling.symm).IsLinearExtension := by
  refine Equiv.isLinearExtension_iff_strictMono_symm.mpr fun a b hab ↦ ?_
  change T.labeling a < T.labeling b
  have hle' : a ≤ b := hab.le
  have hne : a ≠ b := hab.ne
  have h1 : a.1.1 ≤ b.1.1 := hle'.1
  have h2 : a.1.2 ≤ b.1.2 := hle'.2
  rcases lt_or_eq_of_le h1 with h1' | h1'
  · have hmid : (a.1.1, b.1.2) ∈ outer.cells \ inner.cells :=
      Finset.mem_sdiff.mpr ⟨outer.up_left_mem h1'.le le_rfl (Finset.mem_sdiff.mp b.2).1,
        fun hmem ↦ (Finset.mem_sdiff.mp a.2).2 (inner.up_left_mem le_rfl h2 hmem)⟩
    have hrow : T.labeling a ≤ T.labeling ⟨(a.1.1, b.1.2), hmid⟩ := by
      rcases lt_or_eq_of_le h2 with h2' | h2'
      · exact (T.row_strict a ⟨(a.1.1, b.1.2), hmid⟩ rfl h2').le
      · exact le_of_eq (congrArg T.labeling (Subtype.ext (Prod.ext rfl h2')))
    exact hrow.trans_lt (T.col_strict ⟨(a.1.1, b.1.2), hmid⟩ b rfl h1')
  · have h2' : a.1.2 < b.1.2 := lt_of_le_of_ne h2 fun h ↦
      hne (Subtype.ext (Prod.ext h1' h))
    exact T.row_strict a b h1' h2'

private def linearExtensionToSkew {inner outer : YoungDiagram} (hle : inner ≤ outer)
    (T : Fin (Fintype.card ↥(outer.cells \ inner.cells)) ≃ ↥(outer.cells \ inner.cells))
    (hT : T.IsLinearExtension) :
    SkewStandardYoungTableau inner outer where
  le := hle
  labeling := T.symm.trans (finCongr (card_sdiff_eq hle))
  row_strict' := fun a b hi hj ↦ by
    have hlt : a < b := lt_of_le_of_ne ⟨hi.le, hj.le⟩ fun h ↦
      hj.ne (congrArg (fun x : ↥(outer.cells \ inner.cells) ↦ x.1.2) h)
    have hsym := hT.symm_lt_of_lt hlt
    exact Fin.lt_def.mpr (by
      simpa only [Equiv.trans_apply, finCongr_apply, Fin.val_cast] using Fin.lt_def.mp hsym)
  col_strict' := fun a b hj hi ↦ by
    have hlt : a < b := lt_of_le_of_ne ⟨hi.le, hj.le⟩ fun h ↦
      hi.ne (congrArg (fun x : ↥(outer.cells \ inner.cells) ↦ x.1.1) h)
    have hsym := hT.symm_lt_of_lt hlt
    exact Fin.lt_def.mpr (by
      simpa only [Equiv.trans_apply, finCongr_apply, Fin.val_cast] using Fin.lt_def.mp hsym)

/-- Canonical bijection `SkewSetValuedSYT inner outer 0 ≃ SkewStandardYoungTableau inner outer`
when `inner ≤ outer`. -/
noncomputable def equivSkewStandardZero {inner outer : YoungDiagram} (hle : inner ≤ outer) :
    SkewSetValuedSYT inner outer 0 ≃ SkewStandardYoungTableau inner outer where
  toFun S :=
    let T := SetValuedLinearExtension.equivLinearExtensionZero _ S
    linearExtensionToSkew hle T.1 T.2
  invFun T :=
    (SetValuedLinearExtension.equivLinearExtensionZero _).symm
      ⟨(finCongr (card_sdiff_eq hle)).trans T.labeling.symm, skew_to_isLinearExtension hle T⟩
  left_inv S := by
    let e0 := SetValuedLinearExtension.equivLinearExtensionZero
      ↥(outer.cells \ inner.cells)
    have hEq : (⟨(finCongr (card_sdiff_eq hle)).trans (linearExtensionToSkew hle (e0 S).1
        (e0 S).2).labeling.symm,
        skew_to_isLinearExtension hle (linearExtensionToSkew hle (e0 S).1 (e0 S).2)⟩ :
        {T : Fin (Fintype.card ↥(outer.cells \ inner.cells)) ≃
          ↥(outer.cells \ inner.cells) // T.IsLinearExtension}) = e0 S := by
      refine Subtype.ext (Equiv.ext fun i ↦ ?_)
      simp [linearExtensionToSkew]
    change e0.symm ⟨_, _⟩ = S
    rw [hEq]
    exact e0.left_inv S
  right_inv T := by
    let e0 := SetValuedLinearExtension.equivLinearExtensionZero
      ↥(outer.cells \ inner.cells)
    let P : {T : Fin (Fintype.card ↥(outer.cells \ inner.cells)) ≃
      ↥(outer.cells \ inner.cells) // T.IsLinearExtension} :=
      ⟨(finCongr (card_sdiff_eq hle)).trans T.labeling.symm, skew_to_isLinearExtension hle T⟩
    have hR : (e0 (e0.symm P)).1 = P.1 := congrArg Subtype.val (e0.right_inv P)
    ext c
    change (finCongr (card_sdiff_eq hle) ((e0 (e0.symm P)).1.symm c)).val = (T.labeling c).val
    rw [hR]
    change (finCongr (card_sdiff_eq hle)
      (((finCongr (card_sdiff_eq hle)).trans T.labeling.symm).symm c)).val = (T.labeling c).val
    rw [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]

@[simp]
theorem equivSkewStandardZero_apply_val {inner outer : YoungDiagram} (hle : inner ≤ outer)
    (S : SkewSetValuedSYT inner outer 0) (c : ↥(outer.cells \ inner.cells)) :
    (equivSkewStandardZero hle S c).val =
      ((SetValuedLinearExtension.equivLinearExtensionZero _ S).1.symm c).val := by
  change (finCongr (card_sdiff_eq hle)
    ((SetValuedLinearExtension.equivLinearExtensionZero _ S).1.symm c)).val = _
  rw [finCongr_apply, Fin.val_cast]

end SkewSetValuedSYT

/-! ### Initial subshapes of standard Young tableaux -/

/-- The initial subshape of a standard Young tableau $T$ of shape $\mu$ consisting of all cells
receiving the smallest $t$ labels (strictly below $t$). -/
def initialSubshape {μ : YoungDiagram} (T : StandardYoungTableau μ) (t : ℕ) :
    YoungDiagram where
  cells := μ.cells.filter fun c ↦ ∃ hc : c ∈ μ, (T ⟨c, hc⟩).val < t
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells] at ha ⊢
    obtain ⟨ha_mem, ha_mem', hat⟩ := ha
    have hba' : b ≤ a := hba
    have hb_mem : b ∈ μ := μ.isLowerSet hba' ha_mem
    refine ⟨hb_mem, hb_mem, ?_⟩
    rcases eq_or_ne b a with rfl | hne
    · exact hat
    · have hT : T ⟨b, hb_mem⟩ < T ⟨a, ha_mem'⟩ := by
        rcases lt_or_eq_of_le (show b.1 ≤ a.1 from hba'.1) with h1 | h1
        · have hc : (b.1, a.2) ∈ μ := μ.up_left_mem h1.le le_rfl ha_mem
          have hrow : T ⟨b, hb_mem⟩ ≤ T ⟨(b.1, a.2), hc⟩ := by
            rcases lt_or_eq_of_le (show b.2 ≤ a.2 from hba'.2) with h2 | h2
            · exact (T.row_strict h2 hc).le
            · exact le_of_eq (congrArg T (Subtype.ext (Prod.ext rfl h2)))
          exact hrow.trans_lt (T.col_strict h1 ha_mem')
        · have h2 : b.2 < a.2 := lt_of_le_of_ne hba'.2 fun h ↦ hne (Prod.ext h1 h)
          have hsub : (⟨b, hb_mem⟩ : ↥μ.cells) =
              ⟨(a.1, b.2), μ.up_left_mem le_rfl h2.le ha_mem⟩ :=
            Subtype.ext (Prod.ext h1 rfl)
          rw [hsub]
          exact T.row_strict h2 ha_mem'
      exact lt_trans (Fin.lt_def.mp hT) hat

/-- Definitional characterization of the cell finset of `initialSubshape T t`. -/
theorem cells_initialSubshape {μ : YoungDiagram} (T : StandardYoungTableau μ) (t : ℕ) :
    (initialSubshape T t).cells = μ.cells.filter fun c ↦ ∃ hc : c ∈ μ, (T ⟨c, hc⟩).val < t :=
  (rfl)

@[simp, grind =]
theorem mem_initialSubshape {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (t : ℕ) {c : ℕ × ℕ} (hc : c ∈ μ) :
    c ∈ initialSubshape T t ↔ (T ⟨c, hc⟩).val < t := by
  change c ∈ μ.cells.filter (fun d ↦ ∃ hd : d ∈ μ, (T ⟨d, hd⟩).val < t) ↔ (T ⟨c, hc⟩).val < t
  simp only [Finset.mem_filter, YoungDiagram.mem_cells]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hc, hc, h⟩⟩

/-- Every initial subshape `initialSubshape T t` is contained in $\mu$. -/
theorem initialSubshape_le {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (t : ℕ) : initialSubshape T t ≤ μ :=
  Finset.filter_subset _ _

@[simp]
theorem initialSubshape_zero {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    initialSubshape T 0 = ⊥ := by
  ext c
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells]
  refine ⟨fun hc ↦ ?_, fun hc ↦ False.elim (by simp at hc)⟩
  have hlt := (mem_initialSubshape T 0 (initialSubshape_le T 0 hc)).mp hc
  omega

@[simp]
theorem initialSubshape_card {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    initialSubshape T μ.card = μ := by
  ext c
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells]
  exact ⟨fun hc ↦ initialSubshape_le T μ.card hc,
    fun hc ↦ (mem_initialSubshape T μ.card hc).mpr (T ⟨c, hc⟩).isLt⟩

/-- `initialSubshape T` is monotone in the threshold $t$. -/
theorem initialSubshape_mono {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {s t : ℕ} (hst : s ≤ t) : initialSubshape T s ≤ initialSubshape T t := by
  intro c hc
  have hmem := initialSubshape_le T s hc
  rw [mem_initialSubshape T s hmem] at hc
  rw [mem_initialSubshape T t hmem]
  exact lt_of_lt_of_le hc hst

/-- For $t \le |\mu|$, `initialSubshape T t` has cardinality $t$. -/
@[simp]
theorem card_initialSubshape {μ : YoungDiagram} (T : StandardYoungTableau μ)
    {t : ℕ} (ht : t ≤ μ.card) : (initialSubshape T t).card = t := by
  have himg : (initialSubshape T t).cells =
      (Finset.univ.filter fun x : Fin μ.card ↦ x.val < t).image
        (fun x ↦ (T.toTableau.symm x).1) := by
    ext c
    simp only [Finset.mem_image]
    change c ∈ μ.cells.filter (fun d ↦ ∃ hd : d ∈ μ, (T ⟨d, hd⟩).val < t) ↔ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, YoungDiagram.mem_cells]
    refine ⟨fun ⟨hc, _, hlt⟩ ↦ ⟨T ⟨c, hc⟩, hlt, ?_⟩, ?_⟩
    · change (T.toTableau.symm (T.toTableau ⟨c, hc⟩)).1 = c
      rw [Equiv.symm_apply_apply]
    rintro ⟨x, hx, rfl⟩
    refine ⟨(T.toTableau.symm x).2, (T.toTableau.symm x).2, ?_⟩
    change (T.toTableau (T.toTableau.symm x)).val < t
    rw [Equiv.apply_symm_apply]
    exact hx
  rw [YoungDiagram.card, himg, Finset.card_image_of_injective _ (fun x y h ↦
    T.toTableau.symm.injective (Subtype.ext h))]
  have hr : (Finset.univ.filter fun x : Fin μ.card ↦ x.val < t).image Fin.val =
      Finset.range t := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx,
      fun ha ↦ ⟨⟨a, lt_of_lt_of_le ha ht⟩, ha, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hr, Finset.card_range]

/-! ### Shared index type for unrestricted rectangular two-row set-valued tableaux -/

/-- Index `(b, k)` satisfying `2 * b + k = n` for the unrestricted disjoint union
$\bigsqcup_{2b + k = n} \mathrm{SYT}^{+k}(2 \times b)$. -/
@[ext]
structure TwoRowRectUnrestrictedIndex (n : ℕ) where
  /-- Number of columns $b$ of the $2 \times b$ rectangular diagram. -/
  b : ℕ
  /-- Number of extra entries $k$ in the set-valued tableau. -/
  k : ℕ
  /-- Total-entry constraint `2 * b + k = n`. -/
  two_mul_add : 2 * b + k = n
  deriving DecidableEq

instance TwoRowRectUnrestrictedIndex.instFintype (n : ℕ) :
    Fintype (TwoRowRectUnrestrictedIndex n) :=
  Fintype.ofEquiv {p : Fin (n + 1) × Fin (n + 1) // 2 * p.1.1 + p.2.1 = n}
    ⟨fun p ↦ ⟨p.1.1.1, p.1.2.1, p.2⟩,
     fun p ↦ ⟨(⟨p.b, by have := p.two_mul_add; omega⟩,
                ⟨p.k, by have := p.two_mul_add; omega⟩), p.two_mul_add⟩,
     fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ ↦ rfl,
     fun ⟨_, _, _⟩ ↦ rfl⟩

end Papers.arxiv_2410_04860
