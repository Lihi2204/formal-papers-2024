module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seamus Albion, Theresia Eisenkölbl, Ilse
   Fischer, Moritz Gangl, Hans Höngesberg, Christian Krattenthaler, Martin Rubey, "A
   Generalization of Conjugation of Integer Partitions", arXiv:2407.16043,
   https://arxiv.org/abs/2407.16043, DOI: https://doi.org/10.37236/13489. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16043.QBinomialIdentity
public import Papers.arxiv_2407_16043.RemainderDiagramBlowUp

/-!
# Combinatorial Proof of the Fixed-Statistics Generating Function (`arXiv:2407.16043`)

Second (bijective) proof of the fixed-statistics generating function by cutting green-cell
columns and outer frames from yellow-free remainder diagrams
(`rc.tex`).

## Main declarations

- **Yellow-free remainder diagrams and case split**: `RemainderDiagram.ofYellowFree`,
  `RemainderDiagram.greenCols`, `RemainderDiagram.yellowFreeDiagrams`,
  `RemainderDiagram.yellowFreeCase1`, `RemainderDiagram.yellowFreeCase2`,
  `RemainderDiagram.sum_yellowFreeDiagrams_eq_add`.
- **Bijective column-cutting decompositions**:
  `RemainderDiagram.yellowFreeCase1Equiv`, `RemainderDiagram.sum_yellowFreeCase1_pow`,
  `RemainderDiagram.yellowFreeCase2Equiv`, `RemainderDiagram.sum_yellowFreeCase2_pow`.
- **Combinatorial generating-function identities**:
  `RemainderDiagram.sum_yellowFreeDiagrams_pow_comb`,
  `RemainderDiagram.sum_yellowFreeDiagrams_pow`,
  `RemainderDiagram.sum_yellowFreeSubtype_pow`.
- **Concrete benchmarks**: `RemainderDiagram.ofPartition_four_lam74_mem_case1`, `lam97`
  ($(20, 20, 18, 16, 12, 8, 3) \vdash 97$ at $s = 4$), and
  `RemainderDiagram.ofPartition_four_lam97_mem_case2`.

## Source correspondence

- `rc.tex:1474-1481`, `\eqref{EquationForCombInterpretation}`:
  `RemainderDiagram.sum_yellowFreeDiagrams_pow_comb`,
  `RemainderDiagram.sum_yellowFreeDiagrams_pow`.
- `rc.tex:1486-1560`, `\label{eq:1}`: `RemainderDiagram.yellowFreeCase1`,
  `RemainderDiagram.yellowFreeCase1Equiv`, `RemainderDiagram.sum_yellowFreeCase1_pow`,
  `RemainderDiagram.ofPartition_four_lam74_mem_case1`.
- `rc.tex:1564-1679`, `\label{fig:12}`, `\label{fig:13}`, `\label{eq:2}`:
  `RemainderDiagram.yellowFreeCase2`, `RemainderDiagram.yellowFreeCase2Equiv`,
  `RemainderDiagram.sum_yellowFreeCase2_pow`, `lam97`,
  `RemainderDiagram.ofPartition_four_lam97_mem_case2`.
-/

public section

namespace Papers.arxiv_2407_16043

open QAnalogue
open YoungDiagram hiding ofPartition transpose

namespace RemainderDiagram

instance instDecidableEq : DecidableEq RemainderDiagram := fun a b ↦
  decidable_of_iff
    (a.interior.cells = b.interior.cells ∧ a.green = b.green ∧ a.yellow = b.yellow)
    ⟨fun ⟨h1, h2, h3⟩ ↦ RemainderDiagram.ext (YoungDiagram.ext h1) h2 h3,
     fun h ↦ ⟨congrArg (YoungDiagram.cells ∘ interior) h, congrArg green h, congrArg yellow h⟩⟩

/-! ### Yellow-Free Remainder Diagrams and Column Addability -/

/-- Constructs a yellow-free remainder diagram from an interior Young diagram `ν` and a finite
set `G` of addable outer-corner cells of `ν`. -/
def ofYellowFree (ν : YoungDiagram) (G : Finset (ℕ × ℕ))
    (hG : ∀ c ∈ G, ν.IsAddable c) : RemainderDiagram where
  interior := ν
  green := G
  yellow := ∅
  green_mem_addables := hG
  yellow_notMem := fun _ hc ↦ absurd hc (Finset.notMem_empty _)
  yellow_snd_eq_rowLen := fun _ hc ↦ absurd hc (Finset.notMem_empty _)
  yellow_fst_pos := fun _ hc ↦ absurd hc (Finset.notMem_empty _)
  yellow_prev_coloured := fun _ hc ↦ absurd hc (Finset.notMem_empty _)
  green_yellow_disjoint := Finset.disjoint_empty_right _

@[simp, grind =] theorem interior_ofYellowFree (ν : YoungDiagram) (G : Finset (ℕ × ℕ))
    (hG : ∀ c ∈ G, ν.IsAddable c) : (ofYellowFree ν G hG).interior = ν := by rfl

@[simp, grind =] theorem green_ofYellowFree (ν : YoungDiagram) (G : Finset (ℕ × ℕ))
    (hG : ∀ c ∈ G, ν.IsAddable c) : (ofYellowFree ν G hG).green = G := by rfl

@[simp, grind =] theorem yellow_ofYellowFree (ν : YoungDiagram) (G : Finset (ℕ × ℕ))
    (hG : ∀ c ∈ G, ν.IsAddable c) : (ofYellowFree ν G hG).yellow = ∅ := by rfl

/-- Every remainder diagram with `D.yellow = ∅` equals `ofYellowFree D.interior D.green ...`. -/
theorem eq_ofYellowFree {D : RemainderDiagram} (hy : D.yellow = ∅) :
    D = ofYellowFree D.interior D.green D.green_mem_addables := by ext <;> simp [hy]

private lemma isAddable_iff_colLen {ν : YoungDiagram} {p : ℕ × ℕ} :
    ν.IsAddable p ↔ p.1 = ν.colLen p.2 ∧ ∀ j' < p.2, p.1 < ν.colLen j' := by
  have htr : ν.IsAddable p ↔ ν.transpose.IsAddable (p.2, p.1) := by rw [isAddable_transpose]; rfl
  rw [htr, isAddable_iff_rowLen, YoungDiagram.rowLen_transpose]
  refine and_congr_right fun _ ↦ ⟨fun h j' hj' ↦ ?_, fun h j' hj' ↦ ?_⟩
  · have hstep := h (p.2 - 1) (by omega)
    rw [YoungDiagram.rowLen_transpose] at hstep
    exact hstep.trans_le (ν.colLen_anti j' (p.2 - 1) (by omega))
  · rw [YoungDiagram.rowLen_transpose]; exact h j' (by omega)

/-- The finite set of column indices occupied by green cells of `D`. -/
@[expose] def greenCols (D : RemainderDiagram) : Finset ℕ := D.green.image Prod.snd

/-- Explicit unfolding of `RemainderDiagram.greenCols`. -/
theorem greenCols_def (D : RemainderDiagram) : D.greenCols = D.green.image Prod.snd := rfl

@[simp, grind =] theorem mem_greenCols {D : RemainderDiagram} {j : ℕ} :
    j ∈ D.greenCols ↔ (D.interior.colLen j, j) ∈ D.green := by
  rw [greenCols_def, Finset.mem_image]
  exact ⟨fun ⟨c, hc, hsnd⟩ ↦ hsnd ▸ (D.green_mem_addables c hc).fst_eq_colLen ▸ hc,
    fun h ↦ ⟨(D.interior.colLen j, j), h, rfl⟩⟩

@[simp, grind =] theorem card_greenCols (D : RemainderDiagram) :
    D.greenCols.card = D.green.card :=
  Finset.card_image_of_injOn fun _ h₁ _ h₂ h ↦ eq_of_mem_green_of_snd_eq h₁ h₂ h

/-- Membership in `D.green` via `D.greenCols`. -/
theorem mem_green_iff_greenCols {D : RemainderDiagram} {p : ℕ × ℕ} :
    p ∈ D.green ↔ p.2 ∈ D.greenCols ∧ p.1 = D.interior.colLen p.2 :=
  ⟨fun hp ↦ ⟨mem_greenCols.mpr ((D.green_mem_addables p hp).fst_eq_colLen ▸ hp),
    (D.green_mem_addables p hp).fst_eq_colLen⟩,
   fun ⟨hj, hp1⟩ ↦ by have hg := mem_greenCols.mp hj; rwa [← hp1, Prod.eta] at hg⟩

/-- Column lengths of `D.fullDiagram` when `D.yellow = ∅`. -/
theorem colLen_fullDiagram_of_yellow_eq_empty {D : RemainderDiagram} (hy : D.yellow = ∅) (j : ℕ) :
    D.fullDiagram.colLen j = D.interior.colLen j + if j ∈ D.greenCols then 1 else 0 := by
  refine eq_of_forall_lt_iff fun i ↦ ?_
  rw [← mem_iff_lt_colLen, mem_fullDiagram, hy, mem_iff_lt_colLen, mem_green_iff_greenCols]
  simp only [Finset.notMem_empty, or_false]
  by_cases hj : j ∈ D.greenCols
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
    exact ⟨fun h ↦ by rcases h with hi | ⟨_, rfl⟩ <;> omega,
      fun h ↦ (lt_or_eq_of_le (Nat.lt_succ_iff.mp h)).elim .inl fun heq ↦ .inr ⟨hj, heq⟩⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, add_zero]
    exact ⟨fun h ↦ h.elim id fun ⟨h', _⟩ ↦ absurd h' hj, .inl⟩

/-- Every green-cell column index lies strictly below `D.fullDiagram.rowLen 0`. -/
theorem lt_rowLen_zero_fullDiagram_of_mem_greenCols {D : RemainderDiagram} {j : ℕ}
    (hj : j ∈ D.greenCols) : j < D.fullDiagram.rowLen 0 :=
  (mem_iff_lt_rowLen.mp (mem_fullDiagram.mpr (.inr (.inl (mem_greenCols.mp hj))))).trans_le
    (D.fullDiagram.rowLen_anti 0 _ (Nat.zero_le _))

/-- Finite set of all yellow-free remainder diagrams with `m` green cells, `rStat = r`, and
`cStat = c`. -/
def yellowFreeDiagrams (m r c : ℕ) : Finset RemainderDiagram :=
  ((rectBox (r + m) (c + m)).attach.biUnion fun ⟨f, hf⟩ ↦
    let ν := YoungDiagram.ofRowLensFin f (mem_rectBox_iff.mp hf).1
    ν.addables.powerset.attach.image fun ⟨G, hG⟩ ↦
      ofYellowFree ν G fun _ hp ↦ mem_addables.mp (Finset.mem_powerset.mp hG hp)).filter
    fun D ↦ D.green.card = m ∧ D.rStat = r ∧ D.cStat = c

@[simp, grind =] theorem mem_yellowFreeDiagrams {m r c : ℕ} {D : RemainderDiagram} :
    D ∈ yellowFreeDiagrams m r c ↔
      D.yellow = ∅ ∧ D.green.card = m ∧ D.rStat = r ∧ D.cStat = c := by
  unfold yellowFreeDiagrams
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_attach, true_and,
    Finset.mem_image, Subtype.exists]
  refine ⟨fun ⟨⟨_, _, _, _, hD⟩, hgr, hr, hc⟩ ↦ ⟨hD ▸ yellow_ofYellowFree _ _ _, hgr, hr, hc⟩, ?_⟩
  rintro ⟨hy, hgr, hr, hc⟩
  have hrow_eq : YoungDiagram.ofRowLensFin (fun i : Fin (r + m) ↦ D.interior.rowLen i)
      (fun _ _ hij ↦ D.interior.rowLen_anti _ _ hij) = D.interior := by
    refine YoungDiagram.ofRowLensFin_rowLen D.interior ?_
    have h1 : D.interior.colLen 0 ≤ D.fullDiagram.colLen 0 :=
      colLen_le_of_le (fun _ hp ↦ mem_fullDiagram.mpr (.inl hp)) 0
    have h2 := D.rStat_add_coloured_card
    rw [coloured_card, hy, Finset.card_empty, add_zero] at h2; omega
  refine ⟨⟨fun i : Fin (r + m) ↦ D.interior.rowLen i, ?_, D.green, ?_, ?_⟩, hgr, hr, hc⟩
  · rw [mem_rectBox_iff]; have hcol := D.cStat_add_green_card
    refine ⟨fun i₁ i₂ hij ↦ D.interior.rowLen_anti i₁ i₂ hij, fun i ↦ ?_⟩
    have hle1 : D.interior.rowLen i ≤ D.fullDiagram.rowLen i :=
      rowLen_le_of_le (fun _ hp ↦ mem_fullDiagram.mpr (.inl hp)) i
    have hle2 := D.fullDiagram.rowLen_anti 0 i (Nat.zero_le _); omega
  · rw [Finset.mem_powerset]; intro p hp
    simpa [hrow_eq] using mem_addables.mpr (D.green_mem_addables p hp)
  · ext p <;> simp [hrow_eq, hy]

/-- Equivalent characterization of `yellowFreeDiagrams m r c` via row and column counts of
`D.fullDiagram`. -/
theorem mem_yellowFreeDiagrams_iff_fullDiagram {m r c : ℕ} {D : RemainderDiagram} :
    D ∈ yellowFreeDiagrams m r c ↔
      D.yellow = ∅ ∧ D.green.card = m ∧
        D.fullDiagram.colLen 0 = r + m ∧ D.fullDiagram.rowLen 0 = c + m := by
  rw [mem_yellowFreeDiagrams]; refine and_congr_right fun hy ↦ and_congr_right fun hgr ↦ ?_
  have hcol : D.coloured.card = m := by rw [coloured_card, hy, Finset.card_empty, add_zero, hgr]
  refine ⟨fun ⟨hr, hc⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have := D.rStat_add_coloured_card; have := D.cStat_add_green_card; omega
  · rw [rStat_def, cStat_def, h1, h2, hgr, hy, Finset.card_empty]; omega

/-- First subclass of yellow-free remainder diagrams (`D.interior.colLen 0 = r + m`): the bottom
row of `D.fullDiagram` contains an interior cell. -/
def yellowFreeCase1 (m r c : ℕ) : Finset RemainderDiagram :=
  (yellowFreeDiagrams m r c).filter fun D ↦ D.interior.colLen 0 = r + m

/-- Explicit unfolding of `RemainderDiagram.yellowFreeCase1`. -/
theorem yellowFreeCase1_def (m r c : ℕ) : yellowFreeCase1 m r c =
    (yellowFreeDiagrams m r c).filter fun D ↦ D.interior.colLen 0 = r + m := by rfl

@[simp, grind =] theorem mem_yellowFreeCase1 {m r c : ℕ} {D : RemainderDiagram} :
    D ∈ yellowFreeCase1 m r c ↔
      D ∈ yellowFreeDiagrams m r c ∧ D.interior.colLen 0 = r + m := by
  rw [yellowFreeCase1_def, Finset.mem_filter]

/-- Second subclass of yellow-free remainder diagrams (`D.interior.colLen 0 < r + m`): the bottom
row of `D.fullDiagram` consists solely of a green cell. -/
def yellowFreeCase2 (m r c : ℕ) : Finset RemainderDiagram :=
  (yellowFreeDiagrams m r c).filter fun D ↦ D.interior.colLen 0 < r + m

/-- Explicit unfolding of `RemainderDiagram.yellowFreeCase2`. -/
theorem yellowFreeCase2_def (m r c : ℕ) : yellowFreeCase2 m r c =
    (yellowFreeDiagrams m r c).filter fun D ↦ D.interior.colLen 0 < r + m := by rfl

@[simp, grind =] theorem mem_yellowFreeCase2 {m r c : ℕ} {D : RemainderDiagram} :
    D ∈ yellowFreeCase2 m r c ↔
      D ∈ yellowFreeDiagrams m r c ∧ D.interior.colLen 0 < r + m := by
  rw [yellowFreeCase2_def, Finset.mem_filter]

attribute [irreducible] yellowFreeDiagrams yellowFreeCase1 yellowFreeCase2

/-- Disjointness of `yellowFreeCase1 m r c` and `yellowFreeCase2 m r c`. -/
theorem disjoint_yellowFreeCase1_yellowFreeCase2 (m r c : ℕ) :
    Disjoint (yellowFreeCase1 m r c) (yellowFreeCase2 m r c) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    ((mem_yellowFreeCase2.mp h2).2.ne (mem_yellowFreeCase1.mp h1).2).elim

/-- Partition of `yellowFreeDiagrams m r c` into `yellowFreeCase1` and `yellowFreeCase2`. -/
theorem yellowFreeDiagrams_eq_union_cases (m r c : ℕ) :
    yellowFreeDiagrams m r c = yellowFreeCase1 m r c ∪ yellowFreeCase2 m r c := by
  ext D; simp only [Finset.mem_union, mem_yellowFreeCase1, mem_yellowFreeCase2]
  refine ⟨fun hD ↦ ?_, fun h ↦ h.elim And.left And.left⟩
  have hfull := (mem_yellowFreeDiagrams_iff_fullDiagram.mp hD).2.2.1
  have hle : D.interior.colLen 0 ≤ D.fullDiagram.colLen 0 :=
    colLen_le_of_le (fun _ hp ↦ mem_fullDiagram.mpr (.inl hp)) 0
  exact (eq_or_lt_of_le (hle.trans_eq hfull)).elim (fun h ↦ .inl ⟨hD, h⟩) (fun h ↦ .inr ⟨hD, h⟩)

/-- Summation over `yellowFreeDiagrams m r c` splits into `yellowFreeCase1` and
`yellowFreeCase2`. -/
theorem sum_yellowFreeDiagrams_eq_add {M : Type*} [AddCommMonoid M] (m r c : ℕ)
    (w : RemainderDiagram → M) :
    ∑ D ∈ yellowFreeDiagrams m r c, w D =
      (∑ D ∈ yellowFreeCase1 m r c, w D) + ∑ D ∈ yellowFreeCase2 m r c, w D := by
  rw [yellowFreeDiagrams_eq_union_cases,
    Finset.sum_union (disjoint_yellowFreeCase1_yellowFreeCase2 m r c)]

/-- Geometric characterization of `yellowFreeCase1`: column `0` contains no green cell. -/
theorem mem_yellowFreeCase1_iff_zero_notMem_greenCols {m r c : ℕ}
    {D : RemainderDiagram} (hD : D ∈ yellowFreeDiagrams m r c) :
    D ∈ yellowFreeCase1 m r c ↔ 0 ∉ D.greenCols := by
  rcases mem_yellowFreeDiagrams_iff_fullDiagram.mp hD with ⟨hy, hgr, hcol, _⟩
  rw [mem_yellowFreeCase1, and_iff_right hD]
  have h0 := colLen_fullDiagram_of_yellow_eq_empty hy 0
  by_cases hmem : 0 ∈ D.greenCols
  · have hm1 : 1 ≤ m := hgr ▸ card_greenCols D ▸ Finset.card_pos.mpr ⟨0, hmem⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h] at h0
    exact ⟨fun _ ↦ by omega, fun hnot ↦ absurd hmem hnot⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem, add_zero] at h0
    exact ⟨fun _ ↦ hmem, fun _ ↦ by omega⟩

/-- Geometric characterization of `yellowFreeCase2`: column `0` contains the bottommost green
cell. -/
theorem mem_yellowFreeCase2_iff_zero_mem_greenCols {m r c : ℕ}
    {D : RemainderDiagram} (hD : D ∈ yellowFreeDiagrams m r c) :
    D ∈ yellowFreeCase2 m r c ↔ 0 ∈ D.greenCols := by
  rcases mem_yellowFreeDiagrams_iff_fullDiagram.mp hD with ⟨hy, hgr, hcol, _⟩
  rw [mem_yellowFreeCase2, and_iff_right hD]
  have h0 := colLen_fullDiagram_of_yellow_eq_empty hy 0
  by_cases hmem : 0 ∈ D.greenCols
  · have hm1 : 1 ≤ m := hgr ▸ card_greenCols D ▸ Finset.card_pos.mpr ⟨0, hmem⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h] at h0
    exact ⟨fun _ ↦ hmem, fun _ ↦ by omega⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem, add_zero] at h0
    exact ⟨fun _ ↦ by omega, fun h ↦ absurd h hmem⟩

/-! ### Master Column-Cutting Equivalence -/

private lemma sum_finset_equiv {α β M : Type*} [AddCommMonoid M] {s : Finset α} {t : Finset β}
    (e : s ≃ t) {f : α → M} {g : β → M} (hfg : ∀ x : s, f x.1 = g (e x).1) :
    ∑ x ∈ s, f x = ∑ y ∈ t, g y :=
  Finset.sum_bij (fun x hx ↦ (e ⟨x, hx⟩).1) (fun x hx ↦ (e ⟨x, hx⟩).2)
    (fun _ _ _ _ h ↦ congrArg Subtype.val (e.injective (Subtype.ext h)))
    (fun y hy ↦ ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2,
      congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩)
    (fun x hx ↦ hfg ⟨x, hx⟩)

private lemma getElem_ne_of_lt_idxOf {l : List ℕ} {x i : ℕ} (hi : i < l.idxOf x)
    (hlt : i < l.length) : l[i] ≠ x := by
  induction l generalizing i with
  | nil => simp at hlt
  | cons a l ih =>
    rw [List.idxOf_cons] at hi
    by_cases hax : (a == x) = true
    · simp [hax] at hi
    · simp only [hax, Bool.false_eq_true, ↓reduceIte] at hi
      cases i with
      | zero => simp only [List.getElem_cons_zero]; intro heq; subst heq; simp at hax
      | succ k => exact ih (by omega) (by rw [List.length_cons] at hlt; omega)

private lemma idxOf_eq_of_forall_lt_ne {l : List ℕ} {i : ℕ} (hi : i < l.length)
    (hne : ∀ j (hj : j < i), l[j]'(lt_trans hj hi) ≠ l[i]) : l.idxOf l[i] = i := by
  have hk_lt : l.idxOf l[i] < l.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem hi)
  rcases lt_trichotomy (l.idxOf l[i]) i with hlt | heq | hgt
  · exact absurd (List.getElem_idxOf hk_lt) (hne _ hlt)
  · exact heq
  · exact absurd rfl (getElem_ne_of_lt_idxOf hgt hi)

private lemma two_le_count_of_lt {l : List ℕ} {i₁ i₂ x : ℕ} (h12 : i₁ < i₂)
    (h2 : i₂ < l.length) (hx1 : l[i₁]'(lt_trans h12 h2) = x) (hx2 : l[i₂] = x) :
    2 ≤ l.count x := by
  induction l generalizing i₁ i₂ with
  | nil => simp at h2
  | cons a l ih =>
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero => omega
      | succ k =>
        simp only [List.getElem_cons_zero] at hx1; subst hx1
        rw [List.length_cons] at h2
        have hpos : 0 < l.count a := List.count_pos_iff.mpr (hx2 ▸ List.getElem_mem (by omega))
        rw [List.count_cons_self]; omega
    | succ k₁ =>
      cases i₂ with
      | zero => omega
      | succ k₂ =>
        have hrec := ih (i₁ := k₁) (i₂ := k₂) (by omega)
          (by rw [List.length_cons] at h2; omega) (by simpa using hx1) (by simpa using hx2)
        rw [List.count_cons]; omega

private lemma count_le_one_of_nodup {l : List ℕ} (hl : l.Nodup) (x : ℕ) : l.count x ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl; rw [List.count_cons]
    by_cases hax : (a == x) = true
    · have ha := beq_iff_eq.mp hax; subst ha; simp [List.count_eq_zero.mpr hl.1]
    · simp only [hax, Bool.false_eq_true, ↓reduceIte, add_zero]; exact ih hl.2

private lemma strictMono_fin_val_ge {K : ℕ} {ψ : Fin K → Fin K} (hψ : StrictMono ψ)
    (a : Fin K) : (a : ℕ) ≤ (ψ a : ℕ) := by
  obtain ⟨v, hv⟩ := a
  induction v with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk : k < K := Nat.lt_of_succ_lt hv
    have h1 := ih hk; have h2 : (ψ ⟨k, hk⟩ : ℕ) < ψ ⟨k + 1, hv⟩ := hψ (by simp [Fin.lt_def])
    dsimp only at h1 h2 ⊢; omega

private lemma orderEmbOfFin_eq_of_strictMono {N K : ℕ} (S : Finset (Fin N))
    (hS : S.card = K) (φ : Fin K → Fin N) (hφ_mono : StrictMono φ)
    (hφ_mem : ∀ a, φ a ∈ S) : ⇑(S.orderEmbOfFin hS) = φ := by
  let ψ : Fin K → Fin K := fun a ↦ (S.orderIsoOfFin hS).symm ⟨φ a, hφ_mem a⟩
  have hcomp : ∀ a, S.orderEmbOfFin hS (ψ a) = φ a := fun a ↦
    congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨φ a, hφ_mem a⟩)
  have hψ_mono : StrictMono ψ := fun a₁ a₂ ha ↦ by
    by_contra! hge
    exact (hφ_mono ha).not_ge (hcomp a₁ ▸ hcomp a₂ ▸ (S.orderEmbOfFin hS).monotone hge)
  funext a; rw [← hcomp a]; congr 1
  have h1 := strictMono_fin_val_ge hψ_mono a
  have h2 := strictMono_fin_val_ge (ψ := fun x ↦ Fin.rev (ψ (Fin.rev x)))
    (fun _ _ hx ↦ Fin.rev_lt_rev.mpr (hψ_mono (Fin.rev_lt_rev.mpr hx))) (Fin.rev a)
  simp only [Fin.rev_rev, Fin.val_rev] at h2
  have := a.isLt; have := (ψ a).isLt; exact Fin.ext (by omega)

private def colDecompBox (K W H : ℕ) :
    Finset ((Fin (W + K) → ℕ) × Finset (Fin (W + K))) :=
  (rectBox (W + K) H ×ˢ Finset.univ).filter fun p ↦
    p.2.card = K ∧ (∀ h0 : 0 < W + K, ⟨0, h0⟩ ∉ p.2 ∧ p.1 ⟨0, h0⟩ = H) ∧
      (∀ j, j ∉ p.2 → 1 ≤ p.1 j) ∧ (∀ j ∈ p.2, ∀ j' < j, p.1 j < p.1 j')

private lemma mem_colDecompBox_of_pos {K W H : ℕ} (hW : 1 ≤ W)
    {p : (Fin (W + K) → ℕ) × Finset (Fin (W + K))} :
    p ∈ colDecompBox K W H ↔
      Antitone p.1 ∧ p.2.card = K ∧ ⟨0, by omega⟩ ∉ p.2 ∧ p.1 ⟨0, by omega⟩ = H ∧
        (∀ j, j ∉ p.2 → 1 ≤ p.1 j) ∧ (∀ j ∈ p.2, ∀ j' < j, p.1 j < p.1 j') := by
  simp only [colDecompBox, Finset.mem_filter, Finset.mem_product, mem_rectBox_iff,
    Finset.mem_univ, and_true]
  exact ⟨fun ⟨⟨ha, _⟩, hc, h0, h1, hlt⟩ ↦ ⟨ha, hc, (h0 (by omega)).1, (h0 (by omega)).2, h1, hlt⟩,
    fun ⟨ha, hc, h0n, h0e, h1, hlt⟩ ↦
      ⟨⟨ha, fun j ↦ (ha (by rw [Fin.le_def]; exact Nat.zero_le _)).trans h0e.le⟩,
        hc, fun _ ↦ ⟨h0n, h0e⟩, h1, hlt⟩⟩

private lemma sort_ge_coe_list_eq {l : List ℕ} (hl : l.SortedGE) :
    (l : Multiset ℕ).sort (· ≥ ·) = l := by
  rw [Multiset.coe_sort]; exact List.mergeSort_eq_self _ hl.pairwise

private lemma sum_singleton_multiset_ofFn {n : ℕ} (f : Fin n → ℕ) :
    ∑ i : Fin n, ({f i} : Multiset ℕ) = (List.ofFn f : Multiset ℕ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.sum_univ_succ, ih fun i ↦ f i.succ, List.ofFn_succ]; simp

private lemma sum_finset_orderEmbOfFin {N K : ℕ} {M : Type*} [AddCommMonoid M]
    (S : Finset (Fin N)) (hS : S.card = K) (F : Fin N → M) :
    ∑ j ∈ S, F j = ∑ a : Fin K, F (S.orderEmbOfFin hS a) :=
  (Finset.sum_bij (fun a _ ↦ S.orderEmbOfFin hS a) (fun a _ ↦ S.orderEmbOfFin_mem hS a)
    (fun _ _ _ _ h ↦ (S.orderEmbOfFin hS).injective h)
    (fun j hj ↦ ⟨(S.orderIsoOfFin hS).symm ⟨j, hj⟩, Finset.mem_univ _,
      congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨j, hj⟩)⟩)
    (fun _ _ ↦ rfl)).symm

private lemma card_compl_fin {W K : ℕ} {S : Finset (Fin (W + K))} (hS : S.card = K) :
    Sᶜ.card = W := by rw [Finset.card_compl, Fintype.card_fin, hS]; omega

private lemma orderEmbOfFin_zero_eq_zero {N W : ℕ} (hW : 1 ≤ W) (hN : 0 < N)
    {T : Finset (Fin N)} (hT : T.card = W) (h0 : ⟨0, hN⟩ ∈ T) :
    T.orderEmbOfFin hT ⟨0, hW⟩ = ⟨0, hN⟩ := by
  let k : Fin W := (T.orderIsoOfFin hT).symm ⟨⟨0, hN⟩, h0⟩
  have hk : T.orderEmbOfFin hT k = ⟨0, hN⟩ :=
    congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply ⟨⟨0, hN⟩, h0⟩)
  suffices k = ⟨0, hW⟩ by rwa [← this]
  refine Fin.ext ?_; change k.1 = 0; by_contra hne
  have hlt : (⟨0, hW⟩ : Fin W) < k := by rw [Fin.lt_def]; change 0 < k.1; omega
  have hlt' := (T.orderEmbOfFin hT).strictMono hlt
  rw [hk, Fin.lt_def] at hlt'; exact Nat.not_lt_zero _ hlt'

private def frameExtend {W : ℕ} (H : ℕ) (f : Fin (W - 1) → ℕ) (b : Fin W) : ℕ :=
  if _h : (b : ℕ) = 0 then H else f ⟨(b : ℕ) - 1, by have := b.isLt; omega⟩ + 1

private lemma antitone_frameExtend {W H : ℕ} (hH : 1 ≤ H) {f : Fin (W - 1) → ℕ}
    (hf : f ∈ rectBox (W - 1) (H - 1)) : Antitone (frameExtend H f) := by
  rcases mem_rectBox_iff.mp hf with ⟨hanti, hle⟩
  intro b₁ b₂ hb; simp only [frameExtend]
  by_cases h1 : (b₁ : ℕ) = 0 <;> by_cases h2 : (b₂ : ℕ) = 0 <;> simp only [h1, h2, ↓reduceDIte]
  · exact le_rfl
  · have := hle ⟨(b₂ : ℕ) - 1, by have := b₂.isLt; omega⟩; omega
  · have : (b₁ : ℕ) ≤ b₂ := hb; omega
  · have : (b₁ : ℕ) ≤ b₂ := hb
    exact Nat.add_le_add_right (hanti (by rw [Fin.le_def]; dsimp only; omega)) 1

private lemma sum_frameExtend {W H : ℕ} (hW : 1 ≤ W) (hH : 1 ≤ H) (f : Fin (W - 1) → ℕ) :
    ∑ b : Fin W, frameExtend H f b = H + W - 1 + ∑ k : Fin (W - 1), f k := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' hW; rw [Fin.sum_univ_succ]
  have h0 : frameExtend H f 0 = H := by simp [frameExtend]
  have hsucc : ∀ k : Fin w, frameExtend H f k.succ = f ⟨k.1, by omega⟩ + 1 :=
    fun k ↦ by simp [frameExtend]
  simp_rw [h0, hsucc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    mul_one]
  have hsum_eq : ∑ x : Fin w, f ⟨x.1, by omega⟩ = ∑ k : Fin (w + 1 - 1), f k :=
    Finset.sum_bij (fun x _ ↦ ⟨x.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg Fin.val h))
      (fun k _ ↦ ⟨⟨k.1, by have := k.isLt; omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [hsum_eq]; omega

private def mergedList {K W : ℕ} (H : ℕ) (g : Fin K → ℕ) (f : Fin (W - 1) → ℕ) : List ℕ :=
  ((List.ofFn (frameExtend H f) ++ List.ofFn g : List ℕ) : Multiset ℕ).sort (· ≥ ·)

private lemma mergedList_props {K W H : ℕ} (hW : 1 ≤ W) (hH : 1 ≤ H)
    {g : Fin K → ℕ} (hg : g ∈ strictRectBox K (H - 1))
    {f : Fin (W - 1) → ℕ} (hf : f ∈ rectBox (W - 1) (H - 1)) :
    let l := mergedList H g f
    l.length = W + K ∧ l.SortedGE ∧
      (∀ x ∈ l, x ≤ H) ∧ H ∈ l ∧ (∀ a : Fin K, g a ∈ l) ∧ l.count 0 ≤ 1 := by
  intro l
  rcases mem_strictRectBox_iff.mp hg with ⟨hg_anti, hg_le⟩
  rcases mem_rectBox_iff.mp hf with ⟨_, hf_le⟩
  let M := frameExtend H f
  have hlen : l.length = W + K := by
    dsimp only [l, mergedList]
    rw [Multiset.length_sort, Multiset.coe_card, List.length_append, List.length_ofFn,
      List.length_ofFn]
  have hmem_iff : ∀ x, x ∈ l ↔ x ∈ List.ofFn M ++ List.ofFn g := fun x ↦ by
    dsimp only [l, mergedList]; rw [Multiset.mem_sort, Multiset.mem_coe]
  have hle_H : ∀ x ∈ l, x ≤ H := fun x hx ↦ by
    rcases List.mem_append.mp ((hmem_iff x).mp hx) with hM | hG
    · rcases List.mem_ofFn.mp hM with ⟨b, rfl⟩
      dsimp only [M, frameExtend]; split_ifs with h0
      · exact le_rfl
      · have := hf_le ⟨(b : ℕ) - 1, by have := b.isLt; omega⟩; omega
    · rcases List.mem_ofFn.mp hG with ⟨a, rfl⟩; have := hg_le a; omega
  have hcnt : l.count 0 ≤ 1 := by
    have hperm : l.Perm (List.ofFn M ++ List.ofFn g) :=
      Multiset.coe_eq_coe.mp (Multiset.sort_eq _ (· ≥ ·))
    have h0_M : (List.ofFn M).count 0 = 0 := List.count_eq_zero.mpr fun h0 ↦ by
      rcases List.mem_ofFn.mp h0 with ⟨b, hb⟩; dsimp only [M, frameExtend] at hb
      by_cases hb0 : (b : ℕ) = 0 <;> simp only [hb0, ↓reduceDIte] at hb <;> omega
    rw [hperm.count_eq, List.count_append, h0_M, zero_add]
    exact count_le_one_of_nodup (List.nodup_ofFn.mpr hg_anti.injective) 0
  exact ⟨hlen, (Multiset.pairwise_sort _ (· ≥ ·)).sortedGE, hle_H,
    (hmem_iff H).mpr (List.mem_append_left _
      (List.mem_ofFn.mpr ⟨⟨0, hW⟩, by simp [M, frameExtend]⟩)),
    fun a ↦ (hmem_iff (g a)).mpr (List.mem_append_right _ (List.mem_ofFn.mpr ⟨a, rfl⟩)), hcnt⟩

private def colDecompFwd {K W H : ℕ} (hW : 1 ≤ W) (_hH : 1 ≤ H)
    (p : colDecompBox K W H) :
    ↥(strictRectBox K (H - 1) ×ˢ rectBox (W - 1) (H - 1)) := by
  rcases (mem_colDecompBox_of_pos hW).mp p.2 with ⟨hL_anti, hcard, h0_not, hL0, _, hlt⟩
  have hW_card : p.1.2ᶜ.card = W := card_compl_fin hcard
  let g : Fin K → ℕ := fun a ↦ p.1.1 (p.1.2.orderEmbOfFin hcard a)
  let f : Fin (W - 1) → ℕ := fun b ↦
    p.1.1 (p.1.2ᶜ.orderEmbOfFin hW_card ⟨(b : ℕ) + 1, by have := b.isLt; omega⟩) - 1
  refine ⟨(g, f), Finset.mem_product.mpr ⟨mem_strictRectBox_iff.mpr ?_, mem_rectBox_iff.mpr ?_⟩⟩
  · refine ⟨fun a₁ a₂ ha ↦ hlt _ (p.1.2.orderEmbOfFin_mem hcard a₂) _
      ((p.1.2.orderEmbOfFin hcard).strictMono ha), fun a ↦ ?_⟩
    have hpos : (⟨0, by omega⟩ : Fin (W + K)) < p.1.2.orderEmbOfFin hcard a := by
      rw [Fin.lt_def]; change 0 < (p.1.2.orderEmbOfFin hcard a).1; by_contra! hle
      have heq : p.1.2.orderEmbOfFin hcard a = ⟨0, by omega⟩ :=
        Fin.ext (show (p.1.2.orderEmbOfFin hcard a).1 = 0 by omega)
      exact h0_not (heq ▸ p.1.2.orderEmbOfFin_mem hcard a)
    have hlt0 := hlt _ (p.1.2.orderEmbOfFin_mem hcard a) ⟨0, by omega⟩ hpos
    rw [hL0] at hlt0; change p.1.1 (p.1.2.orderEmbOfFin hcard a) ≤ H - 1; omega
  · refine ⟨fun b₁ b₂ hb ↦ Nat.sub_le_sub_right (hL_anti ((p.1.2ᶜ.orderEmbOfFin hW_card).monotone
      (by rw [Fin.le_def]; dsimp only; have : (b₁ : ℕ) ≤ b₂ := hb; omega))) 1, fun b ↦ ?_⟩
    have hle0 := hL_anti (a := ⟨0, by omega⟩)
      (b := p.1.2ᶜ.orderEmbOfFin hW_card ⟨(b : ℕ) + 1, by have := b.isLt; omega⟩)
      (by rw [Fin.le_def]; exact Nat.zero_le _)
    rw [hL0] at hle0; change p.1.1 (p.1.2ᶜ.orderEmbOfFin hW_card _) - 1 ≤ H - 1; omega

private lemma frameExtend_colDecompFwd {K W H : ℕ} (hW : 1 ≤ W) (hH : 1 ≤ H)
    (p : colDecompBox K W H) :
    let hcard := ((mem_colDecompBox_of_pos hW).mp p.2).2.1
    frameExtend H (colDecompFwd hW hH p).1.2 =
      fun b : Fin W ↦ p.1.1 (p.1.2ᶜ.orderEmbOfFin (card_compl_fin hcard) b) := by
  rcases (mem_colDecompBox_of_pos hW).mp p.2 with ⟨_, hcard, h0_not, hL0, h1, _⟩
  have hW_card : p.1.2ᶜ.card = W := card_compl_fin hcard
  funext b; dsimp only [frameExtend, colDecompFwd]
  by_cases hb0 : (b : ℕ) = 0
  · simp only [hb0, ↓reduceDIte]
    rw [(Fin.ext hb0 : b = ⟨0, hW⟩),
      orderEmbOfFin_zero_eq_zero hW (by omega) hW_card (Finset.mem_compl.mpr h0_not)]
    exact hL0.symm
  · simp only [hb0, ↓reduceDIte]
    rw [(Fin.ext (show (b : ℕ) - 1 + 1 = b by omega) :
      (⟨(b : ℕ) - 1 + 1, by have := b.isLt; omega⟩ : Fin W) = b)]
    have hge1 := h1 _ (Finset.mem_compl.mp (p.1.2ᶜ.orderEmbOfFin_mem hW_card b)); omega

private lemma multiset_colDecompFwd {K W H : ℕ} (hW : 1 ≤ W) (hH : 1 ≤ H)
    (p : colDecompBox K W H) :
    (List.ofFn p.1.1 : Multiset ℕ) =
      (List.ofFn (frameExtend H (colDecompFwd hW hH p).1.2) : Multiset ℕ) +
        (List.ofFn (colDecompFwd hW hH p).1.1 : Multiset ℕ) := by
  have hcard := ((mem_colDecompBox_of_pos hW).mp p.2).2.1
  rw [← sum_singleton_multiset_ofFn p.1.1,
    ← Finset.sum_compl_add_sum p.1.2 (fun j ↦ ({p.1.1 j} : Multiset ℕ)),
    sum_finset_orderEmbOfFin p.1.2ᶜ (card_compl_fin hcard), sum_finset_orderEmbOfFin p.1.2 hcard,
    frameExtend_colDecompFwd hW hH p, sum_singleton_multiset_ofFn, sum_singleton_multiset_ofFn]
  rfl

private def colDecompInv {K W H : ℕ} (hW : 1 ≤ W) (hH : 1 ≤ H)
    (gf : ↥(strictRectBox K (H - 1) ×ˢ rectBox (W - 1) (H - 1))) :
    colDecompBox K W H := by
  have hg : gf.1.1 ∈ strictRectBox K (H - 1) := (Finset.mem_product.mp gf.2).1
  have hf : gf.1.2 ∈ rectBox (W - 1) (H - 1) := (Finset.mem_product.mp gf.2).2
  obtain ⟨hlen, hsort, hle_H, hH_mem, hg_mem, hcnt0⟩ := mergedList_props hW hH hg hf
  let l := mergedList H gf.1.1 gf.1.2
  let L : Fin (W + K) → ℕ := fun j ↦ l[j.1]'(by rw [hlen]; exact j.isLt)
  let φ : Fin K → Fin (W + K) := fun a ↦
    ⟨l.idxOf (gf.1.1 a), by rw [← hlen, List.idxOf_lt_length_iff]; exact hg_mem a⟩
  have hL_anti : Antitone L := fun i₁ i₂ hij ↦ (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl)
    fun hlt ↦ List.pairwise_iff_getElem.mp hsort.pairwise i₁.1 i₂.1
      (by rw [hlen]; exact i₁.isLt) (by rw [hlen]; exact i₂.isLt) hlt
  have hL_φ : ∀ a : Fin K, L (φ a) = gf.1.1 a := fun _ ↦ List.getElem_idxOf _
  have hφ_lt : ∀ (a : Fin K) (j' : Fin (W + K)), j' < φ a → gf.1.1 a < L j' := fun a j' hj' ↦
    lt_of_le_of_ne (hL_φ a ▸ hL_anti hj'.le)
      (getElem_ne_of_lt_idxOf hj' (by rw [hlen]; exact j'.isLt)).symm
  have hφ_mono : StrictMono φ := fun a₁ a₂ ha ↦ by
    have hg_lt := (mem_strictRectBox_iff.mp hg).1 ha
    by_contra! hge; have hle := hL_anti hge; rw [hL_φ, hL_φ] at hle; omega
  have hL0 : L ⟨0, by omega⟩ = H := by
    refine le_antisymm (hle_H _ (List.getElem_mem _)) ?_
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hH_mem
    exact hget.symm.le.trans
      (hL_anti (a := ⟨0, by omega⟩) (b := ⟨k, by rw [← hlen]; exact hk⟩)
        (by rw [Fin.le_def]; exact Nat.zero_le _))
  refine ⟨(L, Finset.univ.image φ), (mem_colDecompBox_of_pos hW).mpr ⟨hL_anti,
    Finset.card_image_of_injective _ hφ_mono.injective |>.trans (by simp), ?_, hL0, ?_, ?_⟩⟩
  · rintro hmem; rcases Finset.mem_image.mp hmem with ⟨a, _, ha⟩
    have hga : L (φ a) = L ⟨0, by omega⟩ := congrArg L ha
    rw [hL_φ, hL0] at hga; have := (mem_strictRectBox_iff.mp hg).2 a; omega
  · intro j hj; change 1 ≤ L j; by_contra! hlt1
    have hLj0 : L j = 0 := by omega
    have h0_mem : 0 ∈ l := hLj0 ▸ List.getElem_mem _
    have h0_in : 0 ∈ List.ofFn (frameExtend H gf.1.2) ++ List.ofFn gf.1.1 := by
      dsimp only [l, mergedList] at h0_mem; rwa [Multiset.mem_sort, Multiset.mem_coe] at h0_mem
    have h0_g : 0 ∈ List.ofFn gf.1.1 := (List.mem_append.mp h0_in).elim (fun hM ↦ by
      exfalso; rcases List.mem_ofFn.mp hM with ⟨b, hb⟩; dsimp only [frameExtend] at hb
      by_cases hb0 : (b : ℕ) = 0 <;> simp only [hb0, ↓reduceDIte] at hb <;> omega) id
    rcases List.mem_ofFn.mp h0_g with ⟨a, ha0⟩
    have hj_eq : j = φ a := Fin.ext (by_contra fun hne ↦
      (lt_or_gt_of_ne hne).elim (fun hlt ↦ by have := hφ_lt a j hlt; omega) fun hgt ↦ by
        have h2 := two_le_count_of_lt hgt (by rw [hlen]; exact j.isLt)
          (by rw [List.getElem_idxOf, ha0]) hLj0
        dsimp only [l] at h2; omega)
    exact hj (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, hj_eq.symm⟩)
  · intro j hj j' hj'; rcases Finset.mem_image.mp hj with ⟨a, _, rfl⟩
    change L (φ a) < L j'; rw [hL_φ]; exact hφ_lt a j' hj'

private def colDecompEquiv {K W H : ℕ} (hW : 1 ≤ W) (hH : 1 ≤ H) :
    colDecompBox K W H ≃ ↥(strictRectBox K (H - 1) ×ˢ rectBox (W - 1) (H - 1)) where
  toFun := colDecompFwd hW hH
  invFun := colDecompInv hW hH
  left_inv p := by
    rcases (mem_colDecompBox_of_pos hW).mp p.2 with ⟨hL_anti, hcard, _, _, _, hlt⟩
    let gf := colDecompFwd hW hH p
    obtain ⟨hlen, _, _, _, hg_mem, _⟩ := mergedList_props hW hH
      (Finset.mem_product.mp gf.2).1 (Finset.mem_product.mp gf.2).2
    have hsortL : (List.ofFn p.1.1).SortedGE := by
      rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
      intro i₁ i₂ hi₁ hi₂ hij; rw [List.length_ofFn] at hi₁ hi₂
      simp only [List.getElem_ofFn]; exact hL_anti hij.le
    have hl_eq : mergedList H gf.1.1 gf.1.2 = List.ofFn p.1.1 := by
      dsimp only [mergedList]
      rw [← Multiset.coe_add, ← multiset_colDecompFwd hW hH p]
      exact sort_ge_coe_list_eq hsortL
    apply Subtype.ext; apply Prod.ext
    · ext j; change (mergedList H gf.1.1 gf.1.2)[j.1]'(by rw [hlen]; exact j.isLt) = p.1.1 j
      simp [hl_eq]
    · change Finset.univ.image (fun a : Fin K ↦
          (⟨(mergedList H gf.1.1 gf.1.2).idxOf (gf.1.1 a),
            by rw [← hlen, List.idxOf_lt_length_iff]; exact hg_mem a⟩ : Fin (W + K))) = p.1.2
      have hφ_eq : ∀ a : Fin K,
          (⟨(mergedList H gf.1.1 gf.1.2).idxOf (gf.1.1 a),
            by rw [← hlen, List.idxOf_lt_length_iff]; exact hg_mem a⟩ : Fin (W + K)) =
          p.1.2.orderEmbOfFin hcard a := fun a ↦ by
        refine Fin.ext ?_; dsimp only
        have hsa_lt : (p.1.2.orderEmbOfFin hcard a).1 < (List.ofFn p.1.1).length := by
          rw [List.length_ofFn]; exact (p.1.2.orderEmbOfFin hcard a).isLt
        have hga_eq : gf.1.1 a = (List.ofFn p.1.1)[(p.1.2.orderEmbOfFin hcard a).1] := by
          rw [List.getElem_ofFn]; simp only [Fin.eta]; rfl
        simp only [hl_eq, hga_eq]
        refine idxOf_eq_of_forall_lt_ne hsa_lt fun j hj ↦ ?_
        simp only [List.getElem_ofFn, Fin.eta]
        exact (hlt _ (p.1.2.orderEmbOfFin_mem hcard a)
          ⟨j, lt_trans hj (p.1.2.orderEmbOfFin hcard a).isLt⟩ hj).ne'
      ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, hφ_eq]
      exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ p.1.2.orderEmbOfFin_mem hcard a,
        fun hj ↦ ⟨(p.1.2.orderIsoOfFin hcard).symm ⟨j, hj⟩,
          congrArg Subtype.val ((p.1.2.orderIsoOfFin hcard).apply_symm_apply ⟨j, hj⟩)⟩⟩
  right_inv gf := by
    have hg := (Finset.mem_product.mp gf.2).1; have hf := (Finset.mem_product.mp gf.2).2
    obtain ⟨hlen, _, _, _, hg_mem, _⟩ := mergedList_props hW hH hg hf
    let p := colDecompInv hW hH gf
    have hcard := ((mem_colDecompBox_of_pos hW).mp p.2).2.1
    let l := mergedList H gf.1.1 gf.1.2
    let φ : Fin K → Fin (W + K) := fun a ↦
      ⟨l.idxOf (gf.1.1 a), by rw [← hlen, List.idxOf_lt_length_iff]; exact hg_mem a⟩
    have hL_anti : Antitone p.1.1 := ((mem_colDecompBox_of_pos hW).mp p.2).1
    have hL_φ : ∀ a : Fin K, p.1.1 (φ a) = gf.1.1 a := fun _ ↦ List.getElem_idxOf _
    have hφ_mono : StrictMono φ := fun a₁ a₂ ha ↦ by
      have hg_lt := (mem_strictRectBox_iff.mp hg).1 ha
      by_contra! hge; have hle := hL_anti hge; rw [hL_φ, hL_φ] at hle; omega
    have hord_eq : ⇑(p.1.2.orderEmbOfFin hcard) = φ :=
      orderEmbOfFin_eq_of_strictMono p.1.2 hcard φ hφ_mono
        (fun a ↦ Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
    have hg'_eq : (colDecompFwd hW hH p).1.1 = gf.1.1 := by
      funext a; change p.1.1 (p.1.2.orderEmbOfFin hcard a) = gf.1.1 a; rw [hord_eq, hL_φ]
    have hofFn_L : List.ofFn p.1.1 = l :=
      List.ext_getElem (by rw [List.length_ofFn, hlen]) fun _ _ _ ↦ by rw [List.getElem_ofFn]; rfl
    have hmset1 := multiset_colDecompFwd hW hH p; rw [hofFn_L, hg'_eq] at hmset1
    have hmset2 : (l : Multiset ℕ) =
        (List.ofFn (frameExtend H gf.1.2) : Multiset ℕ) + (List.ofFn gf.1.1 : Multiset ℕ) := by
      dsimp only [l, mergedList]; rw [Multiset.sort_eq, ← Multiset.coe_add]
    have hsort_ofFn : ∀ {f' : Fin (W - 1) → ℕ}, f' ∈ rectBox (W - 1) (H - 1) →
        (List.ofFn (frameExtend H f')).SortedGE := fun hf' ↦ by
      rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
      intro i₁ i₂ hi₁ hi₂ hij; rw [List.length_ofFn] at hi₁ hi₂
      simp only [List.getElem_ofFn]; exact antitone_frameExtend hH hf' hij.le
    have hM_list : List.ofFn (frameExtend H (colDecompFwd hW hH p).1.2) =
        List.ofFn (frameExtend H gf.1.2) := by
      rw [← sort_ge_coe_list_eq (hsort_ofFn (Finset.mem_product.mp (colDecompFwd hW hH p).2).2),
        add_right_cancel (hmset1.symm.trans hmset2), sort_ge_coe_list_eq (hsort_ofFn hf)]
    have hf'_eq : (colDecompFwd hW hH p).1.2 = gf.1.2 := funext fun k ↦ by
      have hk_lt : (k : ℕ) + 1 < (List.ofFn (frameExtend H gf.1.2)).length := by
        rw [List.length_ofFn]; have := k.isLt; omega
      have hget := congrArg (fun q : List ℕ ↦ q.getD ((k : ℕ) + 1) 0) hM_list
      rw [List.getD_eq_getElem _ _ (by rw [hM_list]; exact hk_lt),
        List.getD_eq_getElem _ _ hk_lt, List.getElem_ofFn, List.getElem_ofFn] at hget
      dsimp only [frameExtend] at hget
      simp only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta] at hget
      exact Nat.succ.inj hget
    exact Subtype.ext (Prod.ext hg'_eq hf'_eq)

private lemma sum_colDecompEquiv {K W H : ℕ} (hW : 1 ≤ W) (hH : 1 ≤ H)
    (p : colDecompBox K W H) :
    ∑ j : Fin (W + K), p.1.1 j =
      (∑ a : Fin K, (colDecompEquiv hW hH p).1.1 a) + (H + W - 1) +
        ∑ k : Fin (W - 1), (colDecompEquiv hW hH p).1.2 k := by
  have hmset := congrArg Multiset.sum (multiset_colDecompFwd hW hH p)
  simp only [Multiset.sum_add, Multiset.sum_coe, List.sum_ofFn, sum_frameExtend hW hH] at hmset
  change ∑ j, p.1.1 j =
    (∑ a, (colDecompFwd hW hH p).1.1 a) + (H + W - 1) + ∑ k, (colDecompFwd hW hH p).1.2 k
  omega

private lemma sum_colDecompBox_pow {A : Type*} [CommSemiring A] (Q : A)
    {K W H : ℕ} (hW : 1 ≤ W) (hH : 1 ≤ H) :
    ∑ p ∈ colDecompBox K W H, Q ^ (∑ j, p.1 j) =
      Q ^ (K.choose 2 + (H + W - 1)) * qBinom Q H K * qBinom Q (W + H - 2) (W - 1) := by
  have hbij : ∑ p ∈ colDecompBox K W H, Q ^ (∑ j, p.1 j) =
      ∑ gf ∈ strictRectBox K (H - 1) ×ˢ rectBox (W - 1) (H - 1),
        Q ^ ((∑ a, gf.1 a) + (H + W - 1) + ∑ k, gf.2 k) :=
    sum_finset_equiv (colDecompEquiv hW hH) fun p ↦ by rw [sum_colDecompEquiv hW hH p]
  rw [hbij, Finset.sum_product]
  have hprod : ∑ g ∈ strictRectBox K (H - 1), ∑ f ∈ rectBox (W - 1) (H - 1),
        Q ^ ((∑ a, g a) + (H + W - 1) + ∑ k, f k) =
      (Q ^ (H + W - 1) * ∑ g ∈ strictRectBox K (H - 1), Q ^ (∑ a, g a)) *
        ∑ f ∈ rectBox (W - 1) (H - 1), Q ^ (∑ k, f k) := by
    calc ∑ g ∈ strictRectBox K (H - 1), ∑ f ∈ rectBox (W - 1) (H - 1),
          Q ^ ((∑ a, g a) + (H + W - 1) + ∑ k, f k)
      _ = ∑ g ∈ strictRectBox K (H - 1),
            (Q ^ (H + W - 1) * Q ^ (∑ a, g a)) * ∑ f ∈ rectBox (W - 1) (H - 1), Q ^ (∑ k, f k) :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [pow_add]; ring
      _ = (Q ^ (H + W - 1) * ∑ g ∈ strictRectBox K (H - 1), Q ^ (∑ a, g a)) *
            ∑ f ∈ rectBox (W - 1) (H - 1), Q ^ (∑ k, f k) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hprod, sum_strictRectBox_pow, sum_rectBox_pow,
    show H - 1 + 1 = H by omega, show W - 1 + (H - 1) = W + H - 2 by omega]
  simp only [pow_add]; ring

/-! ### Column-Cutting Bijections and Generating Functions for Both Cases -/

private def ydOfColLens {N : ℕ} (L : Fin N → ℕ) (hL : Antitone L) : YoungDiagram :=
  (YoungDiagram.ofRowLensFin L hL).transpose

private lemma colLen_ydOfColLens_of_lt {N : ℕ} (L : Fin N → ℕ) (hL : Antitone L)
    {j : ℕ} (hj : j < N) : (ydOfColLens L hL).colLen j = L ⟨j, hj⟩ := by
  change (YoungDiagram.ofRowLensFin L hL).transpose.colLen j = L ⟨j, hj⟩
  rw [YoungDiagram.colLen_transpose]; exact YoungDiagram.rowLen_ofRowLensFin L hL ⟨j, hj⟩

private lemma colLen_ydOfColLens_of_le {N : ℕ} (L : Fin N → ℕ) (hL : Antitone L)
    {j : ℕ} (hj : N ≤ j) : (ydOfColLens L hL).colLen j = 0 := by
  change (YoungDiagram.ofRowLensFin L hL).transpose.colLen j = 0
  rw [YoungDiagram.colLen_transpose]; exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le L hL hj

private lemma card_ydOfColLens {N : ℕ} (L : Fin N → ℕ) (hL : Antitone L) :
    (ydOfColLens L hL).card = ∑ j : Fin N, L j := by
  change (YoungDiagram.ofRowLensFin L hL).transpose.card = ∑ j : Fin N, L j
  rw [YoungDiagram.card_transpose, YoungDiagram.card_ofRowLensFin]

private lemma ydOfColLens_colLen {N : ℕ} (ν : YoungDiagram) (hν : ν.rowLen 0 ≤ N) :
    ydOfColLens (fun j : Fin N ↦ ν.colLen j) (fun _ _ h ↦ ν.colLen_anti _ _ h) = ν := by
  change (YoungDiagram.ofRowLensFin (fun j : Fin N ↦ ν.colLen j) _).transpose = ν
  simpa only [YoungDiagram.rowLen_transpose, YoungDiagram.transpose_transpose] using
    congrArg YoungDiagram.transpose (YoungDiagram.ofRowLensFin_rowLen ν.transpose
      (by rwa [YoungDiagram.colLen_transpose]))

private lemma card_interior_eq_sum_colLen {N : ℕ} {D : RemainderDiagram}
    (hrow0 : D.fullDiagram.rowLen 0 ≤ N) :
    D.interior.card = ∑ j : Fin N, D.interior.colLen j := by
  have hrow_int : D.interior.rowLen 0 ≤ N :=
    (rowLen_le_of_le (fun _ hp ↦ mem_fullDiagram.mpr (.inl hp)) 0).trans hrow0
  conv_lhs => rw [← ydOfColLens_colLen D.interior hrow_int]
  exact card_ydOfColLens _ _

/-- Shared reconstruction of a yellow-free diagram from `(L, S) ∈ colDecompBox K W H`, optionally
inserting the bottom-row column-`0` green cell `(H, 0)`. -/
private def ofColDecomp {K W H : ℕ} (hW : 1 ≤ W) (addZero : Bool)
    (p : colDecompBox K W H) : RemainderDiagram :=
  let h := (mem_colDecompBox_of_pos hW).mp p.2
  let ν := ydOfColLens p.1.1 h.1
  let G' : Finset (ℕ × ℕ) := p.1.2.image fun j ↦ (p.1.1 j, (j : ℕ))
  let G : Finset (ℕ × ℕ) := if addZero then insert (H, 0) G' else G'
  ofYellowFree ν G fun q hq ↦ by
    have hadd' : ∀ q' ∈ G', ν.IsAddable q' := fun q' hq' ↦ by
      rcases Finset.mem_image.mp hq' with ⟨j, hj, rfl⟩; rw [isAddable_iff_colLen]
      refine ⟨(colLen_ydOfColLens_of_lt p.1.1 h.1 j.isLt).symm, fun j' hj' ↦ ?_⟩
      rw [colLen_ydOfColLens_of_lt p.1.1 h.1 (lt_trans hj' j.isLt)]
      exact h.2.2.2.2.2 j hj ⟨j', lt_trans hj' j.isLt⟩ hj'
    cases addZero with
    | false => exact hadd' q hq
    | true =>
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · rw [isAddable_iff_colLen]
        exact ⟨((colLen_ydOfColLens_of_lt p.1.1 h.1 (by omega)).trans h.2.2.2.1).symm,
          fun _ hj' ↦ by omega⟩
      · exact hadd' q hq'

private lemma ofColDecomp_props {K W H : ℕ} (hW : 1 ≤ W) (addZero : Bool)
    (p : colDecompBox K W H) :
    let D := ofColDecomp hW addZero p
    D.yellow = ∅ ∧
      D.green.card = K + (if addZero then 1 else 0) ∧
      D.interior.colLen 0 = H ∧
      D.fullDiagram.colLen 0 = H + (if addZero then 1 else 0) ∧
      D.fullDiagram.rowLen 0 = W + K ∧
      (∀ j : Fin (W + K), D.interior.colLen j = p.1.1 j) ∧
      D.greenCols =
        (if addZero then insert 0 (p.1.2.image Fin.val) else p.1.2.image Fin.val) := by
  intro D
  rcases (mem_colDecompBox_of_pos hW).mp p.2 with ⟨hL_anti, hcard, h0_not, hL0, h1, _⟩
  have hy_D : D.yellow = ∅ := by dsimp only [D, ofColDecomp]; exact yellow_ofYellowFree _ _ _
  have hG'_card : (p.1.2.image fun j ↦ (p.1.1 j, (j : ℕ))).card = K :=
    (Finset.card_image_of_injective _ fun _ _ h ↦ Fin.ext (congrArg Prod.snd h)).trans hcard
  have h0_not_G' : (H, 0) ∉ (p.1.2.image fun j ↦ (p.1.1 j, (j : ℕ))) := by
    simp only [Finset.mem_image]; rintro ⟨j, hj, heq⟩
    exact h0_not ((Fin.ext (congrArg Prod.snd heq) : j = ⟨0, by omega⟩) ▸ hj)
  have hgc' : (p.1.2.image fun j ↦ (p.1.1 j, (j : ℕ))).image Prod.snd = p.1.2.image Fin.val := by
    ext k; simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨(p.1.1 j, j.1), ⟨j, hj, rfl⟩, rfl⟩
  have hgc_eq : D.greenCols =
      (if addZero then insert 0 (p.1.2.image Fin.val) else p.1.2.image Fin.val) := by
    rw [greenCols_def]; dsimp only [D, ofColDecomp]; rw [green_ofYellowFree]
    cases addZero with
    | false => exact hgc'
    | true => simp only [↓reduceIte, Finset.image_insert, hgc']
  have hcol0_int : D.interior.colLen 0 = H := by
    dsimp only [D, ofColDecomp]; rw [interior_ofYellowFree]
    exact (colLen_ydOfColLens_of_lt p.1.1 hL_anti (by omega)).trans hL0
  have h0_gc_iff : 0 ∈ D.greenCols ↔ addZero = true := by
    rw [hgc_eq]; cases addZero with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_image, iff_false, not_exists, not_and]
      intro j hj hj0; exact h0_not ((Fin.ext hj0 : j = ⟨0, by omega⟩) ▸ hj)
    | true => simp
  have hcol0_full : D.fullDiagram.colLen 0 = H + if addZero then 1 else 0 := by
    rw [colLen_fullDiagram_of_yellow_eq_empty hy_D, hcol0_int]
    cases addZero <;> simp at h0_gc_iff <;> simp [h0_gc_iff]
  have hrow0_full : D.fullDiagram.rowLen 0 = W + K := by
    refine eq_of_forall_lt_iff fun k ↦ ?_
    rw [← mem_iff_lt_rowLen, mem_iff_lt_colLen, colLen_fullDiagram_of_yellow_eq_empty hy_D]
    dsimp only [D, ofColDecomp]; rw [interior_ofYellowFree]
    by_cases hk : k < W + K
    · rw [colLen_ydOfColLens_of_lt p.1.1 hL_anti hk]; refine ⟨fun _ ↦ hk, fun _ ↦ ?_⟩
      by_cases hmem : (⟨k, hk⟩ : Fin (W + K)) ∈ p.1.2
      · have hkg : k ∈ D.greenCols := by
          rw [hgc_eq]; cases addZero with
          | false => exact Finset.mem_image.mpr ⟨⟨k, hk⟩, hmem, rfl⟩
          | true => exact Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr ⟨⟨k, hk⟩, hmem, rfl⟩))
        change 0 < p.1.1 ⟨k, hk⟩ + if k ∈ D.greenCols then 1 else 0
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hkg h]; omega
      · have := h1 ⟨k, hk⟩ hmem; omega
    · have hnot_gc : k ∉ D.greenCols := by
        rw [hgc_eq]; cases addZero <;> simp only [↓reduceIte, Bool.false_eq_true,
          Finset.mem_insert, Finset.mem_image]
        · rintro ⟨j, _, rfl⟩; exact hk j.isLt
        · rintro (rfl | ⟨j, _, rfl⟩)
          · omega
          · exact hk j.isLt
      change 0 < (ydOfColLens p.1.1 hL_anti).colLen k +
        (if k ∈ D.greenCols then 1 else 0) ↔ k < W + K
      rw [colLen_ydOfColLens_of_le p.1.1 hL_anti (Nat.not_lt.mp hk),
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot_gc]; omega
  refine ⟨hy_D, ?_, hcol0_int, hcol0_full, hrow0_full,
    fun j ↦ colLen_ydOfColLens_of_lt p.1.1 hL_anti j.isLt, hgc_eq⟩
  dsimp only [D, ofColDecomp]; rw [green_ofYellowFree]
  cases addZero with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; exact hG'_card
  | true => simp only [↓reduceIte]; rw [Finset.card_insert_of_notMem h0_not_G', hG'_card]

/-- When `1 ≤ m` and `c = 0`, `yellowFreeCase1 m r 0` is empty. -/
theorem yellowFreeCase1_eq_empty_of_zero {m r : ℕ} (hm : 1 ≤ m) :
    yellowFreeCase1 m r 0 = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun D hD ↦ ?_
  have hmem := (mem_yellowFreeCase1.mp hD).1
  have h0_not := (mem_yellowFreeCase1_iff_zero_notMem_greenCols hmem).mp hD
  rcases mem_yellowFreeDiagrams_iff_fullDiagram.mp hmem with ⟨_, hgr, _, hrow0⟩
  have hsub : D.greenCols ⊆ Finset.Ico 1 m := fun j hj ↦ Finset.mem_Ico.mpr
    ⟨Nat.pos_of_ne_zero fun h ↦ h0_not (h ▸ hj),
      by have := lt_rowLen_zero_fullDiagram_of_mem_greenCols hj; omega⟩
  have hcard := Finset.card_le_card hsub
  rw [card_greenCols, hgr, Nat.card_Ico] at hcard; omega

private def case1ColDecompEquiv {m r c : ℕ} (_hm : 1 ≤ m) (hc : 1 ≤ c) :
    yellowFreeCase1 m r c ≃ colDecompBox m c (r + m) where
  toFun D := by
    have hD := (mem_yellowFreeCase1.mp D.2).1
    have h0_not := (mem_yellowFreeCase1_iff_zero_notMem_greenCols hD).mp D.2
    rcases mem_yellowFreeDiagrams_iff_fullDiagram.mp hD with ⟨hy, hgr, _, hrow0⟩
    let S' : Finset (Fin (c + m)) := Finset.univ.filter fun j ↦ (j : ℕ) ∈ D.1.greenCols
    have hbij : S'.card = D.1.greenCols.card :=
      Finset.card_nbij (fun j : Fin (c + m) ↦ (j : ℕ))
        (fun _ hj ↦ (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦
          ⟨⟨k, hrow0 ▸ lt_rowLen_zero_fullDiagram_of_mem_greenCols hk⟩,
            Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩), rfl⟩
    refine ⟨(fun j ↦ D.1.interior.colLen j, S'), (mem_colDecompBox_of_pos hc).mpr
      ⟨fun _ _ h ↦ D.1.interior.colLen_anti _ _ h, by rw [hbij, card_greenCols, hgr],
        fun h ↦ h0_not (Finset.mem_filter.mp h).2, (mem_yellowFreeCase1.mp D.2).2, ?_, ?_⟩⟩
    · intro j hj
      have hj_not : (j : ℕ) ∉ D.1.greenCols :=
        fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hpos : 0 < D.1.fullDiagram.colLen j :=
        mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by rw [hrow0]; exact j.isLt))
      rwa [colLen_fullDiagram_of_yellow_eq_empty hy,
        ite_eq_right_iff.mpr fun h ↦ absurd h hj_not, add_zero] at hpos
    · intro j hj j' hj'
      exact (isAddable_iff_colLen.mp
        (D.1.green_mem_addables _ (mem_greenCols.mp (Finset.mem_filter.mp hj).2))).2 j' hj'
  invFun p :=
    have hp := ofColDecomp_props hc false p
    ⟨ofColDecomp hc false p, mem_yellowFreeCase1.mpr ⟨mem_yellowFreeDiagrams_iff_fullDiagram.mpr
      ⟨hp.1, by simpa using hp.2.1, by simpa using hp.2.2.2.1, hp.2.2.2.2.1⟩, hp.2.2.1⟩⟩
  left_inv D := by
    rcases mem_yellowFreeDiagrams_iff_fullDiagram.mp (mem_yellowFreeCase1.mp D.2).1 with
      ⟨hy, _, _, hrow0⟩
    apply Subtype.ext; apply RemainderDiagram.ext
    · exact ydOfColLens_colLen D.1.interior
        ((rowLen_le_of_le (fun _ hp ↦ mem_fullDiagram.mpr (.inl hp)) 0).trans_eq hrow0)
    · ext q; dsimp only [ofColDecomp]; rw [green_ofYellowFree]
      simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨fun ⟨_, hj, hq⟩ ↦ hq ▸ mem_greenCols.mp hj, fun hq ↦ ?_⟩
      rcases mem_green_iff_greenCols.mp hq with ⟨hq2, hq1⟩
      exact ⟨⟨q.2, hrow0 ▸ lt_rowLen_zero_fullDiagram_of_mem_greenCols hq2⟩,
        hq2, Prod.ext hq1.symm rfl⟩
    · exact (yellow_ofYellowFree _ _ _).trans hy.symm
  right_inv p := by
    have hp := ofColDecomp_props hc false p
    apply Subtype.ext; apply Prod.ext
    · ext j; exact hp.2.2.2.2.2.1 j
    · ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp.2.2.2.2.2.2,
        Bool.false_eq_true, ↓reduceIte, Finset.mem_image]
      exact ⟨fun ⟨j', hj', heq⟩ ↦ Fin.ext heq ▸ hj', fun hj ↦ ⟨j, hj, rfl⟩⟩

/-- Explicit column-cutting bijection between `yellowFreeCase1 m r c` (`1 ≤ m`, `1 ≤ c`) and
`strictRectBox m (r + m - 1) ×ˢ rectBox (c - 1) (r + m - 1)`. -/
def yellowFreeCase1Equiv {m r c : ℕ} (hm : 1 ≤ m) (hc : 1 ≤ c) :
    yellowFreeCase1 m r c ≃ ↥(strictRectBox m (r + m - 1) ×ˢ rectBox (c - 1) (r + m - 1)) :=
  (case1ColDecompEquiv hm hc).trans (colDecompEquiv hc (by omega))

/-- Interior cell-count decomposition under `yellowFreeCase1Equiv`. -/
theorem interior_card_yellowFreeCase1Equiv {m r c : ℕ} (hm : 1 ≤ m) (hc : 1 ≤ c)
    (D : yellowFreeCase1 m r c) :
    D.1.interior.card =
      (∑ a : Fin m, (yellowFreeCase1Equiv hm hc D).1.1 a) + (r + c + m - 1) +
        ∑ k : Fin (c - 1), (yellowFreeCase1Equiv hm hc D).1.2 k := by
  have hrow0 := (mem_yellowFreeDiagrams_iff_fullDiagram.mp (mem_yellowFreeCase1.mp D.2).1).2.2.2
  have hsum := sum_colDecompEquiv hc (by omega : 1 ≤ r + m) (case1ColDecompEquiv hm hc D)
  rw [show r + m + c - 1 = r + c + m - 1 by omega] at hsum
  exact (card_interior_eq_sum_colLen hrow0.le).trans hsum

/-- Generating function of `yellowFreeCase1 m r c` (`1 ≤ m`) over any commutative semiring `A`. -/
theorem sum_yellowFreeCase1_pow {A : Type*} [CommSemiring A] (Q : A)
    {m : ℕ} (hm : 1 ≤ m) (r c : ℕ) :
    ∑ D ∈ yellowFreeCase1 m r c, Q ^ D.interior.card =
      Q ^ (m.choose 2 + (r + c + m - 1)) * qBinom Q (r + m) m *
        if c = 0 then 0 else qBinom Q (r + c + m - 2) (c - 1) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [yellowFreeCase1_eq_empty_of_zero hm]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc.ne']
    have hbij : ∑ D ∈ yellowFreeCase1 m r c, Q ^ D.interior.card =
        ∑ p ∈ colDecompBox m c (r + m), Q ^ (∑ j, p.1 j) :=
      sum_finset_equiv (case1ColDecompEquiv hm hc) fun D ↦ by
        congr 1
        exact card_interior_eq_sum_colLen
          (mem_yellowFreeDiagrams_iff_fullDiagram.mp (mem_yellowFreeCase1.mp D.2).1).2.2.2.le
    rw [hbij, sum_colDecompBox_pow Q hc (by omega : 1 ≤ r + m),
      show r + m + c - 1 = r + c + m - 1 by omega, show c + (r + m) - 2 = r + c + m - 2 by omega]

/-- When `m = 1`, `r = 0`, and `1 ≤ c`, `yellowFreeCase2 1 0 c` is empty. -/
theorem yellowFreeCase2_eq_empty_of_one_zero {c : ℕ} (hc : 1 ≤ c) :
    yellowFreeCase2 1 0 c = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun D hD ↦ ?_
  rcases mem_yellowFreeCase2.mp hD with ⟨hmem, hlt⟩
  rcases mem_yellowFreeDiagrams_iff_fullDiagram.mp hmem with ⟨hy, hgr, _, hrow0⟩
  have hbot : D.interior = ⊥ := rowLen_injective (funext fun i ↦ by
    rw [rowLen_bot]; exact rowLen_eq_zero_of_colLen_le (by omega))
  have hG_sub : D.green ⊆ {(0, 0)} := fun ⟨qi, qj⟩ hq ↦ by
    have hadd := D.green_mem_addables (qi, qj) hq
    rw [hbot, isAddable_iff_rowLen, rowLen_bot] at hadd
    rcases hadd with ⟨rfl, hprev⟩
    rcases Nat.eq_zero_or_pos qi with rfl | hpos
    · simp
    · exfalso; have := hprev (qi - 1) (by omega); simp [rowLen_bot] at this
  have hG_eq : D.green = {(0, 0)} := Finset.eq_of_subset_of_card_le hG_sub (by rw [hgr]; simp)
  have hnot1 : (0, 1) ∉ D.fullDiagram := by rw [mem_fullDiagram, hbot, hG_eq, hy]; simp
  exact hnot1 (mem_iff_lt_rowLen.mpr (by omega))

private def case2ColDecompEquiv {m r c : ℕ} (hm : 1 ≤ m) (hrm : 2 ≤ r + m) :
    yellowFreeCase2 m r c ≃ colDecompBox (m - 1) (c + 1) (r + m - 1) where
  toFun D := by
    have hD := (mem_yellowFreeCase2.mp D.2).1
    have h0_mem := (mem_yellowFreeCase2_iff_zero_mem_greenCols hD).mp D.2
    rcases mem_yellowFreeDiagrams_iff_fullDiagram.mp hD with ⟨hy, hgr, hcol0, hrow0⟩
    let N := (c + 1) + (m - 1)
    let S' : Finset (Fin N) := Finset.univ.filter fun j ↦ (j : ℕ) ∈ D.1.greenCols.erase 0
    have hbij : S'.card = (D.1.greenCols.erase 0).card :=
      Finset.card_nbij (fun j : Fin N ↦ (j : ℕ))
        (fun _ hj ↦ (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦ by
          have hk_lt : k < N := by
            have := lt_rowLen_zero_fullDiagram_of_mem_greenCols (Finset.mem_of_mem_erase hk); omega
          exact ⟨⟨k, hk_lt⟩,
            Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩), rfl⟩
    have hL0 : D.1.interior.colLen 0 = r + m - 1 := by
      have h0 := colLen_fullDiagram_of_yellow_eq_empty hy 0
      rw [hcol0, ite_eq_left_iff.mpr fun h ↦ absurd h0_mem h] at h0; omega
    refine ⟨(fun j ↦ D.1.interior.colLen j, S'),
      (mem_colDecompBox_of_pos (by omega : 1 ≤ c + 1)).mpr
        ⟨fun _ _ h ↦ D.1.interior.colLen_anti _ _ h,
          by rw [hbij, Finset.card_erase_of_mem h0_mem, card_greenCols, hgr],
          by simp [S'], hL0, ?_, ?_⟩⟩
    · intro j hj
      by_cases hj0 : (j : ℕ) = 0
      · change 1 ≤ D.1.interior.colLen j; rw [hj0, hL0]; omega
      · have hj_not : (j : ℕ) ∉ D.1.greenCols := fun h ↦
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨hj0, h⟩⟩)
        have hpos : 0 < D.1.fullDiagram.colLen j :=
          mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by have := j.isLt; omega))
        rwa [colLen_fullDiagram_of_yellow_eq_empty hy,
          ite_eq_right_iff.mpr fun h ↦ absurd h hj_not, add_zero] at hpos
    · intro j hj j' hj'
      exact (isAddable_iff_colLen.mp (D.1.green_mem_addables _
        (mem_greenCols.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hj).2)))).2 j' hj'
  invFun p :=
    have hp := ofColDecomp_props (by omega : 1 ≤ c + 1) true p
    ⟨ofColDecomp (by omega : 1 ≤ c + 1) true p,
      mem_yellowFreeCase2.mpr ⟨mem_yellowFreeDiagrams_iff_fullDiagram.mpr
        ⟨hp.1, by have := hp.2.1; simp at this; omega,
          by have := hp.2.2.2.1; simp at this; omega,
          by have := hp.2.2.2.2.1; omega⟩,
        by rw [hp.2.2.1]; omega⟩⟩
  left_inv D := by
    have hD := (mem_yellowFreeCase2.mp D.2).1
    have h0_mem := (mem_yellowFreeCase2_iff_zero_mem_greenCols hD).mp D.2
    rcases mem_yellowFreeDiagrams_iff_fullDiagram.mp hD with ⟨hy, _, hcol0, hrow0⟩
    have hcol0_int : D.1.interior.colLen 0 = r + m - 1 := by
      have h0 := colLen_fullDiagram_of_yellow_eq_empty hy 0
      rw [hcol0, ite_eq_left_iff.mpr fun h ↦ absurd h0_mem h] at h0; omega
    have hrow_int : D.1.interior.rowLen 0 ≤ (c + 1) + (m - 1) := by
      have := (rowLen_le_of_le (fun _ hp ↦ mem_fullDiagram.mpr (.inl hp)) 0).trans_eq hrow0; omega
    apply Subtype.ext; apply RemainderDiagram.ext
    · exact ydOfColLens_colLen D.1.interior hrow_int
    · ext q; dsimp only [ofColDecomp]; rw [green_ofYellowFree]
      simp only [↓reduceIte, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_erase]
      refine ⟨fun h ↦ h.elim (fun h1 ↦ h1 ▸ hcol0_int ▸ mem_greenCols.mp h0_mem)
        fun ⟨_, ⟨_, hj⟩, h2⟩ ↦ h2 ▸ mem_greenCols.mp hj, fun hq ↦ ?_⟩
      rcases mem_green_iff_greenCols.mp hq with ⟨hq2, hq1⟩
      by_cases hz : q.2 = 0
      · exact .inl (Prod.ext (by rw [hq1, hz, hcol0_int]) hz)
      · have hlt : q.2 < (c + 1) + (m - 1) := by
          have := lt_rowLen_zero_fullDiagram_of_mem_greenCols hq2; omega
        exact .inr ⟨⟨q.2, hlt⟩, ⟨hz, hq2⟩, Prod.ext hq1.symm rfl⟩
    · exact (yellow_ofYellowFree _ _ _).trans hy.symm
  right_inv p := by
    have h0_not := ((mem_colDecompBox_of_pos (by omega : 1 ≤ c + 1)).mp p.2).2.2.1
    have hp := ofColDecomp_props (by omega : 1 ≤ c + 1) true p
    apply Subtype.ext; apply Prod.ext
    · ext j; exact hp.2.2.2.2.2.1 j
    · ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        hp.2.2.2.2.2.2, ↓reduceIte, Finset.mem_insert, Finset.mem_image]
      refine ⟨fun ⟨hj0, h⟩ ↦ h.elim (fun h1 ↦ absurd h1 hj0)
        fun ⟨j', hj', heq⟩ ↦ Fin.ext heq ▸ hj',
        fun hj ↦ ⟨fun h ↦ h0_not ((Fin.ext h : j = ⟨0, by omega⟩) ▸ hj), .inr ⟨j, hj, rfl⟩⟩⟩

/-- Explicit column-cutting bijection between `yellowFreeCase2 m r c` (`1 ≤ m`, `2 ≤ r + m`) and
`strictRectBox (m - 1) (r + m - 2) ×ˢ rectBox c (r + m - 2)`. -/
def yellowFreeCase2Equiv {m r c : ℕ} (hm : 1 ≤ m) (hrm : 2 ≤ r + m) :
    yellowFreeCase2 m r c ≃ ↥(strictRectBox (m - 1) (r + m - 2) ×ˢ rectBox c (r + m - 2)) :=
  (case2ColDecompEquiv hm hrm).trans
    ((colDecompEquiv (K := m - 1) (W := c + 1) (H := r + m - 1) (by omega) (by omega)).trans
      (Equiv.cast (by rw [Nat.add_sub_cancel c 1, show r + m - 1 - 1 = r + m - 2 by omega])))

/-- Generating function of `yellowFreeCase2 m r c` (`1 ≤ m`, `2 ≤ r + c + m`) over any
commutative semiring `A`. -/
theorem sum_yellowFreeCase2_pow {A : Type*} [CommSemiring A] (Q : A)
    {m r c : ℕ} (hm : 1 ≤ m) (hrcm : 2 ≤ r + c + m) :
    ∑ D ∈ yellowFreeCase2 m r c, Q ^ D.interior.card =
      Q ^ ((m - 1).choose 2 + (r + c + m - 1)) *
        qBinom Q (r + m - 1) (m - 1) * qBinom Q (r + c + m - 2) c := by
  by_cases hrm : 2 ≤ r + m
  · have hbij : ∑ D ∈ yellowFreeCase2 m r c, Q ^ D.interior.card =
        ∑ p ∈ colDecompBox (m - 1) (c + 1) (r + m - 1), Q ^ (∑ j, p.1 j) :=
      sum_finset_equiv (case2ColDecompEquiv hm hrm) fun D ↦ by
        have hrow0 :=
          (mem_yellowFreeDiagrams_iff_fullDiagram.mp (mem_yellowFreeCase2.mp D.2).1).2.2.2
        congr 1; exact card_interior_eq_sum_colLen (by omega)
    rw [hbij, sum_colDecompBox_pow Q (by omega : 1 ≤ c + 1) (by omega : 1 ≤ r + m - 1),
      show r + m - 1 + (c + 1) - 1 = r + c + m - 1 by omega,
      show c + 1 + (r + m - 1) - 2 = r + c + m - 2 by omega, Nat.add_sub_cancel]
  · have hr0 : r = 0 := by omega
    have hm1 : m = 1 := by omega
    subst hr0 hm1
    rw [yellowFreeCase2_eq_empty_of_one_zero (by omega), Finset.sum_empty,
      show 0 + c + 1 - 2 = c - 1 by omega, qBinom_eq_zero_of_lt Q (by omega : c - 1 < c), mul_zero]

/-! ### Main Combinatorial Generating Function Identities -/

/-- Combinatorial generating-function formula for yellow-free remainder diagrams (`1 ≤ m`,
`2 ≤ r + c + m`) over any commutative semiring `A`. -/
theorem sum_yellowFreeDiagrams_pow_comb {A : Type*} [CommSemiring A] (Q : A)
    {m r c : ℕ} (hm : 1 ≤ m) (hrcm : 2 ≤ r + c + m) :
    ∑ D ∈ yellowFreeDiagrams m r c, Q ^ D.interior.card =
      Q ^ ((m - 1).choose 2 + (r + c + m - 1)) *
          qBinom Q (r + m - 1) (m - 1) * qBinom Q (r + c + m - 2) c +
        Q ^ (m.choose 2 + (r + c + m - 1)) * qBinom Q (r + m) m *
          if c = 0 then 0 else qBinom Q (r + c + m - 2) (c - 1) := by
  rw [sum_yellowFreeDiagrams_eq_add, sum_yellowFreeCase1_pow Q hm r c,
    sum_yellowFreeCase2_pow Q hm hrcm, add_comm]

/-- Factored generating-function formula for yellow-free remainder diagrams matching the
fixed-statistics generating function (`1 ≤ m`, `2 ≤ r + c + m`). -/
theorem sum_yellowFreeDiagrams_pow {A : Type*} [CommSemiring A] (Q : A)
    {m r c : ℕ} (hm : 1 ≤ m) (hrcm : 2 ≤ r + c + m) :
    ∑ D ∈ yellowFreeDiagrams m r c, Q ^ D.interior.card =
      Q ^ (m.choose 2 + r + c) *
        (qBinom Q (r + m - 1) (m - 1) * qBinom Q (r + c + m - 2) c +
          Q ^ (m - 1) * (qBinom Q (r + m) m *
            if c = 0 then 0 else qBinom Q (r + c + m - 2) (c - 1))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hchoose : (k + 1).choose 2 = k + k.choose 2 := by
    simpa only [Nat.choose_one_right] using Nat.choose_succ_succ k 1
  rw [sum_yellowFreeDiagrams_pow_comb Q (by omega : 1 ≤ k + 1) hrcm]
  simp only [Nat.add_sub_cancel]
  rw [show k.choose 2 + (r + c + (k + 1) - 1) = (k + 1).choose 2 + r + c by omega,
    show (k + 1).choose 2 + (r + c + (k + 1) - 1) = (k + 1).choose 2 + r + c + k by omega]
  simp only [pow_add]; ring

/-- Equivalent `coloured.card = m` subtype `Fintype` instance on yellow-free remainder diagrams. -/
instance instFintypeYellowFreeSubtype (m r c : ℕ) :
    Fintype {D : RemainderDiagram //
      D.yellow = ∅ ∧ D.coloured.card = m ∧ D.rStat = r ∧ D.cStat = c} :=
  Fintype.ofFinset (p := {D | D.yellow = ∅ ∧ D.coloured.card = m ∧ D.rStat = r ∧ D.cStat = c})
    (yellowFreeDiagrams m r c) fun D ↦ by
      change D ∈ yellowFreeDiagrams m r c ↔
        D.yellow = ∅ ∧ D.coloured.card = m ∧ D.rStat = r ∧ D.cStat = c
      rw [mem_yellowFreeDiagrams]
      refine and_congr_right fun hy ↦ and_congr_left fun _ ↦ ?_
      rw [coloured_card, hy, Finset.card_empty, add_zero]

/-- Subtype-sum formulation of the combinatorial generating function (`1 ≤ m`, `2 ≤ r + c + m`). -/
theorem sum_yellowFreeSubtype_pow {A : Type*} [CommSemiring A] (Q : A)
    {m r c : ℕ} (hm : 1 ≤ m) (hrcm : 2 ≤ r + c + m) :
    ∑ D : {D : RemainderDiagram //
        D.yellow = ∅ ∧ D.coloured.card = m ∧ D.rStat = r ∧ D.cStat = c},
      Q ^ D.1.interior.card =
    Q ^ (m.choose 2 + r + c) *
      (qBinom Q (r + m - 1) (m - 1) * qBinom Q (r + c + m - 2) c +
        Q ^ (m - 1) * (qBinom Q (r + m) m *
          if c = 0 then 0 else qBinom Q (r + c + m - 2) (c - 1))) := by
  rw [← sum_yellowFreeDiagrams_pow Q hm hrcm]
  refine Finset.sum_bij (fun D _ ↦ D.1)
    (fun D _ ↦ by
      rcases D.2 with ⟨hy, hcol, hr, hc⟩
      rw [coloured_card, hy, Finset.card_empty, add_zero] at hcol
      exact mem_yellowFreeDiagrams.mpr ⟨hy, hcol, hr, hc⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun D hD ↦ by
      rcases mem_yellowFreeDiagrams.mp hD with ⟨hy, hgr, hr, hc⟩
      exact ⟨⟨D, hy, by rw [coloured_card, hy, Finset.card_empty, add_zero, hgr], hr, hc⟩,
        Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

end RemainderDiagram

/-! ### Concrete Benchmarks for Yellow-Free Decomposition -/

/-- Benchmark partition $(20, 20, 18, 16, 12, 8, 3) \vdash 97$ for $s = 4$. -/
@[expose] def lam97 : Nat.Partition 97 :=
  Nat.Partition.ofSums 97 {20, 20, 18, 16, 12, 8, 3} (by decide)

/-- Explicit unfolding of `lam97`. -/
theorem lam97_def : lam97 = Nat.Partition.ofSums 97 {20, 20, 18, 16, 12, 8, 3} (by decide) := rfl

@[simp, grind =] theorem lam97_parts : lam97.parts = {20, 20, 18, 16, 12, 8, 3} := by
  rw [lam97_def]; simp [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]

@[simp, grind =] theorem partsList_lam97 : partsList lam97 = [20, 20, 18, 16, 12, 8, 3] := by
  rw [partsList_def, lam97_parts]; exact RemainderDiagram.sort_ge_coe_list_eq (by decide)

/-- Remainder sequence modulo `4` of `lam97` is `[2, 3]`. -/
theorem remSeq_four_lam97 : remSeq 4 lam97 = [2, 3] := by
  rw [remSeq_def, partsList_lam97]; decide

/-- Zero-based row indices of remainders modulo `4` in `lam97`. -/
theorem rowIdxSeq_four_lam97 : rowIdxSeq 4 lam97 = [2, 6] := by
  rw [rowIdxSeq_def, partsList_lam97]; decide

/-- Verification of `partDivCount 4 lam97 = 5`. -/
theorem partDivCount_four_lam97 : partDivCount 4 lam97 = 5 := by
  rw [partDivCount_eq_countP_partsList, partsList_lam97]; decide

/-- Verification of `sCellCount 4 lam97 = 3`. -/
theorem sCellCount_four_lam97 : sCellCount 4 lam97 = 3 := by
  rw [sCellCount_eq_sum_range (by decide : 0 < 4), lam97_parts]
  have hcard : ({20, 20, 18, 16, 12, 8, 3} : Multiset ℕ).card = 7 := by decide
  rw [hcard]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, rowLen_ofPartition_eq_getD_partsList,
    partsList_lam97]
  decide

namespace RemainderDiagram

/-- Green cells of `ofPartition 4 lam97` are `{(2, 4), (6, 0)}`. -/
theorem green_ofPartition_four_lam97 : (ofPartition 4 lam97).green = {(2, 4), (6, 0)} := by
  rw [green_ofPartition, rowIdxSeq_four_lam97]
  have hcell : ofPartitionCell 4 lam97 = fun k ↦
      (([2, 6] : List ℕ).getD k 0, ([20, 20, 18, 16, 12, 8, 3] : List ℕ).getD
        (([2, 6] : List ℕ).getD k 0) 0 / 4) := funext fun k ↦ by
    rw [ofPartitionCell_def, rowIdxSeq_four_lam97, rowLen_sReduceYD,
      rowLen_ofPartition_eq_getD_partsList, partsList_lam97]
  have hyel : ofPartitionIsYellow 4 lam97 = fun _ ↦ false := funext fun k ↦ by
    rw [ofPartitionIsYellow_def, remSeq_four_lam97, rowIdxSeq_four_lam97]
    rcases k with _ | _ | _ | k
    · decide
    · decide
    · decide
    · rw [List.getD_eq_default [2, 6] 0 (by simp),
        List.getD_eq_default [2, 6] 0 (by simp)]; simp
  rw [hcell, hyel]; decide

/-- `ofPartition 4 lam97` has no yellow cells. -/
theorem yellow_ofPartition_four_lam97 : (ofPartition 4 lam97).yellow = ∅ :=
  (outer_of_strictMono_remSeq lam97 (by rw [remSeq_four_lam97]; decide)).1

/-- `ofPartition 4 lam74` belongs to `yellowFreeCase1 3 3 2` (`m = 3, r = 3, c = 2`). -/
theorem ofPartition_four_lam74_mem_case1 : ofPartition 4 lam74 ∈ yellowFreeCase1 3 3 2 := by
  have hmem : ofPartition 4 lam74 ∈ yellowFreeDiagrams 3 3 2 := by
    rw [mem_yellowFreeDiagrams]
    refine ⟨yellow_ofPartition_four_lam74, ?_, rStat_ofPartition_four_lam74,
      cStat_ofPartition_four_lam74⟩
    rw [green_ofPartition_four_lam74]; decide
  rw [mem_yellowFreeCase1_iff_zero_notMem_greenCols hmem, greenCols_def,
    green_ofPartition_four_lam74]
  decide

/-- `ofPartition 4 lam97` belongs to `yellowFreeCase2 2 5 3` (`m = 2, r = 5, c = 3`). -/
theorem ofPartition_four_lam97_mem_case2 : ofPartition 4 lam97 ∈ yellowFreeCase2 2 5 3 := by
  have hmem : ofPartition 4 lam97 ∈ yellowFreeDiagrams 2 5 3 := by
    rw [mem_yellowFreeDiagrams]
    refine ⟨yellow_ofPartition_four_lam97, ?_, ?_, ?_⟩
    · rw [green_ofPartition_four_lam97]; decide
    · rw [rStat_ofPartition, partDivCount_four_lam97]
    · rw [cStat_ofPartition, sCellCount_four_lam97]
  rw [mem_yellowFreeCase2_iff_zero_mem_greenCols hmem, greenCols_def,
    green_ofPartition_four_lam97]
  decide

end RemainderDiagram

end Papers.arxiv_2407_16043
