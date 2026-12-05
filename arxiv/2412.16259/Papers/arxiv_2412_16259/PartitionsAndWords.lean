module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian M. Musson, "Young diagrams, deformed
   Calogero-Moser systems and Cayley graphs", arXiv:2412.16259 (v1),
   https://arxiv.org/abs/2412.16259. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Young.YoungDiagram
public import PaperLib.CategoryTheory.Groupoid.SymmetricActionCayley
public import PaperLib.Algebra.LieSuperalgebra.WeylGroupoid

/-!
# Partitions in an $n \times m$ Rectangle, Corners, and Row/Column Operations

This module formalizes Subsections 1.3 and 2.2 of Ian M. Musson,
*Young diagrams, deformed Calogero-Moser systems and Cayley graphs* (`arXiv:2412.16259v1`):

1. **Partitions inside $\mathbf{R}$ and Young diagrams** (Subsection 1.3):
   `RectPartition n m` representing partitions $\lambda = (\lambda_1 \ge \dots \ge \lambda_n \ge 0)$
   with $\lambda_1 \le m$, bridged to Mathlib's canonical `YoungDiagram` carrier via
   `RectPartition.toYoungDiagram`, together with the conjugate partition `RectPartition.conjPart`
   ($\lambda'$) and box count `RectPartition.card` ($|\lambda|$).
2. **Inner/outer corners, the $\mathfrak{T}_{\mathrm{iso}}$-action $F$, and pseudo-corners**
   (Subsections 1.3 & 2.2):
   characterizations of inner and outer corners (Lemmas `\ref{rjs}` and `\ref{rjx}`, `\eqref{qef}`,
   `\eqref{qhf}`), the groupoid action `youngAction n m` (`\eqref{BPG}`), row/column full and
   empty predicates (`\eqref{yyt}`, `\eqref{yys}`), row and column deletion/insertion (`rowDel`,
   `rowIns`, `colDel`, `colIns`), the special partition $\boldsymbol{\lambda} = (m, 1^{n-1})$
   (`hookPartition`), reduced diagrams $X^{\mathrm{red}}$ (`IsReduced`), and pseudo-corner
   rotation (Lemma `\ref{rey}`).

## Main declarations

- `Papers.arxiv_2412_16259.RectPartition`,
  `Papers.arxiv_2412_16259.RectPartition.toYoungDiagram`,
  `Papers.arxiv_2412_16259.RectPartition.conjPart`,
  `Papers.arxiv_2412_16259.RectPartition.card`.
- `Papers.arxiv_2412_16259.RectPartition.IsInnerCorner`,
  `Papers.arxiv_2412_16259.RectPartition.IsOuterCorner`,
  `Papers.arxiv_2412_16259.RectPartition.removeCorner`,
  `Papers.arxiv_2412_16259.RectPartition.addCorner`,
  `Papers.arxiv_2412_16259.youngAction`.
- `Papers.arxiv_2412_16259.RectPartition.rowDel`,
  `Papers.arxiv_2412_16259.RectPartition.rowIns`,
  `Papers.arxiv_2412_16259.RectPartition.colDel`,
  `Papers.arxiv_2412_16259.RectPartition.colIns`,
  `Papers.arxiv_2412_16259.hookPartition`,
  `Papers.arxiv_2412_16259.RectPartition.IsReduced`,
  `Papers.arxiv_2412_16259.RectPartition.outerPseudoCorner_rot`,
  `Papers.arxiv_2412_16259.RectPartition.innerPseudoCorner_rot`.

## Source correspondence

- `main.tex` (`arXiv:2412.16259v1`, Subsection 1.3 `\label{itr2}`,
  Subsection 2.2 `\label{ypc}`, Lemmas `\ref{rjs}`, `\ref{rjx}`, `\ref{rey}`, equations
  `\eqref{pdef}`, `\eqref{BPG}`, `\eqref{yyt}`, `\eqref{yys}`, `\eqref{qef}`, `\eqref{qhf}`).
-/

@[expose] public section

namespace Papers.arxiv_2412_16259

open CategoryTheory LieSuperalgebra

section Partitions

/-- A partition $\lambda = (\lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_n \ge 0)$ fitting inside
an $n \times m$ rectangle $\mathbf{R}$. -/
@[ext]
structure RectPartition (n m : ℕ) where
  /-- Parts $\lambda_1, \dots, \lambda_n$ in descending order (`0`-indexed). -/
  parts : Fin n → ℕ
  /-- Parts are non-increasing: $\lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_n$. -/
  antitone : Antitone parts
  /-- Every part fits within $m$ columns: $\lambda_i \le m$. -/
  le_cols : ∀ i : Fin n, parts i ≤ m
  deriving DecidableEq

namespace RectPartition

/-- The empty partition $\emptyset = (0^n)$ inside $\mathbf{R}$. -/
def empty (n m : ℕ) : RectPartition n m where
  parts _ := 0
  antitone _ _ _ := le_refl 0
  le_cols _ := Nat.zero_le m

/-- The full rectangular partition $(m^n)$ filling $\mathbf{R}$. -/
def full (n m : ℕ) : RectPartition n m where
  parts _ := m
  antitone _ _ _ := le_refl m
  le_cols _ := le_refl m

/-- Total number of boxes $|\lambda| = \sum_{i=1}^n \lambda_i$. -/
def card {n m : ℕ} (lam : RectPartition n m) : ℕ :=
  ∑ i : Fin n, lam.parts i

@[simp, grind =]
theorem card_empty (n m : ℕ) : (empty n m).card = 0 := by
  simp [card, empty]

@[simp, grind =]
theorem card_full (n m : ℕ) : (full n m).card = n * m := by
  simp [card, full]

/-- Canonical embedding of `RectPartition n m` into Mathlib's `YoungDiagram`. -/
def toYoungDiagram {n m : ℕ} (lam : RectPartition n m) : YoungDiagram where
  cells :=
    ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin m))).filter
      (fun p ↦ p.2.1 < lam.parts p.1) |>.image (fun p ↦ (p.1.1, p.2.1))
  isLowerSet := by
    intro a b hle ha
    rcases Finset.mem_image.mp ha with ⟨⟨i₂, j₂⟩, hp₂', rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp₂'
    have hr₁ : b.1 ≤ i₂.1 := hle.1
    have hc₁ : b.2 ≤ j₂.1 := hle.2
    refine Finset.mem_image.mpr
      ⟨(⟨b.1, lt_of_le_of_lt hr₁ i₂.2⟩, ⟨b.2, lt_of_le_of_lt hc₁ j₂.2⟩), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact lt_of_lt_of_le (lt_of_le_of_lt hc₁ hp₂') (lam.antitone hr₁)

/-- Membership in `lam.toYoungDiagram`. -/
theorem mem_toYoungDiagram {n m : ℕ} (lam : RectPartition n m) (c : ℕ × ℕ) :
    c ∈ lam.toYoungDiagram ↔ ∃ hr : c.1 < n, c.2 < lam.parts ⟨c.1, hr⟩ := by
  dsimp only [toYoungDiagram]
  simp only [← YoungDiagram.mem_cells, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, j⟩, hj, rfl⟩
    exact ⟨i.2, hj⟩
  · rintro ⟨hr, hc⟩
    exact ⟨(⟨c.1, hr⟩, ⟨c.2, lt_of_lt_of_le hc (lam.le_cols ⟨c.1, hr⟩)⟩), hc, rfl⟩

/-- `toYoungDiagram` is injective on `RectPartition n m`. -/
theorem toYoungDiagram_injective {n m : ℕ} :
    Function.Injective (toYoungDiagram (n := n) (m := m)) := by
  intro lam₁ lam₂ h
  ext i
  apply Nat.le_antisymm
  · by_contra hlt
    push Not at hlt
    have hmem : (i.1, lam₂.parts i) ∈ lam₁.toYoungDiagram :=
      (mem_toYoungDiagram lam₁ (i.1, lam₂.parts i)).mpr ⟨i.2, hlt⟩
    rw [h, mem_toYoungDiagram] at hmem
    obtain ⟨_, hcontra⟩ := hmem
    exact Nat.lt_irrefl _ hcontra
  · by_contra hlt
    push Not at hlt
    have hmem : (i.1, lam₁.parts i) ∈ lam₂.toYoungDiagram :=
      (mem_toYoungDiagram lam₂ (i.1, lam₁.parts i)).mpr ⟨i.2, hlt⟩
    rw [← h, mem_toYoungDiagram] at hmem
    obtain ⟨_, hcontra⟩ := hmem
    exact Nat.lt_irrefl _ hcontra

/-- The dual (conjugate) partition $\lambda'$ in `RectPartition m n`, whose `j`-th part
(`0`-indexed) is $|\{i \in \mathrm{Fin}\; n \mid j < \lambda_i\}|$. -/
def conjPart {n m : ℕ} (lam : RectPartition n m) : RectPartition m n where
  parts j := (Finset.univ.filter (fun i : Fin n ↦ j.1 < lam.parts i)).card
  antitone j₁ j₂ hj := by
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lt_of_le_of_lt hj hi
  le_cols _ := le_trans (Finset.card_filter_le _ _) (by simp)

/-- Fundamental duality: $j < \lambda_i \iff i < \lambda'_j$. -/
theorem lt_parts_iff_lt_conjPart {n m : ℕ} (lam : RectPartition n m) (i : Fin n) (j : Fin m) :
    j.1 < lam.parts i ↔ i.1 < (conjPart lam).parts j := by
  have hset : Finset.univ.filter (fun k : Fin n ↦ j.1 < lam.parts k) =
      Finset.univ.filter (fun k : Fin n ↦ k.1 < (conjPart lam).parts j) := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have hsub : Finset.Iic k ⊆ Finset.univ.filter (fun r : Fin n ↦ j.1 < lam.parts r) := by
        intro r hr
        simp only [Finset.mem_Iic] at hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_of_lt_of_le hk (lam.antitone hr)
      have hcard := Finset.card_le_card hsub
      rw [Fin.card_Iic] at hcard
      exact hcard
    · simp only [conjPart]
      set c := (Finset.univ.filter (fun r : Fin n ↦ j.1 < lam.parts r)).card
      have hinj : ∀ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < c), k.1 ∈ Finset.range c := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hk ⊢
        exact hk
      calc
        (Finset.univ.filter (fun k : Fin n ↦ k.1 < c)).card
          ≤ (Finset.range c).card := Finset.card_le_card_of_injOn Fin.val hinj (by
            intro a _ b _ hab
            exact Fin.ext hab)
        _ = c := Finset.card_range c
  have hmem := Finset.ext_iff.mp hset i
  simpa using hmem

/-- Involution property $(\lambda')' = \lambda$. -/
@[simp, grind =]
theorem conjPart_conjPart {n m : ℕ} (lam : RectPartition n m) :
    conjPart (conjPart lam) = lam := by
  ext i
  have hset : Finset.univ.filter (fun j : Fin m ↦ i.1 < (conjPart lam).parts j) =
      Finset.univ.filter (fun j : Fin m ↦ j.1 < lam.parts i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (lt_parts_iff_lt_conjPart lam i j).symm
  change (Finset.univ.filter (fun j : Fin m ↦ i.1 < (conjPart lam).parts j)).card = lam.parts i
  rw [hset]
  have hinj : ∀ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < lam.parts i),
      j.1 ∈ Finset.range (lam.parts i) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
    exact hj
  calc
    (Finset.univ.filter (fun j : Fin m ↦ j.1 < lam.parts i)).card
      = (Finset.range (lam.parts i)).card :=
        Finset.card_bij (fun j _ ↦ j.1) hinj (fun _ _ _ _ h ↦ Fin.ext h)
          (fun c hc ↦
            let hc' : c < lam.parts i := Finset.mem_range.mp hc
            ⟨⟨c, lt_of_lt_of_le hc' (lam.le_cols i)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩, rfl⟩)
    _ = lam.parts i := Finset.card_range _

@[simp, grind =]
theorem conjPart_empty (n m : ℕ) : (empty n m).conjPart = empty m n := by
  ext j
  simp [conjPart, empty]

@[simp, grind =]
theorem conjPart_full (n m : ℕ) : (full n m).conjPart = full m n := by
  ext j
  simp [conjPart, full]

/-- Box `(i, j)` in the $n \times m$ rectangle belongs to `lam` iff `j.1 < lam.parts i.rev`
(where `i : Fin n` reverses the descending part index and `j : Fin m` is the column index). -/
def hasBox {n m : ℕ} (lam : RectPartition n m) (i : Fin n) (j : Fin m) : Prop :=
  j.1 < lam.parts i.rev

/-- Dual characterization of box membership: `(i, j) ∈ λ` iff `n - 1 - i < λ'_j`. -/
theorem hasBox_iff_conjPart {n m : ℕ} (lam : RectPartition n m) (i : Fin n) (j : Fin m) :
    lam.hasBox i j ↔ i.rev.1 < (conjPart lam).parts j :=
  lt_parts_iff_lt_conjPart lam i.rev j

/-- Inner corner predicate at `(i, j)` for `lam`: `lam.parts i.rev = j.1 + 1` and
`(conjPart lam).parts j = n - i.1` (corresponding in `1`-based indexing to
$\lambda_{n+1-i} = j$ and $\lambda'_j = n + 1 - i$). -/
def IsInnerCorner {n m : ℕ} (lam : RectPartition n m) (i : Fin n) (j : Fin m) : Prop :=
  lam.parts i.rev = j.1 + 1 ∧ (conjPart lam).parts j = n - i.1

instance {n m : ℕ} (lam : RectPartition n m) (i : Fin n) (j : Fin m) :
    Decidable (lam.IsInnerCorner i j) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Outer corner predicate at `(i, j)` for `lam`: `lam.parts i.rev = j.1` and
`(conjPart lam).parts j = n - 1 - i.1` (corresponding in `1`-based indexing to
$\lambda_{n+1-i} = j - 1$ and $\lambda'_j = n - i$). -/
def IsOuterCorner {n m : ℕ} (lam : RectPartition n m) (i : Fin n) (j : Fin m) : Prop :=
  lam.parts i.rev = j.1 ∧ (conjPart lam).parts j = n - 1 - i.1

instance {n m : ℕ} (lam : RectPartition n m) (i : Fin n) (j : Fin m) :
    Decidable (lam.IsOuterCorner i j) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- `IsInnerCorner lam i j` holds iff `(i, j)` is a box of `lam` whose removal leaves a valid
partition in `RectPartition n m`. -/
theorem isInnerCorner_iff_box_and_valid {n m : ℕ} (lam : RectPartition n m)
    (i : Fin n) (j : Fin m) :
    lam.IsInnerCorner i j ↔
      lam.hasBox i j ∧ ∃ lam' : RectPartition n m,
        ∀ r c, lam'.hasBox r c ↔ lam.hasBox r c ∧ ¬ (r = i ∧ c = j) := by
  constructor
  · rintro ⟨hrow, hcol⟩
    refine ⟨?_, ?_⟩
    · simp [hasBox, hrow]
    · let lam' : RectPartition n m :=
        { parts := fun k ↦ if k = i.rev then lam.parts i.rev - 1 else lam.parts k
          antitone := by
            intro k₁ k₂ hk
            by_cases h₁ : k₁ = i.rev <;> by_cases h₂ : k₂ = i.rev
            · simp [h₁, h₂]
            · subst h₁
              simp only [↓reduceIte, h₂]
              have hlt : i.rev.1 < k₂.1 := lt_of_le_of_ne hk (Fin.val_ne_of_ne (Ne.symm h₂))
              have hnot_mem : ¬ k₂.1 < (conjPart lam).parts j := by
                rw [Fin.val_rev] at hlt
                rw [hcol]
                omega
              have hnot_box : ¬ j.1 < lam.parts k₂ :=
                mt (lt_parts_iff_lt_conjPart lam k₂ j).mp hnot_mem
              omega
            · subst h₂
              simp only [h₁, ↓reduceIte]
              exact le_trans (Nat.sub_le (lam.parts i.rev) 1) (lam.antitone hk)
            · simp only [h₁, h₂, ↓reduceIte]
              exact lam.antitone hk
          le_cols := by
            intro k
            split_ifs
            · exact le_trans (Nat.sub_le _ _) (lam.le_cols _)
            · exact lam.le_cols k }
      refine ⟨lam', fun r c ↦ ?_⟩
      simp only [hasBox, lam']
      by_cases hr : r = i
      · subst hr
        simp only [↓reduceIte, true_and]
        omega
      · have hrev : r.rev ≠ i.rev := fun h ↦ hr (Fin.rev_inj.mp h)
        simp [hrev, hr]
  · rintro ⟨hbox, lam', hlam'⟩
    have hrow_ge : j.1 + 1 ≤ lam.parts i.rev := hbox
    have hrow_le : lam.parts i.rev ≤ j.1 + 1 := by
      by_contra hgt
      push Not at hgt
      let j₁ : Fin m := ⟨j.1 + 1, lt_of_lt_of_le hgt (lam.le_cols i.rev)⟩
      have hbox1 : lam'.hasBox i j₁ := (hlam' i j₁).mpr ⟨hgt, by
        intro h
        have := congrArg Fin.val h.2
        simp [j₁] at this⟩
      have hnot0 : ¬ lam'.hasBox i j := by
        rw [hlam']
        simp
      simp only [hasBox, j₁] at hbox1 hnot0
      omega
    have hcol_ge : n - i.1 ≤ (conjPart lam).parts j := by
      have hlt := (lt_parts_iff_lt_conjPart lam i.rev j).mp hbox
      rw [Fin.val_rev] at hlt
      omega
    have hcol_le : (conjPart lam).parts j ≤ n - i.1 := by
      by_contra hgt
      push Not at hgt
      have hi_pos : 0 < i.1 := by
        have hle := (conjPart lam).le_cols j
        omega
      let i₁ : Fin n := ⟨i.1 - 1, by omega⟩
      have hlt1 : i₁.rev.1 < (conjPart lam).parts j := by
        simp only [i₁, Fin.val_rev]
        omega
      have hbox1 : lam.hasBox i₁ j := (lt_parts_iff_lt_conjPart lam i₁.rev j).mpr hlt1
      have hbox1' : lam'.hasBox i₁ j := (hlam' i₁ j).mpr ⟨hbox1, by
        intro h
        have := congrArg Fin.val h.1
        simp [i₁] at this
        omega⟩
      have hnot0 : ¬ lam'.hasBox i j := by
        rw [hlam']
        simp
      have hle_rev : i.rev ≤ i₁.rev := by
        simp only [Fin.le_def, Fin.val_rev, i₁]
        omega
      have hanti := lam'.antitone hle_rev
      simp only [hasBox] at hbox1' hnot0
      omega
    exact ⟨Nat.le_antisymm hrow_le hrow_ge, Nat.le_antisymm hcol_le hcol_ge⟩

/-- `IsOuterCorner lam i j` holds iff `(i, j)` is outside `lam` and its addition creates a valid
partition in `RectPartition n m`. -/
theorem isOuterCorner_iff_not_box_and_valid {n m : ℕ} (lam : RectPartition n m)
    (i : Fin n) (j : Fin m) :
    lam.IsOuterCorner i j ↔
      ¬ lam.hasBox i j ∧ ∃ lam' : RectPartition n m,
        ∀ r c, lam'.hasBox r c ↔ lam.hasBox r c ∨ (r = i ∧ c = j) := by
  constructor
  · rintro ⟨hrow, hcol⟩
    refine ⟨?_, ?_⟩
    · simp [hasBox, hrow]
    · let lam' : RectPartition n m :=
        { parts := fun k ↦ if k = i.rev then lam.parts i.rev + 1 else lam.parts k
          antitone := by
            intro k₁ k₂ hk
            by_cases h₁ : k₁ = i.rev <;> by_cases h₂ : k₂ = i.rev
            · simp [h₁, h₂]
            · subst h₁
              simp only [↓reduceIte, h₂]
              exact le_trans (lam.antitone hk) (Nat.le_succ (lam.parts i.rev))
            · subst h₂
              simp only [h₁, ↓reduceIte]
              have hlt : k₁.1 < i.rev.1 := lt_of_le_of_ne hk (Fin.val_ne_of_ne h₁)
              have hcol_lt : k₁.1 < (conjPart lam).parts j := by
                rw [Fin.val_rev] at hlt
                rw [hcol]
                omega
              have hbox := (lt_parts_iff_lt_conjPart lam k₁ j).mpr hcol_lt
              omega
            · simp only [h₁, h₂, ↓reduceIte]
              exact lam.antitone hk
          le_cols := by
            intro k
            split_ifs
            · omega
            · exact lam.le_cols k }
      refine ⟨lam', fun r c ↦ ?_⟩
      simp only [hasBox, lam']
      by_cases hr : r = i
      · subst hr
        simp only [↓reduceIte, true_and]
        omega
      · have hrev : r.rev ≠ i.rev := fun h ↦ hr (Fin.rev_inj.mp h)
        simp [hrev, hr]
  · rintro ⟨hnot_box, lam', hlam'⟩
    have hrow_le : lam.parts i.rev ≤ j.1 := Nat.not_lt.mp hnot_box
    have hrow_ge : j.1 ≤ lam.parts i.rev := by
      by_contra hlt
      push Not at hlt
      let j₀ : Fin m := ⟨j.1 - 1, by omega⟩
      have hbox0' : lam'.hasBox i j₀ := by
        have hbox' : lam'.hasBox i j := (hlam' i j).mpr (Or.inr ⟨rfl, rfl⟩)
        simp only [hasBox, j₀] at hbox' ⊢
        omega
      rcases (hlam' i j₀).mp hbox0' with hbox0 | ⟨_, hjj₀⟩
      · simp only [hasBox, j₀] at hbox0
        omega
      · have := congrArg Fin.val hjj₀
        simp [j₀] at this
        omega
    have hcol_le : (conjPart lam).parts j ≤ n - 1 - i.1 := by
      have hnot_lt : ¬ i.rev.1 < (conjPart lam).parts j :=
        mt (lt_parts_iff_lt_conjPart lam i.rev j).mpr hnot_box
      rw [Fin.val_rev] at hnot_lt
      omega
    have hcol_ge : n - 1 - i.1 ≤ (conjPart lam).parts j := by
      by_contra hlt
      push Not at hlt
      let i₀ : Fin n := ⟨i.1 + 1, by omega⟩
      have hbox0' : lam'.hasBox i₀ j := by
        have hbox' : lam'.hasBox i j := (hlam' i j).mpr (Or.inr ⟨rfl, rfl⟩)
        have hle_rev : i₀.rev ≤ i.rev := by
          simp only [Fin.le_def, Fin.val_rev, i₀]
          omega
        exact lt_of_lt_of_le hbox' (lam'.antitone hle_rev)
      rcases (hlam' i₀ j).mp hbox0' with hbox0 | ⟨hii₀, _⟩
      · have hlt0 := (lt_parts_iff_lt_conjPart lam i₀.rev j).mp hbox0
        simp only [i₀, Fin.val_rev] at hlt0
        omega
      · have := congrArg Fin.val hii₀
        simp [i₀] at this
    exact ⟨Nat.le_antisymm hrow_le hrow_ge, Nat.le_antisymm hcol_le hcol_ge⟩

/-- Remove the inner corner `(i, j)` from `lam` (decrementing `lam.parts i.rev` by `1`),
returning `lam` unchanged if `(i, j)` is not an inner corner. -/
def removeCorner {n m : ℕ} (lam : RectPartition n m) (i : Fin n) (j : Fin m) :
    RectPartition n m :=
  if h : lam.IsInnerCorner i j then
    { parts := Function.update lam.parts i.rev (lam.parts i.rev - 1)
      antitone := by
        intro k₁ k₂ hk
        by_cases h₁ : k₁ = i.rev <;> by_cases h₂ : k₂ = i.rev
        · simp [h₁, h₂]
        · subst h₁
          simp only [Function.update_self, Function.update_of_ne h₂]
          have hlt : i.rev.1 < k₂.1 := lt_of_le_of_ne hk (Fin.val_ne_of_ne (Ne.symm h₂))
          have hnot_mem : ¬ k₂.1 < (conjPart lam).parts j := by
            rw [Fin.val_rev] at hlt
            rw [h.2]
            omega
          have hnot_box : ¬ j.1 < lam.parts k₂ :=
            mt (lt_parts_iff_lt_conjPart lam k₂ j).mp hnot_mem
          have hrow := h.1
          omega
        · subst h₂
          simp only [Function.update_of_ne h₁, Function.update_self]
          exact le_trans (Nat.sub_le (lam.parts i.rev) 1) (lam.antitone hk)
        · simp only [Function.update_of_ne h₁, Function.update_of_ne h₂]
          exact lam.antitone hk
      le_cols := by
        intro k
        by_cases hk : k = i.rev
        · subst hk
          simp only [Function.update_self]
          exact le_trans (Nat.sub_le _ _) (lam.le_cols _)
        · simp only [Function.update_of_ne hk]
          exact lam.le_cols k }
  else lam

/-- Add the outer corner `(i, j)` to `lam` (incrementing `lam.parts i.rev` by `1`),
returning `lam` unchanged if `(i, j)` is not an outer corner. -/
def addCorner {n m : ℕ} (lam : RectPartition n m) (i : Fin n) (j : Fin m) :
    RectPartition n m :=
  if h : lam.IsOuterCorner i j then
    { parts := Function.update lam.parts i.rev (lam.parts i.rev + 1)
      antitone := by
        intro k₁ k₂ hk
        by_cases h₁ : k₁ = i.rev <;> by_cases h₂ : k₂ = i.rev
        · simp [h₁, h₂]
        · subst h₁
          simp only [Function.update_self, Function.update_of_ne h₂]
          exact le_trans (lam.antitone hk) (Nat.le_succ (lam.parts i.rev))
        · subst h₂
          simp only [Function.update_of_ne h₁, Function.update_self]
          have hlt : k₁.1 < i.rev.1 := lt_of_le_of_ne hk (Fin.val_ne_of_ne h₁)
          have hcol_lt : k₁.1 < (conjPart lam).parts j := by
            rw [Fin.val_rev] at hlt
            rw [h.2]
            omega
          have hbox := (lt_parts_iff_lt_conjPart lam k₁ j).mpr hcol_lt
          have hrow := h.1
          omega
        · simp only [Function.update_of_ne h₁, Function.update_of_ne h₂]
          exact lam.antitone hk
      le_cols := by
        intro k
        by_cases hk : k = i.rev
        · subst hk
          simp only [Function.update_self]
          have := h.1
          omega
        · simp only [Function.update_of_ne hk]
          exact lam.le_cols k }
  else lam

/-- Explicit part update formula for `removeCorner` at an inner corner. -/
theorem removeCorner_parts_of_isInnerCorner {n m : ℕ} {lam : RectPartition n m}
    {i : Fin n} {j : Fin m} (h : lam.IsInnerCorner i j) :
    (lam.removeCorner i j).parts = Function.update lam.parts i.rev (lam.parts i.rev - 1) := by
  simp only [removeCorner, h, ↓reduceDIte]

/-- Explicit part update formula for `addCorner` at an outer corner. -/
theorem addCorner_parts_of_isOuterCorner {n m : ℕ} {lam : RectPartition n m}
    {i : Fin n} {j : Fin m} (h : lam.IsOuterCorner i j) :
    (lam.addCorner i j).parts = Function.update lam.parts i.rev (lam.parts i.rev + 1) := by
  simp only [addCorner, h, ↓reduceDIte]

/-- Conjugate partition parts after adding an outer corner `(i, j)`. -/
theorem conjPart_addCorner_parts {n m : ℕ} {lam : RectPartition n m}
    {i : Fin n} {j : Fin m} (h : lam.IsOuterCorner i j) :
    (conjPart (lam.addCorner i j)).parts =
      Function.update (conjPart lam).parts j ((conjPart lam).parts j + 1) := by
  ext c
  have hparts := addCorner_parts_of_isOuterCorner h
  by_cases hc : c = j
  · subst hc
    simp only [Function.update_self, conjPart]
    have hset : Finset.univ.filter (fun r : Fin n ↦ c.1 < (lam.addCorner i c).parts r) =
        insert i.rev (Finset.univ.filter (fun r : Fin n ↦ c.1 < lam.parts r)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hparts]
      by_cases hr : r = i.rev
      · subst hr
        simp [h.1]
      · simp [hr]
    have hnotmem : i.rev ∉ Finset.univ.filter (fun r : Fin n ↦ c.1 < lam.parts r) := by
      simp [h.1]
    rw [hset, Finset.card_insert_of_notMem hnotmem]
  · simp only [Function.update_of_ne hc, conjPart]
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hparts]
    by_cases hr : r = i.rev
    · subst hr
      simp only [Function.update_self]
      have hrow := h.1
      omega
    · simp [hr]

/-- Conjugate partition parts after removing an inner corner `(i, j)`. -/
theorem conjPart_removeCorner_parts {n m : ℕ} {lam : RectPartition n m}
    {i : Fin n} {j : Fin m} (h : lam.IsInnerCorner i j) :
    (conjPart (lam.removeCorner i j)).parts =
      Function.update (conjPart lam).parts j ((conjPart lam).parts j - 1) := by
  ext c
  have hparts := removeCorner_parts_of_isInnerCorner h
  by_cases hc : c = j
  · subst hc
    simp only [Function.update_self, conjPart]
    have hset : Finset.univ.filter (fun r : Fin n ↦ c.1 < (lam.removeCorner i c).parts r) =
        (Finset.univ.filter (fun r : Fin n ↦ c.1 < lam.parts r)).erase i.rev := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hparts]
      by_cases hr : r = i.rev
      · subst hr
        simp [h.1]
      · simp [hr]
    have hmem : i.rev ∈ Finset.univ.filter (fun r : Fin n ↦ c.1 < lam.parts r) := by
      simp [h.1]
    rw [hset, Finset.card_erase_of_mem hmem]
  · simp only [Function.update_of_ne hc, conjPart]
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hparts]
    by_cases hr : r = i.rev
    · subst hr
      simp only [Function.update_self]
      have hrow := h.1
      omega
    · simp [hr]

/-- Adding an outer corner `(i, j)` turns `(i, j)` into an inner corner. -/
theorem addCorner_isInnerCorner {n m : ℕ} {lam : RectPartition n m}
    {i : Fin n} {j : Fin m} (h : lam.IsOuterCorner i j) :
    (lam.addCorner i j).IsInnerCorner i j := by
  refine ⟨?_, ?_⟩
  · rw [addCorner_parts_of_isOuterCorner h, Function.update_self, h.1]
  · rw [conjPart_addCorner_parts h, Function.update_self, h.2]
    omega

/-- Removing an inner corner `(i, j)` turns `(i, j)` into an outer corner. -/
theorem removeCorner_isOuterCorner {n m : ℕ} {lam : RectPartition n m}
    {i : Fin n} {j : Fin m} (h : lam.IsInnerCorner i j) :
    (lam.removeCorner i j).IsOuterCorner i j := by
  refine ⟨?_, ?_⟩
  · rw [removeCorner_parts_of_isInnerCorner h, Function.update_self, h.1]
    omega
  · rw [conjPart_removeCorner_parts h, Function.update_self, h.2]
    omega

/-- Mutual inverse property `removeCorner (addCorner lam i j) i j = lam` at an outer corner. -/
theorem removeCorner_addCorner {n m : ℕ} {lam : RectPartition n m}
    {i : Fin n} {j : Fin m} (h : lam.IsOuterCorner i j) :
    (lam.addCorner i j).removeCorner i j = lam := by
  ext k
  rw [removeCorner_parts_of_isInnerCorner (addCorner_isInnerCorner h),
    addCorner_parts_of_isOuterCorner h]
  by_cases hk : k = i.rev
  · subst hk
    simp
  · simp [hk]

/-- Mutual inverse property `addCorner (removeCorner lam i j) i j = lam` at an inner corner. -/
theorem addCorner_removeCorner {n m : ℕ} {lam : RectPartition n m}
    {i : Fin n} {j : Fin m} (h : lam.IsInnerCorner i j) :
    (lam.removeCorner i j).addCorner i j = lam := by
  ext k
  rw [addCorner_parts_of_isOuterCorner (removeCorner_isOuterCorner h),
    removeCorner_parts_of_isInnerCorner h]
  by_cases hk : k = i.rev
  · subst hk
    have hrow := h.1
    simp [hrow]
  · simp [hk]

/-- Adding an outer corner increases the number of boxes by `1`. -/
theorem card_addCorner {n m : ℕ} {lam : RectPartition n m}
    {i : Fin n} {j : Fin m} (h : lam.IsOuterCorner i j) :
    (lam.addCorner i j).card = lam.card + 1 := by
  simp only [card, addCorner_parts_of_isOuterCorner h]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.rev),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i.rev)]
  simp only [Function.update_self]
  have hsum :
      ∑ k ∈ Finset.univ.erase i.rev, Function.update lam.parts i.rev (lam.parts i.rev + 1) k =
      ∑ k ∈ Finset.univ.erase i.rev, lam.parts k := by
    apply Finset.sum_congr rfl
    intro k hk
    exact Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
  rw [hsum]
  omega

/-- Removing an inner corner decreases the number of boxes by `1`. -/
theorem card_removeCorner {n m : ℕ} {lam : RectPartition n m}
    {i : Fin n} {j : Fin m} (h : lam.IsInnerCorner i j) :
    (lam.removeCorner i j).card + 1 = lam.card := by
  have h1 := card_addCorner (removeCorner_isOuterCorner h)
  rw [addCorner_removeCorner h] at h1
  omega

end RectPartition

/-- Domain subset $X_r \subseteq \mathrm{RectPartition}\; n\; m$ of partitions having
`(r.row, r.col)` as an outer corner (when `r.isPos = true`) or inner corner (when
`r.isPos = false`). -/
def cornerDomain {n m : ℕ} (r : IsoRoot n m) : Set (RectPartition n m) :=
  if r.isPos then { lam | lam.IsOuterCorner r.row r.col }
  else { lam | lam.IsInnerCorner r.row r.col }

/-- Corner addition/removal step on `RectPartition n m`: adds `(r.row, r.col)` when
`r.isPos = true` and removes `(r.row, r.col)` when `r.isPos = false`. -/
def cornerStep {n m : ℕ} (r : IsoRoot n m) (lam : RectPartition n m) : RectPartition n m :=
  if r.isPos then lam.addCorner r.row r.col else lam.removeCorner r.row r.col

theorem cornerStep_mem {n m : ℕ} {r : IsoRoot n m} {lam : RectPartition n m}
    (h : lam ∈ cornerDomain r) :
    cornerStep r lam ∈ cornerDomain r.negate := by
  rcases r with ⟨b, i, j⟩
  cases b <;> simp only [cornerDomain, cornerStep, IsoRoot.negate_def, Bool.not_true,
    Bool.not_false, ↓reduceIte, Bool.false_eq_true, Set.mem_ofPred_eq] at h ⊢
  · exact RectPartition.removeCorner_isOuterCorner h
  · exact RectPartition.addCorner_isInnerCorner h

theorem cornerStep_negate_self {n m : ℕ} {r : IsoRoot n m} {lam : RectPartition n m}
    (h : lam ∈ cornerDomain r) :
    cornerStep r.negate (cornerStep r lam) = lam := by
  rcases r with ⟨b, i, j⟩
  cases b <;> simp only [cornerDomain, cornerStep, IsoRoot.negate_def, Bool.not_true,
    Bool.not_false, ↓reduceIte, Bool.false_eq_true, Set.mem_ofPred_eq] at h ⊢
  · exact RectPartition.addCorner_removeCorner h
  · exact RectPartition.removeCorner_addCorner h

/-- Action of the isotropic Weyl groupoid `IsoRoot n m` on `RectPartition n m` by adding and
removing corners on the domains `cornerDomain r`. -/
def youngAction (n m : ℕ) : SymmGroupoidAction (IsoRoot n m) (RectPartition n m) where
  obj r := ⟨cornerDomain r⟩
  map {r s} f :=
    { toEquiv :=
        { toFun := fun x ↦
            ⟨if f.1 then cornerStep r x.1 else x.1, by
              rcases f with ⟨b, rfl⟩
              cases b
              · exact x.2
              · exact cornerStep_mem x.2⟩
          invFun := fun y ↦
            ⟨if f.1 then cornerStep s y.1 else y.1, by
              rcases f with ⟨b, rfl⟩
              cases b
              · exact y.2
              · simpa [IsoRoot.negate_negate] using cornerStep_mem y.2⟩
          left_inv := fun x ↦ by
            apply Subtype.ext
            rcases f with ⟨b, rfl⟩
            cases b
            · rfl
            · exact cornerStep_negate_self x.2
          right_inv := fun y ↦ by
            apply Subtype.ext
            rcases f with ⟨b, rfl⟩
            cases b
            · rfl
            · have hy : y.1 ∈ cornerDomain r.negate := y.2
              simpa [IsoRoot.negate_negate] using cornerStep_negate_self hy } }
  map_id r := by
    apply symmHom_ext
    intro x
    apply Subtype.ext
    rw [symmHomApply_id, symmHomApply_def]
    rfl
  map_comp {r s t} f g := by
    apply symmHom_ext
    intro x
    apply Subtype.ext
    rw [symmHomApply_comp]
    rcases f with ⟨b₁, rfl⟩
    rcases g with ⟨b₂, rfl⟩
    cases b₁ <;> cases b₂
    · simp only [symmHomApply_mk, Equiv.coe_fn_mk]; rfl
    · simp only [symmHomApply_mk, Equiv.coe_fn_mk]; rfl
    · simp only [symmHomApply_mk, Equiv.coe_fn_mk]; rfl
    · simp only [symmHomApply_mk, Equiv.coe_fn_mk]
      change (if (true ^^ true) = true then cornerStep r x.1 else x.1) =
        cornerStep r.negate (cornerStep r x.1)
      simp [cornerStep_negate_self x.2]

end Partitions

section RowColAndPseudoCorners

namespace RectPartition

/-- Row-full predicate on `RectPartition n m` (requiring `0 < n`), asserting that the first part
equals `m`: `lam.parts ⟨0, hn⟩ = m`. -/
def IsRowFull {n m : ℕ} (hn : 0 < n) (lam : RectPartition n m) : Prop :=
  lam.parts ⟨0, hn⟩ = m

/-- Row-empty predicate on `RectPartition n m` (requiring `0 < n`), asserting that the last part
equals `0`: `lam.parts ⟨n - 1, _⟩ = 0`. -/
def IsRowEmpty {n m : ℕ} (hn : 0 < n) (lam : RectPartition n m) : Prop :=
  lam.parts ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0

@[simp]
theorem isRowEmpty_iff_parts {n m : ℕ} (hn : 0 < n) (lam : RectPartition n m) :
    lam.IsRowEmpty hn ↔ lam.parts ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0 :=
  Iff.rfl

/-- Column-full predicate on `RectPartition n m` (requiring `0 < m`), asserting that the first
conjugate part equals `n`: `(conjPart lam).parts ⟨0, hm⟩ = n`. -/
def IsColFull {n m : ℕ} (hm : 0 < m) (lam : RectPartition n m) : Prop :=
  (conjPart lam).parts ⟨0, hm⟩ = n

/-- Column-empty predicate on `RectPartition n m` (requiring `0 < m`), asserting that the last
conjugate part equals `0`: `(conjPart lam).parts ⟨m - 1, _⟩ = 0`. -/
def IsColEmpty {n m : ℕ} (hm : 0 < m) (lam : RectPartition n m) : Prop :=
  (conjPart lam).parts ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = 0

/-- Column-full is equivalent to $\lambda_n \ge 1$. -/
theorem isColFull_iff_last_pos {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (lam : RectPartition n m) :
    lam.IsColFull hm ↔ 1 ≤ lam.parts ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hlt := lt_parts_iff_lt_conjPart lam last ⟨0, hm⟩
  constructor
  · intro hfull
    have h1 : last.1 < (conjPart lam).parts ⟨0, hm⟩ := by
      rw [hfull]
      exact last.2
    exact hlt.mpr h1
  · intro hpos
    dsimp only [IsColFull]
    have h1 : last.1 < (conjPart lam).parts ⟨0, hm⟩ := hlt.mp hpos
    have hle := (conjPart lam).le_cols ⟨0, hm⟩
    change n - 1 < (conjPart lam).parts ⟨0, hm⟩ at h1
    omega

/-- Column-empty is equivalent to $\lambda_1 < m$. -/
theorem isColEmpty_iff_first_lt {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (lam : RectPartition n m) :
    lam.IsColEmpty hm ↔ lam.parts ⟨0, hn⟩ < m := by
  let lastCol : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  have hlt := lt_parts_iff_lt_conjPart lam ⟨0, hn⟩ lastCol
  constructor
  · intro hempty
    by_contra hge
    push Not at hge
    have h1 : lastCol.1 < lam.parts ⟨0, hn⟩ := by
      simp only [lastCol]
      omega
    have h2 := hlt.mp h1
    rw [hempty] at h2
    exact Nat.not_lt_zero _ h2
  · intro hfirst
    have hnot : ¬ lastCol.1 < lam.parts ⟨0, hn⟩ := by
      simp only [lastCol]
      omega
    have hnot2 : ¬ 0 < (conjPart lam).parts lastCol := mt hlt.mpr hnot
    exact Nat.eq_zero_of_not_pos hnot2

/-- Row deletion on `RectPartition n m`: drops the first part `lam.parts 0`, shifts remaining
parts left (`k ↦ lam.parts (k + 1)`), and sets the last part to `0`. -/
def rowDel {n m : ℕ} (lam : RectPartition n m) : RectPartition n m where
  parts k := if hk : k.1 + 1 < n then lam.parts ⟨k.1 + 1, hk⟩ else 0
  antitone k₁ k₂ hk := by
    dsimp only
    split_ifs with h₁ h₂ h₂
    · exact lam.antitone (Nat.succ_le_succ hk)
    · have hk' : k₁.1 ≤ k₂.1 := hk
      omega
    · exact Nat.zero_le _
    · exact le_refl 0
  le_cols k := by
    split_ifs with hk
    · exact lam.le_cols _
    · exact Nat.zero_le m

@[simp]
theorem rowDel_parts {n m : ℕ} (lam : RectPartition n m) (k : Fin n) :
    lam.rowDel.parts k = if hk : k.1 + 1 < n then lam.parts ⟨k.1 + 1, hk⟩ else 0 :=
  rfl

/-- Row insertion on `RectPartition n m`: inserts a full part `m` at index `0` and shifts
existing parts right (`k + 1 ↦ lam.parts k`). -/
def rowIns {n m : ℕ} (lam : RectPartition n m) : RectPartition n m where
  parts k := if hk : k.1 = 0 then m else lam.parts ⟨k.1 - 1, by omega⟩
  antitone k₁ k₂ hk := by
    dsimp only
    split_ifs with h₁ h₂ h₂
    · exact le_refl m
    · have hk' : k₁.1 ≤ k₂.1 := hk
      omega
    · exact lam.le_cols _
    · exact lam.antitone (Nat.sub_le_sub_right hk 1)
  le_cols k := by
    split_ifs
    · exact le_refl m
    · exact lam.le_cols _

@[simp]
theorem rowIns_parts {n m : ℕ} (lam : RectPartition n m) (k : Fin n) :
    lam.rowIns.parts k = if k.1 = 0 then m else lam.parts ⟨k.1 - 1, by omega⟩ :=
  rfl

/-- Column deletion on `RectPartition n m`: decrements each part `lam.parts k` by `1`
(truncated at `0`). -/
def colDel {n m : ℕ} (lam : RectPartition n m) : RectPartition n m where
  parts k := lam.parts k - 1
  antitone _ _ hk := Nat.sub_le_sub_right (lam.antitone hk) 1
  le_cols k := le_trans (Nat.sub_le _ _) (lam.le_cols k)

@[simp]
theorem colDel_parts {n m : ℕ} (lam : RectPartition n m) (k : Fin n) :
    lam.colDel.parts k = lam.parts k - 1 :=
  rfl

/-- Column insertion on `RectPartition n m`: increments each part `lam.parts k` by `1`,
clamped at `m`. -/
def colIns {n m : ℕ} (lam : RectPartition n m) : RectPartition n m where
  parts k := min m (lam.parts k + 1)
  antitone _ _ hk := min_le_min_left m (Nat.add_le_add_right (lam.antitone hk) 1)
  le_cols _ := min_le_left m _

@[simp]
theorem colIns_parts {n m : ℕ} (lam : RectPartition n m) (k : Fin n) :
    lam.colIns.parts k = min m (lam.parts k + 1) :=
  rfl

theorem rowDel_isRowEmpty {n m : ℕ} (hn : 0 < n) (lam : RectPartition n m) :
    lam.rowDel.IsRowEmpty hn := by
  dsimp only [IsRowEmpty, rowDel]
  have hnot : ¬ (n - 1 + 1 < n) := by omega
  simp only [hnot, ↓reduceDIte]

theorem rowIns_isRowFull {n m : ℕ} (hn : 0 < n) (lam : RectPartition n m) :
    lam.rowIns.IsRowFull hn := by
  dsimp only [IsRowFull, rowIns]
  simp only [↓reduceDIte]

theorem rowIns_rowDel {n m : ℕ} (hn : 0 < n) {lam : RectPartition n m} (h : lam.IsRowFull hn) :
    lam.rowDel.rowIns = lam := by
  ext k
  by_cases hk : k.1 = 0
  · have hk0 : k = ⟨0, hn⟩ := Fin.ext hk
    subst hk0
    dsimp only [rowIns]
    simp only [↓reduceDIte]
    exact h.symm
  · dsimp only [rowIns, rowDel]
    simp only [hk, ↓reduceDIte, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk), k.2]

theorem rowDel_rowIns {n m : ℕ} (hn : 0 < n) {lam : RectPartition n m} (h : lam.IsRowEmpty hn) :
    lam.rowIns.rowDel = lam := by
  ext k
  by_cases hk : k.1 + 1 < n
  · dsimp only [rowDel, rowIns]
    have hne : k.1 + 1 ≠ 0 := by omega
    simp only [hk, hne, ↓reduceDIte, Nat.add_sub_cancel]
  · have hklast : k = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
      ext
      have hk2 := k.2
      dsimp only
      omega
    subst hklast
    dsimp only [rowDel]
    simp only [hk, ↓reduceDIte]
    exact h.symm

theorem card_rowDel {n m : ℕ} (hn : 0 < n) {lam : RectPartition n m} (h : lam.IsRowFull hn) :
    lam.rowDel.card + m = lam.card := by
  dsimp only [card, rowDel]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hn⟩)]
  have hfirst : lam.parts ⟨0, hn⟩ = m := h
  rw [hfirst, add_comm]
  congr 1
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
  have hlast : (if hk : last.1 + 1 < n then lam.parts ⟨last.1 + 1, hk⟩ else 0) = 0 := by
    have hnot : ¬ last.1 + 1 < n := by
      simp only [last]
      omega
    simp [hnot]
  rw [hlast, zero_add]
  refine Finset.sum_nbij (fun k : Fin n ↦ ⟨(k.1 + 1) % n, Nat.mod_lt _ hn⟩) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, last] at hk
    have hlt : k.1 + 1 < n := by
      have : k.1 ≠ n - 1 := fun heq ↦ hk (Fin.ext heq)
      omega
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Nat.mod_eq_of_lt hlt]
    intro heq
    have := congrArg Fin.val heq
    simp at this
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true, last] at hk₁ hk₂
    have hlt₁ : k₁.1 + 1 < n := by
      have : k₁.1 ≠ n - 1 := fun heq ↦ hk₁ (Fin.ext heq)
      omega
    have hlt₂ : k₂.1 + 1 < n := by
      have : k₂.1 ≠ n - 1 := fun heq ↦ hk₂ (Fin.ext heq)
      omega
    have hval := congrArg Fin.val heq
    simp only [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hval
    exact Fin.ext (by omega)
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hr
    have hr0 : r.1 ≠ 0 := fun h0 ↦ hr (Fin.ext h0)
    refine ⟨⟨r.1 - 1, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true, last]
      intro heq
      have := congrArg Fin.val heq
      simp only at this
      omega
    · ext
      simp only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hr0), Nat.mod_eq_of_lt r.2]
  · intro k hk
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, last] at hk
    have hlt : k.1 + 1 < n := by
      have : k.1 ≠ n - 1 := fun heq ↦ hk (Fin.ext heq)
      omega
    simp [hlt, Nat.mod_eq_of_lt hlt]

theorem card_rowIns {n m : ℕ} (hn : 0 < n) {lam : RectPartition n m} (h : lam.IsRowEmpty hn) :
    lam.rowIns.card = lam.card + m := by
  have h1 := card_rowDel hn (rowIns_isRowFull hn lam)
  rw [rowDel_rowIns hn h] at h1
  exact h1.symm

theorem colDel_isColEmpty {n m : ℕ} (hm : 0 < m) (lam : RectPartition n m) :
    lam.colDel.IsColEmpty hm := by
  dsimp only [IsColEmpty, conjPart]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  simp only [colDel]
  have hle := lam.le_cols i
  omega

theorem colIns_isColFull {n m : ℕ} (hm : 0 < m) (lam : RectPartition n m) :
    lam.colIns.IsColFull hm := by
  dsimp only [IsColFull, conjPart]
  have huniv : Finset.univ.filter (fun i : Fin n ↦ 0 < lam.colIns.parts i) = Finset.univ := by
    ext i
    simp [colIns, hm]
  rw [huniv, Finset.card_univ, Fintype.card_fin]

theorem colIns_colDel {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {lam : RectPartition n m}
    (h : lam.IsColFull hm) :
    lam.colDel.colIns = lam := by
  have hlast : 1 ≤ lam.parts ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
    (isColFull_iff_last_pos hn hm lam).mp h
  ext k
  have hk_ge : 1 ≤ lam.parts k :=
    le_trans hlast (lam.antitone (Nat.le_sub_one_of_lt k.2))
  have hk_le : lam.parts k ≤ m := lam.le_cols k
  simp only [colIns, colDel]
  omega

theorem colDel_colIns {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {lam : RectPartition n m}
    (h : lam.IsColEmpty hm) :
    lam.colIns.colDel = lam := by
  have hfirst : lam.parts ⟨0, hn⟩ < m := (isColEmpty_iff_first_lt hn hm lam).mp h
  ext k
  have hk_lt : lam.parts k < m := lt_of_le_of_lt (lam.antitone (Nat.zero_le k.1)) hfirst
  simp only [colDel, colIns]
  omega

theorem card_colDel {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {lam : RectPartition n m}
    (h : lam.IsColFull hm) :
    lam.colDel.card + n = lam.card := by
  have hlast : 1 ≤ lam.parts ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
    (isColFull_iff_last_pos hn hm lam).mp h
  simp only [card, colDel]
  have hsub : ∀ k : Fin n, lam.parts k - 1 + 1 = lam.parts k := by
    intro k
    have hk_ge : 1 ≤ lam.parts k :=
      le_trans hlast (lam.antitone (Nat.le_sub_one_of_lt k.2))
    omega
  calc
    (∑ k : Fin n, (lam.parts k - 1)) + n
      = ∑ k : Fin n, (lam.parts k - 1 + 1) := by
          rw [Finset.sum_add_distrib]
          simp
    _ = ∑ k : Fin n, lam.parts k := Finset.sum_congr rfl (fun k _ ↦ hsub k)

theorem card_colIns {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {lam : RectPartition n m}
    (h : lam.IsColEmpty hm) :
    lam.colIns.card = lam.card + n := by
  have h1 := card_colDel hn hm (colIns_isColFull hm lam)
  rw [colDel_colIns hn hm h] at h1
  exact h1.symm

/-- Conjugate partition parts after `rowDel` on a row-full partition. -/
theorem conjPart_rowDel_parts {n m : ℕ} (hn : 0 < n) {lam : RectPartition n m}
    (h : lam.IsRowFull hn) (j : Fin m) :
    (conjPart lam.rowDel).parts j = (conjPart lam).parts j - 1 := by
  dsimp only [conjPart]
  let first : Fin n := ⟨0, hn⟩
  have hmem : first ∈ Finset.univ.filter (fun i : Fin n ↦ j.1 < lam.parts i) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, first]
    rw [h]
    exact j.2
  rw [← Finset.card_erase_of_mem hmem]
  refine Finset.card_nbij (fun k : Fin n ↦ ⟨(k.1 + 1) % n, Nat.mod_lt _ hn⟩) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    dsimp only [rowDel] at hk
    split_ifs at hk with hlt
    · simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        first, Nat.mod_eq_of_lt hlt]
      exact ⟨fun heq ↦ by have := congrArg Fin.val heq; simp at this, hk⟩
    · exact absurd hk (Nat.not_lt_zero _)
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    dsimp only [rowDel] at hk₁ hk₂
    split_ifs at hk₁ with hlt₁ <;> try exact absurd hk₁ (Nat.not_lt_zero _)
    split_ifs at hk₂ with hlt₂ <;> try exact absurd hk₂ (Nat.not_lt_zero _)
    have hval := congrArg Fin.val heq
    simp only [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hval
    exact Fin.ext (by omega)
  · intro r hr
    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter] at hr
    have hr0 : r.1 ≠ 0 := fun h0 ↦ hr.1 (Fin.ext h0)
    refine ⟨⟨r.1 - 1, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [rowDel]
      simp only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hr0), r.2, ↓reduceDIte, hr.2.2]
    · ext
      simp only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hr0), Nat.mod_eq_of_lt r.2]

/-- Conjugate partition parts after `colDel`. -/
theorem conjPart_colDel_parts {n m : ℕ} (hm : 0 < m) {lam : RectPartition n m}
    (j : Fin m) :
    (conjPart lam.colDel).parts j =
      if hj : j.1 + 1 < m then (conjPart lam).parts ⟨j.1 + 1, hj⟩ else 0 := by
  dsimp only [conjPart]
  split_ifs with hj
  · refine Finset.card_nbij id ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, id_eq] at hi ⊢
      change j.1 < lam.parts i - 1 at hi
      omega
    · intro _ _ _ _ h
      exact h
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨i, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      change j.1 < lam.parts i - 1
      omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    simp only [colDel]
    have hle := lam.le_cols i
    omega

/-- The hook partition $(m, 1^{n-1})$ in `RectPartition n m` (with `parts 0 = m` and
`parts k = 1` for `k > 0`, assuming `0 < m`). -/
def hookPartition (n m : ℕ) (hm : 0 < m) : RectPartition n m where
  parts k := if k.1 = 0 then m else 1
  antitone k₁ k₂ hk := by
    have hk' : k₁.1 ≤ k₂.1 := hk
    dsimp only
    split_ifs with h₁ h₂ h₂
    · exact le_refl m
    · omega
    · exact hm
    · exact le_refl 1
  le_cols k := by
    split_ifs
    · exact le_refl m
    · exact hm

/-- Containment of `hookPartition n m hm` in `lam`:
`(hookPartition n m hm).parts k ≤ lam.parts k` for all `k : Fin n`. -/
def ContainsHook {n m : ℕ} (hm : 0 < m) (lam : RectPartition n m) : Prop :=
  ∀ k : Fin n, (hookPartition n m hm).parts k ≤ lam.parts k

theorem containsHook_iff {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (lam : RectPartition n m) :
    lam.ContainsHook hm ↔ lam.IsRowFull hn ∧ lam.IsColFull hm := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 : m ≤ lam.parts ⟨0, hn⟩ := h ⟨0, hn⟩
      have hle := lam.le_cols ⟨0, hn⟩
      exact Nat.le_antisymm hle h0
    · rw [isColFull_iff_last_pos hn hm]
      have hlast : (if n - 1 = 0 then m else 1) ≤
          lam.parts ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
        h ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      split_ifs at hlast with h0
      · omega
      · exact hlast
  · rintro ⟨hrow, hcol⟩ k
    change (if k.1 = 0 then m else 1) ≤ lam.parts k
    by_cases hk : k.1 = 0
    · simp only [hk, ↓reduceIte]
      have hk0 : k = ⟨0, hn⟩ := Fin.ext hk
      rw [hk0, hrow]
    · simp only [hk, ↓reduceIte]
      have hlast := (isColFull_iff_last_pos hn hm lam).mp hcol
      exact le_trans hlast (lam.antitone (Nat.le_sub_one_of_lt k.2))

/-- Reduced partition predicate on `RectPartition n m` (requiring `0 < n` and `0 < m`), asserting
that `lam` is both row-empty (`lam.parts ⟨n - 1, _⟩ = 0`) and column-empty
(`(conjPart lam).parts ⟨m - 1, _⟩ = 0`). -/
def IsReduced {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (lam : RectPartition n m) : Prop :=
  lam.IsRowEmpty hn ∧ lam.IsColEmpty hm

/-- If `0 < n`, `0 < m`, and `lam` contains `hookPartition n m hm`, then `(n - 1, 0)` is not an
outer corner of `lam`, whereas `(0, 0)` is an outer corner of `lam.rowDel` and `(n - 1, m - 1)`
is an outer corner of `lam.colDel`. -/
theorem outerPseudoCorner_rot {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {lam : RectPartition n m}
    (hhook : lam.ContainsHook hm) :
    ¬ lam.IsOuterCorner ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ⟨0, hm⟩ ∧
      lam.rowDel.IsOuterCorner ⟨0, hn⟩ ⟨0, hm⟩ ∧
      lam.colDel.IsOuterCorner ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
        ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
  obtain ⟨hrow, hcol⟩ := (containsHook_iff hn hm lam).mp hhook
  have hrev_last : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n).rev = ⟨0, hn⟩ := by
    ext
    dsimp [Fin.rev]
    omega
  have hrev_first : (⟨0, hn⟩ : Fin n).rev = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
    ext
    dsimp [Fin.rev]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h1, _⟩
    rw [hrev_last, hrow] at h1
    dsimp only at h1
    omega
  · refine ⟨?_, ?_⟩
    · rw [hrev_first]
      exact rowDel_isRowEmpty hn lam
    · rw [conjPart_rowDel_parts hn hrow ⟨0, hm⟩, hcol]
      simp
  · refine ⟨?_, ?_⟩
    · rw [hrev_last]
      dsimp only [colDel]
      rw [hrow]
    · rw [conjPart_colDel_parts hm ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩]
      have hnot : ¬ (m - 1 + 1 < m) := by omega
      simp [hnot]

/-- If `0 < n`, `0 < m`, and `lam` is reduced (`lam.IsReduced hn hm`), then `(0, m - 1)` is not
an inner corner of `lam`, whereas `(n - 1, m - 1)` is an inner corner of `lam.rowIns` and
`(0, 0)` is an inner corner of `lam.colIns`. -/
theorem innerPseudoCorner_rot {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {lam : RectPartition n m}
    (hred : lam.IsReduced hn hm) :
    ¬ lam.IsInnerCorner ⟨0, hn⟩ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ∧
      lam.rowIns.IsInnerCorner ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
        ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ∧
      lam.colIns.IsInnerCorner ⟨0, hn⟩ ⟨0, hm⟩ := by
  obtain ⟨hrow, hcol⟩ := hred
  have hrev_last : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n).rev = ⟨0, hn⟩ := by
    ext
    dsimp [Fin.rev]
    omega
  have hrev_first : (⟨0, hn⟩ : Fin n).rev = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
    ext
    dsimp [Fin.rev]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h1, _⟩
    rw [hrev_first, hrow] at h1
    omega
  · refine ⟨?_, ?_⟩
    · rw [hrev_last, rowIns_isRowFull hn lam]
      dsimp only
      omega
    · have h1 := conjPart_rowDel_parts hn (rowIns_isRowFull hn lam)
        ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
      rw [rowDel_rowIns hn hrow, hcol] at h1
      have hle := (conjPart lam.rowIns).le_cols ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
      have hlt : 0 < (conjPart lam.rowIns).parts ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
        have hbox := lt_parts_iff_lt_conjPart lam.rowIns ⟨0, hn⟩
          ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
        apply hbox.mp
        rw [rowIns_isRowFull hn lam]
        dsimp only
        omega
      dsimp only at hle ⊢
      omega
  · refine ⟨?_, ?_⟩
    · rw [hrev_first]
      dsimp only [colIns]
      rw [hrow]
      omega
    · rw [colIns_isColFull hm lam]
      simp

end RectPartition

end RowColAndPseudoCorners

section DefinitionalApi

namespace RectPartition

theorem empty_def (n m : ℕ) :
    empty n m =
      { parts := fun _ ↦ 0
        antitone := (empty n m).antitone
        le_cols := (empty n m).le_cols } := rfl

theorem full_def (n m : ℕ) :
    full n m =
      { parts := fun _ ↦ m
        antitone := (full n m).antitone
        le_cols := (full n m).le_cols } := rfl

theorem card_def {n m : ℕ} (lam : RectPartition n m) :
    lam.card = ∑ i : Fin n, lam.parts i := rfl

theorem conjPart_def {n m : ℕ} (lam : RectPartition n m) :
    lam.conjPart =
      { parts := fun j ↦ (Finset.univ.filter (fun i : Fin n ↦ j.1 < lam.parts i)).card
        antitone := (conjPart lam).antitone
        le_cols := (conjPart lam).le_cols } := rfl

theorem IsOuterCorner_def {n m : ℕ} (lam : RectPartition n m) (i : Fin n) (j : Fin m) :
    lam.IsOuterCorner i j = (lam.parts i.rev = j.1 ∧ (conjPart lam).parts j = n - 1 - i.1) := rfl

theorem IsRowFull_def {n m : ℕ} (hn : 0 < n) (lam : RectPartition n m) :
    lam.IsRowFull hn = (lam.parts ⟨0, hn⟩ = m) := rfl

theorem IsRowEmpty_def {n m : ℕ} (hn : 0 < n) (lam : RectPartition n m) :
    lam.IsRowEmpty hn = (lam.parts ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0) := rfl

theorem IsColFull_def {n m : ℕ} (hm : 0 < m) (lam : RectPartition n m) :
    lam.IsColFull hm = ((conjPart lam).parts ⟨0, hm⟩ = n) := rfl

theorem IsColEmpty_def {n m : ℕ} (hm : 0 < m) (lam : RectPartition n m) :
    lam.IsColEmpty hm = ((conjPart lam).parts ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = 0) := rfl

end RectPartition

theorem cornerDomain_def {n m : ℕ} (r : IsoRoot n m) :
    cornerDomain r =
      if r.isPos then { lam | lam.IsOuterCorner r.row r.col }
      else { lam | lam.IsInnerCorner r.row r.col } := rfl

theorem cornerStep_def {n m : ℕ} (r : IsoRoot n m) (lam : RectPartition n m) :
    cornerStep r lam =
      if r.isPos then lam.addCorner r.row r.col else lam.removeCorner r.row r.col := rfl

end DefinitionalApi

end Papers.arxiv_2412_16259
