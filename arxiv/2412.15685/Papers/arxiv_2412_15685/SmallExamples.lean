module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Anita Pasotti, "Shiftable
   Heffter spaces", arXiv:2412.15685, https://arxiv.org/abs/2412.15685v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15685.Defs
public import Papers.arxiv_2412_15685.PandiagonalMagic
public import Papers.arxiv_2412_15685.RecursiveConstruction

import Mathlib.Data.Fintype.Basic

/-!
# Concrete Shiftable Heffter Spaces and Margossian Magic Squares

Explicit small shiftable Heffter spaces of degree $3$, recursive $\star$-product examples, and
order-$4$ and order-$8$ Graeco-Latin and Margossian magic squares from Marco Buratti and Anita
Pasotti, *Shiftable Heffter Spaces* (`arXiv:2412.15685v1`), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_15685.ex20PointSet`, `Papers.arxiv_2412_15685.ex20Classes`,
  `Papers.arxiv_2412_15685.isShiftableHeffterSpace_ex20`: explicit shiftable $(20, 4; 3)$
  Heffter space on a half-set of $[-20, 20]$ with $15$ blocks of size $4$.
- `Papers.arxiv_2412_15685.ex24PointSet`, `Papers.arxiv_2412_15685.ex24Classes`,
  `Papers.arxiv_2412_15685.isShiftableHeffterSpace_ex24`: explicit shiftable $(24, 4; 3)$
  Heffter space on a half-set of $[-24, 24]$ with $18$ blocks of size $4$.
- `Papers.arxiv_2412_15685.ex40PointSet`, `Papers.arxiv_2412_15685.ex40Classes`,
  `Papers.arxiv_2412_15685.starBlock_ex20PointSet`,
  `Papers.arxiv_2412_15685.starClass_ex20Classes_trivial`,
  `Papers.arxiv_2412_15685.isShiftableHeffterSpace_ex40`: explicit shiftable $(40, 4; 3)$
  Heffter space obtained via the $\star_{20}$-product with the trivial $(2, 1; 3)$ space.
- `Papers.arxiv_2412_15685.k4FactorClasses`,
  `Papers.arxiv_2412_15685.isResolvableSpace_k4Factor`,
  `Papers.arxiv_2412_15685.ex80Classes`,
  `Papers.arxiv_2412_15685.starClass_ex20Classes_k4Factor`,
  `Papers.arxiv_2412_15685.isShiftableHeffterSpace_ex80`: one-factorization of $K_4$ on $[0, 3]$
  and explicit shiftable $(80, 8; 3)$ Heffter space obtained via the $\star_{20}$-product.
- `Papers.arxiv_2412_15685.exPair4`, `Papers.arxiv_2412_15685.exM4`,
  `Papers.arxiv_2412_15685.margossianPair_four`,
  `Papers.arxiv_2412_15685.margossianSquare_four`,
  `Papers.arxiv_2412_15685.isMargossianMagicSquare_exM4`: order-$4$ Graeco-Latin array and
  Margossian magic square $M(4)$.
- `Papers.arxiv_2412_15685.exPair8`, `Papers.arxiv_2412_15685.exM8`,
  `Papers.arxiv_2412_15685.margossianPair_eight`,
  `Papers.arxiv_2412_15685.margossianSquare_eight`,
  `Papers.arxiv_2412_15685.isMargossianMagicSquare_exM8`: order-$8$ Graeco-Latin array and
  Margossian magic square $M(8)$.

## Source correspondence

- `main.tex` (`arXiv:2412.15685v1`):
  - Lines 154–192 (Example 1.3): shiftable $(20, 4; 3)$ Heffter space (`ex20PointSet`,
    `ex20Class1`, `ex20Class2`, `ex20Class3`, `ex20Classes`, `isShiftableHeffterSpace_ex20`).
  - Lines 194–234 (Example 1.4): shiftable $(24, 4; 3)$ Heffter space (`ex24PointSet`,
    `ex24Class1`, `ex24Class2`, `ex24Class3`, `ex24Classes`, `isShiftableHeffterSpace_ex24`).
  - Lines 335–392 (Example 2.2): shiftable $(40, 4; 3)$ Heffter space (`ex40PointSet`,
    `ex40Class1`, `ex40Class2`, `ex40Class3`, `ex40Classes`, `starBlock_ex20PointSet`,
    `starClass_ex20Classes_trivial`, `isShiftableHeffterSpace_ex40`).
  - Lines 396–455 (Example 2.3): $K_4$ one-factorization and shiftable $(80, 8; 3)$ Heffter space
    (`k4FactorClasses`, `isResolvableSpace_k4Factor`, `ex80Class1`, `ex80Class2`, `ex80Class3`,
    `ex80Classes`, `starClass_ex20Classes_k4Factor`, `isShiftableHeffterSpace_ex80`).
  - Lines 521–536 (Example 3.3): order-$4$ Graeco-Latin and Margossian squares (`exPair4`, `exM4`,
    `margossianPair_four`, `margossianSquare_four`, `isMargossianMagicSquare_exM4`).
  - Lines 538–562 (Example 3.4): order-$8$ Graeco-Latin and Margossian squares (`exPair8`, `exM8`,
    `margossianPair_eight`, `margossianSquare_eight`, `isMargossianMagicSquare_exM8`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2412_15685

open Finset BlockDesign

/-! ### List-Reflection and $\star$-Expansion Helpers -/

private lemma sum_toFinset_of_nodup {l : List ℤ} (h : l.Nodup) : ∑ x ∈ l.toFinset, x = l.sum := by
  induction l with
  | nil => simp
  | cons a s ih =>
    rw [List.nodup_cons] at h
    rw [List.toFinset_cons, sum_insert (List.mem_toFinset.not.mpr h.1), ih h.2, List.sum_cons]

private abbrev ValidClassList (L : List ℤ) (k : ℕ) (C : List (List ℤ)) : Prop :=
  (∀ b ∈ C, b.Nodup ∧ b.length = k ∧ ∀ x ∈ b, x ∈ L) ∧
    (∀ b₁ ∈ C, ∀ b₂ ∈ C, (∃ z, z ∈ b₁ ∧ z ∈ b₂) → b₁ = b₂) ∧
    (∀ x ∈ L, ∃ b ∈ C, x ∈ b)

private abbrev OrthogonalClassLists (C₁ C₂ : List (List ℤ)) : Prop :=
  ∀ a ∈ C₁, ∀ b ∈ C₂, ∀ x ∈ a, ∀ y ∈ a, x ∈ b → y ∈ b → x = y

private lemma isResolvableSpace_three_of_lists {L : List ℤ} {v k : ℕ}
    {C₀ C₁ C₂ : List (List ℤ)} (hv : 0 < v) (hk : 0 < k) (hL : L.Nodup) (hlen : L.length = v)
    (hc₀ : ValidClassList L k C₀) (hc₁ : ValidClassList L k C₁) (hc₂ : ValidClassList L k C₂)
    (ho01 : OrthogonalClassLists C₀ C₁) (ho02 : OrthogonalClassLists C₀ C₂)
    (ho12 : OrthogonalClassLists C₁ C₂) :
    IsResolvableSpace L.toFinset v k 3
      ![(C₀.map List.toFinset).toFinset,
        (C₁.map List.toFinset).toFinset,
        (C₂.map List.toFinset).toFinset] := by
  have hpart : ∀ {C : List (List ℤ)}, ValidClassList L k C →
      (∀ B ∈ (C.map List.toFinset).toFinset, #B = k) ∧
      (∀ B₁ ∈ (C.map List.toFinset).toFinset, ∀ B₂ ∈ (C.map List.toFinset).toFinset,
        B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
      (∀ B ∈ (C.map List.toFinset).toFinset, B ⊆ L.toFinset) ∧
      (∀ x ∈ L.toFinset, ∃ B ∈ (C.map List.toFinset).toFinset, x ∈ B) := fun hc ↦ by
    refine ⟨fun B hB ↦ ?_, fun B₁ hB₁ B₂ hB₂ hne ↦ ?_, fun B hB x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rcases List.mem_map.mp (List.mem_toFinset.mp hB) with ⟨b, hb, rfl⟩
      rw [List.toFinset_card_of_nodup (hc.1 b hb).1]; exact (hc.1 b hb).2.1
    · rcases List.mem_map.mp (List.mem_toFinset.mp hB₁) with ⟨b₁, hb₁, rfl⟩
      rcases List.mem_map.mp (List.mem_toFinset.mp hB₂) with ⟨b₂, hb₂, rfl⟩
      rw [disjoint_left]; intro z hz₁ hz₂
      exact hne (congrArg List.toFinset
        (hc.2.1 b₁ hb₁ b₂ hb₂ ⟨z, List.mem_toFinset.mp hz₁, List.mem_toFinset.mp hz₂⟩))
    · rcases List.mem_map.mp (List.mem_toFinset.mp hB) with ⟨b, hb, rfl⟩
      exact List.mem_toFinset.mpr ((hc.1 b hb).2.2 x (List.mem_toFinset.mp hx))
    · obtain ⟨b, hb, hxb⟩ := hc.2.2 x (List.mem_toFinset.mp hx)
      exact ⟨b.toFinset, List.mem_toFinset.mpr (List.mem_map.mpr ⟨b, hb, rfl⟩),
        List.mem_toFinset.mpr hxb⟩
  have hinter : ∀ {C_a C_b : List (List ℤ)}, OrthogonalClassLists C_a C_b →
      ∀ A ∈ (C_a.map List.toFinset).toFinset, ∀ B ∈ (C_b.map List.toFinset).toFinset,
        #(A ∩ B) ≤ 1 := fun ho A hA B hB ↦ by
    rcases List.mem_map.mp (List.mem_toFinset.mp hA) with ⟨a, ha, rfl⟩
    rcases List.mem_map.mp (List.mem_toFinset.mp hB) with ⟨b, hb, rfl⟩
    refine card_le_one.mpr fun x hx y hy ↦ ?_
    rw [mem_inter, List.mem_toFinset, List.mem_toFinset] at hx hy
    exact ho a ha b hb x hx.1 y hy.1 hx.2 hy.2
  rw [isResolvableSpace_iff]
  refine ⟨hv, hk, by decide, (List.toFinset_card_of_nodup hL).trans hlen,
    fun i ↦ ?_, fun i j hij A hA B hB ↦ ?_⟩
  · match i with
    | ⟨0, _⟩ => exact hpart hc₀
    | ⟨1, _⟩ => exact hpart hc₁
    | ⟨2, _⟩ => exact hpart hc₂
  · match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hij
    | ⟨0, _⟩, ⟨1, _⟩ => exact hinter ho01 A hA B hB
    | ⟨0, _⟩, ⟨2, _⟩ => exact hinter ho02 A hA B hB
    | ⟨1, _⟩, ⟨0, _⟩ => rw [inter_comm]; exact hinter ho01 B hB A hA
    | ⟨1, _⟩, ⟨2, _⟩ => exact hinter ho12 A hA B hB
    | ⟨2, _⟩, ⟨0, _⟩ => rw [inter_comm]; exact hinter ho02 B hB A hA
    | ⟨2, _⟩, ⟨1, _⟩ => rw [inter_comm]; exact hinter ho12 B hB A hA

private lemma isShiftableHeffterSpace_three_of_lists {L : List ℤ} {v k : ℕ}
    {C₀ C₁ C₂ : List (List ℤ)} (hv : 0 < v) (hk : 0 < k) (heven : Even k)
    (hL : L.Nodup ∧ L.length = v ∧ (∀ x ∈ L, -(v : ℤ) ≤ x ∧ x ≤ v ∧ x ≠ 0 ∧ -x ∉ L) ∧
      ∀ x ∈ Icc (1 : ℤ) v, x ∈ L ∨ -x ∈ L)
    (hc₀ : ValidClassList L k C₀ ∧
      ∀ b ∈ C₀, b.sum = 0 ∧ (b.filter (decide <| 0 < ·)).length = k / 2)
    (hc₁ : ValidClassList L k C₁ ∧
      ∀ b ∈ C₁, b.sum = 0 ∧ (b.filter (decide <| 0 < ·)).length = k / 2)
    (hc₂ : ValidClassList L k C₂ ∧
      ∀ b ∈ C₂, b.sum = 0 ∧ (b.filter (decide <| 0 < ·)).length = k / 2)
    (ho : OrthogonalClassLists C₀ C₁ ∧ OrthogonalClassLists C₀ C₂ ∧ OrthogonalClassLists C₁ C₂) :
    IsShiftableHeffterSpace L.toFinset v k 3
      ![(C₀.map List.toFinset).toFinset,
        (C₁.map List.toFinset).toFinset,
        (C₂.map List.toFinset).toFinset] := by
  have hhalf : IsIntHalfSet v L.toFinset := by
    rw [isIntHalfSet_iff]
    refine ⟨fun x hx ↦ ⟨(hL.2.2.1 x (List.mem_toFinset.mp hx)).1,
      (hL.2.2.1 x (List.mem_toFinset.mp hx)).2.1⟩,
      fun h0 ↦ (hL.2.2.1 0 (List.mem_toFinset.mp h0)).2.2.1 rfl,
      fun x hx hnx ↦ (hL.2.2.1 x (List.mem_toFinset.mp hx)).2.2.2 (List.mem_toFinset.mp hnx),
      fun x hx1 hxv ↦ (hL.2.2.2 x (mem_Icc.mpr ⟨hx1, hxv⟩)).imp List.mem_toFinset.mpr
        List.mem_toFinset.mpr⟩
  have hzs : ∀ {C : List (List ℤ)},
      (ValidClassList L k C ∧ ∀ b ∈ C, b.sum = 0 ∧ (b.filter (decide <| 0 < ·)).length = k / 2) →
      Finset.IsZeroSumBlocks (C.map List.toFinset).toFinset ∧
        ∀ B ∈ (C.map List.toFinset).toFinset, #(posPart B) = k / 2 := fun hc ↦ by
    rw [Finset.isZeroSumBlocks_iff]
    refine ⟨fun B hB ↦ ?_, fun B hB ↦ ?_⟩
    · rcases List.mem_map.mp (List.mem_toFinset.mp hB) with ⟨b, hb, rfl⟩
      rw [sum_toFinset_of_nodup (hc.1.1 b hb).1]; exact (hc.2 b hb).1
    · rcases List.mem_map.mp (List.mem_toFinset.mp hB) with ⟨b, hb, rfl⟩
      have hfilt : posPart b.toFinset = (b.filter (decide <| 0 < ·)).toFinset := by
        ext x; simp [posPart_def]
      rw [hfilt, List.toFinset_card_of_nodup ((hc.1.1 b hb).1.filter _)]
      exact (hc.2 b hb).2
  rw [isShiftableHeffterSpace_iff, isIntHeffterSpace_iff]
  refine ⟨⟨hhalf, isResolvableSpace_three_of_lists hv hk hL.1 hL.2.1 hc₀.1 hc₁.1 hc₂.1
    ho.1 ho.2.1 ho.2.2, fun i ↦ ?_⟩, heven, fun i B hB ↦ ?_⟩
  · match i with
    | ⟨0, _⟩ => exact (hzs hc₀).1
    | ⟨1, _⟩ => exact (hzs hc₁).1
    | ⟨2, _⟩ => exact (hzs hc₂).1
  · match i with
    | ⟨0, _⟩ => exact (hzs hc₀).2 B hB
    | ⟨1, _⟩ => exact (hzs hc₁).2 B hB
    | ⟨2, _⟩ => exact (hzs hc₂).2 B hB

private lemma starBlock_union_left (v : ℕ) (A₁ A₂ B : Finset ℤ) :
    starBlock v (A₁ ∪ A₂) B = starBlock v A₁ B ∪ starBlock v A₂ B := by
  ext x
  simp only [mem_starBlock, mem_union]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ha.elim (fun h1 ↦ Or.inl ⟨a, h1, b, hb, h⟩)
      (fun h2 ↦ Or.inr ⟨a, h2, b, hb, h⟩),
    fun h ↦ h.elim (fun ⟨a, h1, b, hb, hx⟩ ↦ ⟨a, Or.inl h1, b, hb, hx⟩)
      (fun ⟨a, h2, b, hb, hx⟩ ↦ ⟨a, Or.inr h2, b, hb, hx⟩)⟩

private lemma starBlock_ten_two (v : ℕ) (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ b₁ b₂ : ℤ) :
    starBlock v {a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀} {b₁, b₂} =
      {starOp v a₁ b₁, starOp v a₂ b₁, starOp v a₃ b₁, starOp v a₄ b₁, starOp v a₅ b₁,
       starOp v a₆ b₁, starOp v a₇ b₁, starOp v a₈ b₁, starOp v a₉ b₁, starOp v a₁₀ b₁,
       starOp v a₁ b₂, starOp v a₂ b₂, starOp v a₃ b₂, starOp v a₄ b₂, starOp v a₅ b₂,
       starOp v a₆ b₂, starOp v a₇ b₂, starOp v a₈ b₂, starOp v a₉ b₂, starOp v a₁₀ b₂} := by
  ext x
  simp only [mem_starBlock, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]
  constructor
  · rintro ((rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl) |
      (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl)) <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

private lemma starClass_five_two (v : ℕ) (A₁ A₂ A₃ A₄ A₅ B₁ B₂ : Finset ℤ) :
    starClass v {A₁, A₂, A₃, A₄, A₅} {B₁, B₂} =
      {starBlock v A₁ B₁, starBlock v A₁ B₂,
       starBlock v A₂ B₁, starBlock v A₂ B₂,
       starBlock v A₃ B₁, starBlock v A₃ B₂,
       starBlock v A₄ B₁, starBlock v A₄ B₂,
       starBlock v A₅ B₁, starBlock v A₅ B₂} := by
  ext C
  simp only [mem_starClass, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]
  constructor
  · rintro ((rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl)) <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

private lemma starBlock_four_one (v : ℕ) (a₁ a₂ a₃ a₄ b : ℤ) :
    starBlock v {a₁, a₂, a₃, a₄} {b} =
      {starOp v a₁ b, starOp v a₂ b, starOp v a₃ b, starOp v a₄ b} := by
  ext x
  simp only [mem_starBlock, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]
  constructor
  · rintro (rfl | rfl | rfl | rfl) <;> simp
  · rintro (rfl | rfl | rfl | rfl) <;> simp

private lemma starBlock_four_two (v : ℕ) (a₁ a₂ a₃ a₄ b₁ b₂ : ℤ) :
    starBlock v {a₁, a₂, a₃, a₄} {b₁, b₂} =
      {starOp v a₁ b₁, starOp v a₂ b₁, starOp v a₃ b₁, starOp v a₄ b₁,
       starOp v a₁ b₂, starOp v a₂ b₂, starOp v a₃ b₂, starOp v a₄ b₂} := by
  ext x
  simp only [mem_starBlock, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]
  constructor
  · rintro ((rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl)) <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

/-! ### Shiftable $(20, 4; 3)$ Heffter Space -/

/-- Ground half-set $V = V^+ \cup V^-$ of $[-20, 20]$ for the $(20, 4; 3)$ shiftable Heffter
space. -/
def ex20PointSet : Finset ℤ :=
  ({2, 4, 6, 9, 10, 11, 12, 15, 17, 19} : Finset ℤ) ∪
    {-1, -3, -5, -7, -8, -13, -14, -16, -18, -20}

/-- Definitional equation for `ex20PointSet`. -/
lemma ex20PointSet_def :
    ex20PointSet = ({2, 4, 6, 9, 10, 11, 12, 15, 17, 19} : Finset ℤ) ∪
      {-1, -3, -5, -7, -8, -13, -14, -16, -18, -20} := by rfl

/-- Positive subset $V^+$ of `ex20PointSet`. -/
lemma posPart_ex20PointSet :
    posPart ex20PointSet = {2, 4, 6, 9, 10, 11, 12, 15, 17, 19} := by
  rw [posPart_def]; decide

/-- Negative subset $V^-$ of `ex20PointSet`. -/
lemma negPart_ex20PointSet :
    negPart ex20PointSet = {-1, -3, -5, -7, -8, -13, -14, -16, -18, -20} := by
  rw [negPart_def]; decide

/-- First parallel class $\mathcal{P}_1$ of the $(20, 4; 3)$ shiftable Heffter space. -/
def ex20Class1 : Finset (Finset ℤ) :=
  {{-1, 2, 17, -18}, {-3, 6, 10, -13}, {4, -5, -8, 9}, {-7, 12, 15, -20}, {11, -14, -16, 19}}

/-- Definitional equation for `ex20Class1`. -/
lemma ex20Class1_def : ex20Class1 =
    {{-1, 2, 17, -18}, {-3, 6, 10, -13}, {4, -5, -8, 9},
     {-7, 12, 15, -20}, {11, -14, -16, 19}} := by rfl

/-- Second parallel class $\mathcal{P}_2$ of the $(20, 4; 3)$ shiftable Heffter space. -/
def ex20Class2 : Finset (Finset ℤ) :=
  {{-1, 6, 9, -14}, {2, -5, -7, 10}, {-3, 4, 19, -20}, {-8, 11, 15, -18}, {12, -13, -16, 17}}

/-- Definitional equation for `ex20Class2`. -/
lemma ex20Class2_def : ex20Class2 =
    {{-1, 6, 9, -14}, {2, -5, -7, 10}, {-3, 4, 19, -20},
     {-8, 11, 15, -18}, {12, -13, -16, 17}} := by rfl

/-- Third parallel class $\mathcal{P}_3$ of the $(20, 4; 3)$ shiftable Heffter space. -/
def ex20Class3 : Finset (Finset ℤ) :=
  {{-1, 10, 11, -20}, {2, -8, -13, 19}, {-3, 9, 12, -18}, {4, -7, -14, 17}, {-5, 6, 15, -16}}

/-- Definitional equation for `ex20Class3`. -/
lemma ex20Class3_def : ex20Class3 =
    {{-1, 10, 11, -20}, {2, -8, -13, 19}, {-3, 9, 12, -18},
     {4, -7, -14, 17}, {-5, 6, 15, -16}} := by rfl

/-- Resolution `![ex20Class1, ex20Class2, ex20Class3]` of the $(20, 4; 3)$ shiftable Heffter
space. -/
def ex20Classes : Fin 3 → Finset (Finset ℤ) :=
  ![ex20Class1, ex20Class2, ex20Class3]

/-- Definitional equation for `ex20Classes`. -/
lemma ex20Classes_def : ex20Classes = ![ex20Class1, ex20Class2, ex20Class3] := by rfl

@[simp, grind =] lemma ex20Classes_zero : ex20Classes 0 = ex20Class1 := by rfl
@[simp, grind =] lemma ex20Classes_one : ex20Classes 1 = ex20Class2 := by rfl
@[simp, grind =] lemma ex20Classes_two : ex20Classes 2 = ex20Class3 := by rfl

/-- `ex20Classes` is the resolution of a shiftable $(20, 4; 3)$ Heffter space on
`ex20PointSet`. -/
theorem isShiftableHeffterSpace_ex20 :
    IsShiftableHeffterSpace ex20PointSet 20 4 3 ex20Classes := by
  have h := isShiftableHeffterSpace_three_of_lists
    (L := [2, 4, 6, 9, 10, 11, 12, 15, 17, 19] ++ [-1, -3, -5, -7, -8, -13, -14, -16, -18, -20])
    (v := 20) (k := 4)
    (C₀ := [[-1, 2, 17, -18], [-3, 6, 10, -13], [4, -5, -8, 9],
            [-7, 12, 15, -20], [11, -14, -16, 19]])
    (C₁ := [[-1, 6, 9, -14], [2, -5, -7, 10], [-3, 4, 19, -20],
            [-8, 11, 15, -18], [12, -13, -16, 17]])
    (C₂ := [[-1, 10, 11, -20], [2, -8, -13, 19], [-3, 9, 12, -18],
            [4, -7, -14, 17], [-5, 6, 15, -16]])
    (by decide) (by decide) ⟨2, rfl⟩ (by decide)
    (by decide) (by decide) (by decide) (by decide)
  rw [ex20PointSet_def, ex20Classes_def, ex20Class1_def, ex20Class2_def, ex20Class3_def]
  simpa only [List.toFinset_append, List.map, List.toFinset_cons, List.toFinset_nil,
    insert_empty] using h

/-! ### Shiftable $(24, 4; 3)$ Heffter Space -/

/-- Ground half-set $V = V^+ \cup V^-$ of $[-24, 24]$ for the $(24, 4; 3)$ shiftable Heffter
space. -/
def ex24PointSet : Finset ℤ :=
  ({1, 4, 5, 7, 9, 12, 14, 16, 18, 20, 21, 23} : Finset ℤ) ∪
    {-2, -3, -6, -8, -10, -11, -13, -15, -17, -19, -22, -24}

/-- Definitional equation for `ex24PointSet`. -/
lemma ex24PointSet_def :
    ex24PointSet = ({1, 4, 5, 7, 9, 12, 14, 16, 18, 20, 21, 23} : Finset ℤ) ∪
      {-2, -3, -6, -8, -10, -11, -13, -15, -17, -19, -22, -24} := by rfl

/-- Positive subset $V^+$ of `ex24PointSet`. -/
lemma posPart_ex24PointSet :
    posPart ex24PointSet = {1, 4, 5, 7, 9, 12, 14, 16, 18, 20, 21, 23} := by
  rw [posPart_def]; decide

/-- Negative subset $V^-$ of `ex24PointSet`. -/
lemma negPart_ex24PointSet :
    negPart ex24PointSet = {-2, -3, -6, -8, -10, -11, -13, -15, -17, -19, -22, -24} := by
  rw [negPart_def]; decide

/-- First parallel class $\mathcal{P}_1$ of the $(24, 4; 3)$ shiftable Heffter space. -/
def ex24Class1 : Finset (Finset ℤ) :=
  {{1, -2, -13, 14}, {-3, 4, 5, -6}, {7, -8, -15, 16},
   {9, -10, -11, 12}, {-17, 18, 23, -24}, {-19, 20, 21, -22}}

/-- Definitional equation for `ex24Class1`. -/
lemma ex24Class1_def : ex24Class1 =
    {{1, -2, -13, 14}, {-3, 4, 5, -6}, {7, -8, -15, 16},
     {9, -10, -11, 12}, {-17, 18, 23, -24}, {-19, 20, 21, -22}} := by rfl

/-- Second parallel class $\mathcal{P}_2$ of the $(24, 4; 3)$ shiftable Heffter space. -/
def ex24Class2 : Finset (Finset ℤ) :=
  {{1, -6, -15, 20}, {-2, 7, 12, -17}, {-3, 9, 16, -22},
   {4, -8, -19, 23}, {5, -10, -13, 18}, {-11, 14, 21, -24}}

/-- Definitional equation for `ex24Class2`. -/
lemma ex24Class2_def : ex24Class2 =
    {{1, -6, -15, 20}, {-2, 7, 12, -17}, {-3, 9, 16, -22},
     {4, -8, -19, 23}, {5, -10, -13, 18}, {-11, 14, 21, -24}} := by rfl

/-- Third parallel class $\mathcal{P}_3$ of the $(24, 4; 3)$ shiftable Heffter space. -/
def ex24Class3 : Finset (Finset ℤ) :=
  {{1, -8, -11, 18}, {-2, 5, 16, -19}, {-3, 7, 20, -24},
   {4, -10, -15, 21}, {-6, 9, 14, -17}, {12, -13, -22, 23}}

/-- Definitional equation for `ex24Class3`. -/
lemma ex24Class3_def : ex24Class3 =
    {{1, -8, -11, 18}, {-2, 5, 16, -19}, {-3, 7, 20, -24},
     {4, -10, -15, 21}, {-6, 9, 14, -17}, {12, -13, -22, 23}} := by rfl

/-- Resolution `![ex24Class1, ex24Class2, ex24Class3]` of the $(24, 4; 3)$ shiftable Heffter
space. -/
def ex24Classes : Fin 3 → Finset (Finset ℤ) :=
  ![ex24Class1, ex24Class2, ex24Class3]

/-- Definitional equation for `ex24Classes`. -/
lemma ex24Classes_def : ex24Classes = ![ex24Class1, ex24Class2, ex24Class3] := by rfl

@[simp, grind =] lemma ex24Classes_zero : ex24Classes 0 = ex24Class1 := by rfl
@[simp, grind =] lemma ex24Classes_one : ex24Classes 1 = ex24Class2 := by rfl
@[simp, grind =] lemma ex24Classes_two : ex24Classes 2 = ex24Class3 := by rfl

/-- `ex24Classes` is the resolution of a shiftable $(24, 4; 3)$ Heffter space on
`ex24PointSet`. -/
theorem isShiftableHeffterSpace_ex24 :
    IsShiftableHeffterSpace ex24PointSet 24 4 3 ex24Classes := by
  have h := isShiftableHeffterSpace_three_of_lists
    (L := [1, 4, 5, 7, 9, 12, 14, 16, 18, 20, 21, 23] ++
          [-2, -3, -6, -8, -10, -11, -13, -15, -17, -19, -22, -24])
    (v := 24) (k := 4)
    (C₀ := [[1, -2, -13, 14], [-3, 4, 5, -6], [7, -8, -15, 16],
            [9, -10, -11, 12], [-17, 18, 23, -24], [-19, 20, 21, -22]])
    (C₁ := [[1, -6, -15, 20], [-2, 7, 12, -17], [-3, 9, 16, -22],
            [4, -8, -19, 23], [5, -10, -13, 18], [-11, 14, 21, -24]])
    (C₂ := [[1, -8, -11, 18], [-2, 5, 16, -19], [-3, 7, 20, -24],
            [4, -10, -15, 21], [-6, 9, 14, -17], [12, -13, -22, 23]])
    (by decide) (by decide) ⟨2, rfl⟩ (by decide)
    (by decide) (by decide) (by decide) (by decide)
  rw [ex24PointSet_def, ex24Classes_def, ex24Class1_def, ex24Class2_def, ex24Class3_def]
  simpa only [List.toFinset_append, List.map, List.toFinset_cons, List.toFinset_nil,
    insert_empty] using h

/-! ### Recursive Shiftable $(40, 4; 3)$ Heffter Space -/

/-- Ground half-set $U = U^+ \cup U^-$ of $[-40, 40]$ for the $(40, 4; 3)$ shiftable Heffter
space. -/
def ex40PointSet : Finset ℤ :=
  ({2, 4, 6, 9, 10, 11, 12, 15, 17, 19,
    22, 24, 26, 29, 30, 31, 32, 35, 37, 39} : Finset ℤ) ∪
  {-1, -3, -5, -7, -8, -13, -14, -16, -18, -20,
   -21, -23, -25, -27, -28, -33, -34, -36, -38, -40}

/-- Definitional equation for `ex40PointSet`. -/
lemma ex40PointSet_def : ex40PointSet =
    ({2, 4, 6, 9, 10, 11, 12, 15, 17, 19,
      22, 24, 26, 29, 30, 31, 32, 35, 37, 39} : Finset ℤ) ∪
    {-1, -3, -5, -7, -8, -13, -14, -16, -18, -20,
     -21, -23, -25, -27, -28, -33, -34, -36, -38, -40} := by rfl

/-- First parallel class $\mathcal{Q}_1$ of the $(40, 4; 3)$ shiftable Heffter space. -/
def ex40Class1 : Finset (Finset ℤ) :=
  {{-1, 2, 17, -18}, {-21, 22, 37, -38}, {-3, 6, 10, -13}, {-23, 26, 30, -33},
   {4, -5, -8, 9}, {24, -25, -28, 29}, {-7, 12, 15, -20}, {-27, 32, 35, -40},
   {11, -14, -16, 19}, {31, -34, -36, 39}}

/-- Definitional equation for `ex40Class1`. -/
lemma ex40Class1_def : ex40Class1 =
    {{-1, 2, 17, -18}, {-21, 22, 37, -38}, {-3, 6, 10, -13}, {-23, 26, 30, -33},
     {4, -5, -8, 9}, {24, -25, -28, 29}, {-7, 12, 15, -20}, {-27, 32, 35, -40},
     {11, -14, -16, 19}, {31, -34, -36, 39}} := by rfl

/-- Second parallel class $\mathcal{Q}_2$ of the $(40, 4; 3)$ shiftable Heffter space. -/
def ex40Class2 : Finset (Finset ℤ) :=
  {{-1, 6, 9, -14}, {-21, 26, 29, -34}, {2, -5, -7, 10}, {22, -25, -27, 30},
   {-3, 4, 19, -20}, {-23, 24, 39, -40}, {-8, 11, 15, -18}, {-28, 31, 35, -38},
   {12, -13, -16, 17}, {32, -33, -36, 37}}

/-- Definitional equation for `ex40Class2`. -/
lemma ex40Class2_def : ex40Class2 =
    {{-1, 6, 9, -14}, {-21, 26, 29, -34}, {2, -5, -7, 10}, {22, -25, -27, 30},
     {-3, 4, 19, -20}, {-23, 24, 39, -40}, {-8, 11, 15, -18}, {-28, 31, 35, -38},
     {12, -13, -16, 17}, {32, -33, -36, 37}} := by rfl

/-- Third parallel class $\mathcal{Q}_3$ of the $(40, 4; 3)$ shiftable Heffter space. -/
def ex40Class3 : Finset (Finset ℤ) :=
  {{-1, 10, 11, -20}, {-21, 30, 31, -40}, {2, -8, -13, 19}, {22, -28, -33, 39},
   {-3, 9, 12, -18}, {-23, 29, 32, -38}, {4, -7, -14, 17}, {24, -27, -34, 37},
   {-5, 6, 15, -16}, {-25, 26, 35, -36}}

/-- Definitional equation for `ex40Class3`. -/
lemma ex40Class3_def : ex40Class3 =
    {{-1, 10, 11, -20}, {-21, 30, 31, -40}, {2, -8, -13, 19}, {22, -28, -33, 39},
     {-3, 9, 12, -18}, {-23, 29, 32, -38}, {4, -7, -14, 17}, {24, -27, -34, 37},
     {-5, 6, 15, -16}, {-25, 26, 35, -36}} := by rfl

/-- Resolution `![ex40Class1, ex40Class2, ex40Class3]` of the $(40, 4; 3)$ shiftable Heffter
space. -/
def ex40Classes : Fin 3 → Finset (Finset ℤ) :=
  ![ex40Class1, ex40Class2, ex40Class3]

/-- Definitional equation for `ex40Classes`. -/
lemma ex40Classes_def : ex40Classes = ![ex40Class1, ex40Class2, ex40Class3] := by rfl

@[simp, grind =] lemma ex40Classes_zero : ex40Classes 0 = ex40Class1 := by rfl
@[simp, grind =] lemma ex40Classes_one : ex40Classes 1 = ex40Class2 := by rfl
@[simp, grind =] lemma ex40Classes_two : ex40Classes 2 = ex40Class3 := by rfl

/-- The $\star_{20}$-product of `ex20PointSet` with `[0, 1]` equals `ex40PointSet`. -/
theorem starBlock_ex20PointSet : starBlock 20 ex20PointSet (Icc 0 1) = ex40PointSet := by
  have h01 : Icc (0 : ℤ) 1 = {0, 1} := by decide
  rw [h01, ex20PointSet_def, ex40PointSet_def, starBlock_union_left, starBlock_ten_two,
    starBlock_ten_two]
  simp only [starOp_def, Nat.cast_ofNat, Int.reduceLE, ↓reduceIte, Int.reduceMul, Int.reduceAdd,
    Int.reduceSub]

/-- Multiplying each class of `ex20Classes` by `{{0}, {1}}` via $\star_{20}$ produces
`ex40Classes`. -/
theorem starClass_ex20Classes_trivial :
    (fun i ↦ starClass 20 (ex20Classes i) {{0}, {1}}) = ex40Classes := by
  funext i
  rw [ex20Classes_def, ex40Classes_def]
  match i with
  | ⟨0, _⟩ =>
    change starClass 20 ex20Class1 {{0}, {1}} = ex40Class1
    rw [ex20Class1_def, ex40Class1_def, starClass_five_two]
    simp only [starBlock_four_one, starOp_def, Nat.cast_ofNat, Int.reduceLE, ↓reduceIte,
      Int.reduceMul, Int.reduceAdd, Int.reduceSub]
  | ⟨1, _⟩ =>
    change starClass 20 ex20Class2 {{0}, {1}} = ex40Class2
    rw [ex20Class2_def, ex40Class2_def, starClass_five_two]
    simp only [starBlock_four_one, starOp_def, Nat.cast_ofNat, Int.reduceLE, ↓reduceIte,
      Int.reduceMul, Int.reduceAdd, Int.reduceSub]
  | ⟨2, _⟩ =>
    change starClass 20 ex20Class3 {{0}, {1}} = ex40Class3
    rw [ex20Class3_def, ex40Class3_def, starClass_five_two]
    simp only [starBlock_four_one, starOp_def, Nat.cast_ofNat, Int.reduceLE, ↓reduceIte,
      Int.reduceMul, Int.reduceAdd, Int.reduceSub]

/-- `ex40Classes` is the resolution of a shiftable $(40, 4; 3)$ Heffter space on
`ex40PointSet`. -/
theorem isShiftableHeffterSpace_ex40 :
    IsShiftableHeffterSpace ex40PointSet 40 4 3 ex40Classes := by
  have h := isShiftableHeffterSpace_ex20.mul_trivial (w := 2) (by decide)
  have hIcc : Icc (0 : ℤ) ((2 : ℕ) - 1) = Icc 0 1 := rfl
  have himg : (Icc (0 : ℤ) 1).image (fun x ↦ ({x} : Finset ℤ)) = {{0}, {1}} := by decide
  rw [hIcc, himg, starBlock_ex20PointSet, starClass_ex20Classes_trivial] at h
  exact h

/-! ### One-Factorization of $K_4$ and Recursive Shiftable $(80, 8; 3)$ Heffter Space -/

/-- One-factorization `![{{0, 1}, {2, 3}}, {{0, 2}, {1, 3}}, {{0, 3}, {1, 2}}]` of the complete
graph $K_4$ on `[0, 3]`. -/
def k4FactorClasses : Fin 3 → Finset (Finset ℤ) :=
  ![{{0, 1}, {2, 3}}, {{0, 2}, {1, 3}}, {{0, 3}, {1, 2}}]

/-- Definitional equation for `k4FactorClasses`. -/
lemma k4FactorClasses_def :
    k4FactorClasses = ![{{0, 1}, {2, 3}}, {{0, 2}, {1, 3}}, {{0, 3}, {1, 2}}] := by rfl

@[simp, grind =] lemma k4FactorClasses_zero : k4FactorClasses 0 = {{0, 1}, {2, 3}} := by rfl
@[simp, grind =] lemma k4FactorClasses_one : k4FactorClasses 1 = {{0, 2}, {1, 3}} := by rfl
@[simp, grind =] lemma k4FactorClasses_two : k4FactorClasses 2 = {{0, 3}, {1, 2}} := by rfl

/-- The one-factorization `k4FactorClasses` on `[0, 3]` is a $(4, 2; 3)$ resolvable space. -/
theorem isResolvableSpace_k4Factor :
    IsResolvableSpace (Icc (0 : ℤ) (4 - 1)) 4 2 3 k4FactorClasses := by
  have h := isResolvableSpace_three_of_lists
    (L := [0, 1, 2, 3]) (v := 4) (k := 2)
    (C₀ := [[0, 1], [2, 3]]) (C₁ := [[0, 2], [1, 3]]) (C₂ := [[0, 3], [1, 2]])
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hIcc : ([0, 1, 2, 3] : List ℤ).toFinset = Icc (0 : ℤ) (4 - 1) := by decide
  rw [k4FactorClasses_def, ← hIcc]
  simpa only [List.map, List.toFinset_cons, List.toFinset_nil, insert_empty] using h

/-- First parallel class $\mathcal{Q}_1$ of the $(80, 8; 3)$ shiftable Heffter space. -/
def ex80Class1 : Finset (Finset ℤ) :=
  {{-1, 2, 17, -18, -21, 22, 37, -38}, {-41, 42, 57, -58, -61, 62, 77, -78},
   {-3, 6, 10, -13, -23, 26, 30, -33}, {-43, 46, 50, -53, -63, 66, 70, -73},
   {4, -5, -8, 9, 24, -25, -28, 29}, {44, -45, -48, 49, 64, -65, -68, 69},
   {-7, 12, 15, -20, -27, 32, 35, -40}, {-47, 52, 55, -60, -67, 72, 75, -80},
   {11, -14, -16, 19, 31, -34, -36, 39}, {51, -54, -56, 59, 71, -74, -76, 79}}

/-- Definitional equation for `ex80Class1`. -/
lemma ex80Class1_def : ex80Class1 =
    {{-1, 2, 17, -18, -21, 22, 37, -38}, {-41, 42, 57, -58, -61, 62, 77, -78},
     {-3, 6, 10, -13, -23, 26, 30, -33}, {-43, 46, 50, -53, -63, 66, 70, -73},
     {4, -5, -8, 9, 24, -25, -28, 29}, {44, -45, -48, 49, 64, -65, -68, 69},
     {-7, 12, 15, -20, -27, 32, 35, -40}, {-47, 52, 55, -60, -67, 72, 75, -80},
     {11, -14, -16, 19, 31, -34, -36, 39}, {51, -54, -56, 59, 71, -74, -76, 79}} := by rfl

/-- Second parallel class $\mathcal{Q}_2$ of the $(80, 8; 3)$ shiftable Heffter space. -/
def ex80Class2 : Finset (Finset ℤ) :=
  {{-1, 6, 9, -14, -41, 46, 49, -54}, {-21, 26, 29, -34, -61, 66, 69, -74},
   {2, -5, -7, 10, 42, -45, -47, 50}, {22, -25, -27, 30, 62, -65, -67, 70},
   {-3, 4, 19, -20, -43, 44, 59, -60}, {-23, 24, 39, -40, -63, 64, 79, -80},
   {-8, 11, 15, -18, -48, 51, 55, -58}, {-28, 31, 35, -38, -68, 71, 75, -78},
   {12, -13, -16, 17, 52, -53, -56, 57}, {32, -33, -36, 37, 72, -73, -76, 77}}

/-- Definitional equation for `ex80Class2`. -/
lemma ex80Class2_def : ex80Class2 =
    {{-1, 6, 9, -14, -41, 46, 49, -54}, {-21, 26, 29, -34, -61, 66, 69, -74},
     {2, -5, -7, 10, 42, -45, -47, 50}, {22, -25, -27, 30, 62, -65, -67, 70},
     {-3, 4, 19, -20, -43, 44, 59, -60}, {-23, 24, 39, -40, -63, 64, 79, -80},
     {-8, 11, 15, -18, -48, 51, 55, -58}, {-28, 31, 35, -38, -68, 71, 75, -78},
     {12, -13, -16, 17, 52, -53, -56, 57}, {32, -33, -36, 37, 72, -73, -76, 77}} := by rfl

/-- Third parallel class $\mathcal{Q}_3$ of the $(80, 8; 3)$ shiftable Heffter space. -/
def ex80Class3 : Finset (Finset ℤ) :=
  {{-1, 10, 11, -20, -61, 70, 71, -80}, {-21, 30, 31, -40, -41, 50, 51, -60},
   {2, -8, -13, 19, 62, -68, -73, 79}, {22, -28, -33, 39, 42, -48, -53, 59},
   {-3, 9, 12, -18, -63, 69, 72, -78}, {-23, 29, 32, -38, -43, 49, 52, -58},
   {4, -7, -14, 17, 64, -67, -74, 77}, {24, -27, -34, 37, 44, -47, -54, 57},
   {-5, 6, 15, -16, -65, 66, 75, -76}, {-25, 26, 35, -36, -45, 46, 55, -56}}

/-- Definitional equation for `ex80Class3`. -/
lemma ex80Class3_def : ex80Class3 =
    {{-1, 10, 11, -20, -61, 70, 71, -80}, {-21, 30, 31, -40, -41, 50, 51, -60},
     {2, -8, -13, 19, 62, -68, -73, 79}, {22, -28, -33, 39, 42, -48, -53, 59},
     {-3, 9, 12, -18, -63, 69, 72, -78}, {-23, 29, 32, -38, -43, 49, 52, -58},
     {4, -7, -14, 17, 64, -67, -74, 77}, {24, -27, -34, 37, 44, -47, -54, 57},
     {-5, 6, 15, -16, -65, 66, 75, -76}, {-25, 26, 35, -36, -45, 46, 55, -56}} := by rfl

/-- Resolution `![ex80Class1, ex80Class2, ex80Class3]` of the $(80, 8; 3)$ shiftable Heffter
space. -/
def ex80Classes : Fin 3 → Finset (Finset ℤ) :=
  ![ex80Class1, ex80Class2, ex80Class3]

/-- Definitional equation for `ex80Classes`. -/
lemma ex80Classes_def : ex80Classes = ![ex80Class1, ex80Class2, ex80Class3] := by rfl

@[simp, grind =] lemma ex80Classes_zero : ex80Classes 0 = ex80Class1 := by rfl
@[simp, grind =] lemma ex80Classes_one : ex80Classes 1 = ex80Class2 := by rfl
@[simp, grind =] lemma ex80Classes_two : ex80Classes 2 = ex80Class3 := by rfl

/-- Multiplying `ex20Classes` by `k4FactorClasses` classwise via $\star_{20}$ produces
`ex80Classes`. -/
theorem starClass_ex20Classes_k4Factor :
    (fun i ↦ starClass 20 (ex20Classes i) (k4FactorClasses i)) = ex80Classes := by
  funext i
  rw [ex20Classes_def, k4FactorClasses_def, ex80Classes_def]
  match i with
  | ⟨0, _⟩ =>
    change starClass 20 ex20Class1 {{0, 1}, {2, 3}} = ex80Class1
    rw [ex20Class1_def, ex80Class1_def, starClass_five_two]
    simp only [starBlock_four_two, starOp_def, Nat.cast_ofNat, Int.reduceLE, ↓reduceIte,
      Int.reduceMul, Int.reduceAdd, Int.reduceSub]
  | ⟨1, _⟩ =>
    change starClass 20 ex20Class2 {{0, 2}, {1, 3}} = ex80Class2
    rw [ex20Class2_def, ex80Class2_def, starClass_five_two]
    simp only [starBlock_four_two, starOp_def, Nat.cast_ofNat, Int.reduceLE, ↓reduceIte,
      Int.reduceMul, Int.reduceAdd, Int.reduceSub]
  | ⟨2, _⟩ =>
    change starClass 20 ex20Class3 {{0, 3}, {1, 2}} = ex80Class3
    rw [ex20Class3_def, ex80Class3_def, starClass_five_two]
    simp only [starBlock_four_two, starOp_def, Nat.cast_ofNat, Int.reduceLE, ↓reduceIte,
      Int.reduceMul, Int.reduceAdd, Int.reduceSub]

/-- `ex80Classes` is the resolution of a shiftable $(80, 8; 3)$ Heffter space on
`starBlock 20 ex20PointSet (Icc 0 3)`. -/
theorem isShiftableHeffterSpace_ex80 :
    IsShiftableHeffterSpace (starBlock 20 ex20PointSet (Icc 0 3)) 80 8 3 ex80Classes := by
  have h := isShiftableHeffterSpace_ex20.star isResolvableSpace_k4Factor
  have hIcc : Icc (0 : ℤ) ((4 : ℕ) - 1) = Icc 0 3 := rfl
  rw [hIcc, starClass_ex20Classes_k4Factor] at h
  exact h

/-! ### Order-4 Graeco-Latin Square and Margossian Square $M(4)$ -/

/-- Explicit $4 \times 4$ Graeco-Latin array $A$ of pairs in $\{0, 1, 2, 3\}^2$ for the order-$4$
Margossian construction. -/
def exPair4 : Matrix (Fin 4) (Fin 4) (ℕ × ℕ) :=
  Matrix.of
    ![![(3, 3), (0, 1), (1, 3), (2, 1)],
      ![(1, 0), (2, 2), (3, 0), (0, 2)],
      ![(3, 1), (0, 3), (1, 1), (2, 3)],
      ![(1, 2), (2, 0), (3, 2), (0, 0)]]

/-- Definitional equation for `exPair4`. -/
lemma exPair4_def : exPair4 = Matrix.of
    ![![(3, 3), (0, 1), (1, 3), (2, 1)],
      ![(1, 0), (2, 2), (3, 0), (0, 2)],
      ![(3, 1), (0, 3), (1, 1), (2, 3)],
      ![(1, 2), (2, 0), (3, 2), (0, 0)]] := by rfl

/-- Explicit order-$4$ Margossian magic square $M(4)$. -/
def exM4 : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of
    ![![11, 2, 7, 14],
      ![5, 16, 9, 4],
      ![10, 3, 6, 15],
      ![8, 13, 12, 1]]

/-- Definitional equation for `exM4`. -/
lemma exM4_def : exM4 = Matrix.of
    ![![11, 2, 7, 14],
      ![5, 16, 9, 4],
      ![10, 3, 6, 15],
      ![8, 13, 12, 1]] := by rfl

/-- The general Graeco-Latin formula `margossianPair 4` evaluates to `exPair4`. -/
theorem margossianPair_four : Matrix.of (margossianPair 4) = exPair4 := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.of_apply, margossianPair_apply, exPair4_def]
  revert i j
  decide

/-- The general Margossian construction `margossianSquare 4` evaluates to `exM4`. -/
theorem margossianSquare_four : margossianSquare 4 = exM4 := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [margossianSquare_apply, margossianPair_apply, margossianPerm_apply, exM4_def,
    Matrix.of_apply]
  revert i j
  decide

/-- `exM4` is a Margossian magic square of order $4$. -/
theorem isMargossianMagicSquare_exM4 : IsMargossianMagicSquare 4 exM4 := by
  rw [← margossianSquare_four]
  exact isMargossianMagicSquare_margossianSquare (by decide) ⟨1, rfl⟩

/-! ### Order-8 Graeco-Latin Square and Margossian Square $M(8)$ -/

/-- Explicit $8 \times 8$ Graeco-Latin array $A$ of pairs in $\{0, \dots, 7\}^2$ for the order-$8$
Margossian construction. -/
def exPair8 : Matrix (Fin 8) (Fin 8) (ℕ × ℕ) :=
  Matrix.of
    ![![(5, 5), (6, 1), (7, 5), (0, 1), (1, 5), (2, 1), (3, 5), (4, 1)],
      ![(1, 6), (2, 2), (3, 6), (4, 2), (5, 6), (6, 2), (7, 6), (0, 2)],
      ![(5, 7), (6, 3), (7, 7), (0, 3), (1, 7), (2, 3), (3, 7), (4, 3)],
      ![(1, 0), (2, 4), (3, 0), (4, 4), (5, 0), (6, 4), (7, 0), (0, 4)],
      ![(5, 1), (6, 5), (7, 1), (0, 5), (1, 1), (2, 5), (3, 1), (4, 5)],
      ![(1, 2), (2, 6), (3, 2), (4, 6), (5, 2), (6, 6), (7, 2), (0, 6)],
      ![(5, 3), (6, 7), (7, 3), (0, 7), (1, 3), (2, 7), (3, 3), (4, 7)],
      ![(1, 4), (2, 0), (3, 4), (4, 0), (5, 4), (6, 0), (7, 4), (0, 0)]]

/-- Definitional equation for `exPair8`. -/
lemma exPair8_def : exPair8 = Matrix.of
    ![![(5, 5), (6, 1), (7, 5), (0, 1), (1, 5), (2, 1), (3, 5), (4, 1)],
      ![(1, 6), (2, 2), (3, 6), (4, 2), (5, 6), (6, 2), (7, 6), (0, 2)],
      ![(5, 7), (6, 3), (7, 7), (0, 3), (1, 7), (2, 3), (3, 7), (4, 3)],
      ![(1, 0), (2, 4), (3, 0), (4, 4), (5, 0), (6, 4), (7, 0), (0, 4)],
      ![(5, 1), (6, 5), (7, 1), (0, 5), (1, 1), (2, 5), (3, 1), (4, 5)],
      ![(1, 2), (2, 6), (3, 2), (4, 6), (5, 2), (6, 6), (7, 2), (0, 6)],
      ![(5, 3), (6, 7), (7, 3), (0, 7), (1, 3), (2, 7), (3, 3), (4, 7)],
      ![(1, 4), (2, 0), (3, 4), (4, 0), (5, 4), (6, 0), (7, 4), (0, 0)]] := by rfl

/-- Explicit order-$8$ Margossian magic square $M(8)$. -/
def exM8 : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of
    ![![55, 42, 39, 2, 15, 18, 31, 58],
      ![14, 19, 30, 59, 54, 43, 38, 3],
      ![53, 44, 37, 4, 13, 20, 29, 60],
      ![9, 24, 25, 64, 49, 48, 33, 8],
      ![50, 47, 34, 7, 10, 23, 26, 63],
      ![11, 22, 27, 62, 51, 46, 35, 6],
      ![52, 45, 36, 5, 12, 21, 28, 61],
      ![16, 17, 32, 57, 56, 41, 40, 1]]

/-- Definitional equation for `exM8`. -/
lemma exM8_def : exM8 = Matrix.of
    ![![55, 42, 39, 2, 15, 18, 31, 58],
      ![14, 19, 30, 59, 54, 43, 38, 3],
      ![53, 44, 37, 4, 13, 20, 29, 60],
      ![9, 24, 25, 64, 49, 48, 33, 8],
      ![50, 47, 34, 7, 10, 23, 26, 63],
      ![11, 22, 27, 62, 51, 46, 35, 6],
      ![52, 45, 36, 5, 12, 21, 28, 61],
      ![16, 17, 32, 57, 56, 41, 40, 1]] := by rfl

/-- The general Graeco-Latin formula `margossianPair 8` evaluates to `exPair8`. -/
theorem margossianPair_eight : Matrix.of (margossianPair 8) = exPair8 := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.of_apply, margossianPair_apply, exPair8_def]
  revert i j
  decide

/-- The general Margossian construction `margossianSquare 8` evaluates to `exM8`. -/
theorem margossianSquare_eight : margossianSquare 8 = exM8 := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [margossianSquare_apply, margossianPair_apply, margossianPerm_apply, exM8_def,
    Matrix.of_apply]
  revert i j
  decide

/-- `exM8` is a Margossian magic square of order $8$. -/
theorem isMargossianMagicSquare_exM8 : IsMargossianMagicSquare 8 exM8 := by
  rw [← margossianSquare_eight]
  exact isMargossianMagicSquare_margossianSquare (by decide) ⟨2, rfl⟩

end Papers.arxiv_2412_15685
