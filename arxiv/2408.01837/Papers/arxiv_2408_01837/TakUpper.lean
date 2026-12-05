module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Paul Ellis, Michael Richter,
   and Thotsaporn Aek Thanatipanonda, "The Penults of Tak: Adventures in impartial, normal-play,
   positional games", arXiv:2408.01837 (v1), https://arxiv.org/abs/2408.01837v1. Original paper
   copyright (c) 2024 Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek
   Thanatipanonda, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2408_01837.TakSmall

/-!
# Variable Diamond, L-Snakes, and $U(n) = n^2 - 2n$ for Impartial Tak

Formalization of Section 3 intermediate penults (`fig:intermediate penults`) of
Alexeev–Ellis–Richter–Thanatipanonda (`arXiv:2408.01837v1`): Variable Diamond and L-snake
penult constructions across $[n^2 - 4(n - 2) - 2, n^2 - 2n]$ (`4 <= n`) and the sharp maximum
penult size $U(n) = n^2 - 2n$ for $n \ge 2$.

## Main declarations

- `Papers.arxiv_2408_01837.takVariableDiamond`, `Papers.arxiv_2408_01837.takLSnakeA`,
  `Papers.arxiv_2408_01837.takLSnakeB`, `Papers.arxiv_2408_01837.exists_tak_isPenult_card_eq`,
  `Papers.arxiv_2408_01837.takMaxPenult_eq`

## Source correspondence

- `main.tex` (`arXiv:2408.01837v1`): Section 3 (lines 326–381).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_01837
open Combinatorics.Grid

section VariableDiamondAndLSnakes

/-- Variable Diamond Tak penult (`fig:intermediate penults` (a)), constructed for `4 ≤ n` and
`2 ≤ k, l ≤ n - 2` with `n ^ 2 - 2 * n - k - l + 4` tokens. -/
def takVariableDiamond (n k l : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ ¬ ((p.1.1 = 0 ∧ n - 1 - l ≤ p.2.1 ∧ p.2.1 ≤ n - 2) ∨
    (1 ≤ p.1.1 ∧ p.1.1 ≤ n - 2 ∧
      (p.2.1 = (if p.1.1 ≤ n - 1 - l then n - 1 - l - p.1.1 else 0) ∨
       p.2.1 = (if p.1.1 ≤ k then n - 1 else n - 1 + k - p.1.1))) ∨
    (p.1.1 = n - 1 ∧ 1 ≤ p.2.1 ∧ p.2.1 ≤ k))

/-- Definitional unfolding of `takVariableDiamond`. -/
lemma takVariableDiamond_def (n k l : ℕ) : takVariableDiamond n k l = Finset.univ.filter fun p ↦
    ¬ ((p.1.1 = 0 ∧ n - 1 - l ≤ p.2.1 ∧ p.2.1 ≤ n - 2) ∨ (1 ≤ p.1.1 ∧ p.1.1 ≤ n - 2 ∧
        (p.2.1 = (if p.1.1 ≤ n - 1 - l then n - 1 - l - p.1.1 else 0) ∨
         p.2.1 = (if p.1.1 ≤ k then n - 1 else n - 1 + k - p.1.1))) ∨
      (p.1.1 = n - 1 ∧ 1 ≤ p.2.1 ∧ p.2.1 ≤ k)) := by rfl

/-- Membership characterization for `takVariableDiamond`. -/
theorem mem_takVariableDiamond_iff {n k l : ℕ} {p : Fin n × Fin n} : p ∈ takVariableDiamond n k l ↔
    ¬ ((p.1.1 = 0 ∧ n - 1 - l ≤ p.2.1 ∧ p.2.1 ≤ n - 2) ∨ (1 ≤ p.1.1 ∧ p.1.1 ≤ n - 2 ∧
        (p.2.1 = (if p.1.1 ≤ n - 1 - l then n - 1 - l - p.1.1 else 0) ∨
         p.2.1 = (if p.1.1 ≤ k then n - 1 else n - 1 + k - p.1.1))) ∨
      (p.1.1 = n - 1 ∧ 1 ≤ p.2.1 ∧ p.2.1 ≤ k)) := by
  rw [takVariableDiamond_def, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ p)

private lemma card_col_slice_Ico {n a b : ℕ} (hb : b ≤ n) (x : Fin n)
    {S : Finset (Fin n × Fin n)} (hmem : ∀ y : Fin n, (x, y) ∈ S ↔ a ≤ y.1 ∧ y.1 < b) :
    (S.filter fun p ↦ p.1 = x).card = b - a := by
  have hn : 0 < n := x.pos
  let g : ℕ → Fin n × Fin n := fun y ↦ (x, ⟨y % n, Nat.mod_lt y hn⟩)
  have heq : S.filter (fun p ↦ p.1 = x) = (Finset.Ico a b).image g := by
    ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Ico, g]
    refine ⟨fun ⟨hu, hux⟩ ↦ ?_, ?_⟩
    · subst hux
      exact ⟨v.1, (hmem v).mp hu, Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt v.isLt))⟩
    · rintro ⟨y, ⟨hy1, hy2⟩, huv⟩; obtain ⟨hu, hv⟩ := Prod.ext_iff.mp huv
      dsimp at hu hv; subst hu hv
      refine ⟨(hmem _).mpr ⟨?_, ?_⟩, rfl⟩ <;> (dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
  rw [heq, Finset.card_image_of_injOn (fun y₁ hy₁ y₂ hy₂ h ↦ by
    simp only [Finset.coe_Ico, Set.mem_Ico] at hy₁ hy₂
    have := congrArg (fun z : Fin n × Fin n ↦ z.2.1) h
    dsimp [g] at this; rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this),
    Nat.card_Ico]

/-- Cardinality of `takVariableDiamond n k l`: `n ^ 2 - 2 * n - k - l + 4`. -/
theorem card_takVariableDiamond {n k l : ℕ} (hn : 4 ≤ n)
    (hk2 : 2 ≤ k) (hkn : k ≤ n - 2) (hl2 : 2 ≤ l) (hln : l ≤ n - 2) :
    (takVariableDiamond n k l).card = n ^ 2 - 2 * n - k - l + 4 := by
  let E : Finset (Fin n × Fin n) := Finset.univ \ takVariableDiamond n k l
  have hEs : E.card + (takVariableDiamond n k l).card = n * n := by
    simpa [E, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (takVariableDiamond n k l))
  have hcol : ∀ x : Fin n, (E.filter fun p ↦ p.1 = x).card =
      if x.1 = 0 then l else if x.1 = n - 1 then k else 2 := fun x ↦ by
    by_cases hx0 : x.1 = 0
    · simp only [hx0, ↓reduceIte]
      rw [card_col_slice_Ico (a := n - 1 - l) (b := n - 1) (by omega) x fun y ↦ by
        simp only [E, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_takVariableDiamond_iff,
          not_not]
        exact ⟨by rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> omega,
          fun ⟨h1, h2⟩ ↦ .inl ⟨hx0, h1, by omega⟩⟩]; omega
    · by_cases hxn : x.1 = n - 1
      · simp only [↓reduceIte, hxn]
        rw [card_col_slice_Ico (a := 1) (b := k + 1) (by omega) x fun y ↦ by
          simp only [E, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_takVariableDiamond_iff,
            not_not]
          exact ⟨by rintro (⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h⟩) <;> omega,
            fun ⟨h1, h2⟩ ↦ .inr (.inr ⟨hxn, h1, by omega⟩)⟩]
        simp only [Nat.add_sub_cancel]; split_ifs <;> omega
      · simp only [hx0, hxn, ↓reduceIte]
        let y2 := if x.1 ≤ n - 1 - l then n - 1 - l - x.1 else 0
        let y1 := if x.1 ≤ k then n - 1 else n - 1 + k - x.1
        have hlt12 : y2 < y1 ∧ y1 < n := by have := x.isLt; dsimp [y2, y1]; split_ifs <;> omega
        let p2 : Fin n × Fin n := (x, ⟨y2, by omega⟩); let p1 : Fin n × Fin n := (x, ⟨y1, by omega⟩)
        have hne : p2 ≠ p1 := fun h ↦ by
          have := congrArg (fun z : Fin n × Fin n ↦ z.2.1) h; dsimp [p2, p1] at this; omega
        rw [show E.filter (fun p ↦ p.1 = x) = {p2, p1} by
          ext ⟨a, b⟩; simp only [E, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
            mem_takVariableDiamond_iff, not_not, Finset.mem_insert, Finset.mem_singleton, p2, p1]
          refine ⟨?_, ?_⟩
          · rintro ⟨hmem, rfl⟩
            rcases hmem with ⟨h1, _⟩ | ⟨_, _, h2 | h1⟩ | ⟨h1, _⟩ <;> try omega
            exacts [.inl (Prod.ext rfl (Fin.ext h2)), .inr (Prod.ext rfl (Fin.ext h1))]
          · rintro (h | h) <;> obtain ⟨ha, hb⟩ := Prod.ext_iff.mp h <;> dsimp at ha hb <;>
              subst ha hb <;> exact ⟨.inr (.inl ⟨by omega, by omega, by simp [y2, y1]⟩), rfl⟩,
          Finset.card_pair hne]
  let z0 : Fin n := ⟨0, by omega⟩; let zn : Fin n := ⟨n - 1, by omega⟩
  have hzne : zn ≠ z0 := fun h ↦ by have := congrArg Fin.val h; dsimp [zn, z0] at this; omega
  have hEcard : E.card = 2 * n + k + l - 4 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      fun _ _ ↦ Finset.mem_univ _]
    simp_rw [hcol]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z0),
      ← Finset.add_sum_erase (Finset.univ.erase z0) _
        (Finset.mem_erase.mpr ⟨hzne, Finset.mem_univ zn⟩)]
    have hcongr : ∀ x ∈ (Finset.univ.erase z0).erase zn,
        (if x.1 = 0 then l else if x.1 = n - 1 then k else 2) = 2 := by
      intro x hx; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
      have h1 : x.1 ≠ 0 := fun h ↦ hx.2 (Fin.ext h)
      have h2 : x.1 ≠ n - 1 := fun h ↦ hx.1 (Fin.ext h)
      simp only [h1, ↓reduceIte, h2]
    have hrest : ∑ x ∈ (Finset.univ.erase z0).erase zn,
        (if x.1 = 0 then l else if x.1 = n - 1 then k else 2) = 2 * (n - 2) := by
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hzne, Finset.mem_univ zn⟩),
        Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin]
      simp only [smul_eq_mul]; omega
    have h0 : z0.1 = 0 := rfl; have hn1 : zn.1 = n - 1 := rfl; have hn1_ne : n - 1 ≠ 0 := by omega
    simp only [h0, ↓reduceIte, hn1, hn1_ne, hrest]; omega
  have h4n : 4 * n ≤ n * n := Nat.mul_le_mul_right n hn
  rw [sq]; omega

private def diamondBaseTag (n k l : ℕ) (z : Fin n × Fin n) : Fin 5 :=
  if z.1.1 = 0 ∧ z.2.1 = n - 1 then 0 else if z.1.1 = n - 1 ∧ z.2.1 = 0 then 1
  else if z.1.1 + z.2.1 < n - 1 - l then 2 else if n - 1 + k < z.1.1 + z.2.1 then 3 else 4

private def diamondMergeIdx (n : ℕ) (p : Fin n × Fin n) : Fin 4 :=
  if (p.1.1 = 0 ∧ p.2.1 = n - 2) ∨ (p.1.1 = 1 ∧ p.2.1 = n - 1) then 0
  else if (p.1.1 = n - 2 ∧ p.2.1 = 0) ∨ (p.1.1 = n - 1 ∧ p.2.1 = 1) then 1
  else if p.1.1 + p.2.1 ≤ n - 2 then 2 else 3

private def diamondStepTag (n k l : ℕ) (p z : Fin n × Fin n) : Fin 5 :=
  if (p.1.1 = 0 ∧ p.2.1 = n - 1) ∨ (p.1.1 = n - 1 ∧ p.2.1 = 0) then diamondBaseTag n k l z
  else if z = p then 4 else let t := diamondBaseTag n k l z
    if t.1 = (diamondMergeIdx n p).1 then 4 else t

private lemma diamondMergeIdx_spec {n k l : ℕ} (hn : 4 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n - 2)
    (hl2 : 2 ≤ l) (hln : l ≤ n - 2) {p : Fin n × Fin n} (hp : p ∉ takVariableDiamond n k l) :
    (diamondMergeIdx n p = 0 → (p.1.1 = 0 ∧ p.2.1 = n - 2) ∨ (p.1.1 = 1 ∧ p.2.1 = n - 1)) ∧
    (diamondMergeIdx n p = 1 → (p.1.1 = n - 2 ∧ p.2.1 = 0) ∨ (p.1.1 = n - 1 ∧ p.2.1 = 1)) ∧
    (diamondMergeIdx n p = 2 → p.1.1 ≤ n - 3 ∧ p.2.1 ≤ n - 3 ∧ p.1.1 + p.2.1 ≤ n - 3) ∧
    (diamondMergeIdx n p = 3 → 2 ≤ p.1.1 ∧ 2 ≤ p.2.1 ∧ n ≤ p.1.1 + p.2.1) := by
  rw [mem_takVariableDiamond_iff, not_not] at hp
  have := p.1.isLt; have := p.2.isLt; dsimp [diamondMergeIdx]
  split_ifs with h0 h1 h2
  · exact ⟨fun _ ↦ h0, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
      fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ h1, fun h ↦ absurd h (by decide),
      fun h ↦ absurd h (by decide)⟩
  · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun _ ↦ ?_,
      fun h ↦ absurd h (by decide)⟩
    simp only [not_or, not_and_or] at h0 h1; rcases h0 with ⟨h0a, _⟩; rcases h1 with ⟨h1a, _⟩
    rcases h0a with h0a | h0a <;> rcases h1a with h1a | h1a <;>
      rcases hp with ⟨_, ha, hb⟩ | ⟨_, _, h' | h'⟩ | ⟨_, ha, hb⟩ <;> (try split_ifs at *) <;>
      exact ⟨by omega, by omega, by omega⟩
  · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
      fun h ↦ absurd h (by decide), fun _ ↦ ?_⟩
    simp only [not_or, not_and_or] at h0 h1; rcases h0 with ⟨_, h0b⟩; rcases h1 with ⟨_, h1b⟩
    rcases h0b with h0b | h0b <;> rcases h1b with h1b | h1b <;>
      rcases hp with ⟨_, ha, hb⟩ | ⟨_, _, h' | h'⟩ | ⟨_, ha, hb⟩ <;> (try split_ifs at *) <;>
      exact ⟨by omega, by omega, by omega⟩

private lemma diamond_corner_no_adj {n k l : ℕ} (hn : 4 ≤ n) (hk2 : 2 ≤ k) (hl2 : 2 ≤ l)
    {p z : Fin n × Fin n} (hp : (p.1.1 = 0 ∧ p.2.1 = n - 1) ∨ (p.1.1 = n - 1 ∧ p.2.1 = 0))
    (hz : z ∈ takVariableDiamond n k l) : ¬ (rectGridGraph n n).Adj p z := by
  intro hadj; rw [mem_takVariableDiamond_iff] at hz; rw [rectGridGraph_adj_iff] at hadj
  rcases p with ⟨px, py⟩; rcases z with ⟨zx, zy⟩
  have := zx.isLt; have := zy.isLt
  rcases hadj with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> simp only [Fin.ext_iff] at h1 h2 <;> dsimp at *
  · rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · exact hz (.inl ⟨by clear hz; omega, by clear hz; omega, by clear hz; omega⟩)
    · exact hz (.inr (.inr ⟨by clear hz; omega, by clear hz; omega, by clear hz; omega⟩))
  · rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · exact hz (.inr (.inl ⟨by clear hz; omega, by clear hz; omega, .inr (by split_ifs <;> omega)⟩))
    · exact hz (.inr (.inl ⟨by clear hz; omega, by clear hz; omega, .inl (by split_ifs <;> omega)⟩))

private lemma diamondBaseTag_hadj {n k l : ℕ} (hn : 4 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n - 2)
    (hl2 : 2 ≤ l) (hln : l ≤ n - 2) {a b : Fin n × Fin n}
    (ha : a ∈ takVariableDiamond n k l) (hb : b ∈ takVariableDiamond n k l)
    (hab : (rectGridGraph n n).Adj a b) : diamondBaseTag n k l a = diamondBaseTag n k l b := by
  have hne : ∀ z ∈ takVariableDiamond n k l,
      z.1.1 + z.2.1 ≠ n - 1 - l ∧ z.1.1 + z.2.1 ≠ n - 1 + k := by
    intro z hz; rw [mem_takVariableDiamond_iff] at hz; have := z.1.isLt; have := z.2.isLt
    refine ⟨fun h ↦ hz ?_, fun h ↦ hz ?_⟩
    · by_cases h0 : z.1.1 = 0
      · exact .inl ⟨h0, by omega, by omega⟩
      · exact .inr (.inl ⟨by omega, by omega, .inl (by split_ifs <;> omega)⟩)
    · by_cases hn1 : z.1.1 = n - 1
      · exact .inr (.inr ⟨hn1, by omega, by omega⟩)
      · exact .inr (.inl ⟨by omega, by omega, .inr (by split_ifs <;> omega)⟩)
  obtain ⟨hal, hak⟩ := hne a ha; obtain ⟨hbl, hbk⟩ := hne b hb
  have hab' := hab; rw [rectGridGraph_adj_iff] at hab
  have := a.1.isLt; have := a.2.isLt; have := b.1.isLt; have := b.2.isLt
  have hd : a.1.1 + 1 = b.1.1 ∧ a.2.1 = b.2.1 ∨ b.1.1 + 1 = a.1.1 ∧ a.2.1 = b.2.1 ∨
      a.2.1 + 1 = b.2.1 ∧ a.1.1 = b.1.1 ∨ b.2.1 + 1 = a.2.1 ∧ a.1.1 = b.1.1 := by
    rcases hab with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> simp only [Fin.ext_iff] at h1 h2 <;> omega
  have ha0 : ¬ (a.1.1 = 0 ∧ a.2.1 = n - 1) :=
    fun h ↦ diamond_corner_no_adj hn hk2 hl2 (.inl h) hb hab'
  have hb0 : ¬ (b.1.1 = 0 ∧ b.2.1 = n - 1) :=
    fun h ↦ diamond_corner_no_adj hn hk2 hl2 (.inl h) ha hab'.symm
  have ha1 : ¬ (a.1.1 = n - 1 ∧ a.2.1 = 0) :=
    fun h ↦ diamond_corner_no_adj hn hk2 hl2 (.inr h) hb hab'
  have hb1 : ¬ (b.1.1 = n - 1 ∧ b.2.1 = 0) :=
    fun h ↦ diamond_corner_no_adj hn hk2 hl2 (.inr h) ha hab'.symm
  dsimp [diamondBaseTag]; simp only [ha0, hb0, ha1, hb1, ↓reduceIte]
  split_ifs <;> omega

private lemma diamondStepTag_hadj {n k l : ℕ} (hn : 4 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n - 2)
    (hl2 : 2 ≤ l) (hln : l ≤ n - 2) {p : Fin n × Fin n} (hp : p ∉ takVariableDiamond n k l) :
    ∀ u ∈ insert p (takVariableDiamond n k l), ∀ v ∈ insert p (takVariableDiamond n k l),
      (rectGridGraph n n).Adj u v → diamondStepTag n k l p u = diamondStepTag n k l p v := by
  by_cases hpc : (p.1.1 = 0 ∧ p.2.1 = n - 1) ∨ (p.1.1 = n - 1 ∧ p.2.1 = 0)
  · intro u hu v hv huv; dsimp [diamondStepTag]; simp only [hpc, ↓reduceIte]
    rcases Finset.mem_insert.mp hu with rfl | huS <;>
      rcases Finset.mem_insert.mp hv with rfl | hvS
    · exact absurd huv ((rectGridGraph n n).loopless.irrefl _)
    · exact absurd huv (diamond_corner_no_adj hn hk2 hl2 hpc hvS)
    · exact absurd huv.symm (diamond_corner_no_adj hn hk2 hl2 hpc huS)
    · exact diamondBaseTag_hadj hn hk2 hkn hl2 hln huS hvS huv
  · have hm := diamondMergeIdx_spec hn hk2 hkn hl2 hln hp
    have hstep_p : ∀ {v : Fin n × Fin n}, v ∈ takVariableDiamond n k l →
        (rectGridGraph n n).Adj p v → diamondStepTag n k l p p = diamondStepTag n k l p v := by
      intro v hv hpv; rw [rectGridGraph_adj_iff] at hpv
      have := p.1.isLt; have := p.2.isLt; have := v.1.isLt; have := v.2.isLt
      have hpv' : p.1.1 + 1 = v.1.1 ∧ p.2.1 = v.2.1 ∨ v.1.1 + 1 = p.1.1 ∧ p.2.1 = v.2.1 ∨
          p.2.1 + 1 = v.2.1 ∧ p.1.1 = v.1.1 ∨ v.2.1 + 1 = p.2.1 ∧ p.1.1 = v.1.1 := by
        rcases hpv with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> simp only [Fin.ext_iff] at h1 h2 <;> omega
      have hvp : v ≠ p := fun h ↦ hp (h ▸ hv)
      have hor : diamondBaseTag n k l v = 4 ∨
          (diamondBaseTag n k l v).1 = (diamondMergeIdx n p).1 := by
        generalize hidx : diamondMergeIdx n p = idx; fin_cases idx
        · have h := hm.1 hidx; dsimp [diamondBaseTag]; split_ifs <;> simp_all <;> omega
        · have h := hm.2.1 hidx; dsimp [diamondBaseTag]; split_ifs <;> simp_all <;> omega
        · have h := hm.2.2.1 hidx; dsimp [diamondBaseTag]; split_ifs <;> simp_all <;> omega
        · have h := hm.2.2.2 hidx; dsimp [diamondBaseTag]; split_ifs <;> simp_all <;> omega
      dsimp [diamondStepTag]; simp only [hpc, ↓reduceIte, hvp]
      rcases hor with h4 | hm'
      · rw [h4]; dsimp; split_ifs <;> rfl
      · simp only [hm', ↓reduceIte]
    intro u hu v hv huv
    rcases Finset.mem_insert.mp hu with hu_eq | huS <;>
      rcases Finset.mem_insert.mp hv with hv_eq | hvS
    · subst hu_eq hv_eq; exact absurd huv ((rectGridGraph n n).loopless.irrefl _)
    · subst hu_eq; exact hstep_p hvS huv
    · subst hv_eq; exact (hstep_p huS huv.symm).symm
    · have hup : u ≠ p := fun h ↦ hp (h ▸ huS); have hvp : v ≠ p := fun h ↦ hp (h ▸ hvS)
      dsimp [diamondStepTag]
      simp only [hpc, hup, hvp, ↓reduceIte, diamondBaseTag_hadj hn hk2 hkn hl2 hln huS hvS huv]

private lemma diamondStepTag_hsep {n k l : ℕ} (hn : 4 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n - 2)
    (hl2 : 2 ≤ l) (hln : l ≤ n - 2) {p : Fin n × Fin n} (hp : p ∉ takVariableDiamond n k l) :
    ∀ u ∈ insert p (takVariableDiamond n k l), ∀ v ∈ insert p (takVariableDiamond n k l),
      diamondStepTag n k l p u = diamondStepTag n k l p v →
      ¬ (u.1.val = 0 ∧ v.1.val = n - 1) ∧ ¬ (u.2.val = 0 ∧ v.2.val = n - 1) := by
  have hpE := mt (@mem_takVariableDiamond_iff n k l p).mpr hp; rw [not_not] at hpE
  have hp1 := p.1.isLt; have hp2 := p.2.isLt
  by_cases hpc : (p.1.1 = 0 ∧ p.2.1 = n - 1) ∨ (p.1.1 = n - 1 ∧ p.2.1 = 0)
  · have hbd : ∀ z ∈ insert p (takVariableDiamond n k l),
        (z.1.1 = 0 → diamondBaseTag n k l z = 0 ∨ diamondBaseTag n k l z = 2) ∧
        (z.1.1 = n - 1 → diamondBaseTag n k l z = 1 ∨ diamondBaseTag n k l z = 3) ∧
        (z.2.1 = 0 → diamondBaseTag n k l z = 1 ∨ diamondBaseTag n k l z = 2) ∧
        (z.2.1 = n - 1 → diamondBaseTag n k l z = 0 ∨ diamondBaseTag n k l z = 3) := by
      intro z hz; have hz1 := z.1.isLt; have hz2 := z.2.isLt
      rcases Finset.mem_insert.mp hz with rfl | hzS
      · dsimp [diamondBaseTag]; refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
          (split_ifs <;> omega)
      · rw [mem_takVariableDiamond_iff] at hzS; dsimp [diamondBaseTag]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
        · have : z.2.1 = n - 1 ∨ z.2.1 < n - 1 - l := by
            by_contra h'; rw [not_or] at h'; exact hzS (.inl ⟨h, by omega, by omega⟩)
          split_ifs <;> omega
        · have : z.2.1 = 0 ∨ k < z.2.1 := by
            by_contra h'; rw [not_or] at h'; exact hzS (.inr (.inr ⟨h, by omega, by omega⟩))
          split_ifs <;> omega
        · have : z.1.1 = n - 1 ∨ z.1.1 < n - 1 - l := by
            by_contra h'; rw [not_or] at h'
            exact hzS (.inr (.inl ⟨by omega, by omega, .inl (by split_ifs <;> omega)⟩))
          split_ifs <;> omega
        · have : z.1.1 = 0 ∨ k < z.1.1 := by
            by_contra h'; rw [not_or] at h'
            exact hzS (.inr (.inl ⟨by omega, by omega, .inr (by split_ifs <;> omega)⟩))
          split_ifs <;> omega
    intro u hu v hv heq; dsimp [diamondStepTag] at heq; simp only [hpc, ↓reduceIte] at heq
    refine ⟨fun ⟨hu0, hvn⟩ ↦ ?_, fun ⟨hu0, hvn⟩ ↦ ?_⟩
    · rcases (hbd u hu).1 hu0 with h | h <;> rcases (hbd v hv).2.1 hvn with g | g <;>
        rw [h, g] at heq <;> exact absurd heq (by decide)
    · rcases (hbd u hu).2.2.1 hu0 with h | h <;> rcases (hbd v hv).2.2.2 hvn with g | g <;>
        rw [h, g] at heq <;> exact absurd heq (by decide)
  · have hms : ∀ (t : Fin 5) (m : Fin 4), t.1 = m.1 →
        (if t.1 = (diamondMergeIdx n p).1 then (4 : Fin 5) else t) = t ∨
        ((if t.1 = (diamondMergeIdx n p).1 then (4 : Fin 5) else t) = 4 ∧
          diamondMergeIdx n p = m) := by
      intro t m htm; by_cases hm : diamondMergeIdx n p = m
      · exact .inr ⟨by simp [hm, htm], hm⟩
      · have hne : t.1 ≠ (diamondMergeIdx n p).1 := fun h ↦ hm (Fin.ext (h.symm.trans htm))
        exact .inl (by simp [hne])
    have hcls : ∀ {z : Fin n × Fin n} (a b : Fin 5) (m1 m2 : Fin 4), a.1 = m1.1 → b.1 = m2.1 →
        (z = p → diamondMergeIdx n p = m1 ∨ diamondMergeIdx n p = m2) →
        (z ≠ p → diamondBaseTag n k l z = a ∨ diamondBaseTag n k l z = b) →
        diamondStepTag n k l p z = a ∨ diamondStepTag n k l p z = b ∨
        (diamondStepTag n k l p z = 4 ∧ (diamondMergeIdx n p = m1 ∨ diamondMergeIdx n p = m2)) := by
      intro z a b m1 m2 ham hbm hp_m hbase
      by_cases hzp : z = p
      · refine .inr (.inr ⟨?_, hp_m hzp⟩)
        dsimp [diamondStepTag]; simp only [hpc, hzp, ↓reduceIte]
      · dsimp [diamondStepTag]; simp only [hpc, hzp, ↓reduceIte]
        rcases hbase hzp with ha | hb
        · rw [ha]; rcases hms a m1 ham with h | ⟨h, hm⟩
          · exact .inl h
          · exact .inr (.inr ⟨h, .inl hm⟩)
        · rw [hb]; rcases hms b m2 hbm with h | ⟨h, hm⟩
          · exact .inr (.inl h)
          · exact .inr (.inr ⟨h, .inr hm⟩)
    have hx0_cls : ∀ {z : Fin n × Fin n}, z ∈ insert p (takVariableDiamond n k l) → z.1.1 = 0 →
        diamondStepTag n k l p z = 0 ∨ diamondStepTag n k l p z = 2 ∨
        (diamondStepTag n k l p z = 4 ∧ (diamondMergeIdx n p = 0 ∨ diamondMergeIdx n p = 2)) := by
      intro z hz hx0; have hz2 := z.2.isLt
      refine hcls 0 2 0 2 rfl rfl (fun hzp ↦ ?_) (fun hzp ↦ ?_)
      · rw [hzp] at hx0; by_cases h0 : diamondMergeIdx n p = 0; · exact .inl h0
        exact .inr (by dsimp [diamondMergeIdx] at h0 ⊢; split_ifs at h0 ⊢ <;> omega)
      · have hzS := (Finset.mem_insert.mp hz).resolve_left hzp
        rw [mem_takVariableDiamond_iff] at hzS
        have : z.2.1 = n - 1 ∨ z.2.1 < n - 1 - l := by
          by_contra h'; rw [not_or] at h'; exact hzS (.inl ⟨hx0, by omega, by omega⟩)
        dsimp [diamondBaseTag]; split_ifs <;> omega
    have hxn_cls : ∀ {z : Fin n × Fin n}, z ∈ insert p (takVariableDiamond n k l) →
        z.1.1 = n - 1 → diamondStepTag n k l p z = 1 ∨ diamondStepTag n k l p z = 3 ∨
        (diamondStepTag n k l p z = 4 ∧ (diamondMergeIdx n p = 1 ∨ diamondMergeIdx n p = 3)) := by
      intro z hz hxn; have hz2 := z.2.isLt
      refine hcls 1 3 1 3 rfl rfl (fun hzp ↦ ?_) (fun hzp ↦ ?_)
      · rw [hzp] at hxn; by_cases h1 : diamondMergeIdx n p = 1; · exact .inl h1
        exact .inr (by dsimp [diamondMergeIdx] at h1 ⊢; split_ifs at h1 ⊢ <;> omega)
      · have hzS := (Finset.mem_insert.mp hz).resolve_left hzp
        rw [mem_takVariableDiamond_iff] at hzS
        have : z.2.1 = 0 ∨ k < z.2.1 := by
          by_contra h'; rw [not_or] at h'; exact hzS (.inr (.inr ⟨hxn, by omega, by omega⟩))
        dsimp [diamondBaseTag]; split_ifs <;> omega
    have hy0_cls : ∀ {z : Fin n × Fin n}, z ∈ insert p (takVariableDiamond n k l) → z.2.1 = 0 →
        diamondStepTag n k l p z = 1 ∨ diamondStepTag n k l p z = 2 ∨
        (diamondStepTag n k l p z = 4 ∧ (diamondMergeIdx n p = 1 ∨ diamondMergeIdx n p = 2)) := by
      intro z hz hy0; have hz1 := z.1.isLt
      refine hcls 1 2 1 2 rfl rfl (fun hzp ↦ ?_) (fun hzp ↦ ?_)
      · rw [hzp] at hy0; by_cases h1 : diamondMergeIdx n p = 1; · exact .inl h1
        exact .inr (by dsimp [diamondMergeIdx] at h1 ⊢; split_ifs at h1 ⊢ <;> omega)
      · have hzS := (Finset.mem_insert.mp hz).resolve_left hzp
        rw [mem_takVariableDiamond_iff] at hzS
        have : z.1.1 = n - 1 ∨ z.1.1 < n - 1 - l := by
          by_contra h'; rw [not_or] at h'
          exact hzS (.inr (.inl ⟨by omega, by omega, .inl (by split_ifs <;> omega)⟩))
        dsimp [diamondBaseTag]; split_ifs <;> omega
    have hyn_cls : ∀ {z : Fin n × Fin n}, z ∈ insert p (takVariableDiamond n k l) →
        z.2.1 = n - 1 → diamondStepTag n k l p z = 0 ∨ diamondStepTag n k l p z = 3 ∨
        (diamondStepTag n k l p z = 4 ∧ (diamondMergeIdx n p = 0 ∨ diamondMergeIdx n p = 3)) := by
      intro z hz hyn; have hz1 := z.1.isLt
      refine hcls 0 3 0 3 rfl rfl (fun hzp ↦ ?_) (fun hzp ↦ ?_)
      · rw [hzp] at hyn; by_cases h0 : diamondMergeIdx n p = 0; · exact .inl h0
        exact .inr (by dsimp [diamondMergeIdx] at h0 ⊢; split_ifs at h0 ⊢ <;> omega)
      · have hzS := (Finset.mem_insert.mp hz).resolve_left hzp
        rw [mem_takVariableDiamond_iff] at hzS
        have : z.1.1 = 0 ∨ k < z.1.1 := by
          by_contra h'; rw [not_or] at h'
          exact hzS (.inr (.inl ⟨by omega, by omega, .inr (by split_ifs <;> omega)⟩))
        dsimp [diamondBaseTag]; split_ifs <;> omega
    intro u hu v hv heq; refine ⟨?_, ?_⟩
    · rintro ⟨hu0, hvn⟩
      rcases hx0_cls hu hu0 with h | h | ⟨h, hm1⟩ <;>
        rcases hxn_cls hv hvn with g | g | ⟨g, hm2⟩ <;> rw [h, g] at heq
      all_goals
        first
        | exact absurd heq (by decide)
        | (rcases hm1 with a | a <;> rcases hm2 with b | b <;>
            exact absurd (a.symm.trans b) (by decide))
    · rintro ⟨hu0, hvn⟩
      rcases hy0_cls hu hu0 with h | h | ⟨h, hm1⟩ <;>
        rcases hyn_cls hv hvn with g | g | ⟨g, hm2⟩ <;> rw [h, g] at heq
      all_goals
        first
        | exact absurd heq (by decide)
        | (rcases hm1 with a | a <;> rcases hm2 with b | b <;>
            exact absurd (a.symm.trans b) (by decide))

/-- Every `takVariableDiamond n k l` (`4 ≤ n`, `2 ≤ k, l ≤ n - 2`) is a penult of
`takDigraph n`. -/
theorem isPenult_takVariableDiamond {n k l : ℕ} (hn : 4 ≤ n)
    (hk2 : 2 ≤ k) (hkn : k ≤ n - 2) (hl2 : 2 ≤ l) (hln : l ≤ n - 2) :
    IsPenult (takDigraph n) (takVariableDiamond n k l) := by
  rw [isPenult_takDigraph_iff (by omega)]
  have hp0 : (⟨0, by omega⟩, ⟨n - 2, by omega⟩) ∉ takVariableDiamond n k l := by
    rw [mem_takVariableDiamond_iff, not_not]; left; refine ⟨rfl, ?_, le_rfl⟩; dsimp; omega
  refine ⟨fun hW ↦ not_isTakWin_of_componentTag (diamondStepTag n k l _)
      (diamondStepTag_hadj hn hk2 hkn hl2 hln hp0)
      (diamondStepTag_hsep hn hk2 hkn hl2 hln hp0)
      (hW.mono (Finset.subset_insert _ _)), fun p hp ↦ ?_⟩
  refine ⟨not_isTakWin_of_componentTag (diamondStepTag n k l p)
    (diamondStepTag_hadj hn hk2 hkn hl2 hln hp)
    (diamondStepTag_hsep hn hk2 hkn hl2 hln hp), ?_⟩
  have hpE := mt (@mem_takVariableDiamond_iff n k l p).mpr hp
  rw [not_not] at hpE; have hp1 := p.1.isLt; have hp2 := p.2.isLt
  by_cases hmid : 1 ≤ p.1.1 ∧ p.1.1 ≤ n - 2
  · let y2 := if p.1.1 ≤ n - 1 - l then n - 1 - l - p.1.1 else 0
    let y1 := if p.1.1 ≤ k then n - 1 else n - 1 + k - p.1.1
    let qy := if p.2.1 = y2 then y1 else y2
    let q : Fin n × Fin n := (p.1, ⟨qy, by dsimp [qy, y2, y1]; split_ifs <;> omega⟩)
    have hqp : q ≠ p := fun h ↦ by
      have := congrArg (fun z : Fin n × Fin n ↦ z.2.1) h; dsimp [q, qy, y2, y1] at this
      rcases hpE with ⟨h1, _⟩ | ⟨_, _, h2 | h1⟩ | ⟨h1, _⟩ <;> split_ifs at * <;> omega
    have hqS : q ∉ takVariableDiamond n k l := by
      rw [mem_takVariableDiamond_iff, not_not]
      exact .inr (.inl ⟨hmid.1, hmid.2, by dsimp [q, qy, y2, y1]; split_ifs <;> simp⟩)
    refine ⟨q, fun h ↦ hqS ((Finset.mem_insert.mp h).resolve_left hqp),
      isTakWin_iff.mpr (.inr (isTakVertWin_of_mem_col (by omega) p.1 fun y ↦ ?_))⟩
    by_cases hyS : (p.1, y) ∈ takVariableDiamond n k l
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyS)
    · rw [mem_takVariableDiamond_iff, not_not] at hyS; dsimp at hyS
      have hys : y.1 = p.2.1 ∨ y.1 = q.2.1 := by
        rcases hyS with ⟨h1, _⟩ | ⟨_, _, hy2 | hy1⟩ | ⟨h1, _⟩ <;>
          rcases hpE with ⟨h1', _⟩ | ⟨_, _, h2' | h1'⟩ | ⟨h1', _⟩ <;>
          first | omega | (dsimp [q, qy]; split_ifs <;> omega)
      rcases hys with hy | hy
      · rw [show (p.1, y) = p from Prod.ext rfl (Fin.ext hy)]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · rw [show (p.1, y) = q from Prod.ext rfl (Fin.ext hy)]; exact Finset.mem_insert_self _ _
  · have hrow2 : 1 ≤ p.2.1 ∧ p.2.1 ≤ n - 2 := by
      rcases hpE with ⟨_, h1, h2⟩ | ⟨h1, h2, _⟩ | ⟨_, h1, h2⟩ <;> omega
    let xL := if p.2.1 < n - 1 - l then n - 1 - l - p.2.1 else 0
    let xR := if p.2.1 ≤ k then n - 1 else n - 1 + k - p.2.1
    let qx := if p.1.1 = xL then xR else xL
    let q : Fin n × Fin n := (⟨qx, by dsimp [qx, xL, xR]; split_ifs <;> omega⟩, p.2)
    have hqp : q ≠ p := fun h ↦ by
      have := congrArg (fun z : Fin n × Fin n ↦ z.1.1) h; dsimp [q, qx, xL, xR] at this
      rcases hpE with ⟨h1, _⟩ | ⟨_, _⟩ | ⟨h1, _⟩ <;> split_ifs at * <;> omega
    have hqx_cases : q.1.1 = 0 ∨ q.1.1 = n - 1 ∨
        (1 ≤ q.1.1 ∧ q.1.1 ≤ n - 2 ∧
          ((p.2.1 = if q.1.1 ≤ n - 1 - l then n - 1 - l - q.1.1 else 0) ∨
           p.2.1 = if q.1.1 ≤ k then n - 1 else n - 1 + k - q.1.1)) := by
      dsimp [q, qx, xL, xR]; split_ifs <;> omega
    have hqS : q ∉ takVariableDiamond n k l := by
      rw [mem_takVariableDiamond_iff, not_not]; dsimp [q]
      rcases hqx_cases with h0 | hn1 | hmid'
      · exact .inl ⟨h0, by dsimp [q, qx, xL, xR] at h0; split_ifs at h0 <;> omega, hrow2.2⟩
      · refine .inr (.inr ⟨hn1, hrow2.1, ?_⟩)
        dsimp [q, qx, xL, xR] at hn1; split_ifs at hn1 <;> omega
      · exact .inr (.inl hmid')
    refine ⟨q, fun h ↦ hqS ((Finset.mem_insert.mp h).resolve_left hqp),
      isTakWin_iff.mpr (.inl (isTakHorizWin_of_mem_row (by omega) p.2 fun x ↦ ?_))⟩
    by_cases hxS : (x, p.2) ∈ takVariableDiamond n k l
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxS)
    · rw [mem_takVariableDiamond_iff, not_not] at hxS; dsimp at hxS
      have hxs : x.1 = xL ∨ x.1 = xR := by
        rcases hxS with ⟨h1, _, h3⟩ | ⟨_, _, hx2 | hx1⟩ | ⟨h1, _, h3⟩
        · left; dsimp [xL]; simp only [show ¬ (p.2.1 < n - 1 - l) by omega, ↓reduceIte]; exact h1
        · left; dsimp [xL]; split_ifs at hx2 ⊢ <;> omega
        · right; dsimp [xR]; split_ifs at hx1 ⊢ <;> omega
        · right; dsimp [xR]; simp only [h3, ↓reduceIte]; exact h1
      have hps : p.1.1 = xL ∨ p.1.1 = xR := by
        rcases hpE with ⟨h1, _, h3⟩ | ⟨_, _⟩ | ⟨h1, _, h3⟩
        · left; dsimp [xL]; simp only [show ¬ (p.2.1 < n - 1 - l) by omega, ↓reduceIte]; exact h1
        · omega
        · right; dsimp [xR]; simp only [h3, ↓reduceIte]; exact h1
      have hq1_eq : q.1.1 = if p.1.1 = xL then xR else xL := rfl
      have hxq : x.1 = p.1.1 ∨ x.1 = q.1.1 := by
        by_cases hpxL : p.1.1 = xL <;> simp only [hq1_eq, hpxL, ↓reduceIte] <;>
          rcases hxs with hx | hx <;> rcases hps with hp' | hp' <;> omega
      rcases hxq with hx | hx
      · rw [show (x, p.2) = p from Prod.ext (Fin.ext hx) rfl]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · rw [show (x, p.2) = q from Prod.ext (Fin.ext hx) rfl]; exact Finset.mem_insert_self _ _

/-- First L-Snake Tak penult (`fig:intermediate penults` (b)) with `(n - 2) ^ 2 + 2` tokens. -/
def takLSnakeA (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦
  (p.1.1 < n - 2 ∧ p.2.1 < n - 2) ∨
  (p.1.1 = n - 2 ∧ p.2.1 = n - 2) ∨ (p.1.1 = n - 1 ∧ p.2.1 = n - 1)

/-- Definitional unfolding of `takLSnakeA`. -/
lemma takLSnakeA_def (n : ℕ) : takLSnakeA n = Finset.univ.filter fun p ↦
    (p.1.1 < n - 2 ∧ p.2.1 < n - 2) ∨
    (p.1.1 = n - 2 ∧ p.2.1 = n - 2) ∨ (p.1.1 = n - 1 ∧ p.2.1 = n - 1) := by rfl

/-- Second L-Snake Tak penult (`fig:intermediate penults` (c)) with `(n - 2) ^ 2 + 3` tokens. -/
def takLSnakeB (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦
  (p.1.1 < n - 2 ∧ p.2.1 < n - 2) ∨ (p.1.1 = n - 1 ∧ p.2.1 = n - 2) ∨
  (p.1.1 = n - 2 ∧ p.2.1 = n - 1) ∨ (p.1.1 = n - 1 ∧ p.2.1 = n - 1)

/-- Definitional unfolding of `takLSnakeB`. -/
lemma takLSnakeB_def (n : ℕ) : takLSnakeB n = Finset.univ.filter fun p ↦
    (p.1.1 < n - 2 ∧ p.2.1 < n - 2) ∨ (p.1.1 = n - 1 ∧ p.2.1 = n - 2) ∨
    (p.1.1 = n - 2 ∧ p.2.1 = n - 1) ∨ (p.1.1 = n - 1 ∧ p.2.1 = n - 1) := by rfl

private lemma card_subgrid_lt {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 < n - 2 ∧ p.2.1 < n - 2).card =
      (n - 2) ^ 2 := by
  let I : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ x.1 < n - 2
  have hI : I.card = n - 2 := by
    have heq : I = Finset.univ.map ⟨fun x : Fin (n - 2) ↦ ⟨x.1, by omega⟩,
        fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
      ext x; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun h ↦ ⟨⟨x.1, h⟩, Fin.ext rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.isLt⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hprod : Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1.1 < n - 2 ∧ p.2.1 < n - 2) =
      I ×ˢ I := by ext ⟨x, y⟩; simp [I]
  rw [hprod, Finset.card_product, hI, sq]

/-- Cardinality of `takLSnakeA n` (`4 ≤ n`): `(n - 2) ^ 2 + 2`. -/
theorem card_takLSnakeA {n : ℕ} (hn : 4 ≤ n) : (takLSnakeA n).card = (n - 2) ^ 2 + 2 := by
  let sq := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 < n - 2 ∧ p.2.1 < n - 2
  let a : Fin n × Fin n := (⟨n - 2, by omega⟩, ⟨n - 2, by omega⟩)
  let b : Fin n × Fin n := (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩)
  rw [show takLSnakeA n = insert b (insert a sq) by
    ext ⟨x, y⟩; simp only [takLSnakeA_def, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, sq, a, b, Prod.ext_iff, Fin.ext_iff]; tauto,
    Finset.card_insert_of_notMem (by simp [sq, a, b]; omega),
    Finset.card_insert_of_notMem (by simp [sq, a]), card_subgrid_lt (by omega)]
/-- Cardinality of `takLSnakeB n` (`4 ≤ n`): `(n - 2) ^ 2 + 3`. -/
theorem card_takLSnakeB {n : ℕ} (hn : 4 ≤ n) : (takLSnakeB n).card = (n - 2) ^ 2 + 3 := by
  let sq := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 < n - 2 ∧ p.2.1 < n - 2
  let a : Fin n × Fin n := (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩)
  let b : Fin n × Fin n := (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)
  let c : Fin n × Fin n := (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩)
  rw [show takLSnakeB n = insert c (insert b (insert a sq)) by
    ext ⟨x, y⟩; simp only [takLSnakeB_def, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, sq, a, b, c, Prod.ext_iff, Fin.ext_iff]; tauto,
    Finset.card_insert_of_notMem (by simp [sq, a, b, c]; omega),
    Finset.card_insert_of_notMem (by simp [sq, a, b]; omega),
    Finset.card_insert_of_notMem (by simp [sq, a]), card_subgrid_lt (by omega)]

private lemma isTakWin_lsnake_outer {n : ℕ} (hn : 4 ≤ n) {S : Finset (Fin n × Fin n)}
    (hmem : ∀ z : Fin n × Fin n, z.1.1 < n - 2 ∨ z.2.1 < n - 2 →
      (z ∈ S ↔ z.1.1 < n - 2 ∧ z.2.1 < n - 2))
    {p : Fin n × Fin n} (hp : p ∉ S) (hlt : p.1.1 < n - 2 ∨ p.2.1 < n - 2) :
    ∃ q ∉ insert p S, IsTakWin n (insert q (insert p S)) := by
  have hp1 := p.1.isLt; have hp2 := p.2.isLt
  by_cases hpy : p.2.1 < n - 2
  · have hpx : n - 2 ≤ p.1.1 :=
      by_contra fun hlt' ↦ hp ((hmem p (.inl (by omega))).mpr ⟨by omega, hpy⟩)
    let qx := if p.1.1 = n - 2 then n - 1 else n - 2
    let q : Fin n × Fin n := (⟨qx, by dsimp [qx]; split_ifs <;> omega⟩, p.2)
    have hqp : q ≠ p := fun h ↦ by
      have := congrArg (fun z : Fin n × Fin n ↦ z.1.1) h; dsimp [q, qx] at this
      split_ifs at this <;> omega
    have hqS : q ∉ S := fun h ↦ by
      have h1 := (hmem q (.inr hpy)).mp h; dsimp [q, qx] at h1; split_ifs at h1 <;> omega
    refine ⟨q, fun h ↦ hqS ((Finset.mem_insert.mp h).resolve_left hqp),
      isTakWin_iff.mpr (.inl (isTakHorizWin_of_mem_row (by omega) p.2 fun x ↦ ?_))⟩
    by_cases hx : x.1 < n - 2
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        ((hmem (x, p.2) (.inl hx)).mpr ⟨hx, hpy⟩))
    · have := x.isLt; by_cases hxp : x.1 = p.1.1
      · exact (show (x, p.2) = p from Prod.ext (Fin.ext hxp) rfl) ▸
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · have hxq : x.1 = qx := by dsimp [qx]; split_ifs <;> omega
        exact (show (x, p.2) = q from Prod.ext (Fin.ext hxq) rfl) ▸ Finset.mem_insert_self _ _
  · have hpx : p.1.1 < n - 2 := hlt.resolve_right hpy
    let qy := if p.2.1 = n - 2 then n - 1 else n - 2
    let q : Fin n × Fin n := (p.1, ⟨qy, by dsimp [qy]; split_ifs <;> omega⟩)
    have hqp : q ≠ p := fun h ↦ by
      have := congrArg (fun z : Fin n × Fin n ↦ z.2.1) h; dsimp [q, qy] at this
      split_ifs at this <;> omega
    have hqS : q ∉ S := fun h ↦ by
      have h1 := (hmem q (.inl hpx)).mp h; dsimp [q, qy] at h1; split_ifs at h1 <;> omega
    refine ⟨q, fun h ↦ hqS ((Finset.mem_insert.mp h).resolve_left hqp),
      isTakWin_iff.mpr (.inr (isTakVertWin_of_mem_col (by omega) p.1 fun y ↦ ?_))⟩
    by_cases hy : y.1 < n - 2
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        ((hmem (p.1, y) (.inr hy)).mpr ⟨hpx, hy⟩))
    · have := y.isLt; by_cases hyp : y.1 = p.2.1
      · exact (show (p.1, y) = p from Prod.ext rfl (Fin.ext hyp)) ▸
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · have hyq : y.1 = qy := by dsimp [qy]; split_ifs <;> omega
        exact (show (p.1, y) = q from Prod.ext rfl (Fin.ext hyq)) ▸ Finset.mem_insert_self _ _

private lemma exists_walk_append3 {n : ℕ} {T : Finset (Fin n × Fin n)} {s a b c d : Fin n × Fin n}
    (hw : ∃ w : (rectGridGraph n n).Walk s a, ∀ z ∈ w.support, z ∈ T)
    (hab : (rectGridGraph n n).Adj a b) (hbc : (rectGridGraph n n).Adj b c)
    (hcd : (rectGridGraph n n).Adj c d) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T) :
    ∃ w : (rectGridGraph n n).Walk s d, ∀ z ∈ w.support, z ∈ T := by
  obtain ⟨w, hw⟩ := hw
  refine ⟨w.append (.cons hab (.cons hbc (.cons hcd .nil))), fun z hz ↦ ?_⟩
  rcases List.mem_append.mp (SimpleGraph.Walk.support_append _ _ ▸ hz) with h | h
  · exact hw z h
  · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
      List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> assumption

private lemma grid_adj_nat {n : ℕ} {u v : Fin n × Fin n} (huv : (rectGridGraph n n).Adj u v) :
    (u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1) ∧ u.2.1 = v.2.1 ∨
    (u.2.1 + 1 = v.2.1 ∨ v.2.1 + 1 = u.2.1) ∧ u.1.1 = v.1.1 := by
  rw [rectGridGraph_adj_iff] at huv
  rcases huv with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> simp only [Fin.ext_iff] at h1 h2 <;> omega

private lemma not_isTakWin_of_two_tag {n : ℕ} (hn : 4 ≤ n) {T : Finset (Fin n × Fin n)}
    (f : Fin n × Fin n → Fin 2)
    (h0 : ∀ z ∈ T, f z = 0 → z.1.1 ≤ n - 2 ∧ z.2.1 ≤ n - 2)
    (h1 : ∀ z ∈ T, f z = 1 → 1 ≤ z.1.1 ∧ 1 ≤ z.2.1)
    (hadj01 : ∀ u ∈ T, ∀ v ∈ T, (rectGridGraph n n).Adj u v → f u = 0 → f v = 1 → False) :
    ¬ IsTakWin n T := by
  refine not_isTakWin_of_componentTag f (fun u hu v hv huv ↦ ?_) (fun u hu v hv heq ↦ ?_)
  · match hfu : f u, hfv : f v with
    | 0, 0 | 1, 1 => rfl
    | 0, 1 => exact False.elim (hadj01 u hu v hv huv hfu hfv)
    | 1, 0 => exact False.elim (hadj01 v hv u hu huv.symm hfv hfu)
  · rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
    match hfu : f (ux, uy) with
    | 0 => have := h0 (ux, uy) hu hfu; have := h0 (vx, vy) hv (heq.symm.trans hfu); dsimp at *
           exact ⟨by omega, by omega⟩
    | 1 => have := h1 (ux, uy) hu hfu; have := h1 (vx, vy) hv (heq.symm.trans hfu); dsimp at *
           exact ⟨by omega, by omega⟩

private lemma not_isTakWin_insert_isolated {n m : ℕ} (hn : 4 ≤ n) {S : Finset (Fin n × Fin n)}
    {p : Fin n × Fin n} (hp : p ∉ S) (hiso : ∀ z ∈ S, ¬ (rectGridGraph n n).Adj p z)
    (base : Fin n × Fin n → Fin m)
    (hadj : ∀ u ∈ S, ∀ v ∈ S, (rectGridGraph n n).Adj u v → base u = base v)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, base u = base v →
      ¬ (u.1.val = 0 ∧ v.1.val = n - 1) ∧ ¬ (u.2.val = 0 ∧ v.2.val = n - 1)) :
    ¬ IsTakWin n (insert p S) := by
  let f : Fin n × Fin n → Fin (m + 1) := fun z ↦ if z = p then Fin.last m else (base z).castSucc
  refine not_isTakWin_of_componentTag f (fun u hu v hv huv ↦ ?_) (fun u hu v hv heq ↦ ?_)
  · rcases Finset.mem_insert.mp hu with rfl | huS <;> rcases Finset.mem_insert.mp hv with rfl | hvS
    · exact absurd huv ((rectGridGraph n n).loopless.irrefl _)
    · exact absurd huv (hiso v hvS)
    · exact absurd huv.symm (hiso u huS)
    · have hup : u ≠ p := fun h ↦ hp (h ▸ huS); have hvp : v ≠ p := fun h ↦ hp (h ▸ hvS)
      dsimp [f]; simp only [hup, hvp, ↓reduceIte, hadj u huS v hvS huv]
  · rcases Finset.mem_insert.mp hu with rfl | huS <;> rcases Finset.mem_insert.mp hv with rfl | hvS
    · omega
    · have hvp : v ≠ u := fun h ↦ hp (h ▸ hvS)
      dsimp [f] at heq; simp only [hvp, ↓reduceIte] at heq
      exact absurd (congrArg Fin.val heq) (by simp; omega)
    · have hup : u ≠ v := fun h ↦ hp (h ▸ huS)
      dsimp [f] at heq; simp only [hup, ↓reduceIte] at heq
      exact absurd (congrArg Fin.val heq) (by simp; omega)
    · have hup : u ≠ p := fun h ↦ hp (h ▸ huS); have hvp : v ≠ p := fun h ↦ hp (h ▸ hvS)
      dsimp [f] at heq; simp only [hup, hvp, ↓reduceIte] at heq
      exact hsep u huS v hvS (Fin.castSucc_inj.mp heq)

/-- `takLSnakeA n` is a penult of `takDigraph n` for `4 ≤ n`. -/
theorem isPenult_takLSnakeA {n : ℕ} (hn : 4 ≤ n) : IsPenult (takDigraph n) (takLSnakeA n) := by
  rw [isPenult_takDigraph_iff (by omega)]
  have hmemA : ∀ z : Fin n × Fin n, z ∈ takLSnakeA n ↔ (z.1.1 < n - 2 ∧ z.2.1 < n - 2) ∨
      (z.1.1 = n - 2 ∧ z.2.1 = n - 2) ∨ (z.1.1 = n - 1 ∧ z.2.1 = n - 1) := fun _ ↦ by
    simp [takLSnakeA_def]
  have hnotWin : ∀ p ∉ takLSnakeA n, ¬ IsTakWin n (insert p (takLSnakeA n)) := by
    intro p hp; rw [hmemA] at hp; have hp1 := p.1.isLt; have hp2 := p.2.isLt
    by_cases h1 : (p.1.1 = n - 2 ∧ p.2.1 = n - 1) ∨ (p.1.1 = n - 1 ∧ p.2.1 = n - 2)
    · let f : Fin n × Fin n → Fin 2 := fun z ↦ if z.1.1 < n - 2 ∧ z.2.1 < n - 2 then 0 else 1
      have h0 : ∀ z ∈ insert p (takLSnakeA n), f z = 0 → z.1.1 < n - 2 ∧ z.2.1 < n - 2 := by
        intro z _ hfz; dsimp [f] at hfz; split_ifs at hfz with h'
        exacts [h', absurd hfz (by decide)]
      have h1' : ∀ z ∈ insert p (takLSnakeA n), f z = 1 → n - 2 ≤ z.1.1 ∧ n - 2 ≤ z.2.1 := by
        intro z hz hfz; dsimp [f] at hfz; split_ifs at hfz with h'
        · exact absurd hfz (by decide)
        · rcases Finset.mem_insert.mp hz with rfl | hzS
          exacts [by omega, by rw [hmemA] at hzS; omega]
      exact not_isTakWin_of_two_tag hn f (fun z hz hfz ↦ by have := h0 z hz hfz; omega)
        (fun z hz hfz ↦ by have := h1' z hz hfz; omega)
        (fun u hu v hv huv hfu hfv ↦ by
          have := grid_adj_nat huv; have := h0 u hu hfu; have := h1' v hv hfv; omega)
    · by_cases h2 : (p.1.1 = n - 2 ∧ p.2.1 < n - 2) ∨ (p.1.1 < n - 2 ∧ p.2.1 = n - 2)
      · let f : Fin n × Fin n → Fin 2 := fun z ↦ if z.1.1 = n - 1 ∧ z.2.1 = n - 1 then 1 else 0
        have h1' : ∀ z ∈ insert p (takLSnakeA n), f z = 1 → z.1.1 = n - 1 ∧ z.2.1 = n - 1 := by
          intro z _ hfz; dsimp [f] at hfz; split_ifs at hfz with h'
          exacts [h', absurd hfz (by decide)]
        have h0' : ∀ z ∈ insert p (takLSnakeA n), f z = 0 → z.1.1 ≤ n - 2 ∧ z.2.1 ≤ n - 2 := by
          intro z hz hfz; dsimp [f] at hfz; split_ifs at hfz with h'
          · exact absurd hfz (by decide)
          · rcases Finset.mem_insert.mp hz with rfl | hzS
            exacts [by omega, by rw [hmemA] at hzS; omega]
        exact not_isTakWin_of_two_tag hn f h0' (fun z hz hfz ↦ by have := h1' z hz hfz; omega)
          (fun u hu v hv huv hfu hfv ↦ by
            have := grid_adj_nat huv; have := h0' u hu hfu; have := h1' v hv hfv; omega)
      · refine not_isTakWin_insert_isolated hn ((hmemA p).not.mpr hp)
          (fun z hz hadj ↦ by rw [hmemA] at hz; have := grid_adj_nat hadj; omega)
          (fun z ↦ if z.1.1 < n - 2 ∧ z.2.1 < n - 2 then (0 : Fin 3)
            else if z.1.1 = n - 2 ∧ z.2.1 = n - 2 then 1 else 2)
          (fun u hu v hv huv ↦ by
            rw [hmemA] at hu hv; have := grid_adj_nat huv; split_ifs <;> omega)
          (fun u hu v hv heq ↦ by rw [hmemA] at hu hv; split_ifs at heq <;> omega)
  have hp0 : (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) ∉ takLSnakeA n := by rw [hmemA]; dsimp; omega
  refine ⟨fun hW ↦ hnotWin _ hp0 (hW.mono (Finset.subset_insert _ _)),
    fun p hp ↦ ⟨hnotWin p hp, ?_⟩⟩
  by_cases hlt : p.1.1 < n - 2 ∨ p.2.1 < n - 2
  · exact isTakWin_lsnake_outer hn (fun z hz ↦ by rw [hmemA]; omega) hp hlt
  · have hpS := hmemA p |>.not.mp hp; have hp1 := p.1.isLt; have hp2 := p.2.isLt
    let s2 : Fin n × Fin n := (⟨n - 2, by omega⟩, ⟨n - 2, by omega⟩)
    rcases (by omega : (p.1.1 = n - 1 ∧ p.2.1 = n - 2) ∨ (p.1.1 = n - 2 ∧ p.2.1 = n - 1)) with
      ⟨hp1e, hp2e⟩ | ⟨hp1e, hp2e⟩
    · let q : Fin n × Fin n := (⟨n - 2, by omega⟩, ⟨n - 3, by omega⟩)
      refine ⟨q, by simp [Finset.mem_insert, hmemA, q, Prod.ext_iff, Fin.ext_iff]; omega, ?_⟩
      obtain ⟨w, hw⟩ := @exists_walk_append3 n _
        (⟨0, by omega⟩, ⟨n - 3, by omega⟩) (⟨n - 3, by omega⟩, ⟨n - 3, by omega⟩) q s2 p
        (exists_walk_horiz_segment ⟨n - 3, by omega⟩ (Nat.zero_le _) (by omega)
          fun x _ hx2 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            ((hmemA _).mpr (.inl ⟨by dsimp; omega, by dsimp; omega⟩))))
        (by rw [rectGridGraph_adj_iff]; right; exact ⟨rfl, .inl (by dsimp [q]; omega)⟩)
        (by rw [rectGridGraph_adj_iff]; left; exact ⟨rfl, .inl (by dsimp [q, s2]; omega)⟩)
        (by rw [rectGridGraph_adj_iff]; right
            exact ⟨Fin.ext hp2e.symm, .inl (by dsimp [s2]; omega)⟩)
        (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          ((hmemA s2).mpr (.inr (.inl ⟨rfl, rfl⟩)))))
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      exact isTakWin_iff.mpr (.inl (isTakHorizWin_of_walk_mem rfl hp1e w hw))
    · let q : Fin n × Fin n := (⟨n - 3, by omega⟩, ⟨n - 2, by omega⟩)
      refine ⟨q, by simp [Finset.mem_insert, hmemA, q, Prod.ext_iff, Fin.ext_iff]; omega, ?_⟩
      obtain ⟨w, hw⟩ := @exists_walk_append3 n _
        (⟨n - 3, by omega⟩, ⟨0, by omega⟩) (⟨n - 3, by omega⟩, ⟨n - 3, by omega⟩) q s2 p
        (exists_walk_vert_segment ⟨n - 3, by omega⟩ (Nat.zero_le _) (by omega)
          fun y _ hy2 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            ((hmemA _).mpr (.inl ⟨by dsimp; omega, by dsimp; omega⟩))))
        (by rw [rectGridGraph_adj_iff]; left; exact ⟨rfl, .inl (by dsimp [q]; omega)⟩)
        (by rw [rectGridGraph_adj_iff]; right; exact ⟨rfl, .inl (by dsimp [q, s2]; omega)⟩)
        (by rw [rectGridGraph_adj_iff]; left
            exact ⟨Fin.ext hp1e.symm, .inl (by dsimp [s2]; omega)⟩)
        (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          ((hmemA s2).mpr (.inr (.inl ⟨rfl, rfl⟩)))))
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      exact isTakWin_iff.mpr (.inr (isTakVertWin_of_walk_mem rfl hp2e w hw))

/-- `takLSnakeB n` is a penult of `takDigraph n` for `4 ≤ n`. -/
theorem isPenult_takLSnakeB {n : ℕ} (hn : 4 ≤ n) : IsPenult (takDigraph n) (takLSnakeB n) := by
  rw [isPenult_takDigraph_iff (by omega)]
  have hmemB : ∀ z : Fin n × Fin n, z ∈ takLSnakeB n ↔ (z.1.1 < n - 2 ∧ z.2.1 < n - 2) ∨
      (z.1.1 = n - 1 ∧ z.2.1 = n - 2) ∨ (z.1.1 = n - 2 ∧ z.2.1 = n - 1) ∨
      (z.1.1 = n - 1 ∧ z.2.1 = n - 1) := fun _ ↦ by simp [takLSnakeB_def]
  have hnotWin : ∀ p ∉ takLSnakeB n, ¬ IsTakWin n (insert p (takLSnakeB n)) := by
    intro p hp; rw [hmemB] at hp; have hp1 := p.1.isLt; have hp2 := p.2.isLt
    by_cases h1 : (p.1.1 = n - 2 ∧ p.2.1 < n - 2) ∨ (p.1.1 < n - 2 ∧ p.2.1 = n - 2)
    · let f : Fin n × Fin n → Fin 2 := fun z ↦
        if (z.1.1 < n - 2 ∧ z.2.1 < n - 2) ∨ z = p then 0 else 1
      have h0' : ∀ z ∈ insert p (takLSnakeB n),
          f z = 0 → z.1.1 ≤ n - 2 ∧ z.2.1 ≤ n - 2 ∧ (z.1.1 < n - 2 ∨ z.2.1 < n - 2) := by
        intro z _ hfz; dsimp [f] at hfz; split_ifs at hfz with h'
        exacts [by rcases h' with h' | rfl <;> omega, absurd hfz (by decide)]
      have h1' : ∀ z ∈ insert p (takLSnakeB n),
          f z = 1 → n - 2 ≤ z.1.1 ∧ n - 2 ≤ z.2.1 ∧ (z.1.1 = n - 1 ∨ z.2.1 = n - 1) := by
        intro z hz hfz; dsimp [f] at hfz; split_ifs at hfz with h'
        · exact absurd hfz (by decide)
        · rcases Finset.mem_insert.mp hz with rfl | hzS
          exacts [absurd (Or.inr rfl) h', by rw [hmemB] at hzS; omega]
      exact not_isTakWin_of_two_tag hn f (fun z hz hfz ↦ by have := h0' z hz hfz; omega)
        (fun z hz hfz ↦ by have := h1' z hz hfz; omega)
        (fun u hu v hv huv hfu hfv ↦ by
          have := grid_adj_nat huv; have := h0' u hu hfu; have := h1' v hv hfv; omega)
    · by_cases h2 : (p.1.1 = n - 2 ∧ p.2.1 = n - 2) ∨
          (p.1.1 = n - 1 ∧ p.2.1 = n - 3) ∨ (p.1.1 = n - 3 ∧ p.2.1 = n - 1)
      · let f : Fin n × Fin n → Fin 2 := fun z ↦ if z.1.1 < n - 2 ∧ z.2.1 < n - 2 then 0 else 1
        have h0' : ∀ z ∈ insert p (takLSnakeB n), f z = 0 → z.1.1 < n - 2 ∧ z.2.1 < n - 2 := by
          intro z _ hfz; dsimp [f] at hfz; split_ifs at hfz with h'
          exacts [h', absurd hfz (by decide)]
        have h1' : ∀ z ∈ insert p (takLSnakeB n), f z = 1 → 1 ≤ z.1.1 ∧ 1 ≤ z.2.1 ∧
            ((n - 2 ≤ z.1.1 ∧ n - 2 ≤ z.2.1) ∨ n - 1 ≤ z.1.1 ∨ n - 1 ≤ z.2.1) := by
          intro z hz hfz; dsimp [f] at hfz; split_ifs at hfz with h'
          · exact absurd hfz (by decide)
          · rcases Finset.mem_insert.mp hz with rfl | hzS
            exacts [by omega, by rw [hmemB] at hzS; omega]
        exact not_isTakWin_of_two_tag hn f (fun z hz hfz ↦ by have := h0' z hz hfz; omega)
          (fun z hz hfz ↦ by have := h1' z hz hfz; omega)
          (fun u hu v hv huv hfu hfv ↦ by
            have := grid_adj_nat huv; have := h0' u hu hfu; have := h1' v hv hfv; omega)
      · exact not_isTakWin_insert_isolated hn ((hmemB p).not.mpr hp)
          (fun z hz hadj ↦ by rw [hmemB] at hz; have := grid_adj_nat hadj; omega)
          (fun z ↦ if z.1.1 < n - 2 ∧ z.2.1 < n - 2 then (0 : Fin 2) else 1)
          (fun u hu v hv huv ↦ by
            rw [hmemB] at hu hv; have := grid_adj_nat huv; split_ifs <;> omega)
          (fun u hu v hv heq ↦ by rw [hmemB] at hu hv; split_ifs at heq <;> omega)
  have hp0 : (⟨n - 2, by omega⟩, ⟨n - 2, by omega⟩) ∉ takLSnakeB n := by rw [hmemB]; dsimp; omega
  refine ⟨fun hW ↦ hnotWin _ hp0 (hW.mono (Finset.subset_insert _ _)),
    fun p hp ↦ ⟨hnotWin p hp, ?_⟩⟩
  by_cases hlt : p.1.1 < n - 2 ∨ p.2.1 < n - 2
  · exact isTakWin_lsnake_outer hn (fun z hz ↦ by rw [hmemB]; omega) hp hlt
  · have hpS := hmemB p |>.not.mp hp; have hp1 := p.1.isLt; have hp2 := p.2.isLt
    have hp_eq : p.1.1 = n - 2 ∧ p.2.1 = n - 2 := by omega
    let q : Fin n × Fin n := (⟨n - 2, by omega⟩, ⟨n - 3, by omega⟩)
    let s3 : Fin n × Fin n := (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩)
    refine ⟨q, by simp [Finset.mem_insert, hmemB, q, Prod.ext_iff, Fin.ext_iff]; omega, ?_⟩
    obtain ⟨w, hw⟩ := @exists_walk_append3 n _
      (⟨0, by omega⟩, ⟨n - 3, by omega⟩) (⟨n - 3, by omega⟩, ⟨n - 3, by omega⟩) q p s3
      (exists_walk_horiz_segment ⟨n - 3, by omega⟩ (Nat.zero_le _) (by omega) fun x _ hx2 ↦
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          ((hmemB _).mpr (.inl ⟨by dsimp; omega, by dsimp; omega⟩))))
      (by rw [rectGridGraph_adj_iff]; right; exact ⟨rfl, .inl (by dsimp [q]; omega)⟩)
      (by rw [rectGridGraph_adj_iff]; left
          exact ⟨Fin.ext (by dsimp [q]; omega), .inl (by dsimp [q]; omega)⟩)
      (by rw [rectGridGraph_adj_iff]; right
          exact ⟨Fin.ext (by dsimp [s3]; omega), .inl (by dsimp [s3]; omega)⟩)
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem ((hmemB s3).mpr (.inr (.inl ⟨rfl, rfl⟩)))))
    exact isTakWin_iff.mpr (.inl (isTakHorizWin_of_walk_mem rfl rfl w hw))

/-- Main Proposition (`main.tex` Section 3): for `4 ≤ n` and every integer `x` in the interval
`[n ^ 2 - 4 * (n - 2) - 2, n ^ 2 - 2 * n]`, there exists a penult of **Impartial Tak** on
`Fin n × Fin n` with `x` tokens. -/
theorem exists_tak_isPenult_card_eq {n x : ℕ} (hn : 4 ≤ n)
    (hlo : n ^ 2 - 4 * (n - 2) - 2 ≤ x) (hhi : x ≤ n ^ 2 - 2 * n) :
    ∃ S : Finset (Fin n × Fin n), IsPenult (takDigraph n) S ∧ S.card = x := by
  have h4n : 4 * n ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right n hn
  have hsq : (n - 2) ^ 2 + 2 = n ^ 2 - 4 * (n - 2) - 2 := by
    zify [show 2 ≤ n by omega, show 4 * (n - 2) ≤ n ^ 2 by omega,
      show 2 ≤ n ^ 2 - 4 * (n - 2) by omega]; ring
  by_cases hxA : x = n ^ 2 - 4 * (n - 2) - 2
  · exact ⟨takLSnakeA n, isPenult_takLSnakeA hn, by rw [card_takLSnakeA hn, hsq, hxA]⟩
  · by_cases hxB : x = n ^ 2 - 4 * (n - 2) - 1
    · exact ⟨takLSnakeB n, isPenult_takLSnakeB hn, by rw [card_takLSnakeB hn]; omega⟩
    · let d := n ^ 2 - 2 * n - x; let k := min (d + 2) (n - 2); let l := d + 4 - k
      have hk2 : 2 ≤ k := by dsimp [k]; omega
      have hkn : k ≤ n - 2 := min_le_right _ _
      have hl2 : 2 ≤ l := by dsimp [l, k]; omega
      have hln : l ≤ n - 2 := by dsimp [l, k, d]; omega
      exact ⟨takVariableDiamond n k l, isPenult_takVariableDiamond hn hk2 hkn hl2 hln,
        by rw [card_takVariableDiamond hn hk2 hkn hl2 hln]; dsimp [l, k, d]; omega⟩

/-- Corollary* (`main.tex` Section 3): for all `n ≥ 2`, the maximum size of a penult of
**Impartial Tak** on `Fin n × Fin n` equals `n ^ 2 - 2 * n`. -/
theorem takMaxPenult_eq {n : ℕ} (hn : 2 ≤ n) : takMaxPenult n = n ^ 2 - 2 * n := by
  refine le_antisymm (takMaxPenult_le (by omega)) ?_
  rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | hn4
  · simp
  · exact (show 3 ^ 2 - 2 * 3 = tak3x3Diag.card by rw [card_tak3x3Diag]; decide) ▸
      le_takMaxPenult_of_isPenult isPenult_takDigraph_three_diag
  · have h4n : 4 * n ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right n hn4
    obtain ⟨S, hS, hcard⟩ := exists_tak_isPenult_card_eq hn4 (by omega) le_rfl
    exact hcard ▸ le_takMaxPenult_of_isPenult hS
end VariableDiamondAndLSnakes
end Papers.arxiv_2408_01837
