module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kada Williams, "The Width of Hamming
   Balls", arXiv:2411.01496, https://arxiv.org/abs/2411.01496. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01496.HarperProduct

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# Split-Coordinate Block Decomposition `B_{i, j}`

Formalization of the split-coordinate block decomposition $B_{i,j}$, rank function, block
cardinalities, and layer-sum formulas for downward-closed block subposets of $2^{[p+q]}$, used in
Section 3 of Kada Williams, "The Width of Hamming Balls" (`arXiv:2411.01496`).

## Main declarations

- `Papers.arxiv_2411_01496.leftCenter`, `Papers.arxiv_2411_01496.leftPart`,
  `Papers.arxiv_2411_01496.rightPart`, `Papers.arxiv_2411_01496.remCount`,
  `Papers.arxiv_2411_01496.addCount`: split-coordinate block parameters $(i, j)$.
- `Papers.arxiv_2411_01496.IsDownwardClosedBlock`,
  `Papers.arxiv_2411_01496.BlockSubposet`, `Papers.arxiv_2411_01496.maxRemInit`,
  `Papers.arxiv_2411_01496.blockSubposet_posetRank`: downward-closed block subposets and their
  exact rank function.
- `Papers.arxiv_2411_01496.bBlock`, `Papers.arxiv_2411_01496.card_bBlock`,
  `Papers.arxiv_2411_01496.zBlock`, `Papers.arxiv_2411_01496.bBlock_sub_layer_sum`,
  `Papers.arxiv_2411_01496.bBlock_succ_layer_sum`: block cardinalities and rank-layer sums.

## Source correspondence

- `main.tex`, Section 3 (Hamming balls are LYM posets):
  - Block decomposition $B_{i,j}$ and rank/layer formulas: `leftPart`, `rightPart`, `remCount`,
    `addCount`, `BlockSubposet`, `blockSubposet_posetRank`, `bBlock`, `card_bBlock`.
-/

@[expose] public section

namespace Papers.arxiv_2411_01496

/-! ### Split-coordinate block decomposition `B_{i, j}` -/

section BlockDecomposition

/-- Canonical `p`-element center `Sum.inl '' Finset.univ` in `Fin p ⊕ Fin q`. -/
def leftCenter (p q : ℕ) : Finset (Fin p ⊕ Fin q) := Finset.univ.image Sum.inl

/-- Membership characterization of `leftCenter`. -/
@[simp, grind =]
theorem mem_leftCenter {p q : ℕ} {z : Fin p ⊕ Fin q} :
    z ∈ leftCenter p q ↔ ∃ x : Fin p, Sum.inl x = z := by
  simp [leftCenter]

/-- Symmetric-difference cardinality splits as `(S \ T).card + (T \ S).card`. -/
private lemma card_symmDiff_eq_card_sdiff_add {α : Type*} [DecidableEq α] (S T : Finset α) :
    (symmDiff S T).card = (S \ T).card + (T \ S).card := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun a h1 h2 ↦
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1

/-- The `Fin p`-coordinate slice of `S : Finset (Fin p ⊕ Fin q)`. -/
def leftPart {p q : ℕ} (S : Finset (Fin p ⊕ Fin q)) : Finset (Fin p) :=
  Finset.univ.filter fun x ↦ Sum.inl x ∈ S

/-- The `Fin q`-coordinate slice of `S : Finset (Fin p ⊕ Fin q)`. -/
def rightPart {p q : ℕ} (S : Finset (Fin p ⊕ Fin q)) : Finset (Fin q) :=
  Finset.univ.filter fun y ↦ Sum.inr y ∈ S

/-- Membership characterization of `leftPart`. -/
@[simp, grind =]
theorem mem_leftPart {p q : ℕ} {S : Finset (Fin p ⊕ Fin q)} {x : Fin p} :
    x ∈ leftPart S ↔ Sum.inl x ∈ S := by
  simp [leftPart]

/-- Membership characterization of `rightPart`. -/
@[simp, grind =]
theorem mem_rightPart {p q : ℕ} {S : Finset (Fin p ⊕ Fin q)} {y : Fin q} :
    y ∈ rightPart S ↔ Sum.inr y ∈ S := by
  simp [rightPart]

/-- Cardinality of `leftPart S` is at most `p`. -/
theorem leftPart_card_le {p q : ℕ} (S : Finset (Fin p ⊕ Fin q)) : (leftPart S).card ≤ p := by
  simpa [Fintype.card_fin] using Finset.card_le_univ (leftPart S)

/-- Cardinality of `rightPart S` is at most `q`. -/
theorem rightPart_card_le {p q : ℕ} (S : Finset (Fin p ⊕ Fin q)) : (rightPart S).card ≤ q := by
  simpa [Fintype.card_fin] using Finset.card_le_univ (rightPart S)

/-- Inclusion on `Finset (Fin p ⊕ Fin q)` holds if and only if both `leftPart` and `rightPart`
inclusions hold. -/
theorem subset_iff_leftPart_rightPart {p q : ℕ} {S₁ S₂ : Finset (Fin p ⊕ Fin q)} :
    S₁ ⊆ S₂ ↔ leftPart S₁ ⊆ leftPart S₂ ∧ rightPart S₁ ⊆ rightPart S₂ := by
  constructor
  · intro h; exact ⟨fun x hx ↦ mem_leftPart.mpr (h (mem_leftPart.mp hx)),
      fun y hy ↦ mem_rightPart.mpr (h (mem_rightPart.mp hy))⟩
  · rintro ⟨hL, hR⟩ z hz; rcases z with x | y
    · exact mem_leftPart.mp (hL (mem_leftPart.mpr hz))
    · exact mem_rightPart.mp (hR (mem_rightPart.mpr hz))

/-- Cardinality of `S` splits as `(leftPart S).card + (rightPart S).card`. -/
theorem card_eq_leftPart_add_rightPart {p q : ℕ} (S : Finset (Fin p ⊕ Fin q)) :
    S.card = (leftPart S).card + (rightPart S).card := by
  have heq : S = (leftPart S).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (rightPart S).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext z; rcases z with x | y <;> simp
  have hdisj : Disjoint ((leftPart S).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((rightPart S).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]; rintro _ h1 h2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
    rcases h1 with ⟨x, _, rfl⟩; rcases h2 with ⟨y, _, h⟩; cases h
  calc S.card
    _ = ((leftPart S).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (rightPart S).map ⟨Sum.inr, Sum.inr_injective⟩).card := congrArg Finset.card heq
    _ = (leftPart S).card + (rightPart S).card := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

/-- Number `i` of elements removed from `{1, ..., p}` in `S : Finset (Fin p ⊕ Fin q)`. -/
def remCount (p : ℕ) {q : ℕ} (S : Finset (Fin p ⊕ Fin q)) : ℕ := p - (leftPart S).card

/-- Number `j` of elements included from `{p + 1, ..., p + q}` in `S : Finset (Fin p ⊕ Fin q)`. -/
def addCount {p q : ℕ} (S : Finset (Fin p ⊕ Fin q)) : ℕ := (rightPart S).card

/-- Definitional characterization of `remCount`. -/
theorem remCount_def (p : ℕ) {q : ℕ} (S : Finset (Fin p ⊕ Fin q)) :
    remCount p S = p - (leftPart S).card := rfl

/-- Definitional characterization of `addCount`. -/
theorem addCount_def {p q : ℕ} (S : Finset (Fin p ⊕ Fin q)) :
    addCount S = (rightPart S).card := rfl

/-- `remCount p S` is at most `p`. -/
theorem remCount_le {p q : ℕ} (S : Finset (Fin p ⊕ Fin q)) : remCount p S ≤ p :=
  Nat.sub_le _ _

/-- `addCount S` is at most `q`. -/
theorem addCount_le {p q : ℕ} (S : Finset (Fin p ⊕ Fin q)) : addCount S ≤ q :=
  rightPart_card_le S

/-- Cardinality of `S` equals `p - remCount p S + addCount S`. -/
theorem card_eq_sub_remCount_add_addCount {p q : ℕ} (S : Finset (Fin p ⊕ Fin q)) :
    S.card = p - remCount p S + addCount S := by
  have hle := leftPart_card_le S
  rw [card_eq_leftPart_add_rightPart, remCount, addCount]; omega

/-- Hamming distance from `S` to `leftCenter p q` equals `remCount p S + addCount S`. -/
theorem card_symmDiff_leftCenter {p q : ℕ} (S : Finset (Fin p ⊕ Fin q)) :
    (symmDiff S (leftCenter p q)).card = remCount p S + addCount S := by
  rw [card_symmDiff_eq_card_sdiff_add, add_comm]
  have h1 : leftCenter p q \ S = (Finset.univ \ leftPart S).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext z; rcases z with x | y <;> simp [leftCenter]
  have h2 : S \ leftCenter p q = (rightPart S).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext z; rcases z with x | y <;> simp [leftCenter]
  rw [h1, h2, Finset.card_map, Finset.card_map,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  rfl

/-- Downward closure predicate on block indices `(i, j) ∈ ℕ × ℕ`: replacing `i` or `j` by a
smaller value preserves membership in the block family. -/
def IsDownwardClosedBlock (P : ℕ × ℕ → Prop) : Prop :=
  ∀ ⦃a b a' b' : ℕ⦄, a' ≤ a → b' ≤ b → P (a, b) → P (a', b')

/-- Definitional characterization of `IsDownwardClosedBlock`. -/
theorem isDownwardClosedBlock_def (P : ℕ × ℕ → Prop) :
    IsDownwardClosedBlock P ↔
      ∀ ⦃a b a' b' : ℕ⦄, a' ≤ a → b' ≤ b → P (a, b) → P (a', b') :=
  Iff.rfl

/-- Predicate characterization of `IsDownwardClosedBlock`. -/
@[simp, grind =]
theorem isDownwardClosedBlock_iff (P : ℕ × ℕ → Prop) :
    IsDownwardClosedBlock P ↔
      ∀ ⦃a b a' b' : ℕ⦄, a' ≤ a → b' ≤ b → P (a, b) → P (a', b') :=
  Iff.rfl

/-- Subposet of `Finset (Fin p ⊕ Fin q)` consisting of sets whose `(remCount, addCount)` pair
satisfies `P`. -/
def BlockSubposet (p q : ℕ) (P : ℕ × ℕ → Prop) : Type :=
  {S : Finset (Fin p ⊕ Fin q) // P (remCount p S, addCount S)}

/-- Induced `PartialOrder` on `BlockSubposet p q P`. -/
instance (p q : ℕ) (P : ℕ × ℕ → Prop) : PartialOrder (BlockSubposet p q P) :=
  inferInstanceAs (PartialOrder {S : Finset (Fin p ⊕ Fin q) // P (remCount p S, addCount S)})

/-- Induced `Fintype` instance on `BlockSubposet p q P`. -/
noncomputable instance (p q : ℕ) (P : ℕ × ℕ → Prop) : Fintype (BlockSubposet p q P) := by
  classical
  exact inferInstanceAs (Fintype {S : Finset (Fin p ⊕ Fin q) // P (remCount p S, addCount S)})

/-- Induced `DecidableEq` instance on `BlockSubposet p q P`. -/
noncomputable instance (p q : ℕ) (P : ℕ × ℕ → Prop) : DecidableEq (BlockSubposet p q P) := by
  classical
  exact inferInstanceAs (DecidableEq {S : Finset (Fin p ⊕ Fin q) // P (remCount p S, addCount S)})

/-- Maximum number `i ≤ p` such that `(i, 0)` belongs to `P`. -/
noncomputable def maxRemInit (p : ℕ) (P : ℕ × ℕ → Prop) : ℕ := by
  classical
  exact Finset.sup ((Finset.range (p + 1)).filter fun i ↦ P (i, 0)) id

/-- Definitional characterization of `maxRemInit`. -/
theorem maxRemInit_def (p : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred fun i ↦ P (i, 0)] :
    maxRemInit p P =
      Finset.sup ((Finset.range (p + 1)).filter fun i ↦ P (i, 0)) id := by
  dsimp only [maxRemInit]; convert rfl

/-- `maxRemInit p P` is at most `p`. -/
theorem maxRemInit_le (p : ℕ) (P : ℕ × ℕ → Prop) : maxRemInit p P ≤ p := by
  classical
  rw [maxRemInit_def]
  refine Finset.sup_le fun i hi ↦ ?_
  rw [Finset.mem_filter, Finset.mem_range] at hi
  exact Nat.lt_succ_iff.mp hi.1

/-- Whenever `(0, 0)` satisfies `P`, `(maxRemInit p P, 0)` also satisfies `P`. -/
theorem maxRemInit_spec {p : ℕ} {P : ℕ × ℕ → Prop} (h0 : P (0, 0)) :
    P (maxRemInit p P, 0) := by
  classical
  have hne : ((Finset.range (p + 1)).filter fun i ↦ P (i, 0)).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ p), h0⟩⟩
  obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup _ hne id
  rw [maxRemInit_def, hsup]
  exact (Finset.mem_filter.mp hm).2

/-- Any `i ≤ p` with `P (i, 0)` satisfies `i ≤ maxRemInit p P`. -/
theorem le_maxRemInit_of_le {p : ℕ} {P : ℕ × ℕ → Prop} {i : ℕ} (hip : i ≤ p) (hi : P (i, 0)) :
    i ≤ maxRemInit p P := by
  classical
  rw [maxRemInit_def]
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hip), hi⟩)

/-- For the Hamming ball condition `i + j ≤ ρ`, `maxRemInit` equals `min p ρ`. -/
theorem maxRemInit_add_le_eq_min (p ρ : ℕ) :
    maxRemInit p (fun ij ↦ ij.1 + ij.2 ≤ ρ) = min p ρ := by
  refine le_antisymm ?_ ?_
  · exact le_min (maxRemInit_le p _) (by
      have h := maxRemInit_spec (p := p) (P := fun ij ↦ ij.1 + ij.2 ≤ ρ) (Nat.zero_le _)
      simpa using h)
  · exact le_maxRemInit_of_le (min_le_left _ _) (by simp)

/-- For the convex-hull condition `i ≤ ρ ∧ j ≤ ρ`, `maxRemInit` equals `min p ρ`. -/
theorem maxRemInit_max_le_eq_min (p ρ : ℕ) :
    maxRemInit p (fun ij ↦ ij.1 ≤ ρ ∧ ij.2 ≤ ρ) = min p ρ := by
  refine le_antisymm ?_ ?_
  · exact le_min (maxRemInit_le p _) (maxRemInit_spec (p := p)
      (P := fun ij ↦ ij.1 ≤ ρ ∧ ij.2 ≤ ρ) ⟨Nat.zero_le _, Nat.zero_le _⟩).1
  · exact le_maxRemInit_of_le (min_le_left _ _) ⟨min_le_right p ρ, Nat.zero_le _⟩

/-- Every element `S` of a downward-closed `BlockSubposet p q P` satisfies
`remCount p S.1 ≤ maxRemInit p P`. -/
theorem remCount_le_maxRemInit {p q : ℕ} {P : ℕ × ℕ → Prop} (hP : IsDownwardClosedBlock P)
    (S : BlockSubposet p q P) : remCount p S.1 ≤ maxRemInit p P :=
  le_maxRemInit_of_le (remCount_le S.1) (hP le_rfl (Nat.zero_le _) S.2)

/-- Every element `S` of a downward-closed `BlockSubposet p q P` has cardinality at least
`p - maxRemInit p P`. -/
theorem sub_maxRemInit_le_card {p q : ℕ} {P : ℕ × ℕ → Prop} (hP : IsDownwardClosedBlock P)
    (S : BlockSubposet p q P) : p - maxRemInit p P ≤ S.1.card := by
  have h1 := remCount_le_maxRemInit hP S
  have h2 := card_eq_sub_remCount_add_addCount S.1
  omega

/-- Exact poset rank formula for any downward-closed `BlockSubposet p q P`:
`posetRank S = S.1.card - (p - maxRemInit p P)`. -/
theorem blockSubposet_posetRank {p q : ℕ} {P : ℕ × ℕ → Prop} (hP : IsDownwardClosedBlock P)
    (h0 : P (0, 0)) (S : BlockSubposet p q P) :
    posetRank S = S.1.card - (p - maxRemInit p P) := by
  refine posetRank_eq_of_graded (fun T : BlockSubposet p q P ↦ T.1.card - (p - maxRemInit p P))
    ?_ ?_ S
  · intro T hmin
    have hadd0 : addCount T.1 = 0 := by
      by_contra hpos
      have hne : (rightPart T.1).Nonempty := Finset.card_pos.mp (by rw [addCount] at hpos; omega)
      obtain ⟨y, hy⟩ := hne
      let T' : Finset (Fin p ⊕ Fin q) := T.1.erase (Sum.inr y)
      have hL : leftPart T' = leftPart T.1 := by ext x; simp [T', mem_leftPart]
      have hR : rightPart T' = (rightPart T.1).erase y := by ext z; simp [T', mem_rightPart]
      have hrem : remCount p T' = remCount p T.1 := by simp [remCount, hL]
      have hadd : addCount T' = addCount T.1 - 1 := by
        rw [addCount, hR, Finset.card_erase_of_mem hy]; rfl
      have hmem : P (remCount p T', addCount T') := by
        rw [hrem, hadd]; exact hP le_rfl (Nat.sub_le _ _) T.2
      have hlt : (⟨T', hmem⟩ : BlockSubposet p q P) < T :=
        Finset.erase_ssubset (mem_rightPart.mp hy)
      exact absurd (hmin hlt.le) (not_le_of_gt hlt)
    have hrem : remCount p T.1 = maxRemInit p P := by
      refine le_antisymm (remCount_le_maxRemInit hP T) ?_
      by_contra hlt
      have hlt' : remCount p T.1 < maxRemInit p P := by omega
      have hmle := maxRemInit_le p P
      have hle_L := leftPart_card_le T.1
      have hpos : 0 < (leftPart T.1).card := by rw [remCount] at hlt'; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      let T' : Finset (Fin p ⊕ Fin q) := T.1.erase (Sum.inl x)
      have hL : leftPart T' = (leftPart T.1).erase x := by ext z; simp [T', mem_leftPart]
      have hR : rightPart T' = rightPart T.1 := by ext y; simp [T', mem_rightPart]
      have hrem' : remCount p T' = remCount p T.1 + 1 := by
        rw [remCount, hL, Finset.card_erase_of_mem hx]
        have h1 : 1 ≤ (leftPart T.1).card := Finset.card_pos.mpr ⟨x, hx⟩
        rw [remCount]; omega
      have hadd' : addCount T' = 0 := by rw [addCount, hR]; exact hadd0
      have hmem : P (remCount p T', addCount T') := by
        rw [hrem', hadd']; exact hP (by omega) le_rfl (maxRemInit_spec (p := p) h0)
      have hltT : (⟨T', hmem⟩ : BlockSubposet p q P) < T :=
        Finset.erase_ssubset (mem_leftPart.mp hx)
      exact absurd (hmin hltT.le) (not_le_of_gt hltT)
    have hcard := card_eq_sub_remCount_add_addCount T.1
    rw [hrem, hadd0, add_zero] at hcard; rw [hcard, Nat.sub_self]
  · intro T₁ T₂ ⟨hlt, hcov⟩
    have hsub : T₁.1 ⊂ T₂.1 := hlt
    have hsub_le := Finset.ssubset_iff_subset_ne.mp hsub
    have hle₁ := sub_maxRemInit_le_card hP T₁
    have hle₂ := sub_maxRemInit_le_card hP T₂
    have hcard_eq : T₂.1.card = T₁.1.card + 1 := by
      rcases subset_iff_leftPart_rightPart.mp hsub_le.1 with ⟨hL, hR⟩
      by_cases hLs : leftPart T₁.1 ⊂ leftPart T₂.1
      · obtain ⟨x, hx₂, hx₁⟩ := Finset.exists_of_ssubset hLs
        let T' : Finset (Fin p ⊕ Fin q) := insert (Sum.inl x) T₁.1
        have hL' : leftPart T' = insert x (leftPart T₁.1) := by ext z; simp [T', mem_leftPart]
        have hR' : rightPart T' = rightPart T₁.1 := by ext y; simp [T', mem_rightPart]
        have hrem' : remCount p T' = remCount p T₁.1 - 1 := by
          rw [remCount, hL', Finset.card_insert_of_notMem hx₁, remCount]
          have hle := leftPart_card_le (insert (Sum.inl x) T₁.1)
          rw [hL', Finset.card_insert_of_notMem hx₁] at hle; omega
        have hadd' : addCount T' = addCount T₁.1 := by simp [addCount, hR']
        have hmem' : P (remCount p T', addCount T') := by
          rw [hrem', hadd']; exact hP (Nat.sub_le _ _) le_rfl T₁.2
        have hlt1 : T₁ < ⟨T', hmem'⟩ := Finset.ssubset_insert (fun h ↦ hx₁ (mem_leftPart.mpr h))
        have hle2 : ⟨T', hmem'⟩ ≤ T₂ :=
          Finset.insert_subset_iff.mpr ⟨mem_leftPart.mp hx₂, hsub_le.1⟩
        rcases eq_or_lt_of_le hle2 with heq | hlt2
        · rw [← congrArg Subtype.val heq]
          exact Finset.card_insert_of_notMem (fun h ↦ hx₁ (mem_leftPart.mpr h))
        · exact absurd hlt2 (hcov hlt1)
      · have hLeq : leftPart T₁.1 = leftPart T₂.1 :=
          le_antisymm hL (by
            by_contra hnot
            exact hLs (Finset.ssubset_iff_subset_ne.mpr ⟨hL, fun heq ↦ hnot (heq ▸ le_rfl)⟩))
        have hRs : rightPart T₁.1 ⊂ rightPart T₂.1 := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hR, fun heq ↦ hsub_le.2 ?_⟩
          ext z; rcases z with x | y
          · rw [← mem_leftPart, ← mem_leftPart, hLeq]
          · rw [← mem_rightPart, ← mem_rightPart, heq]
        obtain ⟨y, hy₂, hy₁⟩ := Finset.exists_of_ssubset hRs
        let T' : Finset (Fin p ⊕ Fin q) := insert (Sum.inr y) T₁.1
        have hL' : leftPart T' = leftPart T₁.1 := by ext x; simp [T', mem_leftPart]
        have hR' : rightPart T' = insert y (rightPart T₁.1) := by ext z; simp [T', mem_rightPart]
        have hrem' : remCount p T' = remCount p T₂.1 := by simp [remCount, hL', hLeq]
        have hadd' : addCount T' = addCount T₁.1 + 1 := by
          rw [addCount, hR', Finset.card_insert_of_notMem hy₁]; rfl
        have hadd_le : addCount T' ≤ addCount T₂.1 := by
          rw [hadd']
          have hsub_add := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hy₂, hR⟩)
          rwa [Finset.card_insert_of_notMem hy₁] at hsub_add
        have hmem' : P (remCount p T', addCount T') := by
          rw [hrem']; exact hP le_rfl hadd_le T₂.2
        have hlt1 : T₁ < ⟨T', hmem'⟩ := Finset.ssubset_insert (fun h ↦ hy₁ (mem_rightPart.mpr h))
        have hle2 : ⟨T', hmem'⟩ ≤ T₂ :=
          Finset.insert_subset_iff.mpr ⟨mem_rightPart.mp hy₂, hsub_le.1⟩
        rcases eq_or_lt_of_le hle2 with heq | hlt2
        · rw [← congrArg Subtype.val heq]
          exact Finset.card_insert_of_notMem (fun h ↦ hy₁ (mem_rightPart.mpr h))
        · exact absurd hlt2 (hcov hlt1)
    omega

/-- The block `B_{a, b}` of elements in `BlockSubposet p q P` with `remCount = a` and
`addCount = b`. -/
noncomputable def bBlock (p q : ℕ) (P : ℕ × ℕ → Prop) (a b : ℕ) : Finset (BlockSubposet p q P) := by
  classical
  exact Finset.univ.filter fun S ↦ remCount p S.1 = a ∧ addCount S.1 = b

/-- Definitional characterization of `bBlock`. -/
theorem bBlock_def (p q : ℕ) (P : ℕ × ℕ → Prop) (a b : ℕ)
    [DecidablePred fun S : BlockSubposet p q P ↦ remCount p S.1 = a ∧ addCount S.1 = b] :
    bBlock p q P a b =
      Finset.univ.filter fun S ↦ remCount p S.1 = a ∧ addCount S.1 = b := by
  dsimp only [bBlock]; convert rfl

/-- Membership characterization of `bBlock`. -/
@[simp, grind =]
theorem mem_bBlock {p q : ℕ} {P : ℕ × ℕ → Prop} {a b : ℕ} {S : BlockSubposet p q P} :
    S ∈ bBlock p q P a b ↔ remCount p S.1 = a ∧ addCount S.1 = b := by
  classical
  simp [bBlock_def]

/-- Exact cardinality of `bBlock p q P a b`: `(if P (a, b) then p.choose a * q.choose b else 0)`.
-/
theorem card_bBlock (p q : ℕ) (P : ℕ × ℕ → Prop) (a b : ℕ) [Decidable (P (a, b))] :
    (bBlock p q P a b).card = if P (a, b) then p.choose a * q.choose b else 0 := by
  classical
  by_cases hPab : P (a, b)
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hPab).elim]
    by_cases hap : a ≤ p
    · by_cases hbq : b ≤ q
      · let φ : Finset (Fin p) × Finset (Fin q) → Finset (Fin p ⊕ Fin q) :=
          fun AB ↦ AB.1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
            AB.2.map ⟨Sum.inr, Sum.inr_injective⟩
        let dom := Finset.powersetCard (p - a) (Finset.univ : Finset (Fin p)) ×ˢ
          Finset.powersetCard b (Finset.univ : Finset (Fin q))
        have hdom_card : dom.card = p.choose a * q.choose b := by
          rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
            Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
            Nat.choose_symm hap]
        rw [← hdom_card]
        refine Finset.card_bij (fun S _ ↦ (leftPart S.1, rightPart S.1))
          (fun S hS ↦ ?_) (fun S₁ h₁ S₂ h₂ heq ↦ ?_) (fun AB hAB ↦ ?_)
        · rw [mem_bBlock] at hS
          have hL : (leftPart S.1).card = p - a := by
            have := leftPart_card_le S.1; rw [← hS.1, remCount]; omega
          exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL⟩,
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS.2⟩⟩
        · have heqL : leftPart S₁.1 = leftPart S₂.1 := congrArg Prod.fst heq
          have heqR : rightPart S₁.1 = rightPart S₂.1 := congrArg Prod.snd heq
          refine Subtype.ext (Finset.ext fun z ↦ ?_)
          rcases z with x | y
          · rw [← mem_leftPart, ← mem_leftPart, heqL]
          · rw [← mem_rightPart, ← mem_rightPart, heqR]
        · rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hAB
          have hL_φ : leftPart (φ AB) = AB.1 := by ext x; simp [φ]
          have hR_φ : rightPart (φ AB) = AB.2 := by ext y; simp [φ]
          have hrem_φ : remCount p (φ AB) = a := by rw [remCount, hL_φ, hAB.1.2]; omega
          have hadd_φ : addCount (φ AB) = b := by rw [addCount, hR_φ, hAB.2.2]
          have hmem_φ : P (remCount p (φ AB), addCount (φ AB)) := by
            rw [hrem_φ, hadd_φ]; exact hPab
          refine ⟨⟨φ AB, hmem_φ⟩, mem_bBlock.mpr ⟨hrem_φ, hadd_φ⟩, Prod.ext hL_φ hR_φ⟩
      · rw [Nat.choose_eq_zero_of_lt (by omega : q < b), mul_zero, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro S hS; rw [mem_bBlock] at hS; have := addCount_le S.1; omega
    · rw [Nat.choose_eq_zero_of_lt (by omega : p < a), zero_mul, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro S hS; rw [mem_bBlock] at hS; have := remCount_le S.1; omega
  · rw [ite_eq_right_iff.mpr fun h ↦ (hPab h).elim, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro S hS; rw [mem_bBlock] at hS; exact hPab (hS.1 ▸ hS.2 ▸ S.2)

/-- Integer-indexed block cardinality `p.choose a * q.choose b` when `0 ≤ a`, `0 ≤ b`, and
`P (a.toNat, b.toNat)`, extended by `0` otherwise. -/
noncomputable def zBlock (p q : ℕ) (P : ℕ × ℕ → Prop) (a b : ℤ) : ℚ := by
  classical
  exact if 0 ≤ a ∧ 0 ≤ b ∧ P (a.toNat, b.toNat) then
    (p.choose a.toNat * q.choose b.toNat : ℚ) else 0

/-- Definitional characterization of `zBlock`. -/
theorem zBlock_def (p q : ℕ) (P : ℕ × ℕ → Prop) (a b : ℤ)
    [Decidable (0 ≤ a ∧ 0 ≤ b ∧ P (a.toNat, b.toNat))] :
    zBlock p q P a b =
      if 0 ≤ a ∧ 0 ≤ b ∧ P (a.toNat, b.toNat) then
        (p.choose a.toNat * q.choose b.toNat : ℚ) else 0 := by
  dsimp only [zBlock]; split_ifs <;> rfl

/-- `zBlock p q P a b` is always nonnegative. -/
theorem zBlock_nonneg (p q : ℕ) (P : ℕ × ℕ → Prop) (a b : ℤ) : 0 ≤ zBlock p q P a b := by
  classical
  rw [zBlock_def]; split_ifs <;> [positivity; exact le_rfl]

/-- Explicit binomial-product formula for `zBlock p q P a b` when `0 ≤ a`, `0 ≤ b`, and
`P (a.toNat, b.toNat)`. -/
theorem zBlock_pos_eq {p q : ℕ} {P : ℕ × ℕ → Prop} {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hP : P (a.toNat, b.toNat)) :
    zBlock p q P a b = (p.choose a.toNat * q.choose b.toNat : ℚ) := by
  classical
  rw [zBlock_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h ⟨ha, hb, hP⟩).elim

/-- `zBlock p q P a b = 0` whenever the admissibility condition fails. -/
theorem zBlock_eq_zero_of_not {p q : ℕ} {P : ℕ × ℕ → Prop} {a b : ℤ}
    (hnot : ¬ (0 ≤ a ∧ 0 ≤ b ∧ P (a.toNat, b.toNat))) : zBlock p q P a b = 0 := by
  classical
  rw [zBlock_def]
  exact ite_eq_right_iff.mpr fun h ↦ (hnot h).elim

/-- On natural numbers `a b : ℕ`, `zBlock p q P a b` equals `(bBlock p q P a b).card`. -/
@[simp, grind =]
theorem zBlock_natCast (p q : ℕ) (P : ℕ × ℕ → Prop) (a b : ℕ) :
    zBlock p q P (a : ℤ) (b : ℤ) = (bBlock p q P a b).card := by
  classical
  rw [zBlock_def, card_bBlock]
  by_cases hP : P (a, b)
  · have hcond : 0 ≤ (a : ℤ) ∧ 0 ≤ (b : ℤ) ∧ P ((a : ℤ).toNat, (b : ℤ).toNat) :=
      ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, by simpa using hP⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim), ite_eq_left_iff.mpr (fun h ↦ (h hP).elim)]
    push_cast; rfl
  · have hcond : ¬ (0 ≤ (a : ℤ) ∧ 0 ≤ (b : ℤ) ∧ P ((a : ℤ).toNat, (b : ℤ).toNat)) := by
      simpa using hP
    rw [ite_eq_right_iff.mpr (fun h ↦ (hcond h).elim), ite_eq_right_iff.mpr (fun h ↦ (hP h).elim),
      Nat.cast_zero]

/-- `zBlock p q P a b = 0` for `a < 0`. -/
theorem zBlock_of_neg_left {p q : ℕ} {P : ℕ × ℕ → Prop} {a b : ℤ} (ha : a < 0) :
    zBlock p q P a b = 0 := by
  classical
  rw [zBlock_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le.mpr ha)

/-- `zBlock p q P a b = 0` for `b < 0`. -/
theorem zBlock_of_neg_right {p q : ℕ} {P : ℕ × ℕ → Prop} {a b : ℤ} (hb : b < 0) :
    zBlock p q P a b = 0 := by
  classical
  rw [zBlock_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 (not_le.mpr hb)

/-- `zBlock p q P a b = 0` for `q < b`. -/
theorem zBlock_of_gt_right {p q : ℕ} {P : ℕ × ℕ → Prop} {a b : ℤ} (hb : q < b) :
    zBlock p q P a b = 0 := by
  classical
  rw [zBlock_def]; split_ifs with h
  · rw [Nat.choose_eq_zero_of_lt (by omega : q < b.toNat), Nat.cast_zero, mul_zero]
  · rfl

/-- Rank-layer sum formula for layer `m` of a downward-closed `BlockSubposet p q P`. -/
theorem bBlock_sub_layer_sum {p q : ℕ} {P : ℕ × ℕ → Prop} (hP : IsDownwardClosedBlock P)
    (h0 : P (0, 0)) (m : ℕ) :
    (layerSize (BlockSubposet p q P) m : ℚ) =
      ∑ k : Fin (q + 2),
        zBlock p q P ((q : ℤ) - k.1 - ((m : ℤ) - maxRemInit p P)) ((q : ℤ) - k.1) := by
  classical
  let d : ℤ := (m : ℤ) - maxRemInit p P
  have hlayer : rankLayer (BlockSubposet p q P) m =
      Finset.univ.biUnion fun k : Fin (q + 2) ↦
        if h : k.1 ≤ q ∧ 0 ≤ (q : ℤ) - k.1 - d then
          bBlock p q P ((q : ℤ) - k.1 - d).toNat (q - k.1)
        else ∅ := by
    ext S; rw [mem_rankLayer_iff, blockSubposet_posetRank hP h0, Finset.mem_biUnion]
    have hcard_S := card_eq_sub_remCount_add_addCount S.1
    have hle_rem := remCount_le S.1
    have hle_add := addCount_le S.1
    have hle_min := sub_maxRemInit_le_card hP S
    have hmax := maxRemInit_le p P
    have hrem_max := remCount_le_maxRemInit hP S
    constructor
    · intro hm
      let k : Fin (q + 2) := ⟨q - addCount S.1, by omega⟩
      have hk_le : k.1 ≤ q := by change q - addCount S.1 ≤ q; omega
      have hsub_eq : (q : ℤ) - k.1 - d = (remCount p S.1 : ℤ) := by
        change (q : ℤ) - ((q - addCount S.1 : ℕ) : ℤ) - ((m : ℤ) - maxRemInit p P) =
          remCount p S.1
        rw [hcard_S] at hm hle_min; omega
      have hk_nn : 0 ≤ (q : ℤ) - k.1 - d := by rw [hsub_eq]; exact Int.natCast_nonneg _
      refine ⟨k, Finset.mem_univ _, ?_⟩
      rw [dite_eq_left_of_eq_true (eq_true ⟨hk_le, hk_nn⟩), mem_bBlock]
      refine ⟨by rw [hsub_eq, Int.toNat_natCast], ?_⟩
      change addCount S.1 = q - (q - addCount S.1); omega
    · rintro ⟨k, _, hkS⟩
      by_cases h : k.1 ≤ q ∧ 0 ≤ (q : ℤ) - k.1 - d
      · rw [dite_eq_left_of_eq_true (eq_true h), mem_bBlock] at hkS
        have hrem_eq : remCount p S.1 = ((q : ℤ) - k.1 - d).toNat := hkS.1
        have hadd_eq : addCount S.1 = q - k.1 := hkS.2
        rw [hcard_S, hrem_eq, hadd_eq]
        rw [hrem_eq] at hle_rem hrem_max; dsimp only [d] at h hrem_eq hle_rem hrem_max ⊢; omega
      · rw [dite_eq_right_of_eq_false (eq_false h)] at hkS; exact (Finset.notMem_empty _ hkS).elim
  rw [layerSize_def, hlayer, Finset.card_biUnion]
  · push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : k.1 ≤ q ∧ 0 ≤ (q : ℤ) - k.1 - d
    · rw [dite_eq_left_of_eq_true (eq_true h),
        show (q : ℤ) - k.1 - d = (((q : ℤ) - k.1 - d).toNat : ℤ) by omega,
        show (q : ℤ) - k.1 = ((q - k.1 : ℕ) : ℤ) by omega, zBlock_natCast]
      dsimp only [d]; simp only [Int.toNat_natCast]
    · rw [dite_eq_right_of_eq_false (eq_false h), Finset.card_empty, Nat.cast_zero]
      by_cases hk : k.1 ≤ q
      · exact (zBlock_of_neg_left (by dsimp [d] at h ⊢; omega)).symm
      · exact (zBlock_of_neg_right (by omega : (q : ℤ) - k.1 < 0)).symm
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro S h₁ h₂
    by_cases h1 : k₁.1 ≤ q ∧ 0 ≤ (q : ℤ) - k₁.1 - d <;>
      by_cases h2 : k₂.1 ≤ q ∧ 0 ≤ (q : ℤ) - k₂.1 - d
    · rw [dite_eq_left_of_eq_true (eq_true h1), mem_bBlock] at h₁
      rw [dite_eq_left_of_eq_true (eq_true h2), mem_bBlock] at h₂
      exact hne (Fin.ext (by omega))
    · rw [dite_eq_right_of_eq_false (eq_false h2)] at h₂; exact Finset.notMem_empty _ h₂
    · rw [dite_eq_right_of_eq_false (eq_false h1)] at h₁; exact Finset.notMem_empty _ h₁
    · rw [dite_eq_right_of_eq_false (eq_false h1)] at h₁; exact Finset.notMem_empty _ h₁

/-- Rank-layer sum formula for layer `m + 1` of a downward-closed `BlockSubposet p q P`. -/
theorem bBlock_succ_layer_sum {p q : ℕ} {P : ℕ × ℕ → Prop} (hP : IsDownwardClosedBlock P)
    (h0 : P (0, 0)) (m : ℕ) :
    (layerSize (BlockSubposet p q P) (m + 1) : ℚ) =
      ∑ k' : Fin (q + 2),
        zBlock p q P ((q : ℤ) - k'.1 - ((m : ℤ) - maxRemInit p P)) ((q : ℤ) - k'.1 + 1) := by
  rw [bBlock_sub_layer_sum hP h0 (m + 1)]
  conv_lhs => rw [Fin.sum_univ_castSucc]
  conv_rhs => rw [Fin.sum_univ_succ]
  have hL0 : zBlock p q P ((q : ℤ) - (Fin.last (q + 1)).1 -
      (((m + 1 : ℕ) : ℤ) - maxRemInit p P)) ((q : ℤ) - (Fin.last (q + 1)).1) = 0 :=
    zBlock_of_neg_right (by simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]; omega)
  have hR0 : zBlock p q P ((q : ℤ) - (0 : Fin (q + 2)).1 - ((m : ℤ) - maxRemInit p P))
      ((q : ℤ) - (0 : Fin (q + 2)).1 + 1) = 0 :=
    zBlock_of_gt_right (by simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero,
      sub_zero, lt_add_iff_pos_right]; exact Int.zero_lt_one)
  rw [hL0, add_zero, hR0, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  congr 1 <;> ring

end BlockDecomposition

end Papers.arxiv_2411_01496
