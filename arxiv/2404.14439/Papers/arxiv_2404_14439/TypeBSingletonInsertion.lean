module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amrita Acharyya,
   "Type B Set partitions, an analogue of restricted growth functions",
   arXiv:2404.14439 (v1), https://arxiv.org/abs/2404.14439v1.
   Original paper copyright (c) 2024 Amrita Acharyya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2404_14439.TypeBInsertion

/-!
# Type B Singleton-Pair Insertion and Factored Generating Sums

This module constructs the singleton-pair insertion and erasure operations `insertSingletonPair`
and `eraseSingletonPair` (via order-preserving pair index lifting `liftIdx`) used to prove the
type B $q$-Stirling recurrences for $\mathrm{inv}$ and $los_{B'}$ in `arXiv:2404.14439v1`
(Section 2, lines 240--253 and 296--325).

## Main declarations

- `Papers.arxiv_2404_14439.sum_pairBool_inv`, `sum_pairBool_losB'`: $q$-integer identities
  summing singleton-pair increments over insertion positions and orientations.
- `insertSingletonPair`: singleton-pair insertion adding `{±(n + 1)}` as a new adjacent
  block pair at slot `i : Fin (k + 1)` with orientation `posEven : Bool`.
- `inv_insertSingletonPair`, `losB'_insertSingletonPair`: $\mathrm{inv}$ and $los_{B'}$
  increments under singleton-pair insertion.
- `sum_ordered_singletonTop`, `sum_standard_singletonTop`: factored generating sums over
  singleton-top ordered and standard signed set partitions.

## Source correspondence

Source file: `main.tex` (`arXiv:2404.14439v1`, lines 240--253,
296--325):
- Singleton-pair insertion/erasure infrastructure for the Sagan--Swanson $\mathrm{inv}$ and
  Acharyya $los_{B'}$ recurrences: `insertSingletonPair`, `inv_insertSingletonPair`,
  `losB'_insertSingletonPair`, `sum_ordered_singletonTop`, `sum_standard_singletonTop`.
-/

public section

namespace Papers.arxiv_2404_14439

open scoped Finset
open OrderedSignedPartition (partner partner_odd partner_even)

/-! ### 1. $q$-Sum Identities over Insertion Positions and Orientations -/

/-- Sum of `q ^ (2 * (k - p.1) + if p.2 then 0 else 1)` over `(p.1, p.2)` equals
`[2 * k + 2]_q`. -/
lemma sum_pairBool_inv {A : Type*} [Semiring A] (q : A) (k : ℕ) :
    ∑ p : Fin (k + 1) × Bool, q ^ (2 * (k - p.1.1) + if p.2 then 0 else 1) =
      QAnalogue.qInt q (2 * k + 2) := by
  refine sum_pairBool_eq q k _ (fun p ↦ by cases p.2 <;> dsimp <;> omega) ?_ ?_
  · rintro ⟨⟨_, _⟩, b₁⟩ ⟨⟨_, _⟩, b₂⟩ h; dsimp only at h
    cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at h <;>
      first | omega | exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
  · intro x hx; refine ⟨(⟨k - x / 2, by omega⟩, decide (x % 2 = 0)), ?_⟩
    rcases Nat.mod_two_eq_zero_or_one x with hm | hm <;> simp [hm] <;> omega

/-- Sum of `q ^ (2 * p.1 + if p.2 then 2 else 1)` over `(p.1, p.2)` equals
`q * [2 * k + 2]_q`. -/
lemma sum_pairBool_losB' {A : Type*} [CommSemiring A] (q : A) (k : ℕ) :
    ∑ p : Fin (k + 1) × Bool, q ^ (2 * p.1.1 + if p.2 then 2 else 1) =
      q * QAnalogue.qInt q (2 * k + 2) := by
  have hshift :
      ∑ p : Fin (k + 1) × Bool, q ^ (2 * p.1.1 + if p.2 then 2 else 1) =
        q * ∑ p : Fin (k + 1) × Bool, q ^ (2 * p.1.1 + if p.2 then 1 else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    cases p.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> rw [← pow_succ']
  rw [hshift]; congr 1
  refine sum_pairBool_eq q k _ (fun p ↦ by cases p.2 <;> dsimp <;> omega) ?_ ?_
  · rintro ⟨⟨_, _⟩, b₁⟩ ⟨⟨_, _⟩, b₂⟩ h; dsimp only at h
    cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at h <;>
      first | omega | exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
  · intro x hx; refine ⟨(⟨x / 2, by omega⟩, decide (x % 2 = 1)), ?_⟩
    rcases Nat.mod_two_eq_zero_or_one x with hm | hm <;> simp [hm] <;> omega

/-! ### 2. Index Lifting and Singleton-Pair Insertion -/

private def liftIdx {k : ℕ} (i : Fin (k + 1)) : Fin (2 * k + 1) → Fin (2 * (k + 1) + 1)
  | ⟨0, _⟩ => ⟨0, by omega⟩
  | ⟨m + 1, _⟩ =>
    let q : Fin (k + 1) := i.succAbove ⟨m / 2, by omega⟩
    if m % 2 = 0 then ⟨2 * q.1 + 1, by omega⟩ else ⟨2 * q.1 + 2, by omega⟩

private lemma liftIdx_zero {k : ℕ} (i : Fin (k + 1)) : liftIdx i 0 = 0 := rfl

private lemma liftIdx_odd {k : ℕ} (i : Fin (k + 1)) (j : Fin k) :
    liftIdx i ⟨2 * j.1 + 1, by omega⟩ = ⟨2 * (i.succAbove j).1 + 1, by omega⟩ := by
  have := j.isLt; change (if (2 * j.1) % 2 = 0 then _ else _) = _
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]; congr 1
  simp [show (2 * j.1) / 2 = j.1 by omega]

private lemma liftIdx_even {k : ℕ} (i : Fin (k + 1)) (j : Fin k) :
    liftIdx i ⟨2 * j.1 + 2, by omega⟩ = ⟨2 * (i.succAbove j).1 + 2, by omega⟩ := by
  have := j.isLt; change (if (2 * j.1 + 1) % 2 = 0 then _ else _) = _
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; congr 1
  simp [show (2 * j.1 + 1) / 2 = j.1 by omega]

private lemma liftIdx_last_two_mul {k : ℕ} (a : Fin (k + 1)) :
    liftIdx (Fin.last k) ⟨2 * a.1, by omega⟩ = ⟨2 * a.1, by omega⟩ := by
  rcases a with ⟨_ | a, ha⟩
  · rfl
  · let a' : Fin k := ⟨a, by omega⟩
    have hsucc := Fin.succAbove_of_castSucc_lt (Fin.last k) a' (Fin.mk_lt_mk.mpr (by omega))
    rw [show (⟨2 * (a + 1), by omega⟩ : Fin (2 * k + 1)) = ⟨2 * a'.1 + 2, by omega⟩ from
      Fin.ext (by dsimp [a']; omega), liftIdx_even (Fin.last k) a']
    refine Fin.ext ?_; dsimp only; rw [hsucc]; dsimp only [a', Fin.val_castSucc]; omega

private lemma liftIdx_lt_or_gt {k : ℕ} (i : Fin (k + 1)) (b : Fin (2 * k + 1)) :
    (b.1 ≤ 2 * i.1 ∧ (liftIdx i b).1 < 2 * i.1 + 1) ∨
      (2 * i.1 < b.1 ∧ 2 * i.1 + 2 < (liftIdx i b).1) := by
  by_cases hb0 : b = 0
  · subst hb0; exact .inl ⟨by simp, by rw [liftIdx_zero]; simp⟩
  · have hb_lt := b.isLt; have hb_pos := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hb0)
    let q : Fin k := ⟨(b.1 - 1) / 2, by omega⟩
    have hval : (liftIdx i b).1 = 2 * (i.succAbove q).1 + (b.1 - 2 * q.1) := by
      rcases nonzero_block_pair_cases hb0 with h | h
      · have hl : liftIdx i b = ⟨2 * (i.succAbove q).1 + 1, by omega⟩ := by
          conv_lhs => rw [h]; exact liftIdx_odd i q
        have hv : b.1 = 2 * q.1 + 1 := congrArg Fin.val h; rw [hl]; dsimp only; omega
      · have hl : liftIdx i b = ⟨2 * (i.succAbove q).1 + 2, by omega⟩ := by
          conv_lhs => rw [h]; exact liftIdx_even i q
        have hv : b.1 = 2 * q.1 + 2 := congrArg Fin.val h; rw [hl]; dsimp only; omega
    rcases lt_or_ge q.1 i.1 with hlt | hge
    · have hsucc : (i.succAbove q).1 = q.1 :=
        congrArg Fin.val (Fin.succAbove_of_castSucc_lt i q (Fin.mk_lt_mk.mpr hlt))
      dsimp only [q] at hval hsucc hlt; left; omega
    · have hsucc : (i.succAbove q).1 = q.1 + 1 :=
        congrArg Fin.val (Fin.succAbove_of_le_castSucc i q (Fin.mk_le_mk.mpr hge))
      dsimp only [q] at hval hsucc hge; right; omega

private lemma liftIdx_ne_odd {k : ℕ} (i : Fin (k + 1)) (b : Fin (2 * k + 1)) :
    liftIdx i b ≠ ⟨2 * i.1 + 1, by omega⟩ := fun h ↦ by
  have hv := congrArg Fin.val h; dsimp at hv
  rcases liftIdx_lt_or_gt i b with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> omega

private lemma liftIdx_ne_even {k : ℕ} (i : Fin (k + 1)) (b : Fin (2 * k + 1)) :
    liftIdx i b ≠ ⟨2 * i.1 + 2, by omega⟩ := fun h ↦ by
  have hv := congrArg Fin.val h; dsimp at hv
  rcases liftIdx_lt_or_gt i b with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> omega

private lemma liftIdx_strictMono {k : ℕ} (i : Fin (k + 1)) : StrictMono (liftIdx i) := by
  intro a b hab; by_cases ha0 : a = 0
  · subst ha0; rw [liftIdx_zero]
    rcases nonzero_block_pair_cases (ne_of_gt hab) with h | h <;>
      [rw [h, liftIdx_odd]; rw [h, liftIdx_even]] <;> exact Fin.mk_lt_mk.mpr (by dsimp; omega)
  · have hb0 : b ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) hab); have := b.isLt
    have hab' := Fin.lt_def.mp hab
    have ha_pos := Nat.pos_of_ne_zero (Fin.val_ne_of_ne ha0)
    have hb_pos := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hb0)
    let j₁ : Fin k := ⟨(a.1 - 1) / 2, by omega⟩; let j₂ : Fin k := ⟨(b.1 - 1) / 2, by omega⟩
    rcases lt_or_eq_of_le (show j₁.1 ≤ j₂.1 by dsimp [j₁, j₂]; omega) with hj_lt | hj_eq
    · have hsucc : (i.succAbove j₁).1 < (i.succAbove j₂).1 := Fin.lt_def.mp
        ((Fin.succAbove_lt_succAbove_iff (p := i)).mpr (Fin.mk_lt_mk.mpr hj_lt))
      rcases nonzero_block_pair_cases ha0 with ha' | ha' <;>
        rcases nonzero_block_pair_cases hb0 with hb' | hb' <;>
        (conv_lhs => rw [ha']) <;> (conv_rhs => rw [hb'])
      · rw [liftIdx_odd i j₁, liftIdx_odd i j₂]; exact Fin.mk_lt_mk.mpr (by omega)
      · rw [liftIdx_odd i j₁, liftIdx_even i j₂]; exact Fin.mk_lt_mk.mpr (by omega)
      · rw [liftIdx_even i j₁, liftIdx_odd i j₂]; exact Fin.mk_lt_mk.mpr (by omega)
      · rw [liftIdx_even i j₁, liftIdx_even i j₂]; exact Fin.mk_lt_mk.mpr (by omega)
    · have hj_eq' : (a.1 - 1) / 2 = (b.1 - 1) / 2 := hj_eq
      have ha' : a = ⟨2 * j₁.1 + 1, by omega⟩ := Fin.ext (by dsimp [j₁]; omega)
      have hb' : b = ⟨2 * j₁.1 + 2, by omega⟩ := Fin.ext (by dsimp [j₁]; omega)
      conv_lhs => rw [ha']
      conv_rhs => rw [hb']
      rw [liftIdx_odd, liftIdx_even]; exact Fin.mk_lt_mk.mpr (by omega)

private lemma eq_odd_or_even_or_liftIdx {k : ℕ} (i : Fin (k + 1)) (b : Fin (2 * (k + 1) + 1)) :
    b = ⟨2 * i.1 + 1, by omega⟩ ∨ b = ⟨2 * i.1 + 2, by omega⟩ ∨
      ∃ b₀ : Fin (2 * k + 1), b = liftIdx i b₀ := by
  by_cases hb0 : b = 0
  · subst hb0; exact .inr (.inr ⟨0, rfl⟩)
  · have := b.isLt; rcases i.eq_self_or_eq_succAbove ⟨(b.1 - 1) / 2, by omega⟩ with hp | ⟨j, hj⟩
    · have hpv : (b.1 - 1) / 2 = i.1 := congrArg Fin.val hp
      rcases nonzero_block_pair_cases hb0 with h | h <;>
        [(exact .inl (h.trans (Fin.ext (by dsimp; omega))));
         (exact .inr (.inl (h.trans (Fin.ext (by dsimp; omega)))))]
    · have hjv : (i.succAbove j).1 = (b.1 - 1) / 2 := congrArg Fin.val hj.symm
      rcases nonzero_block_pair_cases hb0 with h | h
      · exact .inr (.inr ⟨⟨2 * j.1 + 1, by omega⟩, by
          rw [liftIdx_odd, h]; exact Fin.ext (by dsimp; omega)⟩)
      · exact .inr (.inr ⟨⟨2 * j.1 + 2, by omega⟩, by
          rw [liftIdx_even, h]; exact Fin.ext (by dsimp; omega)⟩)

private lemma splitFinSum {M : Type*} [AddCommMonoid M] {k : ℕ} (i : Fin (k + 1))
    (g : Fin (2 * (k + 1) + 1) → M) :
    ∑ b : Fin (2 * (k + 1) + 1), g b =
      g ⟨2 * i.1 + 1, by omega⟩ + g ⟨2 * i.1 + 2, by omega⟩ +
        ∑ b₀ : Fin (2 * k + 1), g (liftIdx i b₀) := by
  let a1 : Fin (2 * (k + 1) + 1) := ⟨2 * i.1 + 1, by omega⟩
  let a2 : Fin (2 * (k + 1) + 1) := ⟨2 * i.1 + 2, by omega⟩
  have huniv : (Finset.univ : Finset (Fin (2 * (k + 1) + 1))) =
      insert a1 (insert a2 (Finset.univ.image (liftIdx i))) := by
    ext b; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff,
      a1, a2]
    simpa [eq_comm] using eq_odd_or_even_or_liftIdx i b
  have ha1 : a1 ∉ insert a2 (Finset.univ.image (liftIdx i)) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    rintro (h | ⟨b₀, hb₀⟩)
    · exact absurd (Fin.mk.inj h) (by omega)
    · exact liftIdx_ne_odd i b₀ hb₀
  have ha2 : a2 ∉ Finset.univ.image (liftIdx i) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨b₀, hb₀⟩; exact liftIdx_ne_even i b₀ hb₀
  rw [huniv, Finset.sum_insert ha1, Finset.sum_insert ha2,
    Finset.sum_image (fun _ _ _ _ h ↦ (liftIdx_strictMono i).injective h), add_assoc]

private def insertSingletonPairBlocks {n k : ℕ} (i : Fin (k + 1)) (posEven : Bool)
    (π' : OrderedSignedPartition n k) : Fin (2 * (k + 1) + 1) → Finset ℤ
  | ⟨0, _⟩ => π'.blocks 0
  | ⟨m + 1, _⟩ =>
    let newPair : Finset ℤ × Finset ℤ :=
      if posEven then ({-topEl n}, {topEl n}) else ({topEl n}, {-topEl n})
    let pairs : Fin (k + 1) → Finset ℤ × Finset ℤ :=
      i.insertNth (α := fun _ ↦ Finset ℤ × Finset ℤ) newPair fun j : Fin k ↦
        (π'.blocks ⟨2 * j.1 + 1, by omega⟩, π'.blocks ⟨2 * j.1 + 2, by omega⟩)
    if m % 2 = 0 then (pairs ⟨m / 2, by omega⟩).1 else (pairs ⟨m / 2, by omega⟩).2

private lemma insertSingletonPairBlocks_zero {n k : ℕ} (i : Fin (k + 1)) (posEven : Bool)
    (π' : OrderedSignedPartition n k) : insertSingletonPairBlocks i posEven π' 0 = π'.blocks 0 :=
  rfl

private lemma insertSingletonPairBlocks_odd {n k : ℕ} (i : Fin (k + 1)) (posEven : Bool)
    (π' : OrderedSignedPartition n k) :
    insertSingletonPairBlocks i posEven π' ⟨2 * i.1 + 1, by omega⟩ =
      if posEven then {-topEl n} else {topEl n} := by
  have := i.isLt
  have hm : (2 * i.1) % 2 = 0 := by omega
  change (if (2 * i.1) % 2 = 0 then _ else _) = _
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h,
    show (⟨(2 * i.1) / 2, by omega⟩ : Fin (k + 1)) = i from Fin.ext (by dsimp; omega),
    Fin.insertNth_apply_same]
  cases posEven <;> rfl

private lemma insertSingletonPairBlocks_even {n k : ℕ} (i : Fin (k + 1)) (posEven : Bool)
    (π' : OrderedSignedPartition n k) :
    insertSingletonPairBlocks i posEven π' ⟨2 * i.1 + 2, by omega⟩ =
      if posEven then {topEl n} else {-topEl n} := by
  have := i.isLt
  have hm : ¬ (2 * i.1 + 1) % 2 = 0 := by omega
  change (if (2 * i.1 + 1) % 2 = 0 then _ else _) = _
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm,
    show (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin (k + 1)) = i from Fin.ext (by dsimp; omega),
    Fin.insertNth_apply_same]
  cases posEven <;> rfl

private lemma insertSingletonPairBlocks_liftIdx {n k : ℕ} (i : Fin (k + 1)) (posEven : Bool)
    (π' : OrderedSignedPartition n k) (b₀ : Fin (2 * k + 1)) :
    insertSingletonPairBlocks i posEven π' (liftIdx i b₀) = π'.blocks b₀ := by
  by_cases hb0 : b₀ = 0
  · subst hb0; rw [liftIdx_zero, insertSingletonPairBlocks_zero]
  · have := b₀.isLt; let q : Fin k := ⟨(b₀.1 - 1) / 2, by omega⟩
    rcases nonzero_block_pair_cases hb0 with h | h <;> rw [h]
    · rw [liftIdx_odd]
      have hm : (2 * (i.succAbove q).1) % 2 = 0 := by omega
      change (if (2 * (i.succAbove q).1) % 2 = 0 then _ else _) = _
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd hm h',
        show (⟨(2 * (i.succAbove q).1) / 2, by omega⟩ : Fin (k + 1)) = i.succAbove q from
          Fin.ext (by dsimp; omega), Fin.insertNth_apply_succAbove]
    · rw [liftIdx_even]
      have hm : ¬ (2 * (i.succAbove q).1 + 1) % 2 = 0 := by omega
      change (if (2 * (i.succAbove q).1 + 1) % 2 = 0 then _ else _) = _
      rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hm,
        show (⟨(2 * (i.succAbove q).1 + 1) / 2, by omega⟩ : Fin (k + 1)) = i.succAbove q from
          Fin.ext (by dsimp; omega), Fin.insertNth_apply_succAbove]

/-- Insert the new singleton block pair `{±(n + 1)}` at slot `i : Fin (k + 1)` of an ordered
signed partition `π' : OrderedSignedPartition n k`, placing `{+(n + 1)}` in the even block
iff `posEven = true`. -/
def insertSingletonPair {n k : ℕ} (i : Fin (k + 1)) (posEven : Bool)
    (π' : OrderedSignedPartition n k) : OrderedSignedPartition (n + 1) (k + 1) where
  blocks := insertSingletonPairBlocks i posEven π'
  nonempty b := by
    rcases eq_odd_or_even_or_liftIdx i b with rfl | rfl | ⟨b₀, rfl⟩
    · rw [insertSingletonPairBlocks_odd]; split_ifs <;> exact Finset.singleton_nonempty _
    · rw [insertSingletonPairBlocks_even]; split_ifs <;> exact Finset.singleton_nonempty _
    · rw [insertSingletonPairBlocks_liftIdx]; exact π'.nonempty b₀
  pairwiseDisjoint := by
    have hd_ol : ∀ a₂,
        Disjoint (insertSingletonPairBlocks i posEven π' ⟨2 * i.1 + 1, by omega⟩)
          (insertSingletonPairBlocks i posEven π' (liftIdx i a₂)) := fun a₂ ↦ by
      rw [insertSingletonPairBlocks_odd, insertSingletonPairBlocks_liftIdx, Finset.disjoint_left]
      intro x hx1 hx2
      cases posEven <;> simp only [↓reduceIte, Bool.false_eq_true, Finset.mem_singleton] at hx1
      · exact topEl_notMem_blocks π' a₂ (hx1 ▸ hx2)
      · exact neg_topEl_notMem_blocks π' a₂ (hx1 ▸ hx2)
    have hd_el : ∀ a₂,
        Disjoint (insertSingletonPairBlocks i posEven π' ⟨2 * i.1 + 2, by omega⟩)
          (insertSingletonPairBlocks i posEven π' (liftIdx i a₂)) := fun a₂ ↦ by
      rw [insertSingletonPairBlocks_even, insertSingletonPairBlocks_liftIdx, Finset.disjoint_left]
      intro x hx1 hx2
      cases posEven <;> simp only [↓reduceIte, Bool.false_eq_true, Finset.mem_singleton] at hx1
      · exact neg_topEl_notMem_blocks π' a₂ (hx1 ▸ hx2)
      · exact topEl_notMem_blocks π' a₂ (hx1 ▸ hx2)
    intro b₁ b₂ hne; rcases eq_odd_or_even_or_liftIdx i b₁ with rfl | rfl | ⟨a₁, rfl⟩ <;>
      rcases eq_odd_or_even_or_liftIdx i b₂ with rfl | rfl | ⟨a₂, rfl⟩
    · exact absurd rfl hne
    · rw [insertSingletonPairBlocks_odd, insertSingletonPairBlocks_even]
      cases posEven <;> simp [topEl_def] <;> omega
    · exact hd_ol a₂
    · rw [insertSingletonPairBlocks_even, insertSingletonPairBlocks_odd]
      cases posEven <;> simp [topEl_def] <;> omega
    · exact absurd rfl hne
    · exact hd_el a₂
    · exact (hd_ol a₁).symm
    · exact (hd_el a₁).symm
    · rw [insertSingletonPairBlocks_liftIdx, insertSingletonPairBlocks_liftIdx]
      exact π'.pairwiseDisjoint fun ha ↦ hne (congrArg (liftIdx i) ha)
  biUnion_eq := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_signedRange_iff]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨b, hb⟩; rcases eq_odd_or_even_or_liftIdx i b with rfl | rfl | ⟨b₀, rfl⟩
      · rw [insertSingletonPairBlocks_odd] at hb; cases posEven <;>
          simp only [↓reduceIte, Bool.false_eq_true, Finset.mem_singleton] at hb <;>
          rw [hb, topEl_def] <;> omega
      · rw [insertSingletonPairBlocks_even] at hb; cases posEven <;>
          simp only [↓reduceIte, Bool.false_eq_true, Finset.mem_singleton] at hb <;>
          rw [hb, topEl_def] <;> omega
      · rw [insertSingletonPairBlocks_liftIdx] at hb
        have := (mem_signedRange_iff n x).mp (π'.subset_signedRange b₀ hb); omega
    · by_cases htop : x = topEl n
      · subst htop; cases posEven <;>
          [(exact ⟨⟨2 * i.1 + 1, by omega⟩, by rw [insertSingletonPairBlocks_odd]; simp⟩);
           (exact ⟨⟨2 * i.1 + 2, by omega⟩, by rw [insertSingletonPairBlocks_even]; simp⟩)]
      · by_cases hntop : x = -topEl n
        · subst hntop; cases posEven <;>
            [(exact ⟨⟨2 * i.1 + 2, by omega⟩, by rw [insertSingletonPairBlocks_even]; simp⟩);
             (exact ⟨⟨2 * i.1 + 1, by omega⟩, by rw [insertSingletonPairBlocks_odd]; simp⟩)]
        · have hxn : x ∈ signedRange n := by
            rw [mem_signedRange_iff]; rw [topEl_def] at htop hntop; omega
          obtain ⟨b₀, _, hxb⟩ := Finset.mem_biUnion.mp (π'.biUnion_eq.symm ▸ hxn)
          exact ⟨liftIdx i b₀, by rwa [insertSingletonPairBlocks_liftIdx]⟩
  zero_mem_zeroBlock := by rw [insertSingletonPairBlocks_zero]; exact π'.zero_mem_zeroBlock
  neg_mem_zeroBlock hx := by
    rw [insertSingletonPairBlocks_zero] at hx ⊢; exact π'.neg_mem_zeroBlock hx
  pair_neg_eq p := by
    rcases i.eq_self_or_eq_succAbove p with hp | ⟨j, rfl⟩
    · subst hp; rw [insertSingletonPairBlocks_even, insertSingletonPairBlocks_odd]
      cases posEven <;> simp
    · rw [← liftIdx_even i j, ← liftIdx_odd i j, insertSingletonPairBlocks_liftIdx,
        insertSingletonPairBlocks_liftIdx, π'.pair_neg_eq j]

private lemma blocks_insertSingletonPair_odd {n k : ℕ} (i : Fin (k + 1)) (posEven : Bool)
    (π' : OrderedSignedPartition n k) :
    (insertSingletonPair i posEven π').blocks ⟨2 * i.1 + 1, by omega⟩ =
      if posEven then {-topEl n} else {topEl n} :=
  insertSingletonPairBlocks_odd i posEven π'

private lemma blocks_insertSingletonPair_even {n k : ℕ} (i : Fin (k + 1)) (posEven : Bool)
    (π' : OrderedSignedPartition n k) :
    (insertSingletonPair i posEven π').blocks ⟨2 * i.1 + 2, by omega⟩ =
      if posEven then {topEl n} else {-topEl n} :=
  insertSingletonPairBlocks_even i posEven π'

private lemma blocks_insertSingletonPair_liftIdx {n k : ℕ} (i : Fin (k + 1)) (posEven : Bool)
    (π' : OrderedSignedPartition n k) (b₀ : Fin (2 * k + 1)) :
    (insertSingletonPair i posEven π').blocks (liftIdx i b₀) = π'.blocks b₀ :=
  insertSingletonPairBlocks_liftIdx i posEven π' b₀

private lemma blockOf_top_insertSingletonPair {n k : ℕ} (i : Fin (k + 1)) (posEven : Bool)
    (π' : OrderedSignedPartition n k) :
    (insertSingletonPair i posEven π').blockOf (topEl n) (topEl_mem_signedRange n) =
      if posEven then ⟨2 * i.1 + 2, by omega⟩ else ⟨2 * i.1 + 1, by omega⟩ := by
  rw [OrderedSignedPartition.blockOf_eq_iff]; cases posEven
  · simp only [Bool.false_eq_true, ↓reduceIte, blocks_insertSingletonPair_odd,
      Finset.mem_singleton]
  · simp only [↓reduceIte, blocks_insertSingletonPair_even, Finset.mem_singleton]

private lemma isSingletonTop_insertSingletonPair {n k : ℕ} (i : Fin (k + 1)) (posEven : Bool)
    (π' : OrderedSignedPartition n k) : IsSingletonTop (insertSingletonPair i posEven π') := by
  rw [isSingletonTop_iff, blockOf_top_insertSingletonPair]; cases posEven <;>
    [simp only [Bool.false_eq_true, ↓reduceIte, blocks_insertSingletonPair_odd];
     simp only [↓reduceIte, blocks_insertSingletonPair_even]]

private lemma minAbs_insertSingletonPair_odd {n k : ℕ} (i : Fin (k + 1)) (posEven : Bool)
    (π' : OrderedSignedPartition n k) :
    (insertSingletonPair i posEven π').minAbs ⟨2 * i.1 + 1, by omega⟩ = n + 1 := by
  simp only [OrderedSignedPartition.minAbs_def, blocks_insertSingletonPair_odd]
  cases posEven <;> simp [topEl_def] <;> omega

private lemma minAbs_insertSingletonPair_even {n k : ℕ} (i : Fin (k + 1)) (posEven : Bool)
    (π' : OrderedSignedPartition n k) :
    (insertSingletonPair i posEven π').minAbs ⟨2 * i.1 + 2, by omega⟩ = n + 1 := by
  rw [OrderedSignedPartition.minAbs_pair_even, minAbs_insertSingletonPair_odd]

private lemma minAbs_insertSingletonPair_liftIdx {n k : ℕ} (i : Fin (k + 1)) (posEven : Bool)
    (π' : OrderedSignedPartition n k) (b₀ : Fin (2 * k + 1)) :
    (insertSingletonPair i posEven π').minAbs (liftIdx i b₀) = π'.minAbs b₀ := by
  simp only [OrderedSignedPartition.minAbs_def, blocks_insertSingletonPair_liftIdx]

private lemma isStandard_insertSingletonPair_iff {n k : ℕ} (i : Fin (k + 1)) (posEven : Bool)
    (π' : OrderedSignedPartition n k) :
    (insertSingletonPair i posEven π').IsStandard ↔
      i = Fin.last k ∧ posEven = true ∧ π'.IsStandard := by
  have hlift_even : ∀ (m : ℕ) (hm : m < k + 1),
      (⟨2 * m, by omega⟩ : Fin (2 * (k + 1) + 1)) = liftIdx (Fin.last k) ⟨2 * m, by omega⟩ :=
    fun m hm ↦ (liftIdx_last_two_mul (⟨m, hm⟩ : Fin (k + 1))).symm
  refine ⟨fun hstd ↦ ?_, ?_⟩
  · let π := insertSingletonPair i posEven π'
    have hpe : posEven = true := by
      have hm := hstd.1 i
      rw [show π.minAbs ⟨2 * i.1 + 2, by omega⟩ = n + 1 from minAbs_insertSingletonPair_even _ _ _,
        show π.blocks ⟨2 * i.1 + 2, by omega⟩ = _ from blocks_insertSingletonPair_even _ _ _] at hm
      cases posEven <;> simp [topEl_def] at hm ⊢; omega
    subst hpe
    have hilast : i = Fin.last k := by
      by_contra hne
      have hilt : i.1 < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) fun h ↦ hne (Fin.ext h)
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have hsucc := congrArg Fin.val (Fin.succAbove_of_le_castSucc i ⟨k', by omega⟩
        (Fin.le_def.mpr (by dsimp; omega)))
      have hsucc' : (i.succAbove ⟨k', by omega⟩).1 = k' + 1 := hsucc
      have hlt_min : π.minAbs ⟨2 * i.1 + 2, by omega⟩ <
          π.minAbs ⟨2 * (k' + 1) + 2, by omega⟩ := by
        simpa [Nat.mul_add] using hstd.2 (Fin.mk_lt_mk.mpr (by omega) :
          (⟨i.1 + 1, by omega⟩ : Fin (k' + 3)) < ⟨k' + 2, by omega⟩)
      have hlift_k : (⟨2 * (k' + 1) + 2, by omega⟩ : Fin (2 * (k' + 2) + 1)) = liftIdx i
          ⟨2 * (⟨k', by omega⟩ : Fin (k' + 1)).1 + 2, by omega⟩ := by
        rw [liftIdx_even]; exact Fin.ext (by dsimp; omega)
      have hle_n : π.minAbs ⟨2 * (k' + 1) + 2, by omega⟩ ≤ n := by
        rw [hlift_k, minAbs_insertSingletonPair_liftIdx]; exact π'.minAbs_le _
      rw [show π.minAbs ⟨2 * i.1 + 2, by omega⟩ = n + 1 from minAbs_insertSingletonPair_even _ _ _]
        at hlt_min
      omega
    subst hilast
    refine ⟨rfl, rfl, (OrderedSignedPartition.isStandard_iff π').mpr ⟨fun j ↦ ?_, fun a b hab ↦ ?_⟩⟩
    · have hm := hstd.1 ⟨j.1, by omega⟩; dsimp only [π] at hm
      have hidx : (⟨2 * j.1 + 2, by omega⟩ : Fin (2 * (k + 1) + 1)) =
          liftIdx (Fin.last k) ⟨2 * j.1 + 2, by omega⟩ := by
        simpa [Nat.mul_add] using hlift_even (j.1 + 1) (by omega)
      rw [hidx, minAbs_insertSingletonPair_liftIdx, blocks_insertSingletonPair_liftIdx] at hm
      exact hm
    · have hlt := hstd.2 (Fin.mk_lt_mk.mpr hab : (⟨a.1, by omega⟩ : Fin (k + 2)) < ⟨b.1, by omega⟩)
      dsimp only [π] at hlt
      rw [hlift_even a.1 a.isLt, hlift_even b.1 b.isLt,
        minAbs_insertSingletonPair_liftIdx, minAbs_insertSingletonPair_liftIdx] at hlt
      exact hlt
  · rintro ⟨hi, hp, hstd⟩; subst hi; subst hp
    rw [OrderedSignedPartition.isStandard_iff]; refine ⟨fun j ↦ ?_, fun a b hab ↦ ?_⟩
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp j.isLt) with hj | hj
      · have hj' : j = Fin.last k := Fin.ext hj; subst hj'
        rw [minAbs_insertSingletonPair_even, blocks_insertSingletonPair_even]; simp [topEl_def]
      · have hidx : (⟨2 * j.1 + 2, by omega⟩ : Fin (2 * (k + 1) + 1)) =
            liftIdx (Fin.last k) ⟨2 * j.1 + 2, by omega⟩ := by
          simpa [Nat.mul_add] using hlift_even (j.1 + 1) (by omega)
        rw [hidx, minAbs_insertSingletonPair_liftIdx, blocks_insertSingletonPair_liftIdx]
        exact hstd.1 ⟨j.1, hj⟩
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp b.isLt) with hb | hb
      · have hb' : b = Fin.last (k + 1) := Fin.ext hb; subst hb'
        have ha : a.1 < k + 1 := Nat.lt_succ_of_le (by have := Fin.lt_def.mp hab; omega)
        dsimp only; rw [hlift_even a.1 ha,
          show (⟨2 * (Fin.last (k + 1)).1, by omega⟩ : Fin (2 * (k + 1) + 1)) =
            ⟨2 * (Fin.last k).1 + 2, by omega⟩ from Fin.ext (by dsimp; omega),
          minAbs_insertSingletonPair_liftIdx, minAbs_insertSingletonPair_even]
        have := π'.minAbs_le ⟨2 * a.1, by omega⟩; omega
      · have ha : a.1 < k + 1 := lt_trans (Fin.lt_def.mp hab) hb; dsimp only
        rw [hlift_even a.1 ha, hlift_even b.1 hb, minAbs_insertSingletonPair_liftIdx,
          minAbs_insertSingletonPair_liftIdx]
        exact hstd.2 (Fin.mk_lt_mk.mpr (Fin.lt_def.mp hab) : (⟨a.1, ha⟩ : Fin (k + 1)) < ⟨b.1, hb⟩)

private lemma card_filter_le_top_zero {n k : ℕ} (i : Fin (k + 1)) (posEven : Bool)
    (π' : OrderedSignedPartition n k) (a : Fin (2 * k + 1)) (j' : Fin (2 * (k + 1) + 1))
    (hj' : (insertSingletonPair i posEven π').minAbs j' = n + 1) :
    #(((insertSingletonPair i posEven π').blocks (liftIdx i a)).filter fun s ↦
        ((insertSingletonPair i posEven π').minAbs j' : ℤ) ≤ s) = 0 := by
  rw [hj', blocks_insertSingletonPair_liftIdx, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s hs; have := (mem_signedRange_iff n s).mp (π'.subset_signedRange a hs); omega

private lemma card_filter_singleton_eq {x : ℤ} (P : ℤ → Prop) [DecidablePred P] :
    #(({x} : Finset ℤ).filter P) = if P x then 1 else 0 := by
  by_cases h : P x <;> [rw [Finset.filter_true_of_mem (by simp [h])];
    rw [Finset.filter_false_of_mem (by simp [h])]] <;> simp [h]

private lemma card_filter_le_singleton_sum {n k : ℕ} (i : Fin (k + 1)) (posEven : Bool)
    (π' : OrderedSignedPartition n k) (b : Fin (2 * k + 1)) :
    #(((insertSingletonPair i posEven π').blocks ⟨2 * i.1 + 1, by omega⟩).filter fun s ↦
        ((insertSingletonPair i posEven π').minAbs (liftIdx i b) : ℤ) ≤ s) +
      #(((insertSingletonPair i posEven π').blocks ⟨2 * i.1 + 2, by omega⟩).filter fun s ↦
        ((insertSingletonPair i posEven π').minAbs (liftIdx i b) : ℤ) ≤ s) = 1 := by
  rw [minAbs_insertSingletonPair_liftIdx, blocks_insertSingletonPair_odd,
    blocks_insertSingletonPair_even]
  have := π'.minAbs_le b
  have h1 : (π'.minAbs b : ℤ) ≤ topEl n := by rw [topEl_def]; omega
  have h2 : ¬ (π'.minAbs b : ℤ) ≤ -topEl n := by rw [topEl_def]; omega
  cases posEven <;> simp only [Bool.false_eq_true, ↓reduceIte, card_filter_singleton_eq, h1, h2]

private lemma sum_double_insertSingletonPair {n k : ℕ} (i : Fin (k + 1)) (posEven : Bool)
    (π' : OrderedSignedPartition n k) (rel : ∀ {m}, Fin (2 * m + 1) → Fin (2 * m + 1) → Prop)
    [∀ {m}, DecidableRel (@rel m)] (hirr : ∀ {m} (x : Fin (2 * m + 1)), ¬ rel x x)
    (hrel : ∀ a b : Fin (2 * k + 1), rel (liftIdx i a) (liftIdx i b) ↔ rel a b)
    (hsing_rel : ∀ j : Fin (2 * k + 1),
      rel ⟨2 * i.1 + 1, by omega⟩ (liftIdx i j) ↔ rel ⟨2 * i.1 + 2, by omega⟩ (liftIdx i j)) :
    (∑ j' : Fin (2 * (k + 1) + 1), ∑ i' : Fin (2 * (k + 1) + 1),
      if rel i' j' then #(((insertSingletonPair i posEven π').blocks i').filter fun s ↦
        ((insertSingletonPair i posEven π').minAbs j' : ℤ) ≤ s) else 0) =
      (∑ j : Fin (2 * k + 1), ∑ a : Fin (2 * k + 1),
        if rel a j then #((π'.blocks a).filter fun s ↦ (π'.minAbs j : ℤ) ≤ s) else 0) +
        (if @rel (k + 1) ⟨2 * i.1 + 1, by omega⟩ ⟨2 * i.1 + 2, by omega⟩ then
          if posEven then 0 else 1 else 0) +
        (if @rel (k + 1) ⟨2 * i.1 + 2, by omega⟩ ⟨2 * i.1 + 1, by omega⟩ then
          if posEven then 1 else 0 else 0) +
        ∑ j : Fin (2 * k + 1), if rel ⟨2 * i.1 + 1, by omega⟩ (liftIdx i j) then 1 else 0 := by
  let π := insertSingletonPair i posEven π'
  let a1 : Fin (2 * (k + 1) + 1) := ⟨2 * i.1 + 1, by omega⟩
  let a2 : Fin (2 * (k + 1) + 1) := ⟨2 * i.1 + 2, by omega⟩
  let term (j' i' : Fin (2 * (k + 1) + 1)) : ℕ :=
    if rel i' j' then #((π.blocks i').filter fun s ↦ (π.minAbs j' : ℤ) ≤ s) else 0
  have h1 : ((n + 1 : ℕ) : ℤ) ≤ topEl n := by rw [topEl_def]
  have h2 : ¬ ((n + 1 : ℕ) : ℤ) ≤ -topEl n := by rw [topEl_def]; omega
  have hsum_lift_zero : ∀ j', π.minAbs j' = n + 1 → ∑ a, term j' (liftIdx i a) = 0 :=
    fun j' hj' ↦ Finset.sum_eq_zero fun a _ ↦ by
      dsimp only [term]; split_ifs <;> [exact card_filter_le_top_zero i posEven π' a j' hj'; rfl]
  have h_odd : ∑ i', term a1 i' = if rel a2 a1 then if posEven then 1 else 0 else 0 := by
    rw [splitFinSum i, hsum_lift_zero a1 (minAbs_insertSingletonPair_odd i posEven π'), add_zero]
    dsimp only [term, π, a1, a2]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hirr _), zero_add]
    by_cases hr : @rel (k + 1) ⟨2 * i.1 + 2, by omega⟩ ⟨2 * i.1 + 1, by omega⟩
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h, ite_eq_left_iff.mpr fun h ↦ absurd hr h,
        minAbs_insertSingletonPair_odd, blocks_insertSingletonPair_even]
      cases posEven <;> simp only [Bool.false_eq_true, ↓reduceIte, card_filter_singleton_eq, h1, h2]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr, ite_eq_right_iff.mpr fun h ↦ absurd h hr]
  have h_even : ∑ i', term a2 i' = if rel a1 a2 then if posEven then 0 else 1 else 0 := by
    rw [splitFinSum i, hsum_lift_zero a2 (minAbs_insertSingletonPair_even i posEven π'), add_zero]
    dsimp only [term, π, a1, a2]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hirr _), add_zero]
    by_cases hr : @rel (k + 1) ⟨2 * i.1 + 1, by omega⟩ ⟨2 * i.1 + 2, by omega⟩
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h, ite_eq_left_iff.mpr fun h ↦ absurd hr h,
        minAbs_insertSingletonPair_even, blocks_insertSingletonPair_odd]
      cases posEven <;> simp only [Bool.false_eq_true, ↓reduceIte, card_filter_singleton_eq, h1, h2]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr, ite_eq_right_iff.mpr fun h ↦ absurd h hr]
  have h_lift : ∀ j : Fin (2 * k + 1),
      ∑ i', term (liftIdx i j) i' =
        (∑ a : Fin (2 * k + 1),
          if rel a j then #((π'.blocks a).filter fun s ↦ (π'.minAbs j : ℤ) ≤ s) else 0) +
          if rel ⟨2 * i.1 + 1, by omega⟩ (liftIdx i j) then 1 else 0 := fun j ↦ by
    rw [splitFinSum i, add_comm _ (∑ a, _)]; congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_; dsimp only [term, π]; simp only [hrel a j]
      split_ifs <;>
        [rw [minAbs_insertSingletonPair_liftIdx, blocks_insertSingletonPair_liftIdx]; rfl]
    · dsimp only [term, π, a1, a2]; by_cases hr1 : rel ⟨2 * i.1 + 1, by omega⟩ (liftIdx i j)
      · have hr2 : rel ⟨2 * i.1 + 2, by omega⟩ (liftIdx i j) := (hsing_rel j).mp hr1
        simp only [hr1, hr2, ↓reduceIte]; exact card_filter_le_singleton_sum i posEven π' j
      · have hr2 : ¬ rel ⟨2 * i.1 + 2, by omega⟩ (liftIdx i j) := fun h ↦ hr1 ((hsing_rel j).mpr h)
        simp only [hr1, hr2, ↓reduceIte, add_zero]
  rw [splitFinSum i, h_odd, h_even, Finset.sum_congr rfl (fun j _ ↦ h_lift j),
    Finset.sum_add_distrib]; dsimp only [a1, a2]; ac_rfl

private lemma sum_Iio_eq_if {M : Type*} [AddCommMonoid M] {m : ℕ} (f : Fin m → Fin m → M) :
    ∑ j, ∑ a ∈ Finset.Iio j, f j a = ∑ j : Fin m, ∑ a : Fin m, if a < j then f j a else 0 :=
  Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_filter]; congr 1; ext; simp [Finset.mem_Iio]

private lemma sum_Ioi_eq_if {M : Type*} [AddCommMonoid M] {m : ℕ} (f : Fin m → Fin m → M) :
    ∑ j, ∑ a ∈ Finset.Ioi j, f j a = ∑ j : Fin m, ∑ a : Fin m, if j < a then f j a else 0 :=
  Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_filter]; congr 1; ext; simp [Finset.mem_Ioi]

/-- Increment of `inv` under inserting singleton pair `{±(n + 1)}` at slot `i`. -/
lemma inv_insertSingletonPair {n k : ℕ} (i : Fin (k + 1)) (posEven : Bool)
    (π' : OrderedSignedPartition n k) :
    (insertSingletonPair i posEven π').inv =
      π'.inv + (2 * (k - i.1) + if posEven then 0 else 1) := by
  rw [OrderedSignedPartition.inv_def, OrderedSignedPartition.inv_def, sum_Iio_eq_if,
    sum_Iio_eq_if, sum_double_insertSingletonPair i posEven π' (fun a b ↦ a < b)
      (fun _ ↦ lt_irrefl _) (fun a b ↦ (liftIdx_strictMono i).lt_iff_lt) (fun j ↦ by
        rcases liftIdx_lt_or_gt i j with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> simp only [Fin.lt_def] <;> omega)]
  have h12 : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * (k + 1) + 1)) < ⟨2 * i.1 + 2, by omega⟩ :=
    Fin.mk_lt_mk.mpr (by omega)
  have h21 : ¬ (⟨2 * i.1 + 2, by omega⟩ : Fin (2 * (k + 1) + 1)) < ⟨2 * i.1 + 1, by omega⟩ :=
    Fin.lt_def.not.mpr (by dsimp; omega)
  have hcnt :
      (∑ j : Fin (2 * k + 1),
        if (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * (k + 1) + 1)) < liftIdx i j then 1 else 0) =
        #(Finset.univ.filter fun j : Fin (2 * k + 1) ↦ 2 * i.1 < j.1) := by
    rw [Finset.card_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases liftIdx_lt_or_gt i j with ⟨hj1, hlt⟩ | ⟨hj2, hgt⟩
    · have hnl : ¬ (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * (k + 1) + 1)) < liftIdx i j := by
        rw [Fin.lt_def]; dsimp only; omega
      simp [hnl, show ¬ 2 * i.1 < j.1 by omega]
    · have hl : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * (k + 1) + 1)) < liftIdx i j := by
        rw [Fin.lt_def]; dsimp only; omega
      simp [hl, hj2]
  rw [hcnt, card_filter_gt_fin (2 * i.1) (by omega)]
  simp only [h12, h21, ↓reduceIte, add_zero]; omega

/-- Increment of `losB'` under inserting singleton pair `{±(n + 1)}` at slot `i`. -/
lemma losB'_insertSingletonPair {n k : ℕ} (i : Fin (k + 1)) (posEven : Bool)
    (π' : OrderedSignedPartition n k) :
    (insertSingletonPair i posEven π').losB' =
      π'.losB' + (2 * i.1 + if posEven then 2 else 1) := by
  rw [OrderedSignedPartition.losB'_def, OrderedSignedPartition.losB'_def, sum_Ioi_eq_if,
    sum_Ioi_eq_if, sum_double_insertSingletonPair i posEven π' (fun a b ↦ b < a)
      (fun _ ↦ lt_irrefl _) (fun a b ↦ (liftIdx_strictMono i).lt_iff_lt) (fun j ↦ by
        rcases liftIdx_lt_or_gt i j with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> simp only [Fin.lt_def] <;> omega)]
  have h12 : ¬ (⟨2 * i.1 + 2, by omega⟩ : Fin (2 * (k + 1) + 1)) < ⟨2 * i.1 + 1, by omega⟩ :=
    Fin.lt_def.not.mpr (by dsimp; omega)
  have h21 : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * (k + 1) + 1)) < ⟨2 * i.1 + 2, by omega⟩ :=
    Fin.mk_lt_mk.mpr (by omega)
  have hcnt :
      (∑ j : Fin (2 * k + 1),
        if liftIdx i j < (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * (k + 1) + 1)) then 1 else 0) =
        #(Finset.univ.filter fun j : Fin (2 * k + 1) ↦ j.1 < 2 * i.1 + 1) := by
    rw [Finset.card_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases liftIdx_lt_or_gt i j with ⟨hj1, hlt⟩ | ⟨hj2, hgt⟩
    · have hl : liftIdx i j < (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * (k + 1) + 1)) := by
        rw [Fin.lt_def]; dsimp only; omega
      simp [hl, show j.1 < 2 * i.1 + 1 by omega]
    · have hnl : ¬ liftIdx i j < (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * (k + 1) + 1)) := by
        rw [Fin.lt_def]; dsimp only; omega
      simp [hnl, show ¬ j.1 < 2 * i.1 + 1 by omega]
  rw [hcnt, card_filter_lt_fin (2 * i.1 + 1) (by omega)]
  simp only [h12, h21, ↓reduceIte, add_zero]; cases posEven <;> simp; omega

private lemma singleton_block_ne_zero {n k : ℕ} (π : OrderedSignedPartition (n + 1) (k + 1))
    (h : IsSingletonTop π) : π.blockOf (topEl n) (topEl_mem_signedRange n) ≠ 0 := fun h0 ↦ by
  have hs : π.blocks 0 = {topEl n} := by rw [← h0]; exact h.blocks_blockOf
  have hz : (0 : ℤ) ∈ ({topEl n} : Finset ℤ) := hs ▸ π.zero_mem_zeroBlock
  rw [Finset.mem_singleton, topEl_def] at hz; omega

private def eraseSingletonPair {n k : ℕ} (π : OrderedSignedPartition (n + 1) (k + 1))
    (h : IsSingletonTop π) : OrderedSignedPartition n k :=
  let r : Fin (2 * (k + 1) + 1) := π.blockOf (topEl n) (topEl_mem_signedRange n)
  let i : Fin (k + 1) := ⟨(r.1 - 1) / 2, by have := r.isLt; omega⟩
  { blocks := fun b ↦ π.blocks (liftIdx i b)
    nonempty := fun _ ↦ π.nonempty _
    pairwiseDisjoint := fun _ _ hne ↦ π.pairwiseDisjoint ((liftIdx_strictMono i).injective.ne hne)
    biUnion_eq := by
      have hr0 : r ≠ 0 := singleton_block_ne_zero π h
      have hsing : π.blocks r = {topEl n} := h.blocks_blockOf
      have hsing_p : π.blocks (partner r) = {-topEl n} := by
        ext x; rw [mem_blocks_partner_iff, hsing, Finset.mem_singleton, Finset.mem_singleton]
        exact neg_eq_iff_eq_neg
      have hnot_r : ∀ b₀, liftIdx i b₀ ≠ r := fun b₀ ↦ by
        rcases nonzero_block_pair_cases hr0 with hr | hr <;>
          [(rw [hr]; exact liftIdx_ne_odd i b₀); (rw [hr]; exact liftIdx_ne_even i b₀)]
      have hnot_pr : ∀ b₀, liftIdx i b₀ ≠ partner r := fun b₀ ↦ by
        rcases nonzero_block_pair_cases hr0 with hr | hr <;>
          [(rw [hr, partner_odd]; exact liftIdx_ne_even i b₀);
           (rw [hr, partner_even]; exact liftIdx_ne_odd i b₀)]
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_signedRange_iff]
      refine ⟨fun ⟨b₀, hxb⟩ ↦ ?_, fun ⟨hx1, hxn⟩ ↦ ?_⟩
      · have hsr := (mem_signedRange_iff (n + 1) x).mp (π.subset_signedRange (liftIdx i b₀) hxb)
        have hxt : x ≠ topEl n := fun heq ↦ Finset.disjoint_left.mp
          (π.pairwiseDisjoint (hnot_r b₀)) (heq ▸ hxb) (hsing ▸ Finset.mem_singleton_self _)
        have hxnt : x ≠ -topEl n := fun heq ↦ Finset.disjoint_left.mp
          (π.pairwiseDisjoint (hnot_pr b₀)) (heq ▸ hxb) (hsing_p ▸ Finset.mem_singleton_self _)
        rw [topEl_def] at hxt hxnt; omega
      · have hx' : x ∈ signedRange (n + 1) := (mem_signedRange_iff (n + 1) x).mpr (by omega)
        let b := π.blockOf x hx'; have hxb := π.mem_blocks_blockOf x hx'
        have hnot_rp : ∀ {b'}, b' = r ∨ b' = partner r → x ∈ π.blocks b' → False := by
          rintro b' (rfl | rfl) hx'
          · rw [hsing, Finset.mem_singleton, topEl_def] at hx'; omega
          · rw [hsing_p, Finset.mem_singleton, topEl_def] at hx'; omega
        rcases eq_odd_or_even_or_liftIdx i b with hb | hb | ⟨b₀, hb⟩ <;>
          [exact absurd (hb ▸ hxb) (hnot_rp (odd_eq_block_or_partner hr0));
           exact absurd (hb ▸ hxb) (hnot_rp (even_eq_block_or_partner hr0)); exact ⟨b₀, hb ▸ hxb⟩]
    zero_mem_zeroBlock := π.zero_mem_zeroBlock
    neg_mem_zeroBlock := π.neg_mem_zeroBlock
    pair_neg_eq := fun j ↦ by rw [liftIdx_even, liftIdx_odd, π.pair_neg_eq] }

private lemma insertSingletonPair_eraseSingletonPair {n k : ℕ}
    (π : OrderedSignedPartition (n + 1) (k + 1)) (h : IsSingletonTop π) :
    let r := π.blockOf (topEl n) (topEl_mem_signedRange n)
    insertSingletonPair ⟨(r.1 - 1) / 2, by have := singleton_block_ne_zero π h; omega⟩
      (decide (r.1 % 2 = 0)) (eraseSingletonPair π h) = π := by
  intro r; have hr0 : r ≠ 0 := singleton_block_ne_zero π h
  let i : Fin (k + 1) := ⟨(r.1 - 1) / 2, by have := r.isLt; omega⟩
  have hsing : π.blocks r = {topEl n} := h.blocks_blockOf
  have hsing_p : π.blocks (partner r) = {-topEl n} := by
    ext x; rw [mem_blocks_partner_iff, hsing, Finset.mem_singleton, Finset.mem_singleton]
    exact neg_eq_iff_eq_neg
  ext b x; rcases eq_odd_or_even_or_liftIdx i b with rfl | rfl | ⟨b₀, rfl⟩
  · rw [blocks_insertSingletonPair_odd]; rcases nonzero_block_pair_cases hr0 with hr | hr
    · have hd : decide (r.1 % 2 = 0) = false := by rw [hr]; simp
      have hr' : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * (k + 1) + 1)) = r := hr.symm
      rw [hd, hr', hsing]; simp
    · have hd : decide (r.1 % 2 = 0) = true := by rw [hr]; simp
      have hpr' : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * (k + 1) + 1)) = partner r := by
        rw [hr, partner_even]
      rw [hd, hpr', hsing_p]; simp
  · rw [blocks_insertSingletonPair_even]; rcases nonzero_block_pair_cases hr0 with hr | hr
    · have hd : decide (r.1 % 2 = 0) = false := by rw [hr]; simp
      have hpr' : (⟨2 * i.1 + 2, by omega⟩ : Fin (2 * (k + 1) + 1)) = partner r := by
        rw [hr, partner_odd]
      rw [hd, hpr', hsing_p]; simp
    · have hd : decide (r.1 % 2 = 0) = true := by rw [hr]; simp
      have hr' : (⟨2 * i.1 + 2, by omega⟩ : Fin (2 * (k + 1) + 1)) = r := hr.symm
      rw [hd, hr', hsing]; simp
  · rw [blocks_insertSingletonPair_liftIdx]; rfl

private lemma singletonTop_inj {n k : ℕ} {i₁ i₂ : Fin (k + 1)} {b₁ b₂ : Bool}
    {π₁ π₂ : OrderedSignedPartition n k}
    (h : insertSingletonPair i₁ b₁ π₁ = insertSingletonPair i₂ b₂ π₂) :
    i₁ = i₂ ∧ b₁ = b₂ ∧ π₁ = π₂ := by
  have hr :
      (if b₁ then (⟨2 * i₁.1 + 2, by omega⟩ : Fin (2 * (k + 1) + 1)) else
        ⟨2 * i₁.1 + 1, by omega⟩) =
      if b₂ then ⟨2 * i₂.1 + 2, by omega⟩ else ⟨2 * i₂.1 + 1, by omega⟩ := by
    rw [← blockOf_top_insertSingletonPair i₁ b₁ π₁, ← blockOf_top_insertSingletonPair i₂ b₂ π₂, h]
  have hib : i₁ = i₂ ∧ b₁ = b₂ := by
    cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hr <;>
      first | (exfalso; have := Fin.mk.inj hr; omega) |
        exact ⟨Fin.ext (by have := Fin.mk.inj hr; omega), rfl⟩
  rcases hib with ⟨rfl, rfl⟩; refine ⟨rfl, rfl, ?_⟩
  ext b₀ x; have hb := congrArg (fun ω ↦ x ∈ ω.blocks (liftIdx i₁ b₀)) h
  rw [blocks_insertSingletonPair_liftIdx, blocks_insertSingletonPair_liftIdx] at hb
  exact eq_iff_iff.mp hb

/-- Factorization of `∑ q ^ stat π` over singleton-top ordered signed partitions in
`OrderedSignedPartition (n + 1) (k + 1)`. -/
lemma sum_ordered_singletonTop {A : Type*} [CommSemiring A] (q : A) (n k : ℕ)
    (stat : ∀ {m r}, OrderedSignedPartition m r → ℕ) (c : Fin (k + 1) × Bool → ℕ)
    (hstat : ∀ (p : Fin (k + 1) × Bool) (π' : OrderedSignedPartition n k),
      stat (insertSingletonPair p.1 p.2 π') = stat π' + c p) :
    ∑ π ∈ (Finset.univ : Finset (OrderedSignedPartition (n + 1) (k + 1))).filter IsSingletonTop,
        q ^ stat π =
      (∑ p : Fin (k + 1) × Bool, q ^ c p) * ∑ π' : OrderedSignedPartition n k, q ^ stat π' := by
  rw [sum_filter_bij IsSingletonTop (fun π ↦ q ^ stat π)
    (fun p' : (Fin (k + 1) × Bool) × OrderedSignedPartition n k ↦
      insertSingletonPair p'.1.1 p'.1.2 p'.2)
    (fun π hs ↦
      let r := π.blockOf (topEl n) (topEl_mem_signedRange n)
      ((⟨(r.1 - 1) / 2, by have := singleton_block_ne_zero π hs; omega⟩, decide (r.1 % 2 = 0)),
        eraseSingletonPair π hs))
    (fun p' ↦ isSingletonTop_insertSingletonPair p'.1.1 p'.1.2 p'.2)
    (by rintro ⟨⟨i₁, b₁⟩, π₁⟩ ⟨⟨i₂, b₂⟩, π₂⟩ h; rcases singletonTop_inj h with ⟨rfl, rfl, rfl⟩; rfl)
    (fun π hs ↦ insertSingletonPair_eraseSingletonPair π hs), Fintype.sum_prod_type]
  simp_rw [hstat, pow_add, ← Finset.sum_mul]; rw [← Finset.mul_sum, mul_comm]

private lemma isStandard_eraseSingletonPair {n k : ℕ}
    (ρ : StandardSignedPartition (n + 1) (k + 1))
    (hs : IsSingletonTop ρ.toOrderedSignedPartition) :
    let r := ρ.blockOf (topEl n) (topEl_mem_signedRange n)
    have := singleton_block_ne_zero ρ.toOrderedSignedPartition hs
    ⟨(r.1 - 1) / 2, by omega⟩ = Fin.last k ∧ decide (r.1 % 2 = 0) = true ∧
      (eraseSingletonPair ρ.toOrderedSignedPartition hs).IsStandard := by
  intro r hne
  refine (isStandard_insertSingletonPair_iff ⟨(r.1 - 1) / 2, by omega⟩
    (decide (r.1 % 2 = 0)) (eraseSingletonPair ρ.toOrderedSignedPartition hs)).mp ?_
  rw [insertSingletonPair_eraseSingletonPair]
  exact ρ.isStandard

/-- Factorization of `∑ q ^ stat ρ` over singleton-top standard signed partitions in
`StandardSignedPartition (n + 1) (k + 1)`. -/
lemma sum_standard_singletonTop {A : Type*} [CommSemiring A] (q : A) (n k : ℕ)
    (stat : ∀ {m r}, OrderedSignedPartition m r → ℕ) (c : ℕ)
    (hstat : ∀ (ρ' : StandardSignedPartition n k),
      stat (insertSingletonPair (Fin.last k) true ρ'.toOrderedSignedPartition) = stat ρ'.1 + c) :
    ∑ ρ ∈ (Finset.univ : Finset (StandardSignedPartition (n + 1) (k + 1))).filter
        (fun ρ ↦ IsSingletonTop ρ.toOrderedSignedPartition), q ^ stat ρ.1 =
      q ^ c * ∑ ρ' : StandardSignedPartition n k, q ^ stat ρ'.1 := by
  rw [sum_filter_bij
    (fun ρ : StandardSignedPartition (n + 1) (k + 1) ↦ IsSingletonTop ρ.toOrderedSignedPartition)
    (fun ρ ↦ q ^ stat ρ.1)
    (fun ρ' : StandardSignedPartition n k ↦ ⟨insertSingletonPair (Fin.last k) true
      ρ'.toOrderedSignedPartition, (isStandard_insertSingletonPair_iff _ _ _).mpr ⟨rfl, rfl,
      ρ'.isStandard⟩⟩)
    (fun ρ hs ↦ ⟨eraseSingletonPair ρ.toOrderedSignedPartition hs,
      (isStandard_eraseSingletonPair ρ hs).2.2⟩)
    (fun _ ↦ isSingletonTop_insertSingletonPair _ _ _)
    (fun _ _ h ↦ StandardSignedPartition.ext (congrArg OrderedSignedPartition.blocks
      (singletonTop_inj (congrArg StandardSignedPartition.toOrderedSignedPartition h)).2.2))
    (fun ρ hs ↦ by
      rcases isStandard_eraseSingletonPair ρ hs with ⟨hi, hpe, _⟩
      have hins := insertSingletonPair_eraseSingletonPair ρ.toOrderedSignedPartition hs
      dsimp only at hi hpe hins
      rw [hi, hpe] at hins
      exact StandardSignedPartition.ext (congrArg OrderedSignedPartition.blocks hins))]
  simp_rw [hstat, pow_add]; rw [← Finset.sum_mul, mul_comm]

end Papers.arxiv_2404_14439
