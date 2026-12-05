module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Ramsay, "Proving the 5-Engel identity
   in the 2-generator group of exponent four", arXiv:2401.13859,
   https://arxiv.org/abs/2401.13859. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Reduced Bracelets, Lyndon Words, and 2-to-1 Splitting

This module formalizes the foundational objects of Section 2 of Colin Ramsay, "Proving the 5-Engel
identity in the 2-generator group of exponent four" (`arXiv:2401.13859`), covering cyclically
reduced words of fixed length, necklace and bracelet quotients, primitivity (Lyndon words),
absence of reflection fixed points, and the exact 2-to-1 correspondence between reduced necklaces
and reduced bracelets.

## Main declarations

- `FreeGroup.CycRedWord`: cyclically reduced words of length $m$ over an alphabet $\alpha$.
- `FreeGroup.CycRedWord.rotate`, `FreeGroup.CycRedWord.invRev`: cyclic rotation and formal
  inversion on cyclically reduced words of fixed length.
- `FreeGroup.NecklaceRel`, `FreeGroup.BraceletRel`, `FreeGroup.necklaceSetoid`,
  `FreeGroup.braceletSetoid`, `FreeGroup.ReducedNecklace`, `FreeGroup.ReducedBracelet`:
  cyclic-rotation and cyclic-rotation-or-inverse equivalence relations and their quotients.
- `FreeGroup.IsPrimitiveCycRed`, `FreeGroup.PrimitiveNecklace`, `FreeGroup.LyndonBracelet`:
  primitivity for cyclically reduced words, equivalence with not being a proper power, and
  quotients of primitive necklaces and Lyndon bracelets.
- `FreeGroup.no_invRev_rotate_eq_self`: no nonempty cyclically reduced word equals a rotation of
  its formal inverse.
- `FreeGroup.two_mul_card_reducedBracelet_eq_card_reducedNecklace`,
  `FreeGroup.two_mul_card_lyndonBracelet_eq_card_primitiveNecklace`: exact 2-to-1 splitting
  between necklaces and bracelets (and between primitive necklaces and Lyndon bracelets).

## Source correspondence

Corresponds to `main.tex`, Section 2 (`\label{sec2}`,
lines 200–213): `FreeGroup.CycRedWord`, `FreeGroup.NecklaceRel`, `FreeGroup.BraceletRel`,
`FreeGroup.ReducedNecklace`, `FreeGroup.ReducedBracelet`, `FreeGroup.IsPrimitiveCycRed`,
`FreeGroup.LyndonBracelet`, `FreeGroup.isPrimitiveCycRed_iff_not_properPower`,
`FreeGroup.isPrimitiveCycRed_iff_not_freeGroup_power`.
-/

public section

namespace Papers.arxiv_2401_13859

namespace FreeGroup

open _root_.FreeGroup

/-! ### Cyclically Reduced Words, Rotations, and Formal Inverses -/

/-- A cyclically reduced word of fixed length `m` over a generating alphabet `α`. -/
@[ext]
structure CycRedWord (α : Type*) (m : ℕ) where
  /-- The underlying list of signed generator letters. -/
  val : List (α × Bool)
  /-- Exact length constraint `val.length = m`. -/
  length_eq : val.length = m
  /-- Proof that `val` is freely and cyclically reduced. -/
  isCyclicallyReduced : IsCyclicallyReduced val

section CycRedWordAPI

variable {α : Type*} {m : ℕ}

private def flipLetter (x : α × Bool) : α × Bool := (x.1, !x.2)

private lemma flipLetter_ne_self (x : α × Bool) : flipLetter x ≠ x := by
  intro h
  have h2 := congrArg Prod.snd h
  cases hx : x.2 <;> simp [flipLetter, hx] at h2

private lemma flipLetter_flipLetter (x : α × Bool) : flipLetter (flipLetter x) = x := by
  cases x
  simp [flipLetter]

private lemma letter_rel_iff_ne_flip (a b : α × Bool) :
    (a.1 = b.1 → a.2 = b.2) ↔ b ≠ flipLetter a := by
  constructor
  · intro h hb
    subst hb
    have h2 : a.2 = !a.2 := h rfl
    cases ha : a.2 <;> simp [ha] at h2
  · intro h hfst
    by_contra hsnd
    apply h
    ext
    · exact hfst.symm
    · cases ha : a.2 <;> cases hb : b.2 <;> simp_all [flipLetter]

instance [DecidableEq α] : DecidableEq (CycRedWord α m) :=
  fun u v ↦ decidable_of_iff (u.val = v.val) CycRedWord.ext_iff.symm

instance [Fintype α] [DecidableEq α] : Fintype (CycRedWord α m) :=
  let _ : DecidablePred (IsReduced (α := α)) :=
    fun L ↦ decidable_of_iff (reduce L = L) isReduced_iff_reduce_eq.symm
  let _ : DecidablePred (IsCyclicallyReduced (α := α)) :=
    fun L ↦ decidable_of_iff
      (IsReduced L ∧ ∀ a ∈ L.getLast?, ∀ b ∈ L.head?, a.1 = b.1 → a.2 = b.2)
      isCyclicallyReduced_iff.symm
  Fintype.ofEquiv { f : Fin m → α × Bool // IsCyclicallyReduced (List.ofFn f) }
    { toFun := fun f ↦ ⟨List.ofFn f.1, List.length_ofFn, f.2⟩
      invFun := fun w ↦ ⟨fun i ↦ w.val[i.1]'(by rw [w.length_eq]; exact i.2), by
        have hof : List.ofFn (fun i : Fin m ↦ w.val[i.1]'(by rw [w.length_eq]; exact i.2)) =
            w.val :=
          List.ext_getElem (by simp [w.length_eq]) fun i hi _ ↦ by simp
        rw [hof]
        exact w.isCyclicallyReduced⟩
      left_inv := fun f ↦ by
        ext i
        · simp
        · simp
      right_inv := fun w ↦ by
        ext1
        exact List.ext_getElem (by simp [w.length_eq]) fun i hi _ ↦ by simp }

private lemma isCyclicallyReduced_rotate_one {L : List (α × Bool)}
    (h : IsCyclicallyReduced L) : IsCyclicallyReduced (L.rotate 1) := by
  cases L with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => simp
    | cons b t =>
      rw [List.rotate_cons_succ, List.rotate_zero]
      rw [isCyclicallyReduced_iff, isReduced_cons_cons] at h
      obtain ⟨⟨hab, hbt⟩, hcy⟩ := h
      rw [isCyclicallyReduced_iff, IsReduced, List.isChain_append]
      refine ⟨⟨hbt, IsReduced.singleton, fun x hx y hy ↦ ?_⟩, fun x hx y hy ↦ ?_⟩
      · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        have hx' : x ∈ (a :: b :: t).getLast? := by
          simpa [List.getLast?_cons] using hx
        exact hcy x hx' a rfl
      · simp only [List.getLast?_concat, Option.mem_def, Option.some.injEq] at hx
        simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hx hy
        exact hab

/-- Cyclic rotation preserves `FreeGroup.IsCyclicallyReduced`. -/
theorem isCyclicallyReduced_rotate {L : List (α × Bool)}
    (h : IsCyclicallyReduced L) (k : ℕ) : IsCyclicallyReduced (L.rotate k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [← List.rotate_rotate]
    exact isCyclicallyReduced_rotate_one ih

/-- Cyclic rotation preserves `FreeGroup.IsCyclicallyReduced` as an equivalence. -/
@[simp, grind =]
theorem isCyclicallyReduced_rotate_iff {L : List (α × Bool)} {k : ℕ} :
    IsCyclicallyReduced (L.rotate k) ↔ IsCyclicallyReduced L := by
  refine ⟨fun h ↦ ?_, fun h ↦ isCyclicallyReduced_rotate h k⟩
  have hr := isCyclicallyReduced_rotate h (L.length - k % L.length)
  have heq : (L.rotate k).rotate (L.length - k % L.length) = L := by
    have h1 := (List.rotate_eq_iff (l := L) (l' := L.rotate k) (n := k)).mp rfl
    simpa [List.length_rotate] using h1.symm
  rwa [heq] at hr

/-- Formal inversion `FreeGroup.invRev` preserves `FreeGroup.IsCyclicallyReduced`. -/
theorem isCyclicallyReduced_invRev_imp {L : List (α × Bool)}
    (h : IsCyclicallyReduced L) : IsCyclicallyReduced (invRev L) := by
  rw [isCyclicallyReduced_iff] at h ⊢
  refine ⟨IsReduced.invRev h.1, fun a ha b hb ↦ ?_⟩
  simp only [invRev, List.getLast?_reverse, List.head?_map, Option.mem_def,
    Option.map_eq_some_iff] at ha
  simp only [invRev, List.head?_reverse, List.getLast?_map, Option.mem_def,
    Option.map_eq_some_iff] at hb
  obtain ⟨a₀, ha₀, rfl⟩ := ha
  obtain ⟨b₀, hb₀, rfl⟩ := hb
  intro hfst
  have hsnd := h.2 b₀ hb₀ a₀ ha₀ hfst.symm
  simp [hsnd]

/-- Formal inversion `FreeGroup.invRev` preserves `FreeGroup.IsCyclicallyReduced` iff. -/
@[simp, grind =]
theorem isCyclicallyReduced_invRev {L : List (α × Bool)} :
    IsCyclicallyReduced (invRev L) ↔ IsCyclicallyReduced L :=
  ⟨fun h ↦ by simpa [invRev_invRev] using isCyclicallyReduced_invRev_imp h,
    isCyclicallyReduced_invRev_imp⟩

/-- Formal inversion commutes with list rotation up to complementary shift. -/
theorem invRev_rotate (L : List (α × Bool)) (k : ℕ) :
    invRev (L.rotate k) = (invRev L).rotate (L.length - k % L.length) := by
  simp only [invRev, List.map_rotate, List.reverse_rotate, List.length_map]

/-- Cyclic rotation of a cyclically reduced word `w` by `k` positions. -/
@[expose]
def CycRedWord.rotate (w : CycRedWord α m) (k : ℕ) : CycRedWord α m where
  val := w.val.rotate k
  length_eq := by simp [w.length_eq]
  isCyclicallyReduced := isCyclicallyReduced_rotate w.isCyclicallyReduced k

/-- Unfolding lemma for `FreeGroup.CycRedWord.rotate`. -/
theorem CycRedWord.rotate_def (w : CycRedWord α m) (k : ℕ) :
    w.rotate k = ⟨w.val.rotate k, by simp [w.length_eq],
      isCyclicallyReduced_rotate w.isCyclicallyReduced k⟩ := rfl

/-- Underlying list of `w.rotate k`. -/
@[simp, grind =]
theorem CycRedWord.val_rotate (w : CycRedWord α m) (k : ℕ) :
    (w.rotate k).val = w.val.rotate k := rfl

/-- Rotating a cyclically reduced word by `0` leaves it unchanged. -/
@[simp, grind =]
theorem CycRedWord.rotate_zero (w : CycRedWord α m) : w.rotate 0 = w := by
  ext1; simp

/-- Composing two cyclic rotations adds the shift amounts. -/
@[simp, grind =]
theorem CycRedWord.rotate_rotate (w : CycRedWord α m) (a b : ℕ) :
    (w.rotate a).rotate b = w.rotate (a + b) := by
  ext1; simp

/-- Rotating a cyclically reduced word of length `m` by `m` returns the original word. -/
@[simp, grind =]
theorem CycRedWord.rotate_length (w : CycRedWord α m) : w.rotate m = w := by
  ext1
  simpa [w.length_eq] using List.rotate_length w.val

/-- Rotating a cyclically reduced word of length `m` depends only on the shift modulo `m`. -/
theorem CycRedWord.rotate_mod (w : CycRedWord α m) (k : ℕ) :
    w.rotate (k % m) = w.rotate k := by
  ext1
  simpa [w.length_eq] using List.rotate_mod w.val k

/-- Formal inverse of a cyclically reduced word `w`. -/
@[expose]
def CycRedWord.invRev (w : CycRedWord α m) : CycRedWord α m where
  val := FreeGroup.invRev w.val
  length_eq := by simp [w.length_eq]
  isCyclicallyReduced := isCyclicallyReduced_invRev.mpr w.isCyclicallyReduced

/-- Unfolding lemma for `FreeGroup.CycRedWord.invRev`. -/
theorem CycRedWord.invRev_def (w : CycRedWord α m) :
    w.invRev = ⟨FreeGroup.invRev w.val, by simp [w.length_eq],
      isCyclicallyReduced_invRev.mpr w.isCyclicallyReduced⟩ := rfl

/-- Underlying list of `w.invRev`. -/
@[simp, grind =]
theorem CycRedWord.val_invRev (w : CycRedWord α m) :
    w.invRev.val = FreeGroup.invRev w.val := rfl

/-- Formal inversion on `CycRedWord α m` is an involution. -/
@[simp, grind =]
theorem CycRedWord.invRev_invRev (w : CycRedWord α m) :
    w.invRev.invRev = w := by
  ext1; simp

/-- Formal inversion of a rotated `CycRedWord` equals a rotation of its formal inverse. -/
theorem CycRedWord.invRev_rotate (w : CycRedWord α m) (k : ℕ) :
    (w.rotate k).invRev = w.invRev.rotate (m - k % m) := by
  ext1
  simp [FreeGroup.invRev_rotate, w.length_eq]

/-- A list of length `(q + 1) * g` fixed by rotation by `g > 0` equals `(q + 1)` concatenated
copies of its prefix of length `g`. -/
theorem flatten_replicate_take_eq_of_rotate_eq {β : Type*} :
    ∀ (q g : ℕ) (L : List β), 0 < g → L.length = (q + 1) * g → L.rotate g = L →
      (List.replicate (q + 1) (L.take g)).flatten = L
  | 0, g, L, _, hlen, _ => by
    have hle : L.length ≤ g := by omega
    simp [List.take_of_length_le hle]
  | q + 1, g, L, hg, hlen, hrot => by
    have hgle : g ≤ L.length := by
      rw [hlen]
      exact Nat.le_mul_of_pos_left g (Nat.succ_pos (q + 1))
    have hdg_len : (L.drop g).length = (q + 1) * g := by
      rw [List.length_drop, hlen, Nat.add_mul, one_mul, Nat.add_sub_cancel]
    have hdg_ge : g ≤ (L.drop g).length := by
      rw [hdg_len]
      exact Nat.le_mul_of_pos_left g (Nat.succ_pos q)
    have hsplit : L = L.drop g ++ L.take g := by
      conv_lhs => rw [← hrot, List.rotate_eq_drop_append_take hgle]
    have htake : L.take g = (L.drop g).take g := by
      conv_lhs => rw [hsplit]
      rw [List.take_append_of_le_length hdg_ge]
    have hdrop : L.drop g = (L.drop g).drop g ++ L.take g := by
      conv_lhs => rw [hsplit]
      rw [List.drop_append_of_le_length hdg_ge]
    have hdroprot : (L.drop g).rotate g = L.drop g := by
      rw [List.rotate_eq_drop_append_take hdg_ge, ← htake]
      exact hdrop.symm
    have ih := flatten_replicate_take_eq_of_rotate_eq q g (L.drop g) hg hdg_len hdroprot
    rw [List.replicate_succ, List.flatten_cons, htake, ih, ← htake, List.take_append_drop]

/-- If a cyclically reduced list `L` is `k` copies of `L.take g` (`k > 0`), then `L.take g` is
cyclically reduced. -/
theorem isCyclicallyReduced_take_of_flatten_replicate {L : List (α × Bool)}
    {k g : ℕ} (hk : 0 < k) (hrep : L = (List.replicate k (L.take g)).flatten)
    (hcr : IsCyclicallyReduced L) : IsCyclicallyReduced (L.take g) := by
  rw [isCyclicallyReduced_iff]
  refine ⟨hcr.isReduced.take g, fun a ha b hb ↦ ?_⟩
  have ha' : a ∈ L.getLast? := by
    rw [hrep, List.getLast?_flatten_replicate (Nat.ne_of_gt hk) (L.take g)]
    exact ha
  have hb' : b ∈ L.head? := by
    rw [hrep, List.head?_flatten_replicate (Nat.ne_of_gt hk) (L.take g)]
    exact hb
  exact hcr.2 a ha' b hb'

/-- Rotating `k ≥ 1` concatenated copies of `u` by `u.length` leaves the word unchanged. -/
theorem rotate_flatten_replicate_eq {β : Type*} {k : ℕ} (hk : 0 < k) (u : List β) :
    (List.replicate k u).flatten.rotate u.length = (List.replicate k u).flatten := by
  cases k with
  | zero => contradiction
  | succ q =>
    have h1 : (List.replicate (q + 1) u).flatten = u ++ (List.replicate q u).flatten := rfl
    have h2 : (List.replicate (q + 1) u).flatten = (List.replicate q u).flatten ++ u := by
      rw [List.replicate_add, List.flatten_append, List.replicate_one, List.flatten_singleton]
    conv_lhs => rw [h1, List.rotate_append_length_eq, ← h2]

/-- Taking the first `u.length` letters of `k ≥ 1` concatenated copies of `u` recovers `u`. -/
theorem take_flatten_replicate_eq {β : Type*} {k : ℕ} (hk : 0 < k) (u : List β) :
    (List.replicate k u).flatten.take u.length = u := by
  cases k with
  | zero => contradiction
  | succ q =>
    have h1 : (List.replicate (q + 1) u).flatten = u ++ (List.replicate q u).flatten := rfl
    rw [h1]
    exact List.take_left' rfl

end CycRedWordAPI

/-! ### Necklace and Bracelet Equivalence Relations and Lyndon Bracelets -/

section Quotients

variable {α : Type*} {m : ℕ}

/-- Two cyclically reduced words of length `m` are necklace-equivalent if one is a cyclic rotation
of the other. -/
@[expose]
def NecklaceRel (u v : CycRedWord α m) : Prop :=
  ∃ k : ℕ, v.val = u.val.rotate k

/-- Unfolding lemma for `FreeGroup.NecklaceRel`. -/
theorem necklaceRel_def (u v : CycRedWord α m) :
    NecklaceRel u v ↔ ∃ k : ℕ, v.val = u.val.rotate k := Iff.rfl

/-- Two cyclically reduced words of length `m` are bracelet-equivalent if the second is a cyclic
rotation of either the first or its formal inverse. -/
@[expose]
def BraceletRel (u v : CycRedWord α m) : Prop :=
  ∃ k : ℕ, v.val = u.val.rotate k ∨ v.val = (FreeGroup.invRev u.val).rotate k

/-- Unfolding lemma for `FreeGroup.BraceletRel`. -/
theorem braceletRel_def (u v : CycRedWord α m) :
    BraceletRel u v ↔ ∃ k : ℕ, v.val = u.val.rotate k ∨ v.val = (FreeGroup.invRev u.val).rotate k :=
  Iff.rfl

/-- `BraceletRel u v` holds iff `v` is necklace-equivalent to `u` or to `u.invRev`. -/
theorem braceletRel_iff_necklaceRel (u v : CycRedWord α m) :
    BraceletRel u v ↔ NecklaceRel u v ∨ NecklaceRel u.invRev v := by
  constructor
  · rintro ⟨k, hk | hk⟩
    · exact Or.inl ⟨k, hk⟩
    · exact Or.inr ⟨k, hk⟩
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · exact ⟨k, Or.inl hk⟩
    · exact ⟨k, Or.inr hk⟩

/-- `FreeGroup.NecklaceRel` is an equivalence relation on `CycRedWord α m`. -/
theorem necklaceRel_equivalence (α : Type*) (m : ℕ) :
    Equivalence (@NecklaceRel α m) where
  refl u := ⟨0, by simp⟩
  symm := by
    rintro u v ⟨k, hk⟩
    exact ⟨v.val.length - k % v.val.length, List.rotate_eq_iff.mp hk.symm⟩
  trans := by
    rintro u v z ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    exact ⟨k₁ + k₂, by rw [hk₂, hk₁, List.rotate_rotate]⟩

/-- `FreeGroup.BraceletRel` is an equivalence relation on `CycRedWord α m`. -/
theorem braceletRel_equivalence (α : Type*) (m : ℕ) :
    Equivalence (@BraceletRel α m) where
  refl u := ⟨0, Or.inl (by simp)⟩
  symm := by
    rintro u v ⟨k, hk | hk⟩
    · exact ⟨v.val.length - k % v.val.length, Or.inl (List.rotate_eq_iff.mp hk.symm)⟩
    · have h1 : FreeGroup.invRev u.val = v.val.rotate (v.val.length - k % v.val.length) :=
        List.rotate_eq_iff.mp hk.symm
      have h2 := congrArg FreeGroup.invRev h1
      rw [FreeGroup.invRev_invRev, FreeGroup.invRev_rotate] at h2
      exact ⟨v.val.length - (v.val.length - k % v.val.length) % v.val.length, Or.inr h2⟩
  trans := by
    rintro u v z ⟨k₁, hk₁ | hk₁⟩ ⟨k₂, hk₂ | hk₂⟩
    · exact ⟨k₁ + k₂, Or.inl (by rw [hk₂, hk₁, List.rotate_rotate])⟩
    · refine ⟨u.val.length - k₁ % u.val.length + k₂, Or.inr ?_⟩
      rw [hk₂, hk₁, FreeGroup.invRev_rotate, List.rotate_rotate]
    · exact ⟨k₁ + k₂, Or.inr (by rw [hk₂, hk₁, List.rotate_rotate])⟩
    · refine ⟨u.val.length - k₁ % u.val.length + k₂, Or.inl ?_⟩
      rw [hk₂, hk₁, FreeGroup.invRev_rotate, FreeGroup.invRev_invRev,
        FreeGroup.invRev_length, List.rotate_rotate]

/-- Setoid of `CycRedWord α m` under cyclic rotations. -/
@[expose]
def necklaceSetoid (α : Type*) (m : ℕ) : Setoid (CycRedWord α m) :=
  ⟨NecklaceRel, necklaceRel_equivalence α m⟩

/-- Setoid of `CycRedWord α m` under cyclic rotations and formal inversion. -/
@[expose]
def braceletSetoid (α : Type*) (m : ℕ) : Setoid (CycRedWord α m) :=
  ⟨BraceletRel, braceletRel_equivalence α m⟩

private lemma exists_rotate_fin_iff {β : Type*} {m : ℕ} (L₁ L₂ : List β)
    (h1 : L₁.length = m) (h2 : L₂.length = m) :
    (∃ k : ℕ, L₂ = L₁.rotate k) ↔ ∃ k : Fin (m + 1), L₂ = L₁.rotate k.1 := by
  constructor
  · rintro ⟨k, hk⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨⟨0, Nat.zero_lt_one⟩, by
        simp [List.length_eq_zero_iff.mp h1, List.length_eq_zero_iff.mp h2]⟩
    · refine ⟨⟨k % m, Nat.lt_succ_of_lt (Nat.mod_lt k hm)⟩, ?_⟩
      rw [← List.rotate_mod L₁ k, h1] at hk
      exact hk
  · rintro ⟨k, hk⟩
    exact ⟨k.1, hk⟩

instance instDecidableRelNecklace [DecidableEq α] :
    DecidableRel (necklaceSetoid α m).r := by
  intro u v
  exact decidable_of_iff (∃ k : Fin (m + 1), v.val = u.val.rotate k.1)
    (by
      rw [← exists_rotate_fin_iff u.val v.val u.length_eq v.length_eq]
      rfl)

instance instDecidableRelBracelet [DecidableEq α] :
    DecidableRel (braceletSetoid α m).r := by
  intro u v
  exact decidable_of_iff
    ((∃ k : Fin (m + 1), v.val = u.val.rotate k.1) ∨
      ∃ k : Fin (m + 1), v.val = (FreeGroup.invRev u.val).rotate k.1)
    (by
      rw [← exists_rotate_fin_iff u.val v.val u.length_eq v.length_eq,
        ← exists_rotate_fin_iff (FreeGroup.invRev u.val) v.val
          (by simp [u.length_eq]) v.length_eq]
      exact (braceletRel_iff_necklaceRel u v).symm)

/-- Quotient of cyclically reduced words of length `m` by cyclic rotations. -/
abbrev ReducedNecklace (α : Type*) (m : ℕ) := Quotient (necklaceSetoid α m)

/-- Quotient of cyclically reduced words of length `m` by cyclic rotations and formal inversion
(reduced bracelets of length `m`). -/
abbrev ReducedBracelet (α : Type*) (m : ℕ) := Quotient (braceletSetoid α m)

/-- A cyclically reduced word `w` of length `m` is primitive if `m > 0` and no nontrivial divisor
`d ∣ m` (`0 < d < m`) fixes `w` under cyclic rotation by `d`. -/
@[expose]
def IsPrimitiveCycRed (w : CycRedWord α m) : Prop :=
  0 < m ∧ ∀ d : ℕ, 0 < d → d < m → d ∣ m → w.val.rotate d ≠ w.val

/-- Unfolding lemma for `FreeGroup.IsPrimitiveCycRed`. -/
theorem isPrimitiveCycRed_def (w : CycRedWord α m) :
    IsPrimitiveCycRed w ↔ 0 < m ∧ ∀ d : ℕ, 0 < d → d < m → d ∣ m → w.val.rotate d ≠ w.val :=
  Iff.rfl

instance instDecidablePredIsPrimitiveCycRed [DecidableEq α] :
    DecidablePred (@IsPrimitiveCycRed α m) := by
  intro w
  refine decidable_of_iff
    (0 < m ∧ ∀ d : Fin m, 0 < d.1 → d.1 ∣ m → w.val.rotate d.1 ≠ w.val) ?_
  constructor
  · rintro ⟨hm, h⟩; exact ⟨hm, fun d hd0 hdm hdvd ↦ h ⟨d, hdm⟩ hd0 hdvd⟩
  · rintro ⟨hm, h⟩; exact ⟨hm, fun d hd0 hdvd ↦ h d.1 hd0 d.2 hdvd⟩

/-- A cyclically reduced word of length `m` is primitive if and only if `m > 0` and it is not a
proper power `u^k` (`k ≥ 2`) of a shorter cyclically reduced word `u`. -/
theorem isPrimitiveCycRed_iff_not_properPower (w : CycRedWord α m) :
    IsPrimitiveCycRed w ↔
      0 < m ∧ ¬ ∃ (k r : ℕ) (u : CycRedWord α r), 2 ≤ k ∧
        w.val = (List.replicate k u.val).flatten := by
  constructor
  · rintro ⟨hm, hprim⟩
    refine ⟨hm, ?_⟩
    rintro ⟨k, r, u, hk, hval⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have hu : u.val = [] := List.length_eq_zero_iff.mp u.length_eq
      have hw : w.val = [] := by simpa [hu] using hval
      have : m = 0 := by rw [← w.length_eq, hw]; simp
      omega
    · have hm_eq : m = k * r := by
        rw [← w.length_eq, hval, List.length_flatten, List.map_replicate, List.sum_replicate,
          smul_eq_mul, u.length_eq]
      have hr_lt : r < m := by
        rw [hm_eq]
        calc
          r = 1 * r := (one_mul r).symm
          _ < k * r := Nat.mul_lt_mul_of_pos_right (by omega) hr
      have hr_dvd : r ∣ m := ⟨k, by rw [hm_eq, mul_comm]⟩
      apply hprim r hr hr_lt hr_dvd
      have hrot := rotate_flatten_replicate_eq (by omega : 0 < k) u.val
      rwa [u.length_eq, ← hval] at hrot
  · rintro ⟨hm, hnp⟩
    refine ⟨hm, fun d hd0 hdm hdvd hrot ↦ ?_⟩
    apply hnp
    obtain ⟨k, hk_eq⟩ := hdvd
    have hk_ge : 2 ≤ k := by
      by_contra hlt
      have hk1 : k ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
      · simp at hk_eq
        omega
      · omega
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' hk_ge
    have hlen : w.val.length = (q + 2) * d := by
      rw [w.length_eq, hk_eq, hq, Nat.mul_comm]
    have hrep := flatten_replicate_take_eq_of_rotate_eq (q + 1) d w.val hd0 hlen hrot
    have hcr := isCyclicallyReduced_take_of_flatten_replicate (Nat.succ_pos (q + 1))
      hrep.symm w.isCyclicallyReduced
    have htakelen : (w.val.take d).length = d := by
      rw [List.length_take, w.length_eq]
      exact min_eq_left (Nat.le_of_lt hdm)
    refine ⟨q + 2, d, ⟨w.val.take d, htakelen, hcr⟩, by omega, hrep.symm⟩

/-- A cyclically reduced word `w` of length `m` is primitive if and only if `m > 0` and its
free-group element `FreeGroup.mk w.val` is not a proper power `g^k` for any `k ≥ 2`. -/
theorem isPrimitiveCycRed_iff_not_freeGroup_power (w : CycRedWord α m) :
    IsPrimitiveCycRed w ↔
      0 < m ∧ ∀ (g : FreeGroup α) (k : ℕ), 2 ≤ k → FreeGroup.mk w.val ≠ g ^ k := by
  classical
  rw [isPrimitiveCycRed_iff_not_properPower]
  refine and_congr_right fun hm ↦ ⟨?_, ?_⟩
  · intro hnp g k hk hpow
    apply hnp
    have hred : w.val = (FreeGroup.mk w.val).toWord := by
      rw [toWord_mk, w.isCyclicallyReduced.isReduced.reduce_eq]
    rw [hpow, toWord_pow,
      reduceCyclically.reduce_flatten_replicate isReduced_toWord k] at hred
    have hk0 : k ≠ 0 := by omega
    simp only [hk0, ↓reduceIte] at hred
    set c := reduceCyclically.conjugator g.toWord
    set r := reduceCyclically g.toWord
    have hr_ne : r ≠ [] := by
      intro hr0
      have hr0' : reduceCyclically g.toWord = [] := hr0
      have hw0 : w.val = [] := by
        have hc := reduceCyclically.conj_conjugator_reduceCyclically g.toWord
        rw [hr0', List.append_nil] at hc
        have hg1 : g = 1 := by
          rw [← mk_toWord (x := g), ← hc, ← mul_mk, ← inv_mk, mul_inv_cancel]
        rw [hg1, one_pow, one_eq_mk] at hpow
        exact w.isCyclicallyReduced.isReduced.eq_of_mk_eq IsReduced.nil hpow
      have : m = 0 := by rw [← w.length_eq, hw0]; simp
      omega
    have hc_nil : c = [] := by
      by_contra hc_ne
      obtain ⟨a, c', hc'⟩ := List.exists_cons_of_ne_nil hc_ne
      have hw_hd : a ∈ w.val.head? := by
        rw [hred, hc']
        simp
      have hw_lt : (a.1, !a.2) ∈ w.val.getLast? := by
        rw [hred, List.getLast?_append_of_ne_nil _ (by simp [invRev, hc']),
          hc', invRev_cons]
        simp [invRev]
      have hsnd := w.isCyclicallyReduced.2 (a.1, !a.2) hw_lt a hw_hd rfl
      cases ha2 : a.2 <;> simp [ha2] at hsnd
    rw [hc_nil, invRev_empty, List.nil_append, List.append_nil] at hred
    refine ⟨k, r.length, ⟨r, rfl, reduceCyclically.isCyclicallyReduced isReduced_toWord⟩, hk, hred⟩
  · rintro hfg ⟨k, r, u, hk, hval⟩
    exact hfg (FreeGroup.mk u.val) k hk (by rw [pow_mk, hval])

/-- Cyclic rotation preserves primitivity. -/
theorem isPrimitiveCycRed_iff_of_necklaceRel {u v : CycRedWord α m}
    (h : NecklaceRel u v) : IsPrimitiveCycRed u ↔ IsPrimitiveCycRed v := by
  obtain ⟨k, hk⟩ := h
  refine and_congr_right fun _ ↦ forall₄_congr fun d _ _ _ ↦ ?_
  rw [hk, List.rotate_rotate, Nat.add_comm k d, ← List.rotate_rotate]
  exact not_congr (List.rotate_eq_rotate (l := u.val.rotate d) (l' := u.val) (n := k)).symm

/-- `FreeGroup.BraceletRel` preserves primitivity. -/
theorem isPrimitiveCycRed_iff_of_braceletRel {u v : CycRedWord α m}
    (h : BraceletRel u v) : IsPrimitiveCycRed u ↔ IsPrimitiveCycRed v := by
  rw [braceletRel_iff_necklaceRel] at h
  rcases h with h | h
  · exact isPrimitiveCycRed_iff_of_necklaceRel h
  · refine Iff.trans ?_ (isPrimitiveCycRed_iff_of_necklaceRel h)
    refine and_congr_right fun _ ↦ forall₄_congr fun d _ _ _ ↦ not_congr ?_
    calc
      u.val.rotate d = u.val
        ↔ u.val = u.val.rotate d := eq_comm
      _ ↔ FreeGroup.invRev u.val = FreeGroup.invRev (u.val.rotate d) :=
          FreeGroup.invRev_injective.eq_iff.symm
      _ ↔ FreeGroup.invRev u.val =
          (FreeGroup.invRev u.val).rotate (u.val.length - d % u.val.length) := by
          rw [FreeGroup.invRev_rotate]
      _ ↔ (FreeGroup.invRev u.val).rotate d = FreeGroup.invRev u.val := by
          rw [← FreeGroup.invRev_length (L₁ := u.val)]
          exact List.rotate_eq_iff.symm

/-- Primitivity predicate on `ReducedNecklace α m`. -/
@[expose]
def isPrimitiveNecklace (n : ReducedNecklace α m) : Prop :=
  Quotient.liftOn n IsPrimitiveCycRed fun _ _ h ↦ propext (isPrimitiveCycRed_iff_of_necklaceRel h)

/-- Evaluating `isPrimitiveNecklace` on a quotient representative. -/
@[simp, grind =]
theorem isPrimitiveNecklace_mk (w : CycRedWord α m) :
    isPrimitiveNecklace (Quotient.mk (necklaceSetoid α m) w) ↔ IsPrimitiveCycRed w :=
  Iff.rfl

/-- Primitivity predicate on `ReducedBracelet α m`. -/
@[expose]
def isPrimitiveBracelet (b : ReducedBracelet α m) : Prop :=
  Quotient.liftOn b IsPrimitiveCycRed fun _ _ h ↦ propext (isPrimitiveCycRed_iff_of_braceletRel h)

/-- Evaluating `isPrimitiveBracelet` on a quotient representative. -/
@[simp, grind =]
theorem isPrimitiveBracelet_mk (w : CycRedWord α m) :
    isPrimitiveBracelet (Quotient.mk (braceletSetoid α m) w) ↔ IsPrimitiveCycRed w :=
  Iff.rfl

/-- Reduced necklaces of length `m` that are primitive (not proper powers). -/
abbrev PrimitiveNecklace (α : Type*) (m : ℕ) :=
  { n : ReducedNecklace α m // isPrimitiveNecklace n }

/-- Lyndon words of length `m`: reduced bracelets that are not proper powers. -/
abbrev LyndonBracelet (α : Type*) (m : ℕ) :=
  { b : ReducedBracelet α m // isPrimitiveBracelet b }

instance [DecidableEq α] : DecidablePred (@isPrimitiveNecklace α m) :=
  fun n ↦ Quotient.recOnSubsingleton n fun w ↦ inferInstanceAs (Decidable (IsPrimitiveCycRed w))

instance [DecidableEq α] : DecidablePred (@isPrimitiveBracelet α m) :=
  fun b ↦ Quotient.recOnSubsingleton b fun w ↦ inferInstanceAs (Decidable (IsPrimitiveCycRed w))

end Quotients

/-! ### Absence of Reflection Fixed Points and 2-to-1 Splitting -/

section ReflectionFree

variable {α : Type*} {m : ℕ}

private lemma getElem_invRev_rotate_eq {L : List (α × Bool)} {m k : ℕ} (hm : 0 < m)
    (hlen : L.length = m) (hrot : (FreeGroup.invRev L).rotate k = L)
    {i j : ℕ} (hi : i < m) (hj : j < m) (hsum : (i + j + k + 1) % m = 0) :
    L[i]'(hlen ▸ hi) = flipLetter (L[j]'(hlen ▸ hj)) := by
  have hi_rot : i < ((FreeGroup.invRev L).rotate k).length := by
    simpa [List.length_rotate, FreeGroup.invRev_length, hlen] using hi
  have hget : L[i]'(hlen ▸ hi) = ((FreeGroup.invRev L).rotate k)[i]'hi_rot := by
    simp [hrot]
  rw [List.getElem_rotate] at hget
  have hinv_len : (FreeGroup.invRev L).length = m := by simp [FreeGroup.invRev_length, hlen]
  have hrev : (FreeGroup.invRev L)[(i + k) % (FreeGroup.invRev L).length]'
      (Nat.mod_lt _ (by rw [hinv_len]; exact hm)) =
      flipLetter (L[m - 1 - (i + k) % m]'(hlen ▸ by
        have := Nat.mod_lt (i + k) hm
        omega)) := by
    simp only [FreeGroup.invRev]
    rw [List.getElem_reverse]
    simp [List.length_map, hlen, flipLetter]
  rw [hrev] at hget
  have hj_eq : j = m - 1 - (i + k) % m := by
    have hmod0 : ((i + k) % m + j + 1) % m = 0 := by
      calc
        ((i + k) % m + j + 1) % m = ((i + k) % m + j % m + 1 % m) % m := by
            simp [Nat.add_mod]
        _ = (i + k + j + 1) % m := by simp [Nat.add_mod]
        _ = (i + j + k + 1) % m := by congr 1; omega
        _ = 0 := hsum
    have hdvd : m ∣ (i + k) % m + j + 1 := Nat.dvd_of_mod_eq_zero hmod0
    obtain ⟨q, hq⟩ := hdvd
    have hr : (i + k) % m < m := Nat.mod_lt _ hm
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hqp
      · simp at hq
      · exact hqp
    have hq_lt : q < 2 := by
      by_contra hge
      have h2q : 2 ≤ q := by omega
      have h2m : 2 * m ≤ m * q := by
        calc
          2 * m ≤ q * m := Nat.mul_le_mul_right m h2q
          _ = m * q := Nat.mul_comm q m
      omega
    have hq1 : q = 1 := by omega
    rw [hq1, mul_one] at hq
    omega
  subst hj_eq
  exact hget

/-- No nonempty cyclically reduced word `w` is equal to a cyclic rotation of its formal inverse
`FreeGroup.invRev w.val`. -/
theorem no_invRev_rotate_eq_self (hm : 0 < m) (w : CycRedWord α m) (k : ℕ) :
    (FreeGroup.invRev w.val).rotate k ≠ w.val := by
  intro hrot
  let c : ℕ := (m - (k + 1) % m) % m
  have hc_lt : c < m := Nat.mod_lt _ hm
  have hc_sum : (c + k + 1) % m = 0 := by
    have hkm : (k + 1) % m < m := Nat.mod_lt _ hm
    calc
      (c + k + 1) % m = ((m - (k + 1) % m) % m + (k + 1) % m) % m := by
          rw [Nat.add_assoc, ← Nat.add_mod_mod]
      _ = (m - (k + 1) % m + (k + 1) % m) % m := by rw [Nat.mod_add_mod]
      _ = m % m := by rw [Nat.sub_add_cancel hkm.le]
      _ = 0 := Nat.mod_self m
  by_cases hc_even : c % 2 = 0
  · let i : ℕ := c / 2
    have hi : i < m := by omega
    have hsum : (i + i + k + 1) % m = 0 := by
      have : i + i = c := by omega
      rw [this]; exact hc_sum
    have heq := getElem_invRev_rotate_eq hm w.length_eq hrot hi hi hsum
    exact flipLetter_ne_self _ heq.symm
  · by_cases hm_odd : m % 2 = 1
    · let i : ℕ := (c + m) / 2
      have hi : i < m := by omega
      have hsum : (i + i + k + 1) % m = 0 := by
        have h2i : i + i = c + m := by omega
        rw [h2i]
        calc
          (c + m + k + 1) % m = (m + (c + k + 1)) % m := by congr 1; omega
          _ = (c + k + 1) % m := Nat.add_mod_left m (c + k + 1)
          _ = 0 := hc_sum
      have heq := getElem_invRev_rotate_eq hm w.length_eq hrot hi hi hsum
      exact flipLetter_ne_self _ heq.symm
    · have hm_even : m % 2 = 0 := by omega
      let i : ℕ := (c - 1) / 2
      have hc_pos : 1 ≤ c := by omega
      have hi : i < m := by omega
      have hj : i + 1 < m := by omega
      have hsum : (i + (i + 1) + k + 1) % m = 0 := by
        have h2i : i + (i + 1) = c := by omega
        rw [h2i]; exact hc_sum
      have heq := getElem_invRev_rotate_eq hm w.length_eq hrot hi hj hsum
      have hchain := (List.isChain_iff_getElem.mp w.isCyclicallyReduced.isReduced) i
        (by rw [w.length_eq]; exact hj)
      have hrel := (letter_rel_iff_ne_flip _ _).mp hchain
      exact hrel (by rw [heq, flipLetter_flipLetter])

/-- Natural map from `ReducedNecklace α m` to `ReducedBracelet α m`. -/
@[expose]
def necklaceToBracelet : ReducedNecklace α m → ReducedBracelet α m :=
  Quotient.map' id fun _ _ ⟨k, hk⟩ ↦ ⟨k, Or.inl hk⟩

/-- Evaluation of `necklaceToBracelet` on a quotient representative. -/
@[simp, grind =]
theorem necklaceToBracelet_mk (w : CycRedWord α m) :
    necklaceToBracelet (Quotient.mk (necklaceSetoid α m) w) =
      Quotient.mk (braceletSetoid α m) w := rfl

/-- Inversion involution on `ReducedNecklace α m`. -/
@[expose]
def invRevNecklace : ReducedNecklace α m → ReducedNecklace α m :=
  Quotient.map' CycRedWord.invRev fun u v ⟨k, hk⟩ ↦
    ⟨u.val.length - k % u.val.length, by simp [hk, FreeGroup.invRev_rotate]⟩

/-- Evaluation of `invRevNecklace` on a quotient representative. -/
@[simp, grind =]
theorem invRevNecklace_mk (w : CycRedWord α m) :
    invRevNecklace (Quotient.mk (necklaceSetoid α m) w) =
      Quotient.mk (necklaceSetoid α m) w.invRev := rfl

/-- `invRevNecklace` is an involution. -/
@[simp, grind =]
theorem invRevNecklace_invRevNecklace (n : ReducedNecklace α m) :
    invRevNecklace (invRevNecklace n) = n := by
  refine Quotient.inductionOn n fun w ↦ ?_
  simp [invRevNecklace_mk]

/-- `necklaceToBracelet` is invariant under `invRevNecklace`. -/
@[simp, grind =]
theorem necklaceToBracelet_invRevNecklace (n : ReducedNecklace α m) :
    necklaceToBracelet (invRevNecklace n) = necklaceToBracelet n := by
  refine Quotient.inductionOn n fun w ↦ Quotient.sound ?_
  exact ⟨0, Or.inr (by simp)⟩

/-- For `m > 0`, `invRevNecklace` has no fixed points. -/
theorem invRevNecklace_ne_self (hm : 0 < m) (n : ReducedNecklace α m) :
    invRevNecklace n ≠ n := by
  refine Quotient.inductionOn n fun w h ↦ ?_
  obtain ⟨k, hk⟩ := Quotient.exact h
  exact no_invRev_rotate_eq_self hm w k hk.symm

/-- Two reduced necklaces project to the same reduced bracelet if and only if they are equal or
formal inverses of each other. -/
theorem necklaceToBracelet_eq_iff (n₁ n₂ : ReducedNecklace α m) :
    necklaceToBracelet n₁ = necklaceToBracelet n₂ ↔ n₁ = n₂ ∨ n₁ = invRevNecklace n₂ := by
  refine Quotient.inductionOn₂ n₁ n₂ fun u v ↦ ?_
  constructor
  · intro h
    have hbr : BraceletRel u v := Quotient.exact h
    rw [braceletRel_iff_necklaceRel] at hbr
    rcases hbr with h1 | h2
    · exact Or.inl (Quotient.sound h1)
    · right
      have h2' : NecklaceRel u v.invRev := by
        obtain ⟨k, hk⟩ := h2
        have hinv := congrArg FreeGroup.invRev hk
        rw [FreeGroup.invRev_rotate, CycRedWord.val_invRev, FreeGroup.invRev_invRev] at hinv
        exact ⟨(FreeGroup.invRev u.val).length - k % (FreeGroup.invRev u.val).length, hinv⟩
      exact Quotient.sound h2'
  · rintro (h | h)
    · exact congrArg necklaceToBracelet h
    · have h' : Quotient.mk (necklaceSetoid α m) u =
          invRevNecklace (Quotient.mk (necklaceSetoid α m) v) := h
      rw [h', necklaceToBracelet_invRevNecklace]

private lemma two_mul_card_fiber_split {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B) (inv : A → A) (hinv_ne : ∀ a : A, inv a ≠ a)
    (hsurj : Function.Surjective f) (hf_eq : ∀ a₁ a₂ : A, f a₁ = f a₂ ↔ a₁ = a₂ ∨ a₁ = inv a₂) :
    2 * Fintype.card B = Fintype.card A := by
  classical
  have hfiber : ∀ b : B, Fintype.card { a : A // f a = b } = 2 := by
    intro b
    obtain ⟨a₀, ha₀⟩ := hsurj b
    have heqv : { a : A // f a = b } ≃ Bool :=
      { toFun := fun a ↦ decide (a.1 = a₀)
        invFun := fun s ↦ bif s then ⟨a₀, ha₀⟩ else ⟨inv a₀, by
          rw [← ha₀]
          exact ((hf_eq (inv a₀) a₀).mpr (Or.inr rfl))⟩
        left_inv := fun ⟨a, ha⟩ ↦ by
          rcases (hf_eq a a₀).mp (ha.trans ha₀.symm) with rfl | rfl
          · simp
          · simp [hinv_ne a₀]
        right_inv := fun s ↦ by cases s <;> simp [hinv_ne a₀] }
    exact (Fintype.card_congr heqv).trans Fintype.card_bool
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm, Fintype.card_sigma]
  simp [hfiber, mul_comm]

/-- For `m > 0`, the number of reduced necklaces of length `m` is twice the number of reduced
bracelets of length `m`. -/
theorem two_mul_card_reducedBracelet_eq_card_reducedNecklace (α : Type*)
    [Fintype α] [DecidableEq α] (hm : 0 < m) :
    2 * Fintype.card (ReducedBracelet α m) = Fintype.card (ReducedNecklace α m) :=
  two_mul_card_fiber_split necklaceToBracelet invRevNecklace (invRevNecklace_ne_self hm)
    (fun b ↦ by obtain ⟨w, rfl⟩ := Quotient.exists_rep b; exact ⟨Quotient.mk _ w, rfl⟩)
    necklaceToBracelet_eq_iff

/-- `isPrimitiveNecklace` is invariant under `invRevNecklace`. -/
theorem isPrimitiveNecklace_invRev (n : ReducedNecklace α m) :
    isPrimitiveNecklace (invRevNecklace n) ↔ isPrimitiveNecklace n := by
  refine Quotient.inductionOn n fun w ↦ ?_
  exact (isPrimitiveCycRed_iff_of_braceletRel ⟨0, Or.inr (by simp)⟩).symm

/-- Natural map from `PrimitiveNecklace α m` to `LyndonBracelet α m`. -/
@[expose]
def primitiveNecklaceToLyndonBracelet :
    PrimitiveNecklace α m → LyndonBracelet α m :=
  fun ⟨n, hn⟩ ↦ ⟨necklaceToBracelet n, by
    revert hn
    refine Quotient.inductionOn n fun _ h ↦ h⟩

/-- Inversion involution on `PrimitiveNecklace α m`. -/
@[expose]
def invRevPrimitiveNecklace :
    PrimitiveNecklace α m → PrimitiveNecklace α m :=
  fun ⟨n, hn⟩ ↦ ⟨invRevNecklace n, (isPrimitiveNecklace_invRev n).mpr hn⟩

/-- For `m > 0`, the number of primitive reduced necklaces of length `m` is twice the number of
Lyndon bracelets of length `m`. -/
theorem two_mul_card_lyndonBracelet_eq_card_primitiveNecklace (α : Type*)
    [Fintype α] [DecidableEq α] (hm : 0 < m) :
    2 * Fintype.card (LyndonBracelet α m) = Fintype.card (PrimitiveNecklace α m) := by
  refine two_mul_card_fiber_split primitiveNecklaceToLyndonBracelet invRevPrimitiveNecklace
    (fun ⟨n, _⟩ h ↦ invRevNecklace_ne_self hm n (congrArg Subtype.val h))
    (fun ⟨b, hb⟩ ↦ ?_) (fun ⟨n₁, _⟩ ⟨n₂, _⟩ ↦ ?_)
  · obtain ⟨w, rfl⟩ := Quotient.exists_rep b
    exact ⟨⟨Quotient.mk _ w, hb⟩, rfl⟩
  · simp [primitiveNecklaceToLyndonBracelet, invRevPrimitiveNecklace, necklaceToBracelet_eq_iff]

end ReflectionFree

end FreeGroup

end Papers.arxiv_2401_13859
