module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marietta Galea, John Baptist Gauci, "The
   minimum orientable genus of the repeated Cartesian product of graphs", arXiv:2405.05368,
   https://arxiv.org/abs/2405.05368v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05368.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Ringel's Quadrilateral Embedding of $K_{2r,2r}$ and White's Face Partition

Formalizes Ringel's quadrilateral rotation system on $K_{2r,2r}$ (`1 ≤ r`) and White's partition
of its $2r^2$ quadrilateral faces into $2r$ pairwise disjoint subsets of $r$ mutually
vertex-disjoint faces covering all $4r$ vertices.

## Main declarations

* `Papers.arxiv_2405_05368.ringelRot`: Ringel's explicit rotation system on
  `completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))`.
* `Papers.arxiv_2405_05368.isQuadRotation_ringelRot`,
  `Papers.arxiv_2405_05368.rotationGenus_ringelRot`,
  `Papers.arxiv_2405_05368.graphGenus_completeBipartiteGraph_two_mul`: every $K_{2r,2r}$
  (`1 ≤ r`) admits a quadrilateral rotation system of rotation genus `(r - 1) ^ 2` and has
  orientable genus `(r - 1) ^ 2`.
* `Papers.arxiv_2405_05368.whitePart`, `Papers.arxiv_2405_05368.whitePartition_spec`:
  White's partition of the `2 * r ^ 2` faces of `ringelRot r` into `2 * r` disjoint classes of
  `r` mutually vertex-disjoint faces covering every vertex (`∃! d, d.fst = v ∧ ...`).

## Source correspondence (`arXiv:2405.05368v1`, `GaleaGauci-final-arxiv.tex`)

* Proposition `\label{theo-Ringel}` (L229–231, Ringel 1965):
  `graphGenus_completeBipartiteGraph_two_mul`.
* Proposition `\label{lem:WhitePartitionK2s2s}` (L234–236, White 1970):
  `whitePart`, `whitePartition_spec`.

## Formalization Notes

* Proposition `\label{lem:WhitePartitionK2s2s}` (L234–236) is phrased universally ("For a
  quadrilateral embedding of $K_{2r,2r}$..."), which fails at `r = 2` (`K_{4,4}` counterexample in
  `ErrataCounterexamples.lean`). It holds existentially for Ringel's quadrilateral embedding for
  every `1 ≤ r`, which suffices for all subsequent handle-link constructions.
-/

public section

namespace Papers.arxiv_2405_05368

open SimpleGraph Equiv Equiv.Perm

/-! ### 1. Parity Signs and Index Helpers on `Fin (2 * r)` -/

section FinParity

/-- Alternating sign `±1` on `Fin (2 * r)`: `+1` on even indices, `-1` on odd indices. -/
@[expose] def kSign {r : ℕ} [NeZero r] (k : Fin (2 * r)) : Fin (2 * r) :=
  if k.val % 2 = 0 then 1 else -1

/-- Definitional unfolding of `kSign`. -/
theorem kSign_def {r : ℕ} [NeZero r] (k : Fin (2 * r)) :
    kSign k = if k.val % 2 = 0 then 1 else -1 := rfl

/-- Embedding `Fin r → Fin (2 * r)` sending `a ↦ 2 * a`. -/
@[expose] def evenFin {r : ℕ} (a : Fin r) : Fin (2 * r) := ⟨2 * a.val, by omega⟩

/-- Embedding `Fin r → Fin (2 * r)` sending `a ↦ 2 * a + 1`. -/
@[expose] def oddFin {r : ℕ} (a : Fin r) : Fin (2 * r) := ⟨2 * a.val + 1, by omega⟩

@[simp]
theorem val_evenFin {r : ℕ} (a : Fin r) : (evenFin a).val = 2 * a.val := rfl

@[simp]
theorem val_oddFin {r : ℕ} (a : Fin r) : (oddFin a).val = 2 * a.val + 1 := rfl

/-- `evenFin` is injective. -/
theorem evenFin_injective (r : ℕ) : Function.Injective (@evenFin r) := fun a b h ↦ by
  have hv := congrArg Fin.val h
  simp only [val_evenFin] at hv
  exact Fin.ext (by omega)

/-- `oddFin` is injective. -/
theorem oddFin_injective (r : ℕ) : Function.Injective (@oddFin r) := fun a b h ↦ by
  have hv := congrArg Fin.val h
  simp only [val_oddFin] at hv
  exact Fin.ext (by omega)

/-- No element of `Fin (2 * r)` is both `evenFin` and `oddFin`. -/
theorem evenFin_ne_oddFin {r : ℕ} (a b : Fin r) : evenFin a ≠ oddFin b := fun h ↦ by
  have hv := congrArg Fin.val h
  simp only [val_evenFin, val_oddFin] at hv
  omega

/-- Every element of `Fin (2 * r)` is either `evenFin a` or `oddFin a`. -/
theorem eq_evenFin_or_oddFin {r : ℕ} (k : Fin (2 * r)) :
    (∃ a : Fin r, k = evenFin a) ∨ (∃ a : Fin r, k = oddFin a) := by
  by_cases hpar : k.val % 2 = 0
  · refine Or.inl ⟨⟨k.val / 2, by omega⟩, Fin.ext ?_⟩
    simp only [val_evenFin]; omega
  · refine Or.inr ⟨⟨k.val / 2, by omega⟩, Fin.ext ?_⟩
    simp only [val_oddFin]; omega

/-- `evenFin a + 1 = oddFin a` in `Fin (2 * r)`. -/
theorem evenFin_add_one {r : ℕ} [NeZero r] (a : Fin r) : evenFin a + 1 = oddFin a := by
  have hr : 1 ≤ r := Nat.succ_le_of_lt a.pos
  have h1 : (1 : Fin (2 * r)).val = 1 := by
    rw [Fin.val_one' (2 * r)]; exact Nat.mod_eq_of_lt (by omega)
  apply Fin.ext
  rw [Fin.val_add, h1, val_evenFin, val_oddFin]
  exact Nat.mod_eq_of_lt (by have := a.isLt; omega)

/-- `oddFin a + 1 = evenFin (a + 1)` in `Fin (2 * r)`. -/
theorem oddFin_add_one {r : ℕ} [NeZero r] (a : Fin r) : oddFin a + 1 = evenFin (a + 1) := by
  have hr : 1 ≤ r := Nat.succ_le_of_lt a.pos
  have h1 : (1 : Fin (2 * r)).val = 1 := by
    rw [Fin.val_one' (2 * r)]; exact Nat.mod_eq_of_lt (by omega)
  have h1r : (1 : Fin r).val = 1 % r := Fin.val_one' r
  apply Fin.ext
  rw [Fin.val_add, h1, val_oddFin, val_evenFin, Fin.val_add, h1r]
  by_cases ha : a.val + 1 = r
  · have har1 : (a.val + 1 % r) % r = 0 := by
      rcases eq_or_ne r 1 with rfl | hr1
      · simp
      · rw [Nat.mod_eq_of_lt (show 1 < r by omega), ha, Nat.mod_self]
    rw [har1, mul_zero, show 2 * a.val + 1 + 1 = 2 * r by omega, Nat.mod_self]
  · have halt : a.val + 1 < r := by have := a.isLt; omega
    have har1 : (a.val + 1 % r) % r = a.val + 1 := by
      rcases eq_or_ne r 1 with rfl | hr1
      · omega
      · rw [Nat.mod_eq_of_lt (show 1 < r by omega), Nat.mod_eq_of_lt halt]
    rw [har1, Nat.mod_eq_of_lt (by omega)]
    ring

/-- `evenFin a - 1 = oddFin (a - 1)` in `Fin (2 * r)`. -/
theorem evenFin_sub_one {r : ℕ} [NeZero r] (a : Fin r) : evenFin a - 1 = oddFin (a - 1) := by
  have h := oddFin_add_one (a - 1)
  rw [sub_add_cancel] at h
  exact (eq_sub_of_add_eq h).symm

/-- `oddFin a - 1 = evenFin a` in `Fin (2 * r)`. -/
theorem oddFin_sub_one {r : ℕ} [NeZero r] (a : Fin r) : oddFin a - 1 = evenFin a :=
  (eq_sub_of_add_eq (evenFin_add_one a)).symm

/-- `kSign` takes values in `{1, -1}`. -/
theorem kSign_eq_one_or_neg_one {r : ℕ} [NeZero r] (k : Fin (2 * r)) :
    kSign k = 1 ∨ kSign k = -1 := by
  rw [kSign_def]; split_ifs <;> simp

/-- `kSign k ≠ 0` whenever `NeZero r`. -/
theorem kSign_ne_zero {r : ℕ} [NeZero r] (k : Fin (2 * r)) : kSign k ≠ 0 := by
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  have h1ne : (1 : Fin (2 * r)) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [Fin.val_one' (2 * r), Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  rcases kSign_eq_one_or_neg_one k with h | h
  · rw [h]; exact h1ne
  · rw [h]; exact neg_ne_zero.mpr h1ne

@[simp]
theorem kSign_evenFin {r : ℕ} [NeZero r] (a : Fin r) : kSign (evenFin a) = 1 := by
  rw [kSign_def]
  split_ifs with h
  · rfl
  · simp [val_evenFin] at h

@[simp]
theorem kSign_oddFin {r : ℕ} [NeZero r] (a : Fin r) : kSign (oddFin a) = -1 := by
  rw [kSign_def]
  split_ifs with h
  · simp [val_oddFin] at h
  · rfl

/-- Adding `1` flips `kSign` on `Fin (2 * r)` when `NeZero r`. -/
theorem kSign_add_one {r : ℕ} [NeZero r] (a : Fin (2 * r)) : kSign (a + 1) = -kSign a := by
  rcases eq_evenFin_or_oddFin a with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · rw [evenFin_add_one, kSign_oddFin, kSign_evenFin]
  · rw [oddFin_add_one, kSign_evenFin, kSign_oddFin, neg_neg]

/-- Subtracting `1` flips `kSign` on `Fin (2 * r)`. -/
theorem kSign_sub_one {r : ℕ} [NeZero r] (a : Fin (2 * r)) : kSign (a - 1) = -kSign a := by
  have h := kSign_add_one (a - 1)
  rw [sub_add_cancel] at h
  rw [h, neg_neg]

/-- Adding `kSign b` flips `kSign a`. -/
theorem kSign_add_kSign {r : ℕ} [NeZero r] (a b : Fin (2 * r)) :
    kSign (a + kSign b) = -kSign a := by
  rcases kSign_eq_one_or_neg_one b with h | h
  · rw [h]; exact kSign_add_one a
  · rw [h, ← sub_eq_add_neg]; exact kSign_sub_one a

/-- Subtracting `kSign b` flips `kSign a`. -/
theorem kSign_sub_kSign {r : ℕ} [NeZero r] (a b : Fin (2 * r)) :
    kSign (a - kSign b) = -kSign a := by
  rcases kSign_eq_one_or_neg_one b with h | h
  · rw [h]; exact kSign_sub_one a
  · rw [h, sub_neg_eq_add]; exact kSign_add_one a

end FinParity

/-! ### 2. Ringel's Quadrilateral Rotation System on $K_{2r,2r}$ -/

section RingelEmbedding

private lemma isGraphRotation_of_fst {V : Type*} {G : SimpleGraph V} {ρ : Perm G.Dart}
    (hfst : ∀ d : G.Dart, (ρ d).fst = d.fst)
    (hsame : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst → ρ.SameCycle d₁ d₂) :
    IsGraphRotation G ρ := by
  have hinv_fst : ∀ d : G.Dart, (ρ⁻¹ d).fst = d.fst := fun d ↦ by
    have h := hfst (ρ⁻¹ d); simpa using h.symm
  have hzpow_fst : ∀ (k : ℤ) (d : G.Dart), ((ρ ^ k) d).fst = d.fst := fun k d ↦
    Int.induction_on k rfl
      (fun _ ih ↦ by rw [add_comm _ (1 : ℤ), zpow_add, zpow_one, Perm.mul_apply, hfst, ih])
      (fun _ ih ↦ by
        rw [sub_eq_add_neg, add_comm _ (-1 : ℤ), zpow_add, zpow_neg_one, Perm.mul_apply,
          hinv_fst, ih])
  refine fun d₁ d₂ ↦ ⟨?_, hsame d₁ d₂⟩
  rintro ⟨k, hk⟩; rw [← hk, hzpow_fst]

private lemma nsmul_one_fin {n : ℕ} [NeZero n] (x : Fin n) : x.val • (1 : Fin n) = x := by
  have h : ∀ k : ℕ, k • (1 : Fin n) = ⟨k % n, Nat.mod_lt _ (NeZero.pos n)⟩ := fun k ↦ by
    induction k with
    | zero => apply Fin.ext; simp
    | succ m ih =>
      rw [succ_nsmul, ih]
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one' n, Nat.add_mod_mod, Nat.mod_add_mod]
  rw [h x.val]
  exact Fin.ext (Nat.mod_eq_of_lt x.isLt)

private lemma nsmul_neg_one_fin {n : ℕ} [NeZero n] (x : Fin n) : x.val • (-1 : Fin n) = -x := by
  rw [smul_neg, nsmul_one_fin]

private def ringelNext (r : ℕ) [NeZero r] :
    (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).Dart →
      (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).Dart
  | ⟨(Sum.inl i, Sum.inr j), _⟩ => ⟨(Sum.inl i, Sum.inr (j + kSign i)), by simp⟩
  | ⟨(Sum.inr j, Sum.inl i), _⟩ => ⟨(Sum.inr j, Sum.inl (i - kSign j)), by simp⟩
  | ⟨(Sum.inl _, Sum.inl _), h⟩ => False.elim (by simp at h)
  | ⟨(Sum.inr _, Sum.inr _), h⟩ => False.elim (by simp at h)

private def ringelPrev (r : ℕ) [NeZero r] :
    (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).Dart →
      (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).Dart
  | ⟨(Sum.inl i, Sum.inr j), _⟩ => ⟨(Sum.inl i, Sum.inr (j - kSign i)), by simp⟩
  | ⟨(Sum.inr j, Sum.inl i), _⟩ => ⟨(Sum.inr j, Sum.inl (i + kSign j)), by simp⟩
  | ⟨(Sum.inl _, Sum.inl _), h⟩ => False.elim (by simp at h)
  | ⟨(Sum.inr _, Sum.inr _), h⟩ => False.elim (by simp at h)

/-- **Ringel's rotation system** on `K_{2r,2r}`
(`completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))`), defined by shifting right-hand neighbors by
`+kSign i` at `Sum.inl i` and left-hand neighbors by `-kSign j` at `Sum.inr j`. -/
def ringelRot (r : ℕ) [NeZero r] :
    Perm (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).Dart where
  toFun := ringelNext r
  invFun := ringelPrev r
  left_inv d := by
    rcases d with ⟨⟨i | j, i' | j'⟩, hadj⟩ <;> simp at hadj
    · exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr (add_sub_cancel_right j' _)))
    · exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (sub_add_cancel i' _)))
  right_inv d := by
    rcases d with ⟨⟨i | j, i' | j'⟩, hadj⟩ <;> simp at hadj
    · exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr (sub_add_cancel j' _)))
    · exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (add_sub_cancel_right i' _)))

private lemma ringelRot_apply_inl {r : ℕ} [NeZero r] (i j : Fin (2 * r)) (h) :
    ringelRot r ⟨(Sum.inl i, Sum.inr j), h⟩ =
      ⟨(Sum.inl i, Sum.inr (j + kSign i)), by simp⟩ := rfl

private lemma ringelRot_apply_inr {r : ℕ} [NeZero r] (j i : Fin (2 * r)) (h) :
    ringelRot r ⟨(Sum.inr j, Sum.inl i), h⟩ =
      ⟨(Sum.inr j, Sum.inl (i - kSign j)), by simp⟩ := rfl

private lemma ringelRot_symm_apply_inl {r : ℕ} [NeZero r] (i j : Fin (2 * r)) (h) :
    (ringelRot r)⁻¹ ⟨(Sum.inl i, Sum.inr j), h⟩ =
      ⟨(Sum.inl i, Sum.inr (j - kSign i)), by simp⟩ := rfl

private lemma ringelRot_symm_apply_inr {r : ℕ} [NeZero r] (j i : Fin (2 * r)) (h) :
    (ringelRot r)⁻¹ ⟨(Sum.inr j, Sum.inl i), h⟩ =
      ⟨(Sum.inr j, Sum.inl (i + kSign j)), by simp⟩ := rfl

/-- `ringelRot r` is a valid graph rotation system on `K_{2r,2r}` for every `[NeZero r]`. -/
theorem isGraphRotation_ringelRot (r : ℕ) [NeZero r] :
    IsGraphRotation (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))) (ringelRot r) := by
  refine isGraphRotation_of_fst ?_ ?_
  · intro d
    rcases d with ⟨⟨i | j, i' | j'⟩, hadj⟩ <;> simp at hadj <;> rfl
  · intro d₁ d₂ hfst
    rcases d₁ with ⟨⟨i₁ | j₁, a₁ | b₁⟩, h1⟩
    · exact False.elim (by simp at h1)
    · rcases d₂ with ⟨⟨i₂ | j₂, a₂ | b₂⟩, h2⟩
      · exact False.elim (by simp at h2)
      · obtain rfl : i₁ = i₂ := Sum.inl.inj hfst
        have hpow : ∀ t : ℕ, (ringelRot r ^ t) ⟨(Sum.inl i₁, Sum.inr b₁), h1⟩ =
            ⟨(Sum.inl i₁, Sum.inr (b₁ + t • kSign i₁)), by simp⟩ := fun t ↦ by
          induction t with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', Perm.mul_apply, ih, ringelRot_apply_inl]
            exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr (by rw [succ_nsmul]; abel)))
        rcases kSign_eq_one_or_neg_one i₁ with hs | hs
        · refine ⟨((b₂ - b₁).val : ℤ), ?_⟩
          rw [zpow_natCast, hpow, hs, nsmul_one_fin]
          exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr (add_sub_cancel b₁ b₂)))
        · refine ⟨((b₁ - b₂).val : ℤ), ?_⟩
          rw [zpow_natCast, hpow, hs, nsmul_neg_one_fin]
          exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr (by abel)))
      · exact (Sum.inl_ne_inr hfst).elim
      · exact False.elim (by simp at h2)
    · rcases d₂ with ⟨⟨i₂ | j₂, a₂ | b₂⟩, h2⟩
      · exact False.elim (by simp at h2)
      · exact (Sum.inr_ne_inl hfst).elim
      · obtain rfl : j₁ = j₂ := Sum.inr.inj hfst
        have hpow : ∀ t : ℕ, (ringelRot r ^ t) ⟨(Sum.inr j₁, Sum.inl a₁), h1⟩ =
            ⟨(Sum.inr j₁, Sum.inl (a₁ - t • kSign j₁)), by simp⟩ := fun t ↦ by
          induction t with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', Perm.mul_apply, ih, ringelRot_apply_inr]
            exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (by rw [succ_nsmul]; abel)))
        rcases kSign_eq_one_or_neg_one j₁ with hs | hs
        · refine ⟨((a₁ - a₂).val : ℤ), ?_⟩
          rw [zpow_natCast, hpow, hs, nsmul_one_fin]
          exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (by abel)))
        · refine ⟨((a₂ - a₁).val : ℤ), ?_⟩
          rw [zpow_natCast, hpow, hs, nsmul_neg_one_fin]
          exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (by abel)))
      · exact False.elim (by simp at h2)
    · exact False.elim (by simp at h1)

/-- Canonical `Sum.inl i → Sum.inr j` dart in `K_{2r,2r}`. -/
@[expose] def dartLR {r : ℕ} (i j : Fin (2 * r)) :
    (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).Dart :=
  ⟨(Sum.inl i, Sum.inr j), by simp⟩

/-- Canonical `Sum.inr j → Sum.inl i` dart in `K_{2r,2r}`. -/
@[expose] def dartRL {r : ℕ} (j i : Fin (2 * r)) :
    (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).Dart :=
  ⟨(Sum.inr j, Sum.inl i), by simp⟩

@[simp]
theorem dartLR_fst {r : ℕ} (i j : Fin (2 * r)) :
    (dartLR i j).fst = Sum.inl i := rfl

@[simp]
theorem dartLR_snd {r : ℕ} (i j : Fin (2 * r)) :
    (dartLR i j).snd = Sum.inr j := rfl

@[simp]
theorem dartRL_fst {r : ℕ} (j i : Fin (2 * r)) :
    (dartRL j i).fst = Sum.inr j := rfl

@[simp]
theorem dartRL_snd {r : ℕ} (j i : Fin (2 * r)) :
    (dartRL j i).snd = Sum.inl i := rfl

private lemma ringel_facePerm_LR {r : ℕ} [NeZero r] (i j : Fin (2 * r)) :
    rotationFacePerm (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))) (ringelRot r)
        (dartLR i j) =
      dartRL j (i + kSign j) := rfl

private lemma ringel_facePerm_RL {r : ℕ} [NeZero r] (j i : Fin (2 * r)) :
    rotationFacePerm (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))) (ringelRot r)
        (dartRL j i) =
      dartLR i (j - kSign i) := rfl

/-- The quadrilateral face of `ringelRot r` starting with dart `dartLR i j`. -/
@[expose] def ringelFace (r : ℕ) [NeZero r] (i j : Fin (2 * r)) :
    RotationFace (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))) (ringelRot r) :=
  rotationFaceOf (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))) (ringelRot r) (dartLR i j)

/-- Exact characterization of the 4 darts on `ringelFace r i j`. -/
theorem mem_rotationFaceDarts_ringelFace {r : ℕ} [NeZero r] (i j : Fin (2 * r)) :
    ∀ d, rotationFaceOf (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))) (ringelRot r) d =
        ringelFace r i j ↔
      d = dartLR i j ∨ d = dartRL j (i + kSign j) ∨
        d = dartLR (i + kSign j) (j + kSign i) ∨ d = dartRL (j + kSign i) i := by
  let K := completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))
  let φ := rotationFacePerm K (ringelRot r)
  have h1 : φ (dartLR i j) = dartRL j (i + kSign j) := rfl
  have h2 : φ (dartRL j (i + kSign j)) = dartLR (i + kSign j) (j + kSign i) := by
    rw [ringel_facePerm_RL, kSign_add_kSign, sub_neg_eq_add]
  have h3 : φ (dartLR (i + kSign j) (j + kSign i)) = dartRL (j + kSign i) i := by
    rw [ringel_facePerm_LR, kSign_add_kSign, add_neg_cancel_right]
  have h4 : φ (dartRL (j + kSign i) i) = dartLR i j := by
    rw [ringel_facePerm_RL, add_sub_cancel_right]
  have hinv_step : ∀ x, x ∈ ({dartLR i j, dartRL j (i + kSign j),
      dartLR (i + kSign j) (j + kSign i), dartRL (j + kSign i) i} : Set K.Dart) →
      φ⁻¹ x ∈ ({dartLR i j, dartRL j (i + kSign j),
        dartLR (i + kSign j) (j + kSign i), dartRL (j + kSign i) i} : Set K.Dart) := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [← h4]; simp
    · rw [← h1]; simp
    · rw [← h2]; simp
    · rw [← h3]; simp
  have hzpow : ∀ (z : ℤ), (φ ^ z) (dartLR i j) = dartLR i j ∨
      (φ ^ z) (dartLR i j) = dartRL j (i + kSign j) ∨
      (φ ^ z) (dartLR i j) = dartLR (i + kSign j) (j + kSign i) ∨
      (φ ^ z) (dartLR i j) = dartRL (j + kSign i) i := fun z ↦ by
    induction z using Int.induction_on with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply]
      rcases ih with h | h | h | h <;> rw [h]
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr h3))
      · exact Or.inl h4
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm (-k : ℤ) (-1), zpow_add, zpow_neg_one, Perm.mul_apply]
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hinv_step _ ih
  intro d
  constructor
  · intro hd
    obtain ⟨z, hz⟩ := ((rotationFaceOf_eq_iff K (ringelRot r)).mp hd).symm
    rw [← hz]
    exact hzpow z
  · rintro (rfl | rfl | rfl | rfl)
    · rfl
    · rw [← h1]; exact rotationFaceOf_facePerm K (ringelRot r) _
    · rw [← h2, ← h1]
      exact (rotationFaceOf_facePerm K (ringelRot r) _).trans
        (rotationFaceOf_facePerm K (ringelRot r) _)
    · rw [← h3, ← h2, ← h1]
      exact (rotationFaceOf_facePerm K (ringelRot r) _).trans
        ((rotationFaceOf_facePerm K (ringelRot r) _).trans
          (rotationFaceOf_facePerm K (ringelRot r) _))

/-- Every face of `ringelRot r` has degree `4`: `ringelRot r` is a quadrilateral rotation
system. -/
theorem isQuadRotation_ringelRot (r : ℕ) [NeZero r]
    [DecidableRel (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).Adj] :
    IsQuadRotation (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))) (ringelRot r) := by
  let K := completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))
  refine ⟨isGraphRotation_ringelRot r, fun f ↦ ?_⟩
  obtain ⟨d, rfl⟩ := rotationFaceOf_surjective K (ringelRot r) f
  have hex : ∃ i j : Fin (2 * r), rotationFaceOf K (ringelRot r) d = ringelFace r i j := by
    rcases d with ⟨⟨i | j, i' | j'⟩, hadj⟩
    · exact False.elim (by simp [K] at hadj)
    · exact ⟨i, j', rfl⟩
    · refine ⟨i' - kSign j, j, ?_⟩
      change rotationFaceOf K (ringelRot r) (dartRL j i') = ringelFace r (i' - kSign j) j
      have hprev : rotationFacePerm K (ringelRot r) (dartLR (i' - kSign j) j) = dartRL j i' := by
        rw [ringel_facePerm_LR, sub_add_cancel]
      rw [← hprev]
      exact rotationFaceOf_facePerm K (ringelRot r) _
    · exact False.elim (by simp [K] at hadj)
  obtain ⟨i, j, hfeq⟩ := hex
  rw [hfeq, rotationFaceDegree_def, rotationFaceDarts_def]
  have hset : Finset.univ.filter (fun x : K.Dart ↦
      rotationFaceOf K (ringelRot r) x = ringelFace r i j) =
      ({dartLR i j, dartRL j (i + kSign j),
        dartLR (i + kSign j) (j + kSign i), dartRL (j + kSign i) i} : Finset K.Dart) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact mem_rotationFaceDarts_ringelFace i j x
  rw [hset]
  have hne_i : i ≠ i + kSign j := fun h ↦
    kSign_ne_zero j (add_left_cancel (h.symm.trans (add_zero i).symm))
  have hne_j : j ≠ j + kSign i := fun h ↦
    kSign_ne_zero i (add_left_cancel (h.symm.trans (add_zero j).symm))
  have hne01 : dartLR i j ≠ dartRL j (i + kSign j) := fun h ↦
    Sum.inl_ne_inr (congrArg (fun d : K.Dart ↦ d.fst) h)
  have hne02 : dartLR i j ≠ dartLR (i + kSign j) (j + kSign i) := fun h ↦
    hne_i (Sum.inl.inj (congrArg (fun d : K.Dart ↦ d.fst) h))
  have hne03 : dartLR i j ≠ dartRL (j + kSign i) i := fun h ↦
    Sum.inl_ne_inr (congrArg (fun d : K.Dart ↦ d.fst) h)
  have hne12 : dartRL j (i + kSign j) ≠ dartLR (i + kSign j) (j + kSign i) := fun h ↦
    Sum.inr_ne_inl (congrArg (fun d : K.Dart ↦ d.fst) h)
  have hne13 : dartRL j (i + kSign j) ≠ dartRL (j + kSign i) i := fun h ↦
    hne_j (Sum.inr.inj (congrArg (fun d : K.Dart ↦ d.fst) h))
  have hne23 : dartLR (i + kSign j) (j + kSign i) ≠ dartRL (j + kSign i) i := fun h ↦
    Sum.inl_ne_inr (congrArg (fun d : K.Dart ↦ d.fst) h)
  rw [Finset.card_insert_of_notMem (by simp [hne01, hne02, hne03]),
    Finset.card_insert_of_notMem (by simp [hne12, hne13]),
    Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]

/-- Number of quadrilateral faces in Ringel's embedding `ringelRot r` of `K_{2r,2r}`:
`2 * r ^ 2`. -/
theorem card_rotationFace_ringelRot (r : ℕ) [NeZero r]
    [DecidableRel (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).Adj] :
    Fintype.card (RotationFace (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r)))
      (ringelRot r)) = 2 * r ^ 2 := by
  let K := completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))
  have hquad := isQuadRotation_ringelRot r
  have h4F := two_mul_card_edgeFinset_eq_four_mul_card_rotationFace_of_isQuadRotation hquad
  have hE : K.edgeFinset.card = 4 * r ^ 2 := by
    rw [card_edgeFinset_completeBipartiteGraph]; ring
  rw [hE] at h4F
  omega

/-- **Ringel's Theorem**: for `1 ≤ r`, the orientable genus of
`K_{2r,2r}` is `(r - 1) ^ 2`. -/
theorem graphGenus_completeBipartiteGraph_two_mul (r : ℕ) (hr : 1 ≤ r) :
    (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).graphGenus = (r - 1) ^ 2 := by
  classical
  have : NeZero r := ⟨by omega⟩
  let K := completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))
  have hconn : K.Connected := connected_completeBipartiteGraph_fin (by omega) (by omega)
  have hd : Nonempty K.Dart := ⟨dartLR ⟨0, by omega⟩ ⟨0, by omega⟩⟩
  have hbip : K.IsBipartite := IsBipartite.completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))
  have hquad := isQuadRotation_ringelRot r
  have hgen := (graphGenus_eq_of_isQuadRotation hconn hd hbip hquad).1
  have hE : K.edgeFinset.card = 4 * r ^ 2 := by
    rw [card_edgeFinset_completeBipartiteGraph]; ring
  have hV : Fintype.card (Fin (2 * r) ⊕ Fin (2 * r)) = 4 * r := by
    rw [Fintype.card_sum, Fintype.card_fin]; ring
  rw [hE, hV] at hgen
  have h4 : 4 * (r - 1) ^ 2 + 2 * (4 * r) = 4 + 4 * r ^ 2 := by
    rcases Nat.exists_eq_add_of_le hr with ⟨k, rfl⟩
    simp only [Nat.add_sub_cancel_left]; ring
  exact Nat.mul_left_cancel (by decide) (Nat.add_right_cancel (hgen.trans h4.symm))

/-- Ringel's rotation system `ringelRot r` realizes a quadrilateral embedding of `K_{2r,2r}` of
orientable rotation genus `(r - 1) ^ 2` for every `[NeZero r]`. -/
theorem rotationGenus_ringelRot (r : ℕ) [NeZero r] :
    (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).rotationGenus (ringelRot r) =
      (r - 1) ^ 2 := by
  classical
  have hr : 1 ≤ r := NeZero.one_le
  let K := completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))
  have hconn : K.Connected := connected_completeBipartiteGraph_fin (by omega) (by omega)
  have hd : Nonempty K.Dart := ⟨dartLR ⟨0, by omega⟩ ⟨0, by omega⟩⟩
  have hbip : K.IsBipartite := IsBipartite.completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))
  have hquad := isQuadRotation_ringelRot r
  exact (graphGenus_eq_of_isQuadRotation hconn hd hbip hquad).2.1.trans
    (graphGenus_completeBipartiteGraph_two_mul r hr)

end RingelEmbedding

/-! ### 3. White's Face Partition of $K_{2r,2r}$ -/

section WhitePartition

private lemma evenFin_add_kSign_odd_parity {r : ℕ} [NeZero r] (a : Fin r) (j : Fin (2 * r)) :
    (evenFin a + kSign j).val % 2 = 1 := by
  rcases kSign_eq_one_or_neg_one j with hk | hk
  · rw [hk, evenFin_add_one, val_oddFin]; omega
  · rw [hk, ← sub_eq_add_neg, evenFin_sub_one, val_oddFin]; omega

/-- Two `ringelFace`s indexed by `evenFin a` are equal if and only if both coordinates match. -/
theorem ringelFace_evenFin_inj {r : ℕ} [NeZero r] {a₁ a₂ : Fin r} {j₁ j₂ : Fin (2 * r)} :
    ringelFace r (evenFin a₁) j₁ = ringelFace r (evenFin a₂) j₂ ↔ a₁ = a₂ ∧ j₁ = j₂ := by
  classical
  constructor
  · intro heq
    have hmem : rotationFaceOf (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r)))
        (ringelRot r) (dartLR (evenFin a₁) j₁) = ringelFace r (evenFin a₂) j₂ := heq
    rw [mem_rotationFaceDarts_ringelFace] at hmem
    rcases hmem with h | h | h | h
    · have hfst : Sum.inl (evenFin a₁) = Sum.inl (evenFin a₂) :=
        congrArg (fun d : (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).Dart ↦ d.fst) h
      have hsnd : Sum.inr j₁ = Sum.inr j₂ :=
        congrArg (fun d : (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).Dart ↦ d.snd) h
      exact ⟨evenFin_injective r (Sum.inl.inj hfst), Sum.inr.inj hsnd⟩
    · exact (Sum.inl_ne_inr
        (congrArg (fun d : (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).Dart ↦ d.fst)
          h)).elim
    · have hfst : evenFin a₁ = evenFin a₂ + kSign j₂ := Sum.inl.inj
        (congrArg (fun d : (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).Dart ↦ d.fst) h)
      have hval : (evenFin a₁).val % 2 = (evenFin a₂ + kSign j₂).val % 2 :=
        congrArg (fun x : Fin (2 * r) ↦ x.val % 2) hfst
      rw [val_evenFin, evenFin_add_kSign_odd_parity] at hval
      omega
    · exact (Sum.inl_ne_inr
        (congrArg (fun d : (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).Dart ↦ d.fst)
          h)).elim
  · rintro ⟨rfl, rfl⟩; rfl

private def ringelClass {r : ℕ} [NeZero r]
    [DecidableRel (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).Adj]
    (c : Fin r × Bool) :
    Finset (RotationFace (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))) (ringelRot r)) :=
  match c.2 with
  | false => Finset.univ.image fun a : Fin r ↦ ringelFace r (evenFin a) (evenFin (a + c.1))
  | true => Finset.univ.image fun a : Fin r ↦ ringelFace r (evenFin a) (oddFin (a + c.1))

/-- Equivalence `Fin (2 * r) ≃ Fin r × Bool` sending `evenFin k ↔ (k, false)` and
`oddFin k ↔ (k, true)`. -/
def finTwoMulEquiv (r : ℕ) : Fin (2 * r) ≃ Fin r × Bool where
  toFun idx := ⟨⟨idx.val / 2, by omega⟩, decide (idx.val % 2 = 1)⟩
  invFun p := if p.2 then oddFin p.1 else evenFin p.1
  left_inv idx := by
    by_cases hpar : idx.val % 2 = 1
    · simp only [hpar, decide_true, ↓reduceIte]
      exact Fin.ext (by simp [val_oddFin]; omega)
    · simp only [hpar, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact Fin.ext (by simp [val_evenFin]; omega)
  right_inv p := by
    rcases p with ⟨a, b⟩
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, val_evenFin, val_oddFin]
    · apply Prod.ext
      · exact Fin.ext (by dsimp only; omega)
      · simp
    · apply Prod.ext
      · exact Fin.ext (by dsimp only; omega)
      · simp [Nat.add_mod]

/-- **White's face partition**: for `idx : Fin (2 * r)`, the
`idx`-th subset of `r` quadrilateral faces of `ringelRot r`. -/
def whitePart (r : ℕ) [NeZero r]
    [DecidableRel (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).Adj]
    (idx : Fin (2 * r)) :
    Finset (RotationFace (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))) (ringelRot r)) :=
  ringelClass (finTwoMulEquiv r idx)

private lemma mem_ringelClass_false_vertex_exact {r : ℕ} [NeZero r]
    [DecidableRel (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).Adj]
    (k : Fin r) (v : Fin (2 * r) ⊕ Fin (2 * r)) :
    ∃! d : (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).Dart,
      d.fst = v ∧
        rotationFaceOf (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))) (ringelRot r) d ∈
          ringelClass (k, false) := by
  have huniq_step : ∀ (d : (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).Dart)
      (a : Fin r),
      rotationFaceOf (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))) (ringelRot r) d =
        ringelFace r (evenFin a) (evenFin (a + k)) →
      d = dartLR (evenFin a) (evenFin (a + k)) ∨
        d = dartRL (evenFin (a + k)) (oddFin a) ∨
        d = dartLR (oddFin a) (oddFin (a + k)) ∨
        d = dartRL (oddFin (a + k)) (evenFin a) := fun d a hd ↦ by
    rw [mem_rotationFaceDarts_ringelFace] at hd
    simpa [kSign_evenFin, evenFin_add_one] using hd
  have hmem_iff : ∀ d,
      rotationFaceOf (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))) (ringelRot r) d ∈
        ringelClass (k, false) ↔
      ∃ a : Fin r,
        d = dartLR (evenFin a) (evenFin (a + k)) ∨
        d = dartRL (evenFin (a + k)) (oddFin a) ∨
        d = dartLR (oddFin a) (oddFin (a + k)) ∨
        d = dartRL (oddFin (a + k)) (evenFin a) := fun d ↦ by
    simp only [ringelClass, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, huniq_step d a ha.symm⟩
    · rintro ⟨a, hd⟩
      refine ⟨a, ?_⟩
      exact ((mem_rotationFaceDarts_ringelFace (evenFin a) (evenFin (a + k)) d).mpr
        (by simpa [kSign_evenFin, evenFin_add_one] using hd)).symm
  rcases v with i | j
  · rcases eq_evenFin_or_oddFin i with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · refine ⟨dartLR (evenFin a) (evenFin (a + k)), ⟨rfl, (hmem_iff _).mpr ⟨a, Or.inl rfl⟩⟩, ?_⟩
      rintro d ⟨hfst, hd⟩
      rcases (hmem_iff d).mp hd with ⟨a', rfl | rfl | rfl | rfl⟩
      · have := evenFin_injective r (Sum.inl.inj hfst); subst this; rfl
      · exact (Sum.inr_ne_inl hfst).elim
      · exact (evenFin_ne_oddFin a a' (Sum.inl.inj hfst.symm)).elim
      · exact (Sum.inr_ne_inl hfst).elim
    · refine ⟨dartLR (oddFin a) (oddFin (a + k)),
        ⟨rfl, (hmem_iff _).mpr ⟨a, Or.inr (Or.inr (Or.inl rfl))⟩⟩, ?_⟩
      rintro d ⟨hfst, hd⟩
      rcases (hmem_iff d).mp hd with ⟨a', rfl | rfl | rfl | rfl⟩
      · exact (evenFin_ne_oddFin a' a (Sum.inl.inj hfst)).elim
      · exact (Sum.inr_ne_inl hfst).elim
      · have := oddFin_injective r (Sum.inl.inj hfst); subst this; rfl
      · exact (Sum.inr_ne_inl hfst).elim
  · rcases eq_evenFin_or_oddFin j with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · refine ⟨dartRL (evenFin b) (oddFin (b - k)),
        ⟨rfl, (hmem_iff _).mpr ⟨b - k, Or.inr (Or.inl (by simp [sub_add_cancel]))⟩⟩, ?_⟩
      rintro d ⟨hfst, hd⟩
      rcases (hmem_iff d).mp hd with ⟨a', rfl | rfl | rfl | rfl⟩
      · exact (Sum.inl_ne_inr hfst).elim
      · have hb : a' + k = b := evenFin_injective r (Sum.inr.inj hfst)
        obtain rfl : a' = b - k := eq_sub_of_add_eq hb
        simp [hb]
      · exact (Sum.inl_ne_inr hfst).elim
      · exact (evenFin_ne_oddFin b (a' + k) (Sum.inr.inj hfst.symm)).elim
    · refine ⟨dartRL (oddFin b) (evenFin (b - k)),
        ⟨rfl, (hmem_iff _).mpr ⟨b - k, Or.inr (Or.inr (Or.inr (by simp [sub_add_cancel])))⟩⟩, ?_⟩
      rintro d ⟨hfst, hd⟩
      rcases (hmem_iff d).mp hd with ⟨a', rfl | rfl | rfl | rfl⟩
      · exact (Sum.inl_ne_inr hfst).elim
      · exact (evenFin_ne_oddFin (a' + k) b (Sum.inr.inj hfst)).elim
      · exact (Sum.inl_ne_inr hfst).elim
      · have hb : a' + k = b := oddFin_injective r (Sum.inr.inj hfst)
        obtain rfl : a' = b - k := eq_sub_of_add_eq hb
        simp [hb]

private lemma mem_ringelClass_true_vertex_exact {r : ℕ} [NeZero r]
    [DecidableRel (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).Adj]
    (k : Fin r) (v : Fin (2 * r) ⊕ Fin (2 * r)) :
    ∃! d : (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).Dart,
      d.fst = v ∧
        rotationFaceOf (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))) (ringelRot r) d ∈
          ringelClass (k, true) := by
  have hmem_iff : ∀ d,
      rotationFaceOf (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))) (ringelRot r) d ∈
        ringelClass (k, true) ↔
      ∃ a : Fin r,
        d = dartLR (evenFin a) (oddFin (a + k)) ∨
        d = dartRL (oddFin (a + k)) (oddFin (a - 1)) ∨
        d = dartLR (oddFin (a - 1)) (evenFin (a + k + 1)) ∨
        d = dartRL (evenFin (a + k + 1)) (evenFin a) := fun d ↦ by
    simp only [ringelClass, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha⟩
      have hd := ha.symm
      rw [mem_rotationFaceDarts_ringelFace] at hd
      refine ⟨a, ?_⟩
      simpa [kSign_evenFin, kSign_oddFin, ← sub_eq_add_neg, evenFin_sub_one,
        oddFin_add_one] using hd
    · rintro ⟨a, hd⟩
      refine ⟨a, ?_⟩
      exact ((mem_rotationFaceDarts_ringelFace (evenFin a) (oddFin (a + k)) d).mpr (by
        simpa [kSign_evenFin, kSign_oddFin, ← sub_eq_add_neg, evenFin_sub_one,
          oddFin_add_one] using hd)).symm
  rcases v with i | j
  · rcases eq_evenFin_or_oddFin i with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · refine ⟨dartLR (evenFin a) (oddFin (a + k)), ⟨rfl, (hmem_iff _).mpr ⟨a, Or.inl rfl⟩⟩, ?_⟩
      rintro d ⟨hfst, hd⟩
      rcases (hmem_iff d).mp hd with ⟨a', rfl | rfl | rfl | rfl⟩
      · have := evenFin_injective r (Sum.inl.inj hfst); subst this; rfl
      · exact (Sum.inr_ne_inl hfst).elim
      · exact (evenFin_ne_oddFin a (a' - 1) (Sum.inl.inj hfst.symm)).elim
      · exact (Sum.inr_ne_inl hfst).elim
    · refine ⟨dartLR (oddFin a) (evenFin (a + 1 + k + 1)),
        ⟨rfl, (hmem_iff _).mpr ⟨a + 1, Or.inr (Or.inr (Or.inl (by simp [add_sub_cancel_right])))⟩⟩,
        ?_⟩
      rintro d ⟨hfst, hd⟩
      rcases (hmem_iff d).mp hd with ⟨a', rfl | rfl | rfl | rfl⟩
      · exact (evenFin_ne_oddFin a' a (Sum.inl.inj hfst)).elim
      · exact (Sum.inr_ne_inl hfst).elim
      · have ha : a' - 1 = a := oddFin_injective r (Sum.inl.inj hfst)
        obtain rfl : a' = a + 1 := eq_add_of_sub_eq ha
        simp [add_sub_cancel_right]
      · exact (Sum.inr_ne_inl hfst).elim
  · rcases eq_evenFin_or_oddFin j with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · refine ⟨dartRL (evenFin b) (evenFin (b - 1 - k)),
        ⟨rfl, (hmem_iff _).mpr ⟨b - 1 - k, Or.inr (Or.inr (Or.inr (by
          rw [show (b - 1 - k) + k + 1 = b by abel])))⟩⟩, ?_⟩
      rintro d ⟨hfst, hd⟩
      rcases (hmem_iff d).mp hd with ⟨a', rfl | rfl | rfl | rfl⟩
      · exact (Sum.inl_ne_inr hfst).elim
      · exact (evenFin_ne_oddFin b (a' + k) (Sum.inr.inj hfst.symm)).elim
      · exact (Sum.inl_ne_inr hfst).elim
      · have hb : a' + k + 1 = b := evenFin_injective r (Sum.inr.inj hfst)
        obtain rfl : a' = b - 1 - k := by
          apply eq_sub_of_add_eq
          exact eq_sub_of_add_eq hb
        simp
    · refine ⟨dartRL (oddFin b) (oddFin (b - k - 1)),
        ⟨rfl, (hmem_iff _).mpr ⟨b - k, Or.inr (Or.inl (by simp [sub_add_cancel]))⟩⟩, ?_⟩
      rintro d ⟨hfst, hd⟩
      rcases (hmem_iff d).mp hd with ⟨a', rfl | rfl | rfl | rfl⟩
      · exact (Sum.inl_ne_inr hfst).elim
      · have hb : a' + k = b := oddFin_injective r (Sum.inr.inj hfst)
        obtain rfl : a' = b - k := eq_sub_of_add_eq hb
        simp [hb]
      · exact (Sum.inl_ne_inr hfst).elim
      · exact (evenFin_ne_oddFin (a' + k + 1) b (Sum.inr.inj hfst)).elim

/-- **White's Partition Lemma (`\label{lem:WhitePartitionK2s2s}`, existential form for Ringel's
embedding)**: for every `[NeZero r]`, the `2 * r ^ 2` quadrilateral faces of `ringelRot r`
partition into `2 * r` pairwise disjoint subsets `whitePart r idx` (`idx : Fin (2 * r)`), each
consisting of `r` mutually vertex-disjoint quadrilateral faces that together visit every vertex of
`K_{2r,2r}` once (and satisfy the unique-outgoing-dart property `∃! d, d.fst = v ∧ ...`). -/
theorem whitePartition_spec (r : ℕ) [NeZero r]
    [DecidableRel (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).Adj] :
    (∀ idx : Fin (2 * r), (whitePart r idx).card = r) ∧
      (∀ idx₁ idx₂ : Fin (2 * r), idx₁ ≠ idx₂ → Disjoint (whitePart r idx₁) (whitePart r idx₂)) ∧
      (Finset.univ.biUnion (whitePart r) = Finset.univ) ∧
      (∀ (idx : Fin (2 * r)) (v : Fin (2 * r) ⊕ Fin (2 * r)),
        ∃! d : (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).Dart,
          d.fst = v ∧
            rotationFaceOf (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))) (ringelRot r) d ∈
              whitePart r idx) ∧
      (∀ (idx : Fin (2 * r)) (f₁ f₂) (_ : f₁ ∈ whitePart r idx) (_ : f₂ ∈ whitePart r idx),
        f₁ ≠ f₂ → ∀ v : Fin (2 * r) ⊕ Fin (2 * r),
          ¬ ((∃ d₁ : (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).Dart,
                rotationFaceOf _ (ringelRot r) d₁ = f₁ ∧ d₁.fst = v) ∧
             (∃ d₂ : (completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))).Dart,
                rotationFaceOf _ (ringelRot r) d₂ = f₂ ∧ d₂.fst = v))) := by
  let K := completeBipartiteGraph (Fin (2 * r)) (Fin (2 * r))
  have hcard_c : ∀ c : Fin r × Bool, (ringelClass c).card = r := fun ⟨k, b⟩ ↦ by
    cases b <;> dsimp [ringelClass]
    · rw [Finset.card_image_of_injective _ (fun a₁ a₂ h ↦
        (ringelFace_evenFin_inj.mp h).1), Finset.card_univ, Fintype.card_fin]
    · rw [Finset.card_image_of_injective _ (fun a₁ a₂ h ↦
        (ringelFace_evenFin_inj.mp h).1), Finset.card_univ, Fintype.card_fin]
  have hdisj_c : ∀ c₁ c₂ : Fin r × Bool, c₁ ≠ c₂ → Disjoint (ringelClass c₁) (ringelClass c₂) := by
    rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ hne
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    cases b₁ <;> cases b₂ <;> simp only [ringelClass, Finset.mem_image, Finset.mem_univ,
        true_and] at hf₁ hf₂
    · rcases hf₁ with ⟨a₁, rfl⟩; rcases hf₂ with ⟨a₂, ha₂⟩
      obtain ⟨rfl, hj⟩ := ringelFace_evenFin_inj.mp ha₂.symm
      have hk := add_left_cancel (evenFin_injective r hj)
      exact hne (Prod.ext hk rfl)
    · rcases hf₁ with ⟨a₁, rfl⟩; rcases hf₂ with ⟨a₂, ha₂⟩
      obtain ⟨_, hj⟩ := ringelFace_evenFin_inj.mp ha₂.symm
      exact evenFin_ne_oddFin _ _ hj
    · rcases hf₁ with ⟨a₁, rfl⟩; rcases hf₂ with ⟨a₂, ha₂⟩
      obtain ⟨_, hj⟩ := ringelFace_evenFin_inj.mp ha₂.symm
      exact evenFin_ne_oddFin _ _ hj.symm
    · rcases hf₁ with ⟨a₁, rfl⟩; rcases hf₂ with ⟨a₂, ha₂⟩
      obtain ⟨rfl, hj⟩ := ringelFace_evenFin_inj.mp ha₂.symm
      have hk := add_left_cancel (oddFin_injective r hj)
      exact hne (Prod.ext hk rfl)
  have hexact_c : ∀ (c : Fin r × Bool) (v : Fin (2 * r) ⊕ Fin (2 * r)),
      ∃! d : K.Dart, d.fst = v ∧ rotationFaceOf K (ringelRot r) d ∈ ringelClass c :=
    fun ⟨k, b⟩ v ↦ by
      cases b
      · exact mem_ringelClass_false_vertex_exact k v
      · exact mem_ringelClass_true_vertex_exact k v
  have hcov : Finset.univ.biUnion (whitePart r) = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro f
    obtain ⟨d, rfl⟩ := rotationFaceOf_surjective K (ringelRot r) f
    have hform : ∃ (a : Fin r) (j : Fin (2 * r)),
        rotationFaceOf K (ringelRot r) d = ringelFace r (evenFin a) j := by
      rcases d with ⟨⟨i | j, i' | j'⟩, hadj⟩
      · exact False.elim (by simp [K] at hadj)
      · rcases eq_evenFin_or_oddFin i with ⟨a, rfl⟩ | ⟨a, rfl⟩
        · exact ⟨a, j', rfl⟩
        · obtain ⟨a', ha'⟩ : ∃ a' : Fin r, oddFin a + kSign j' = evenFin a' := by
            rcases kSign_eq_one_or_neg_one j' with hk | hk
            · exact ⟨a + 1, by rw [hk, oddFin_add_one]⟩
            · exact ⟨a, by rw [hk, ← sub_eq_add_neg, oddFin_sub_one]⟩
          refine ⟨a', j' - 1, ?_⟩
          have hmem : rotationFaceOf K (ringelRot r) (dartLR (oddFin a) j') =
              ringelFace r (evenFin a') (j' - 1) := by
            rw [mem_rotationFaceDarts_ringelFace]
            refine Or.inr (Or.inr (Or.inl ?_))
            have hback : evenFin a' + kSign (j' - 1) = oddFin a := by
              rw [← ha', kSign_sub_one, add_neg_cancel_right]
            have hsec : j' - 1 + kSign (evenFin a') = j' := by
              rw [kSign_evenFin, sub_add_cancel]
            rw [hback, hsec]
          exact hmem
      · have hrl : rotationFaceOf K (ringelRot r) (dartRL j i') =
            rotationFaceOf K (ringelRot r) (dartLR (i' - kSign j) j) := by
          have hstep :
              rotationFacePerm K (ringelRot r) (dartLR (i' - kSign j) j) = dartRL j i' := by
            rw [ringel_facePerm_LR, sub_add_cancel]
          rw [← hstep]
          exact rotationFaceOf_facePerm K (ringelRot r) _
        rcases eq_evenFin_or_oddFin (i' - kSign j) with ⟨a, ha⟩ | ⟨a, ha⟩
        · refine ⟨a, j, ?_⟩
          change rotationFaceOf K (ringelRot r) (dartRL j i') = _
          rw [hrl, ha]; rfl
        · obtain ⟨a', ha'⟩ : ∃ a' : Fin r, oddFin a + kSign j = evenFin a' := by
            rcases kSign_eq_one_or_neg_one j with hk | hk
            · exact ⟨a + 1, by rw [hk, oddFin_add_one]⟩
            · exact ⟨a, by rw [hk, ← sub_eq_add_neg, oddFin_sub_one]⟩
          refine ⟨a', j - 1, ?_⟩
          change rotationFaceOf K (ringelRot r) (dartRL j i') = _
          rw [hrl, ha, mem_rotationFaceDarts_ringelFace]
          refine Or.inr (Or.inr (Or.inl ?_))
          have hback : evenFin a' + kSign (j - 1) = oddFin a := by
            rw [← ha', kSign_sub_one, add_neg_cancel_right]
          have hsec : j - 1 + kSign (evenFin a') = j := by
            rw [kSign_evenFin, sub_add_cancel]
          rw [hback, hsec]
      · exact False.elim (by simp [K] at hadj)
    obtain ⟨a, j, hfeq⟩ := hform
    rcases eq_evenFin_or_oddFin j with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · refine Finset.mem_biUnion.mpr ⟨(finTwoMulEquiv r).symm (b - a, false), Finset.mem_univ _, ?_⟩
      simp only [whitePart, Equiv.apply_symm_apply, ringelClass, Finset.mem_image, Finset.mem_univ,
        true_and]
      exact ⟨a, by rw [hfeq]; simp [add_sub_cancel]⟩
    · refine Finset.mem_biUnion.mpr ⟨(finTwoMulEquiv r).symm (b - a, true), Finset.mem_univ _, ?_⟩
      simp only [whitePart, Equiv.apply_symm_apply, ringelClass, Finset.mem_image, Finset.mem_univ,
        true_and]
      exact ⟨a, by rw [hfeq]; simp [add_sub_cancel]⟩
  refine ⟨fun idx ↦ hcard_c (finTwoMulEquiv r idx),
    fun idx₁ idx₂ hne ↦ hdisj_c _ _ ((finTwoMulEquiv r).injective.ne hne),
    hcov, fun idx v ↦ hexact_c (finTwoMulEquiv r idx) v, ?_⟩
  rintro idx f₁ f₂ hf₁ hf₂ hne v ⟨⟨d₁, hd₁f, hd₁v⟩, ⟨d₂, hd₂f, hd₂v⟩⟩
  have heq : d₁ = d₂ :=
    (hexact_c (finTwoMulEquiv r idx) v).unique ⟨hd₁v, hd₁f ▸ hf₁⟩ ⟨hd₂v, hd₂f ▸ hf₂⟩
  exact hne (by rw [← hd₁f, ← hd₂f, heq])

end WhitePartition

end Papers.arxiv_2405_05368
