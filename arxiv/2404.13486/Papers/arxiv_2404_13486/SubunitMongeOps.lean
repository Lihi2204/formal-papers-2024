module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "An Optimal MPC Algorithm for
   Subunit-Monge Matrix Multiplication, with Applications to LIS", arXiv:2404.13486,
   https://arxiv.org/abs/2404.13486, DOI: https://doi.org/10.1145/3626183.3659974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13486.SubunitMonge

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith

/-!
# Structural Reduction Identities for Subunit-Monge Multiplication

This module proves the structural identities for implicit subunit-Monge matrix multiplication
`boxdot` used in Section 3.1 (compaction of block subproblems), Section 4.1 (extension of
sub-permutation matrices to permutation matrices), and Section 4.2 (active-set restriction for
upper-triangular sub-permutation matrices in the divide-and-conquer LIS algorithm).

## Main definitions

- `IsUpperTriangular`: predicate for upper-triangular sub-permutation matrices (`r ≤ c`).

## Main results

- `boxdot_extendToPerm`: embedding `n₁ × n₂` and `n₂ × n₃` sub-permutation matrices into
  `n₂ × n₂` permutation matrices preserves `boxdot` (`main.tex:648-669`).
- `boxdot_compact`: order-preserving removal of zero rows of `A` and zero columns of `B`
  commutes with `boxdot` (`main.tex:360-362, 646`).
- `boxdot_upperTriangular_restrict`: active-set restriction for upper-triangular matrices
  agreeing with the identity outside a subset (`main.tex:676-681`).
-/

public section

namespace Papers.arxiv_2404_13486

/-- Helper: cardinality of `{x : Fin m | x.val < k}` equals `k` for `k ≤ m`. -/
private lemma card_fin_lt {m : ℕ} (k : ℕ) (hk : k ≤ m) :
    (Finset.univ.filter fun x : Fin m ↦ x.val < k).card = k := by
  have hbij : (Finset.univ.filter fun x : Fin m ↦ x.val < k).card = (Finset.range k).card := by
    refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_range.mpr hx
    · intro x₁ _ x₂ _ h; exact Fin.ext h
    · intro v hv
      have hvlt : v < k := Finset.mem_range.mp hv
      exact ⟨⟨v, lt_of_lt_of_le hvlt hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvlt⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- Helper: cardinality of `{x : Fin m | x.val ≤ r.val}` equals `r.val + 1`. -/
private lemma card_fin_le {m : ℕ} (r : Fin m) :
    (Finset.univ.filter fun x : Fin m ↦ x.val ≤ r.val).card = r.val + 1 := by
  have h := card_fin_lt (m := m) (r.val + 1) r.isLt
  convert h using 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- Helper: for an order embedding `emb : Fin m ↪o Fin n`, the rank function
`rk i = #{x : Fin m | (emb x).val < i.val}` satisfies `x.val < rk i ↔ (emb x).val < i.val`. -/
private lemma card_filter_emb_lt_iff {m n : ℕ} (emb : Fin m ↪o Fin n)
    (i : Fin (n + 1)) (x : Fin m) :
    x.val < (Finset.univ.filter fun y : Fin m ↦ (emb y).val < i.val).card ↔
      (emb x).val < i.val := by
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    have hsub : Finset.univ.filter (fun y : Fin m ↦ (emb y).val < i.val) ⊆
        Finset.univ.filter (fun y : Fin m ↦ y.val < x.val) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact emb.lt_iff_lt.mp (show (emb y).val < (emb x).val from lt_of_lt_of_le hy hge)
    have hcard_le := Finset.card_le_card hsub
    rw [card_fin_lt x.val (Nat.le_of_lt x.isLt)] at hcard_le
    omega
  · intro hlt
    have hsub : Finset.univ.filter (fun y : Fin m ↦ y.val ≤ x.val) ⊆
        Finset.univ.filter (fun y : Fin m ↦ (emb y).val < i.val) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact lt_of_le_of_lt (emb.monotone hy) hlt
    have hcard_le := Finset.card_le_card hsub
    rw [card_fin_le x] at hcard_le
    omega

/-- **Section 4.1 Sub-permutation Extension Identity** (`main.tex:648-669`):
if `P_A` is an `n₁ × n₂` sub-permutation matrix extended on top by `n₂ - n₁` rows to an
`n₂ × n₂` permutation matrix `P'_A`, and `P_B` is an `n₂ × n₃` sub-permutation matrix extended on
the right by `n₂ - n₃` columns to an `n₂ × n₂` permutation matrix `P'_B`, then `P_A ⊞ P_B` is the
bottom-left `n₁ × n₃` submatrix of `P'_A ⊞ P'_B`. -/
theorem boxdot_extendToPerm {n₁ n₂ n₃ : ℕ} (h₁ : n₁ ≤ n₂) (h₃ : n₃ ≤ n₂)
    (A : Fin n₁ ≃. Fin n₂) (B : Fin n₂ ≃. Fin n₃)
    (σA σB : Equiv.Perm (Fin n₂))
    (hExtA : ∀ (i : Fin n₁) (j : Fin n₂),
      σA ⟨i.val + (n₂ - n₁), by omega⟩ = j ↔ A i = some j)
    (hExtB : ∀ (j : Fin n₂) (k : Fin n₃),
      σB j = ⟨k.val, by omega⟩ ↔ B j = some k) :
    ∀ (i : Fin n₁) (k : Fin n₃),
      permBoxdot σA σB ⟨i.val + (n₂ - n₁), by omega⟩ = ⟨k.val, by omega⟩ ↔
        boxdot A B i = some k := by
  have hdistA : ∀ (i : Fin (n₁ + 1)) (j : Fin (n₂ + 1)),
      distMatrix (σA.permMatrix ℕ) ⟨i.val + (n₂ - n₁), by omega⟩ j =
        distMatrix (A.toMatrix : Matrix (Fin n₁) (Fin n₂) ℕ) i j := by
    intro i j
    simp only [distMatrix_eq_sum, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
    have hfilt :
        (∑ r : Fin n₂, ∑ c : Fin n₂,
          if i.val + (n₂ - n₁) ≤ r.val ∧ c.val < j.val then
            (if σA r = c then 1 else 0) else 0) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin n₂ ↦ n₂ - n₁ ≤ r.val), ∑ c : Fin n₂,
          if i.val + (n₂ - n₁) ≤ r.val ∧ c.val < j.val then
            (if σA r = c then 1 else 0) else 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin n₂ ↦ n₂ - n₁ ≤ r.val)]
      have h0 :
          (∑ r ∈ Finset.univ.filter (fun r : Fin n₂ ↦ ¬ n₂ - n₁ ≤ r.val), ∑ c : Fin n₂,
            if i.val + (n₂ - n₁) ≤ r.val ∧ c.val < j.val then
              (if σA r = c then 1 else 0) else 0) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun c _ ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        have hnot : ¬ (i.val + (n₂ - n₁) ≤ r.val ∧ c.val < j.val) := by omega
        simp [hnot]
      rw [h0, add_zero]
    rw [hfilt]
    refine (Finset.sum_bij (fun (r : Fin n₁) _ ↦ (⟨r.val + (n₂ - n₁), by omega⟩ : Fin n₂))
      ?_ ?_ ?_ ?_).symm
    · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
    · intro r₁ _ r₂ _ h
      have hv : r₁.val + (n₂ - n₁) = r₂.val + (n₂ - n₁) := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact ⟨⟨r.val - (n₂ - n₁), by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
    · intro r _
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have h1 : i.val + (n₂ - n₁) ≤ r.val + (n₂ - n₁) ↔ i.val ≤ r.val := by omega
      have h2 : σA ⟨r.val + (n₂ - n₁), by omega⟩ = c ↔ A r = some c := hExtA r c
      simp [h1, h2]
  have hdistB : ∀ (j : Fin (n₂ + 1)) (k : Fin (n₃ + 1)),
      distMatrix (σB.permMatrix ℕ) j ⟨k.val, by omega⟩ =
        distMatrix (B.toMatrix : Matrix (Fin n₂) (Fin n₃) ℕ) j k := by
    intro j k
    simp only [distMatrix_eq_sum, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hfilt :
        (∑ c : Fin n₂,
          if j.val ≤ r.val ∧ c.val < k.val then (if σB r = c then 1 else 0) else 0) =
        ∑ c ∈ Finset.univ.filter (fun c : Fin n₂ ↦ c.val < n₃),
          if j.val ≤ r.val ∧ c.val < k.val then (if σB r = c then 1 else 0) else 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin n₂ ↦ c.val < n₃)]
      have h0 :
          (∑ c ∈ Finset.univ.filter (fun c : Fin n₂ ↦ ¬ c.val < n₃),
            if j.val ≤ r.val ∧ c.val < k.val then (if σB r = c then 1 else 0) else 0) = 0 := by
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        have hnot : ¬ (j.val ≤ r.val ∧ c.val < k.val) := by have := k.isLt; omega
        simp [hnot]
      rw [h0, add_zero]
    rw [hfilt]
    refine (Finset.sum_bij (fun (c : Fin n₃) _ ↦ (⟨c.val, by omega⟩ : Fin n₂))
      ?_ ?_ ?_ ?_).symm
    · intro c _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.isLt⟩
    · intro c₁ _ c₂ _ h; exact Fin.ext (congrArg (Fin.val (n := n₂)) h)
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      exact ⟨⟨c.val, hc⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro c _
      have h2 : σB r = ⟨c.val, by omega⟩ ↔ B r = some c := hExtB r c
      simp [h2]
  have hdistC : ∀ (i : Fin (n₁ + 1)) (k : Fin (n₃ + 1)),
      distMatrix ((permBoxdot σA σB).permMatrix ℕ)
        ⟨i.val + (n₂ - n₁), by omega⟩ ⟨k.val, by omega⟩ =
      distMatrix ((boxdot A B).toMatrix : Matrix (Fin n₁) (Fin n₃) ℕ) i k := by
    intro i k
    rw [distMatrix_permBoxdot, distMatrix_boxdot]
    simp only [minPlusProd_eq_inf']
    refine Finset.inf'_congr Finset.univ_nonempty rfl fun j _ ↦ ?_
    rw [hdistA i j, hdistB j k]
  intro i k
  let i' : Fin n₂ := ⟨i.val + (n₂ - n₁), by omega⟩
  let k' : Fin n₂ := ⟨k.val, by omega⟩
  have hcd1 := distMatrix_crossDiff ((permBoxdot σA σB).permMatrix ℕ) i' k'
  have hcd2 := distMatrix_crossDiff ((boxdot A B).toMatrix : Matrix (Fin n₁) (Fin n₃) ℕ) i k
  have hi1 : i'.castSucc = ⟨i.castSucc.val + (n₂ - n₁), by omega⟩ := Fin.ext rfl
  have hi2 : i'.succ = ⟨i.succ.val + (n₂ - n₁), by omega⟩ := Fin.ext (by simp [i']; omega)
  have hk1 : k'.castSucc = ⟨k.castSucc.val, by omega⟩ := Fin.ext rfl
  have hk2 : k'.succ = ⟨k.succ.val, by omega⟩ := Fin.ext rfl
  rw [hi1, hi2, hk1, hk2, hdistC, hdistC, hdistC, hdistC] at hcd1
  have hentEq :
      ((permBoxdot σA σB).permMatrix ℕ) i' k' =
        ((boxdot A B).toMatrix : Matrix (Fin n₁) (Fin n₃) ℕ) i k := by omega
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq] at hentEq
  constructor
  · intro h
    simp only [i', k', h, ↓reduceIte] at hentEq
    by_contra hne
    simp [hne] at hentEq
  · intro h
    simp only [h, ↓reduceIte] at hentEq
    by_contra hne
    simp [i', k', hne] at hentEq

/-- **Order-Preserving Row/Column Compaction for `boxdot`** (used in Section 3.1 and Section 4.1):
if `rowEmb : Fin m' ↪o Fin m` lists all rows where `A : Fin m ≃. Fin p` is defined, and
`colEmb : Fin n' ↪o Fin n` lists all columns where `B : Fin p ≃. Fin n` is defined, and `A'`, `B'`
are the compacted sub-permutation matrices, then `boxdot A B` has entry `(i, k)` equal to `1` iff
`i = rowEmb i'`, `k = colEmb k'`, and `boxdot A' B' i' = some k'`. -/
theorem boxdot_compact {m' m p n' n : ℕ}
    (rowEmb : Fin m' ↪o Fin m) (colEmb : Fin n' ↪o Fin n)
    (A : Fin m ≃. Fin p) (B : Fin p ≃. Fin n)
    (A' : Fin m' ≃. Fin p) (B' : Fin p ≃. Fin n')
    (hA_zero : ∀ r : Fin m, r ∉ Set.range rowEmb → A r = none)
    (hA_emb : ∀ (r' : Fin m') (j : Fin p), A (rowEmb r') = some j ↔ A' r' = some j)
    (hB_zero : ∀ c : Fin n, c ∉ Set.range colEmb → B.symm c = none)
    (hB_emb : ∀ (j : Fin p) (c' : Fin n'), B j = some (colEmb c') ↔ B' j = some c') :
    ∀ (r : Fin m) (c : Fin n),
      boxdot A B r = some c ↔
        ∃ (r' : Fin m') (c' : Fin n'),
          rowEmb r' = r ∧ colEmb c' = c ∧ boxdot A' B' r' = some c' := by
  let rowRk : Fin (m + 1) → Fin (m' + 1) := fun i ↦
    ⟨(Finset.univ.filter fun r' : Fin m' ↦ (rowEmb r').val < i.val).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩
  let colRk : Fin (n + 1) → Fin (n' + 1) := fun k ↦
    ⟨(Finset.univ.filter fun c' : Fin n' ↦ (colEmb c').val < k.val).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩
  have hrowRk_iff : ∀ (i : Fin (m + 1)) (r' : Fin m'),
      (rowRk i).val ≤ r'.val ↔ i.val ≤ (rowEmb r').val := by
    intro i r'
    have h := card_filter_emb_lt_iff rowEmb i r'
    change (Finset.univ.filter fun x : Fin m' ↦ (rowEmb x).val < i.val).card ≤ r'.val ↔ _
    omega
  have hcolRk_iff : ∀ (k : Fin (n + 1)) (c' : Fin n'),
      c'.val < (colRk k).val ↔ (colEmb c').val < k.val :=
    fun k c' ↦ card_filter_emb_lt_iff colEmb k c'
  have hdistA : ∀ (i : Fin (m + 1)) (j : Fin (p + 1)),
      distMatrix (A.toMatrix : Matrix (Fin m) (Fin p) ℕ) i j =
        distMatrix (A'.toMatrix : Matrix (Fin m') (Fin p) ℕ) (rowRk i) j := by
    intro i j
    simp only [distMatrix_eq_sum, PEquiv.toMatrix_apply, Option.mem_def]
    have hfilt :
        (∑ r : Fin m, ∑ c : Fin p,
          if i.val ≤ r.val ∧ c.val < j.val then (if A r = some c then 1 else 0) else 0) =
        ∑ r ∈ Finset.univ.image rowEmb, ∑ c : Fin p,
          if i.val ≤ r.val ∧ c.val < j.val then (if A r = some c then 1 else 0) else 0 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_).symm
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hnot : r ∉ Set.range rowEmb := by
        rintro ⟨r', rfl⟩
        exact hr (Finset.mem_image_of_mem _ (Finset.mem_univ r'))
      simp [hA_zero r hnot]
    rw [hfilt, Finset.sum_image (fun a _ b _ h ↦ rowEmb.injective h)]
    refine Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    simp [hrowRk_iff, hA_emb]
  have hdistB : ∀ (j : Fin (p + 1)) (k : Fin (n + 1)),
      distMatrix (B.toMatrix : Matrix (Fin p) (Fin n) ℕ) j k =
        distMatrix (B'.toMatrix : Matrix (Fin p) (Fin n') ℕ) j (colRk k) := by
    intro j k
    simp only [distMatrix_eq_sum, PEquiv.toMatrix_apply, Option.mem_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hfilt :
        (∑ c : Fin n,
          if j.val ≤ r.val ∧ c.val < k.val then (if B r = some c then 1 else 0) else 0) =
        ∑ c ∈ Finset.univ.image colEmb,
          if j.val ≤ r.val ∧ c.val < k.val then (if B r = some c then 1 else 0) else 0 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_).symm
      have hnot : c ∉ Set.range colEmb := by
        rintro ⟨c', rfl⟩
        exact hc (Finset.mem_image_of_mem _ (Finset.mem_univ c'))
      have hBnone : B r ≠ some c := by
        intro heq
        have hsym := B.eq_some_iff.mpr heq
        rw [hB_zero c hnot] at hsym
        simp at hsym
      simp [hBnone]
    rw [hfilt, Finset.sum_image (fun a _ b _ h ↦ colEmb.injective h)]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    simp [hcolRk_iff, hB_emb]
  have hfindR : ∀ (r : Fin m) (r' : Fin m'),
      Fin.find? (fun x : Fin m' ↦ decide (rowEmb x = r)) = some r' ↔ rowEmb r' = r := by
    intro r r'
    rw [fin_find?_eq_some_iff_of_unique _ (fun x y hx hy ↦
      rowEmb.injective ((of_decide_eq_true hx).trans (of_decide_eq_true hy).symm)),
      decide_eq_true_eq]
  have hfindC : ∀ (c : Fin n) (c' : Fin n'),
      Fin.find? (fun x : Fin n' ↦ decide (colEmb x = c)) = some c' ↔ colEmb c' = c := by
    intro c c'
    rw [fin_find?_eq_some_iff_of_unique _ (fun x y hx hy ↦
      colEmb.injective ((of_decide_eq_true hx).trans (of_decide_eq_true hy).symm)),
      decide_eq_true_eq]
  let lifted : Fin m ≃. Fin n :=
    { toFun := fun r ↦
        (Fin.find? fun r' : Fin m' ↦ decide (rowEmb r' = r)).bind fun r' ↦
          (boxdot A' B' r').map colEmb
      invFun := fun c ↦
        (Fin.find? fun c' : Fin n' ↦ decide (colEmb c' = c)).bind fun c' ↦
          ((boxdot A' B').symm c').map rowEmb
      inv := fun r c ↦ by
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, hfindR, hfindC]
        constructor
        · rintro ⟨c', hc', r', hr', hrEq⟩
          exact ⟨r', hrEq, c', (boxdot A' B').eq_some_iff.mp hr', hc'⟩
        · rintro ⟨r', hr', c', hc', hcEq⟩
          exact ⟨c', hcEq, r', (boxdot A' B').eq_some_iff.mpr hc', hr'⟩ }
  have hlifted_iff : ∀ r c, lifted r = some c ↔
      ∃ r' c', rowEmb r' = r ∧ colEmb c' = c ∧ boxdot A' B' r' = some c' := by
    intro r c
    simp only [lifted, PEquiv.coe_mk_apply, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      hfindR]
    constructor
    · rintro ⟨r', hr', c', hc', hcEq⟩; exact ⟨r', c', hr', hcEq, hc'⟩
    · rintro ⟨r', c', hr', hc', hbd⟩; exact ⟨r', hr', c', hbd, hc'⟩
  have hlifted_eq : lifted = boxdot A B := by
    apply eq_boxdot_of_distMatrix
    funext i k
    have hdistL : distMatrix (lifted.toMatrix : Matrix (Fin m) (Fin n) ℕ) i k =
        distMatrix ((boxdot A' B').toMatrix : Matrix (Fin m') (Fin n') ℕ) (rowRk i) (colRk k) := by
      simp only [distMatrix_eq_sum, PEquiv.toMatrix_apply, Option.mem_def]
      have hfiltR :
          (∑ r : Fin m, ∑ c : Fin n,
            if i.val ≤ r.val ∧ c.val < k.val then
              (if lifted r = some c then 1 else 0) else 0) =
          ∑ r ∈ Finset.univ.image rowEmb, ∑ c : Fin n,
            if i.val ≤ r.val ∧ c.val < k.val then
              (if lifted r = some c then 1 else 0) else 0 := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_).symm
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        have hne : lifted r ≠ some c := by
          intro h
          rcases (hlifted_iff r c).mp h with ⟨r', _, hr', _, _⟩
          exact hr (hr' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r'))
        simp [hne]
      rw [hfiltR, Finset.sum_image (fun a _ b _ h ↦ rowEmb.injective h)]
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      have hfiltC :
          (∑ c : Fin n,
            if i.val ≤ (rowEmb r').val ∧ c.val < k.val then
              (if lifted (rowEmb r') = some c then 1 else 0) else 0) =
          ∑ c ∈ Finset.univ.image colEmb,
            if i.val ≤ (rowEmb r').val ∧ c.val < k.val then
              (if lifted (rowEmb r') = some c then 1 else 0) else 0 := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_).symm
        have hne : lifted (rowEmb r') ≠ some c := by
          intro h
          rcases (hlifted_iff _ c).mp h with ⟨_, c', _, hc', _⟩
          exact hc (hc' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ c'))
        simp [hne]
      rw [hfiltC, Finset.sum_image (fun a _ b _ h ↦ colEmb.injective h)]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      have hl : lifted (rowEmb r') = some (colEmb c') ↔ boxdot A' B' r' = some c' := by
        rw [hlifted_iff]
        constructor
        · rintro ⟨r'', c'', hr'', hc'', hbd⟩
          rw [rowEmb.injective hr'', colEmb.injective hc''] at hbd
          exact hbd
        · intro hbd; exact ⟨r', c', rfl, rfl, hbd⟩
      simp [hrowRk_iff, hcolRk_iff, hl]
    rw [hdistL, distMatrix_boxdot]
    simp only [minPlusProd_eq_inf']
    refine Finset.inf'_congr Finset.univ_nonempty rfl fun j _ ↦ ?_
    rw [hdistA i j, hdistB j k]
  intro r c
  rw [← hlifted_eq]
  exact hlifted_iff r c

/-- A sub-permutation matrix `f : Fin n ≃. Fin n` is upper-triangular iff every nonzero entry
satisfies `r ≤ c`. -/
def IsUpperTriangular {n : ℕ} (f : Fin n ≃. Fin n) : Prop :=
  ∀ r c : Fin n, f r = some c → r.val ≤ c.val

/-- Unfolding characterization of `IsUpperTriangular`. -/
theorem isUpperTriangular_iff {n : ℕ} (f : Fin n ≃. Fin n) :
    IsUpperTriangular f ↔ ∀ r c : Fin n, f r = some c → r.val ≤ c.val := Iff.rfl

/-- For an upper-triangular sub-permutation matrix, `distMatrix f i j = 0` whenever `j ≤ i`. -/
theorem distMatrix_eq_zero_of_isUpperTriangular {n : ℕ} {f : Fin n ≃. Fin n}
    (hf : IsUpperTriangular f) {i j : Fin (n + 1)} (hji : j ≤ i) :
    distMatrix (f.toMatrix : Matrix (Fin n) (Fin n) ℕ) i j = 0 := by
  simp only [distMatrix_eq_sum, PEquiv.toMatrix_apply, Option.mem_def]
  refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hcond : i.val ≤ r.val ∧ c.val < j.val
  · have hne : f r ≠ some c := by
      intro heq
      have hrc := hf r c heq
      have hji' : j.val ≤ i.val := hji
      omega
    simp [hcond, hne]
  · simp [hcond]

/-- `boxdot` preserves upper-triangularity. -/
theorem isUpperTriangular_boxdot {n : ℕ} {f g : Fin n ≃. Fin n}
    (hf : IsUpperTriangular f) (hg : IsUpperTriangular g) :
    IsUpperTriangular (boxdot f g) := by
  have hzero : ∀ i k : Fin (n + 1), k ≤ i →
      distMatrix ((boxdot f g).toMatrix : Matrix (Fin n) (Fin n) ℕ) i k = 0 := by
    intro i k hki
    rw [distMatrix_boxdot]
    have hle : minPlusProd (distMatrix (f.toMatrix : Matrix (Fin n) (Fin n) ℕ))
        (distMatrix (g.toMatrix : Matrix (Fin n) (Fin n) ℕ)) i k ≤
        distMatrix (f.toMatrix : Matrix (Fin n) (Fin n) ℕ) i k +
        distMatrix (g.toMatrix : Matrix (Fin n) (Fin n) ℕ) k k := minPlusProd_le _ _ _ _ _
    rw [distMatrix_eq_zero_of_isUpperTriangular hf hki,
      distMatrix_eq_zero_of_isUpperTriangular hg le_rfl] at hle
    exact Nat.eq_zero_of_le_zero hle
  intro r c hrc
  by_contra hgt
  push Not at hgt
  have hcd := distMatrix_crossDiff ((boxdot f g).toMatrix : Matrix (Fin n) (Fin n) ℕ) r c
  have h1 : c.succ ≤ r.castSucc := by change c.val + 1 ≤ r.val; omega
  have h2 : c.castSucc ≤ r.succ := by change c.val ≤ r.val + 1; omega
  have h3 : c.castSucc ≤ r.castSucc := by change c.val ≤ r.val; omega
  have h4 : c.succ ≤ r.succ := by change c.val + 1 ≤ r.val + 1; omega
  rw [hzero _ _ h1, hzero _ _ h2, hzero _ _ h3, hzero _ _ h4] at hcd
  have hent : ((boxdot f g).toMatrix : Matrix (Fin n) (Fin n) ℕ) r c = 1 := by
    simp [PEquiv.toMatrix_apply, hrc]
  omega

/-- **Active-Set Restriction Theorem for Upper-Triangular Sub-Permutation Matrices** (used in
Section 4.2 LIS divide-and-conquer): if `A` and `B` are upper-triangular `n × n` sub-permutation
matrices that act as the identity outside a subset enumerated by `emb : Fin m ↪o Fin n`, with
restricted `m × m` matrices `A'` and `B'`, then `boxdot A B` also acts as the identity outside
`range emb` and restricts to `boxdot A' B'` on `range emb`. -/
theorem boxdot_upperTriangular_restrict {m n : ℕ}
    (emb : Fin m ↪o Fin n)
    (A B : Fin n ≃. Fin n) (A' B' : Fin m ≃. Fin m)
    (hAu : IsUpperTriangular A) (hBu : IsUpperTriangular B)
    (hA_out : ∀ r : Fin n, r ∉ Set.range emb → A r = some r)
    (hB_out : ∀ r : Fin n, r ∉ Set.range emb → B r = some r)
    (hA_in : ∀ (r' c' : Fin m), A (emb r') = some (emb c') ↔ A' r' = some c')
    (hB_in : ∀ (r' c' : Fin m), B (emb r') = some (emb c') ↔ B' r' = some c') :
    (∀ r : Fin n, r ∉ Set.range emb → boxdot A B r = some r) ∧
    (∀ r' c' : Fin m, boxdot A B (emb r') = some (emb c') ↔ boxdot A' B' r' = some c') := by
  let rk : Fin (n + 1) → Fin (m + 1) := fun i ↦
    ⟨(Finset.univ.filter fun x : Fin m ↦ (emb x).val < i.val).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩
  have hrk_lt : ∀ (i : Fin (n + 1)) (x : Fin m),
      x.val < (rk i).val ↔ (emb x).val < i.val :=
    fun i x ↦ card_filter_emb_lt_iff emb i x
  have hrk_le : ∀ (i : Fin (n + 1)) (x : Fin m),
      (rk i).val ≤ x.val ↔ i.val ≤ (emb x).val := by
    intro i x; have := hrk_lt i x; omega
  have hrk_mono : Monotone rk := by
    intro a b hab
    change (Finset.univ.filter fun x : Fin m ↦ (emb x).val < a.val).card ≤
      (Finset.univ.filter fun x : Fin m ↦ (emb x).val < b.val).card
    refine Finset.card_le_card fun x hx ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact lt_of_lt_of_le hx hab
  let outCnt : Fin (n + 1) → Fin (n + 1) → ℕ := fun i j ↦
    (Finset.univ.filter fun r : Fin n ↦ i.val ≤ r.val ∧ r.val < j.val ∧ r ∉ Set.range emb).card
  have hdist_split : ∀ (F : Fin n ≃. Fin n) (F' : Fin m ≃. Fin m),
      (∀ r : Fin n, r ∉ Set.range emb → F r = some r) →
      (∀ r' c' : Fin m, F (emb r') = some (emb c') ↔ F' r' = some c') →
      ∀ (i j : Fin (n + 1)),
        distMatrix (F.toMatrix : Matrix (Fin n) (Fin n) ℕ) i j =
          distMatrix (F'.toMatrix : Matrix (Fin m) (Fin m) ℕ) (rk i) (rk j) + outCnt i j := by
    intro F F' hF_out hF_in i j
    simp only [distMatrix_eq_sum, PEquiv.toMatrix_apply, Option.mem_def]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin n ↦ r ∈ Set.range emb)]
    congr 1
    · have himg : Finset.univ.filter (fun r : Fin n ↦ r ∈ Set.range emb) =
          Finset.univ.image emb := by
        ext r; simp
      rw [himg, Finset.sum_image (fun a _ b _ h ↦ emb.injective h)]
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      have hfiltC :
          (∑ c : Fin n,
            if i.val ≤ (emb r').val ∧ c.val < j.val then
              (if F (emb r') = some c then 1 else 0) else 0) =
          ∑ c ∈ Finset.univ.image emb,
            if i.val ≤ (emb r').val ∧ c.val < j.val then
              (if F (emb r') = some c then 1 else 0) else 0 := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_).symm
        have hnot : c ∉ Set.range emb := by
          rintro ⟨c', rfl⟩; exact hc (Finset.mem_image_of_mem _ (Finset.mem_univ c'))
        have hne : F (emb r') ≠ some c := by
          intro hEq
          have h1 := hF_out c hnot
          have hrc := F.inj (Option.mem_def.mpr hEq) (Option.mem_def.mpr h1)
          exact hnot ⟨r', hrc⟩
        simp [hne]
      rw [hfiltC, Finset.sum_image (fun a _ b _ h ↦ emb.injective h)]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      simp [hrk_le, hrk_lt, hF_in]
    · have hrow : ∀ r ∈ Finset.univ.filter (fun r : Fin n ↦ r ∉ Set.range emb),
          (∑ c : Fin n,
            if i.val ≤ r.val ∧ c.val < j.val then (if F r = some c then 1 else 0) else 0) =
          if i.val ≤ r.val ∧ r.val < j.val then 1 else 0 := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rw [hF_out r hr]
        have : ∀ c : Fin n,
            (if i.val ≤ r.val ∧ c.val < j.val then (if some r = some c then 1 else 0) else 0) =
            if c = r then (if i.val ≤ r.val ∧ r.val < j.val then 1 else 0) else 0 := by
          intro c
          by_cases hc : c = r
          · subst hc; simp
          · simp [hc, Ne.symm hc]
        simp_rw [this]
        rw [Finset.sum_ite_eq' Finset.univ r]
        simp
      rw [Finset.sum_congr rfl hrow, Finset.sum_boole, Nat.cast_id]
      congr 1
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
  have hfind_iff : ∀ (r : Fin n) (r' : Fin m),
      Fin.find? (fun x : Fin m ↦ decide (emb x = r)) = some r' ↔ emb r' = r := by
    intro r r'
    rw [fin_find?_eq_some_iff_of_unique _ (fun x y hx hy ↦
      emb.injective ((of_decide_eq_true hx).trans (of_decide_eq_true hy).symm)),
      decide_eq_true_eq]
  let C : Fin n ≃. Fin n :=
    { toFun := fun r ↦
        match Fin.find? fun x : Fin m ↦ decide (emb x = r) with
        | some r' => (boxdot A' B' r').map emb
        | none => some r
      invFun := fun c ↦
        match Fin.find? fun x : Fin m ↦ decide (emb x = c) with
        | some c' => ((boxdot A' B').symm c').map emb
        | none => some c
      inv := fun r c ↦ by
        cases hfc : Fin.find? (fun x : Fin m ↦ decide (emb x = c)) with
        | none =>
          have hc_not : c ∉ Set.range emb := by
            rintro ⟨c', hc'⟩
            have := (hfind_iff c c').mpr hc'
            rw [hfc] at this; simp at this
          cases hfr : Fin.find? (fun x : Fin m ↦ decide (emb x = r)) with
          | none => simp [eq_comm]
          | some r' =>
            simp only [Option.some.injEq, Option.map_eq_some_iff]
            constructor
            · intro hrc; subst hrc
              exact absurd ⟨r', (hfind_iff c r').mp hfr⟩ hc_not
            · rintro ⟨c', _, hc'⟩
              exact absurd ⟨c', hc'⟩ hc_not
        | some c' =>
          have hc' : emb c' = c := (hfind_iff c c').mp hfc
          cases hfr : Fin.find? (fun x : Fin m ↦ decide (emb x = r)) with
          | none =>
            have hr_not : r ∉ Set.range emb := by
              rintro ⟨r', hr'⟩
              have := (hfind_iff r r').mpr hr'
              rw [hfr] at this; simp at this
            simp only [Option.map_eq_some_iff, Option.some.injEq]
            constructor
            · rintro ⟨r', _, hr'⟩; exact absurd ⟨r', hr'⟩ hr_not
            · intro hrc; subst hrc; exact absurd ⟨c', hc'⟩ hr_not
          | some r' =>
            have hr' : emb r' = r := (hfind_iff r r').mp hfr
            simp only [Option.map_eq_some_iff]
            constructor
            · rintro ⟨r'', hr'', heq⟩
              have hrr : r'' = r' := emb.injective (heq.trans hr'.symm)
              subst hrr
              exact ⟨c', (boxdot A' B').eq_some_iff.mp hr'', hc'⟩
            · rintro ⟨c'', hc'', heq⟩
              have hcc : c'' = c' := emb.injective (heq.trans hc'.symm)
              subst hcc
              exact ⟨r', (boxdot A' B').eq_some_iff.mpr hc'', hr'⟩ }
  have hC_out : ∀ r : Fin n, r ∉ Set.range emb → C r = some r := by
    intro r hr
    have hnone : Fin.find? (fun x : Fin m ↦ decide (emb x = r)) = none := by
      cases hf : Fin.find? (fun x : Fin m ↦ decide (emb x = r)) with
      | none => rfl
      | some r' => exact absurd ⟨r', (hfind_iff r r').mp hf⟩ hr
    simp [C, hnone]
  have hC_in : ∀ r' c' : Fin m, C (emb r') = some (emb c') ↔ boxdot A' B' r' = some c' := by
    intro r' c'
    have hsome : Fin.find? (fun x : Fin m ↦ decide (emb x = emb r')) = some r' :=
      (hfind_iff _ r').mpr rfl
    change (match Fin.find? (fun x : Fin m ↦ decide (emb x = emb r')) with
      | some x => (boxdot A' B' x).map emb
      | none => some (emb r')) = some (emb c') ↔ boxdot A' B' r' = some c'
    rw [hsome]
    simp [emb.injective.eq_iff]
  have hA'u : IsUpperTriangular A' := by
    intro r' c' hrc
    exact emb.le_iff_le.mp (hAu _ _ ((hA_in r' c').mpr hrc))
  have hB'u : IsUpperTriangular B' := by
    intro r' c' hrc
    exact emb.le_iff_le.mp (hBu _ _ ((hB_in r' c').mpr hrc))
  have hC_eq : C = boxdot A B := by
    apply eq_boxdot_of_distMatrix
    funext i k
    rw [hdist_split C (boxdot A' B') hC_out hC_in i k, distMatrix_boxdot]
    by_cases hik : i ≤ k
    · have hout_add : ∀ j : Fin (n + 1), i ≤ j → j ≤ k →
          outCnt i j + outCnt j k = outCnt i k := by
        intro j hij hjk
        simp only [outCnt]
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext r
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          have hij' : i.val ≤ j.val := hij
          have hjk' : j.val ≤ k.val := hjk
          constructor
          · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
            · exact ⟨h1, by omega, h3⟩
            · exact ⟨by omega, h2, h3⟩
          · rintro ⟨h1, h2, h3⟩
            by_cases hrj : r.val < j.val
            · exact Or.inl ⟨h1, hrj, h3⟩
            · exact Or.inr ⟨by omega, h2, h3⟩
        · rw [Finset.disjoint_left]
          intro r hr1 hr2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
          omega
      apply le_antisymm
      · rcases exists_eq_minPlusProd
          (distMatrix (A.toMatrix : Matrix (Fin n) (Fin n) ℕ))
          (distMatrix (B.toMatrix : Matrix (Fin n) (Fin n) ℕ)) i k with ⟨j, hj⟩
        rw [hj]
        have hclamp : ∃ j' : Fin (n + 1), i ≤ j' ∧ j' ≤ k ∧
            distMatrix (A.toMatrix : Matrix (Fin n) (Fin n) ℕ) i j' +
            distMatrix (B.toMatrix : Matrix (Fin n) (Fin n) ℕ) j' k ≤
            distMatrix (A.toMatrix : Matrix (Fin n) (Fin n) ℕ) i j +
            distMatrix (B.toMatrix : Matrix (Fin n) (Fin n) ℕ) j k := by
          by_cases hij : i ≤ j
          · by_cases hjk : j ≤ k
            · exact ⟨j, hij, hjk, le_rfl⟩
            · have hkj : k ≤ j := le_of_not_ge hjk
              refine ⟨k, hik, le_rfl, ?_⟩
              have hA_m := distMatrix_monotone_col (A.toMatrix : Matrix (Fin n) (Fin n) ℕ) i hkj
              have hB_z := distMatrix_eq_zero_of_isUpperTriangular hBu le_rfl (i := k)
              omega
          · have hji : j ≤ i := le_of_not_ge hij
            refine ⟨i, le_rfl, hik, ?_⟩
            have hB_a := distMatrix_antitone_row (B.toMatrix : Matrix (Fin n) (Fin n) ℕ) hji k
            have hA_z := distMatrix_eq_zero_of_isUpperTriangular hAu le_rfl (i := i)
            omega
        rcases hclamp with ⟨j', hij', hj'k, hle⟩
        calc minPlusProd (distMatrix (A'.toMatrix : Matrix (Fin m) (Fin m) ℕ))
              (distMatrix (B'.toMatrix : Matrix (Fin m) (Fin m) ℕ)) (rk i) (rk k) + outCnt i k
            ≤ (distMatrix (A'.toMatrix : Matrix (Fin m) (Fin m) ℕ) (rk i) (rk j') +
              distMatrix (B'.toMatrix : Matrix (Fin m) (Fin m) ℕ) (rk j') (rk k)) + outCnt i k :=
              Nat.add_le_add_right (minPlusProd_le _ _ _ _ _) _
          _ = (distMatrix (A'.toMatrix : Matrix (Fin m) (Fin m) ℕ) (rk i) (rk j') + outCnt i j') +
              (distMatrix (B'.toMatrix : Matrix (Fin m) (Fin m) ℕ) (rk j') (rk k) +
                outCnt j' k) := by
              rw [← hout_add j' hij' hj'k]; omega
          _ = distMatrix (A.toMatrix : Matrix (Fin n) (Fin n) ℕ) i j' +
              distMatrix (B.toMatrix : Matrix (Fin n) (Fin n) ℕ) j' k := by
              rw [hdist_split A A' hA_out hA_in i j', hdist_split B B' hB_out hB_in j' k]
          _ ≤ distMatrix (A.toMatrix : Matrix (Fin n) (Fin n) ℕ) i j +
              distMatrix (B.toMatrix : Matrix (Fin n) (Fin n) ℕ) j k := hle
      · rcases exists_eq_minPlusProd
          (distMatrix (A'.toMatrix : Matrix (Fin m) (Fin m) ℕ))
          (distMatrix (B'.toMatrix : Matrix (Fin m) (Fin m) ℕ)) (rk i) (rk k) with ⟨j', hj'⟩
        have hclamp' : ∃ t : Fin (m + 1), rk i ≤ t ∧ t ≤ rk k ∧
            distMatrix (A'.toMatrix : Matrix (Fin m) (Fin m) ℕ) (rk i) t +
            distMatrix (B'.toMatrix : Matrix (Fin m) (Fin m) ℕ) t (rk k) ≤
            distMatrix (A'.toMatrix : Matrix (Fin m) (Fin m) ℕ) (rk i) j' +
            distMatrix (B'.toMatrix : Matrix (Fin m) (Fin m) ℕ) j' (rk k) := by
          have hrkik : rk i ≤ rk k := hrk_mono hik
          by_cases h1 : rk i ≤ j'
          · by_cases h2 : j' ≤ rk k
            · exact ⟨j', h1, h2, le_rfl⟩
            · have h2' : rk k ≤ j' := le_of_not_ge h2
              refine ⟨rk k, hrkik, le_rfl, ?_⟩
              have hAm :=
                distMatrix_monotone_col (A'.toMatrix : Matrix (Fin m) (Fin m) ℕ) (rk i) h2'
              have hBz := distMatrix_eq_zero_of_isUpperTriangular hB'u le_rfl (i := rk k)
              omega
          · have h1' : j' ≤ rk i := le_of_not_ge h1
            refine ⟨rk i, le_rfl, hrkik, ?_⟩
            have hBa := distMatrix_antitone_row (B'.toMatrix : Matrix (Fin m) (Fin m) ℕ) h1' (rk k)
            have hAz := distMatrix_eq_zero_of_isUpperTriangular hA'u le_rfl (i := rk i)
            omega
        rcases hclamp' with ⟨t, hit, htk, htle⟩
        have hlift : ∃ j : Fin (n + 1), i ≤ j ∧ j ≤ k ∧ rk j = t := by
          by_cases heq : t = rk i
          · exact ⟨i, le_rfl, hik, heq.symm⟩
          · have htpos : (rk i).val < t.val := lt_of_le_of_ne hit (fun h ↦ heq (Fin.ext h.symm))
            have htm : t.val - 1 < m := by have := t.isLt; omega
            let x : Fin m := ⟨t.val - 1, htm⟩
            have hx_lt_k : x.val < (rk k).val := by
              have : t.val ≤ (rk k).val := htk
              change t.val - 1 < (rk k).val; omega
            have hx_ge_i : (rk i).val ≤ x.val := by change (rk i).val ≤ t.val - 1; omega
            let j : Fin (n + 1) := (emb x).succ
            refine ⟨j, ?_, ?_, ?_⟩
            · have : i.val ≤ (emb x).val := (hrk_le i x).mp hx_ge_i
              change i.val ≤ (emb x).val + 1; omega
            · have : (emb x).val < k.val := (hrk_lt k x).mp hx_lt_k
              change (emb x).val + 1 ≤ k.val; omega
            · apply Fin.ext
              change (Finset.univ.filter fun y : Fin m ↦ (emb y).val < (emb x).val + 1).card =
                t.val
              have hfilt : (Finset.univ.filter fun y : Fin m ↦ (emb y).val < (emb x).val + 1) =
                  Finset.univ.filter fun y : Fin m ↦ y.val ≤ x.val := by
                ext y
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · intro hy; exact emb.le_iff_le.mp (Nat.le_of_lt_succ hy)
                · intro hy; exact Nat.lt_succ_of_le (emb.monotone hy)
              rw [hfilt, card_fin_le x]
              simp only [x]
              omega
        rcases hlift with ⟨j, hij, hjk, hrkj⟩
        calc minPlusProd (distMatrix (A.toMatrix : Matrix (Fin n) (Fin n) ℕ))
              (distMatrix (B.toMatrix : Matrix (Fin n) (Fin n) ℕ)) i k
            ≤ distMatrix (A.toMatrix : Matrix (Fin n) (Fin n) ℕ) i j +
              distMatrix (B.toMatrix : Matrix (Fin n) (Fin n) ℕ) j k := minPlusProd_le _ _ _ _ _
          _ = (distMatrix (A'.toMatrix : Matrix (Fin m) (Fin m) ℕ) (rk i) t + outCnt i j) +
              (distMatrix (B'.toMatrix : Matrix (Fin m) (Fin m) ℕ) t (rk k) + outCnt j k) := by
              rw [hdist_split A A' hA_out hA_in i j, hdist_split B B' hB_out hB_in j k, hrkj]
          _ = (distMatrix (A'.toMatrix : Matrix (Fin m) (Fin m) ℕ) (rk i) t +
              distMatrix (B'.toMatrix : Matrix (Fin m) (Fin m) ℕ) t (rk k)) + outCnt i k := by
              rw [← hout_add j hij hjk]; omega
          _ ≤ minPlusProd (distMatrix (A'.toMatrix : Matrix (Fin m) (Fin m) ℕ))
              (distMatrix (B'.toMatrix : Matrix (Fin m) (Fin m) ℕ)) (rk i) (rk k) + outCnt i k := by
              rw [hj']; exact Nat.add_le_add_right htle _
    · have hki : k ≤ i := le_of_not_ge hik
      have hC'u : IsUpperTriangular (boxdot A' B') := isUpperTriangular_boxdot hA'u hB'u
      have h1 : minPlusProd (distMatrix (A'.toMatrix : Matrix (Fin m) (Fin m) ℕ))
          (distMatrix (B'.toMatrix : Matrix (Fin m) (Fin m) ℕ)) (rk i) (rk k) = 0 := by
        rw [← distMatrix_boxdot]
        exact distMatrix_eq_zero_of_isUpperTriangular hC'u (hrk_mono hki)
      have h2 : outCnt i k = 0 := by
        simp only [outCnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r _; have : k.val ≤ i.val := hki; omega
      have h3 : minPlusProd (distMatrix (A.toMatrix : Matrix (Fin n) (Fin n) ℕ))
          (distMatrix (B.toMatrix : Matrix (Fin n) (Fin n) ℕ)) i k = 0 := by
        rw [← distMatrix_boxdot]
        exact distMatrix_eq_zero_of_isUpperTriangular (isUpperTriangular_boxdot hAu hBu) hki
      rw [h1, h2, h3]
  rw [← hC_eq]
  exact ⟨hC_out, hC_in⟩

end Papers.arxiv_2404_13486
