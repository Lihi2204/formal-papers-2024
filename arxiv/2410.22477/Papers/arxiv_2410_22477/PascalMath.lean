module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Alexandr Andoni, Hengjie Zhang,
   "Faster Algorithms for Average-Case Orthogonal Vectors and Closest Pair Problems",
   arXiv:2410.22477, https://arxiv.org/abs/2410.22477. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22477.PolynomialExpansion
public import Papers.arxiv_2410_22477.WordRAMBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flat Vector-Pair Encoding and Pascal-Ordered Monomial Matrix Factorization

This module provides the flat Word-RAM input/output encodings (`vecPairInput`, `decodeOVOutput`,
`decodeCPOutput`) and the Pascal-ordered multilinear monomial factorization (`pascalList`,
`pascalLeftMat`, `pascalRightMat`) shared by the average-case OV (Theorem 1.3) and Closest Pair
(Theorem 1.5) Word-RAM algorithms.

## Main definitions

* `vecPairInput`: flat Word-RAM encoding `[n, d] ++ X_bits ++ Y_bits` of length `2 + 2 * n * d`.
* `decodeOVOutput`, `decodeCPOutput`: halt-word decoders for OV and CP.
* `pascalList`, `pascalPrefixLen`, `pascalTotalLen`, `pascalConcat`, `pascalWeightedConcat`:
  Pascal-recurrence ordering of degree-`≤ q` multilinear monomials.
* `pascalLeftMat`, `pascalRightMat`: thin `(N × M_tot)` and `(M_tot × N)` integer matrices.

## Main results

* `vecPairInput_length`, `vecPairInput_inputFits`, `vecPairInput_mem`: exact layout and memory
  readback for `Memory.State.init (vecPairInput X Y)`.
* `pascalList_zipWith_mul_sum`: dot product of `pascalList k u t` and `pascalList k v t` equals
  `C(⟨u, v⟩, t)`.
* `pascalLeftMat_mul_pascalRightMat`, `pascalLeftMat_mul_ov`, `pascalLeftMat_mul_cp`: exact
  polynomial group-sum matrix factorizations.
* `abs_pascalLeftMat_le`, `abs_pascalRightMat_le`: explicit entry magnitude bounds.
-/

public section

namespace Papers.arxiv_2410_22477

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped BigOperators

/-! ### 1. Flat Word-RAM Input and Output Encodings -/

/-- Canonical flat Word-RAM input encoding `[n, d] ++ X_bits ++ Y_bits` for two sets
`X, Y : Fin n → Fin d → Bool` of `n` vectors in `{0, 1}^d`. -/
def vecPairInput {n d : ℕ} (X Y : Fin n → Fin d → Bool) : List ℕ :=
  [n, d] ++
    ((List.finRange n).flatMap fun i =>
      (List.finRange d).map fun k => if X i k then 1 else 0) ++
    ((List.finRange n).flatMap fun j =>
      (List.finRange d).map fun k => if Y j k then 1 else 0)

private theorem flatMap_finRange_len {n L : ℕ} (f : Fin n → List ℕ)
    (hL : ∀ i, (f i).length = L) :
    ((List.finRange n).flatMap f).length = n * L := by
  rw [List.length_flatMap]
  have hmap : (List.finRange n).map (fun i => (f i).length) = List.replicate n L := by
    apply List.ext_getElem (by simp)
    intro idx _ _
    simp [hL]
  rw [hmap, List.sum_replicate, smul_eq_mul]

private theorem flatMap_finRange_get {n L : ℕ} (f : Fin n → List ℕ)
    (hL : ∀ i, (f i).length = L) (i : Fin n) (k : ℕ) (hk : k < L) :
    ((List.finRange n).flatMap f)[i.val * L + k]'(by
      rw [flatMap_finRange_len f hL]
      have h1 := Nat.mul_le_mul_right L i.isLt
      rw [Nat.add_one_mul] at h1; omega) = (f i)[k]'(by rw [hL]; exact hk) := by
  have hlen : ∀ l : List (Fin n), (l.flatMap f).length = l.length * L := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons, List.length_append, hL a, ih, List.length_cons,
        Nat.add_one_mul, Nat.add_comm]
  have hgen : ∀ (l : List (Fin n)) (idx : ℕ) (hidx : idx < l.length) (k : ℕ) (hk : k < L),
      (l.flatMap f)[idx * L + k]'(by
        rw [hlen l]
        have h1 := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hidx)
        rw [Nat.add_one_mul] at h1; omega) =
      (f (l[idx]'hidx))[k]'(by rw [hL]; exact hk) := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons a t ih =>
      intro idx hidx k hk
      cases idx with
      | zero =>
        simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hL]; exact hk)]
      | succ m =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hL, Nat.succ_mul]; omega)]
        have hsub : (m + 1) * L + k - (f a).length = m * L + k := by
          rw [hL, Nat.succ_mul]; omega
        simp only [hsub]
        exact ih m (by simpa using hidx) k hk
  simpa using hgen (List.finRange n) i.val (by simp) k hk

/-- Exact length of `vecPairInput X Y`. -/
theorem vecPairInput_length {n d : ℕ} (X Y : Fin n → Fin d → Bool) :
    (vecPairInput X Y).length = 2 + 2 * (n * d) := by
  unfold vecPairInput
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [flatMap_finRange_len (L := d) _ (fun _ => by simp),
    flatMap_finRange_len (L := d) _ (fun _ => by simp)]
  omega

/-- Header words `n` and `d` at indices `0` and `1` of `vecPairInput X Y`. -/
theorem vecPairInput_header {n d : ℕ} (X Y : Fin n → Fin d → Bool) :
    (vecPairInput X Y).getD 0 0 = n ∧ (vecPairInput X Y).getD 1 0 = d := by
  unfold vecPairInput
  simp [List.getD]

/-- `InputFits w (vecPairInput X Y)` holds once `2 + 2 * (n * d) + n + d + 2` fits in `w` bits. -/
theorem vecPairInput_inputFits {w n d : ℕ} (X Y : Fin n → Fin d → Bool)
    (hfit : Fits w (2 + 2 * (n * d) + n + d + 2)) :
    InputFits w (vecPairInput X Y) := by
  refine ⟨by rw [vecPairInput_length]; exact hfit.of_le (by omega), fun x hx => ?_⟩
  unfold vecPairInput at hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
    List.mem_map, List.mem_finRange, true_and] at hx
  rcases hx with ((rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
  · exact hfit.of_le (by omega)
  · exact hfit.of_le (by omega)
  · split_ifs <;> exact hfit.of_le (by omega)
  · split_ifs <;> exact hfit.of_le (by omega)

private theorem mem_init_at {words : List ℕ} {idx : ℕ} (h : idx < words.length) :
    (Memory.State.init words).mem (idx + 1) = words[idx]'h := by
  change (Data.init (r := 0) words).mem (idx + 1) = _
  rw [Data.init_mem_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- Exact memory readback of `X` and `Y` in `Memory.State.init (vecPairInput X Y)`:
`mem 1 = n`, `mem 2 = d`, `mem (3 + i*d + k) = X i k`, `mem (3 + n*d + j*d + k) = Y j k`. -/
theorem vecPairInput_mem {n d : ℕ} (X Y : Fin n → Fin d → Bool) :
    let s₀ := Memory.State.init (vecPairInput X Y)
    s₀.frontier = 3 + 2 * (n * d) ∧
    s₀.mem 1 = n ∧ s₀.mem 2 = d ∧
    (∀ (i : Fin n) (k : Fin d), s₀.mem (3 + i.val * d + k.val) = if X i k then 1 else 0) ∧
    (∀ (j : Fin n) (k : Fin d),
      s₀.mem (3 + n * d + j.val * d + k.val) = if Y j k then 1 else 0) := by
  dsimp only
  have hlen : (vecPairInput X Y).length = 2 + 2 * (n * d) := vecPairInput_length X Y
  have hlenX : ((List.finRange n).flatMap fun a =>
      (List.finRange d).map fun b => if X a b then 1 else 0).length = n * d :=
    flatMap_finRange_len (L := d) _ (fun _ => by simp)
  refine ⟨by simp [Memory.State.init, hlen]; omega, ?_, ?_, ?_, ?_⟩
  · have h := mem_init_at (words := vecPairInput X Y) (idx := 0) (by omega)
    simpa [vecPairInput] using h
  · have h := mem_init_at (words := vecPairInput X Y) (idx := 1) (by omega)
    simpa [vecPairInput] using h
  · intro i k
    have hmul : (i.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d i.isLt
    rw [Nat.add_one_mul] at hmul
    have hidx : 3 + i.val * d + k.val = (2 + i.val * d + k.val) + 1 := by omega
    rw [hidx, mem_init_at (by omega)]
    unfold vecPairInput
    rw [List.getElem_append_left (by simp [hlenX]; omega)]
    rw [List.getElem_append_right (by simp; omega)]
    have hsub : 2 + i.val * d + k.val - ([n, d] : List ℕ).length = i.val * d + k.val := by
      simp; omega
    simp only [hsub]
    have hget := flatMap_finRange_get (L := d)
      (fun a => (List.finRange d).map fun b => if X a b then 1 else 0)
      (fun _ => by simp) i k.val k.isLt
    simpa using hget
  · intro j k
    have hmul : (j.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d j.isLt
    rw [Nat.add_one_mul] at hmul
    have hidx : 3 + n * d + j.val * d + k.val = (2 + n * d + j.val * d + k.val) + 1 := by omega
    rw [hidx, mem_init_at (by omega)]
    unfold vecPairInput
    rw [List.getElem_append_right (by simp [hlenX]; omega)]
    have hsub : 2 + n * d + j.val * d + k.val -
        ([n, d] ++ (List.finRange n).flatMap fun a =>
          (List.finRange d).map fun b => if X a b then 1 else 0).length =
        j.val * d + k.val := by
      simp [hlenX]; omega
    simp only [hsub]
    have hget := flatMap_finRange_get (L := d)
      (fun a => (List.finRange d).map fun b => if Y a b then 1 else 0)
      (fun _ => by simp) j k.val k.isLt
    simpa using hget

/-- Decodes a Word-RAM halt word for OV: `0 ↦ none`, `1 + i * n + j ↦ some (i, j)`. -/
def decodeOVOutput (n w : ℕ) : Option (Fin n × Fin n) :=
  if w = 0 then none
  else if h : w - 1 < n * n then
    have hn : 0 < n := by
      by_contra h0; push Not at h0; simp [Nat.le_zero.mp h0] at h
    some (⟨(w - 1) / n, (Nat.div_lt_iff_lt_mul hn).mpr h⟩, ⟨(w - 1) % n, Nat.mod_lt _ hn⟩)
  else none

/-- Decoding `0` yields `none`. -/
@[simp]
theorem decodeOVOutput_zero (n : ℕ) : decodeOVOutput n 0 = none := by
  unfold decodeOVOutput; simp

/-- Decoding `1 + i * n + j` recovers `some (i, j)`. -/
theorem decodeOVOutput_pair {n : ℕ} (i j : Fin n) :
    decodeOVOutput n (1 + i.val * n + j.val) = some (i, j) := by
  unfold decodeOVOutput
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hlt : i.val * n + j.val < n * n := by
    have h1 : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n i.isLt
    rw [Nat.add_one_mul] at h1; omega
  have hne : 1 + i.val * n + j.val ≠ 0 := by omega
  have hsub : 1 + i.val * n + j.val - 1 = i.val * n + j.val := by omega
  simp only [hne, ↓reduceIte, hsub, hlt, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq]
  constructor
  · apply Fin.ext; dsimp only
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  · apply Fin.ext; dsimp only
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

/-- Decodes a Word-RAM halt word for CP: `i * n + j ↦ (i, j)`. -/
def decodeCPOutput {n : ℕ} (hn : 0 < n) (w : ℕ) : Fin n × Fin n :=
  if h : w < n * n then
    (⟨w / n, (Nat.div_lt_iff_lt_mul hn).mpr h⟩, ⟨w % n, Nat.mod_lt _ hn⟩)
  else (⟨0, hn⟩, ⟨0, hn⟩)

/-- Decoding `i * n + j` recovers `(i, j)`. -/
theorem decodeCPOutput_pair {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    decodeCPOutput hn (i.val * n + j.val) = (i, j) := by
  unfold decodeCPOutput
  have hlt : i.val * n + j.val < n * n := by
    have h1 : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n i.isLt
    rw [Nat.add_one_mul] at h1; omega
  simp only [hlt, ↓reduceDIte, Prod.mk.injEq]
  constructor
  · apply Fin.ext; dsimp only
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  · apply Fin.ext; dsimp only
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

/-! ### 2. Pascal-Ordered Monomial Evaluations and Matrix Factorization -/

/-- Helper lemma converting `List.getD` to `List.getElem` when in bounds. -/
theorem list_getD_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (h : i < l.length) :
    l.getD i d = l[i]'h := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- Helper lemma converting `List.getD` to the default when out of bounds. -/
theorem list_getD_of_ge {α : Type*} (l : List α) (d : α) {i : ℕ} (h : l.length ≤ i) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

/-- Pascal-ordered list of the `C(k, t)` degree-`t` multilinear monomial indicators of
`v : Fin k → Bool`, built by the Pascal recurrence on coordinates `0 .. k - 1`. -/
def pascalList : ∀ (k : ℕ), (Fin k → Bool) → ℕ → List ℕ
  | _, _, 0 => [1]
  | 0, _, _ + 1 => []
  | k + 1, v, t + 1 =>
      pascalList k (v ∘ Fin.castSucc) (t + 1) ++
        (pascalList k (v ∘ Fin.castSucc) t).map fun x => if v (Fin.last k) then x else 0

/-- Base equation `pascalList k v 0 = [1]`. -/
theorem pascalList_zero (k : ℕ) (v : Fin k → Bool) : pascalList k v 0 = [1] := by
  cases k <;> rfl

/-- Base equation `pascalList 0 v (t + 1) = []`. -/
theorem pascalList_zero_succ (v : Fin 0 → Bool) (t : ℕ) : pascalList 0 v (t + 1) = [] := by
  rfl

/-- Recurrence equation for `pascalList (k + 1) v (t + 1)`. -/
theorem pascalList_succ_succ (k : ℕ) (v : Fin (k + 1) → Bool) (t : ℕ) :
    pascalList (k + 1) v (t + 1) =
      pascalList k (v ∘ Fin.castSucc) (t + 1) ++
        (pascalList k (v ∘ Fin.castSucc) t).map fun x => if v (Fin.last k) then x else 0 := by
  rfl

/-- Exact length `(pascalList k v t).length = k.choose t`. -/
theorem pascalList_length : ∀ (k : ℕ) (v : Fin k → Bool) (t : ℕ),
    (pascalList k v t).length = k.choose t
  | k, v, 0 => by rw [pascalList_zero]; simp
  | 0, v, t + 1 => by rw [pascalList_zero_succ]; simp
  | k + 1, v, t + 1 => by
      rw [pascalList_succ_succ, List.length_append, List.length_map, pascalList_length,
        pascalList_length, Nat.choose_succ_succ, Nat.add_comm]

/-- Every entry of `pascalList k v t` is in `{0, 1}`. -/
theorem pascalList_le_one : ∀ (k : ℕ) (v : Fin k → Bool) (t : ℕ) (x : ℕ),
    x ∈ pascalList k v t → x ≤ 1
  | k, v, 0, x, hx => by rw [pascalList_zero] at hx; simp at hx; omega
  | 0, v, t + 1, _, hx => by rw [pascalList_zero_succ] at hx; simp at hx
  | k + 1, v, t + 1, x, hx => by
      rw [pascalList_succ_succ] at hx
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with h1 | ⟨y, hy, rfl⟩
      · exact pascalList_le_one k _ (t + 1) x h1
      · split_ifs
        · exact pascalList_le_one k _ t y hy
        · exact Nat.zero_le 1

/-- Every entry retrieved via `getD` from `pascalList k v t` is at most `1`. -/
theorem pascalList_getD_le_one {k : ℕ} (v : Fin k → Bool) (t idx : ℕ) :
    (pascalList k v t).getD idx 0 ≤ 1 := by
  by_cases h : idx < (pascalList k v t).length
  · rw [list_getD_of_lt _ _ h]
    exact pascalList_le_one k v t _ (List.getElem_mem h)
  · rw [list_getD_of_ge _ _ (Nat.le_of_not_lt h)]
    exact Nat.zero_le 1

private theorem list_zipWith_append {α β γ : Type*} (f : α → β → γ)
    {l₁ l₂ : List α} {r₁ r₂ : List β} (hlen : l₁.length = r₁.length) :
    List.zipWith f (l₁ ++ l₂) (r₁ ++ r₂) = List.zipWith f l₁ r₁ ++ List.zipWith f l₂ r₂ := by
  induction l₁ generalizing r₁ with
  | nil =>
    cases r₁ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a l₁ ih =>
    cases r₁ with
    | nil => simp at hlen
    | cons b r₁ =>
      simp only [List.cons_append, List.zipWith_cons_cons, List.length_cons] at hlen ⊢
      rw [ih (by omega)]

private theorem list_zipWith_mul_zero_sum (l₁ l₂ : List ℕ) :
    (List.zipWith (· * ·) (l₁.map fun _ => 0) l₂).sum = 0 ∧
    (List.zipWith (· * ·) l₁ (l₂.map fun _ => 0)).sum = 0 := by
  constructor
  · induction l₁ generalizing l₂ with
    | nil => simp
    | cons _ l₁ ih =>
      cases l₂ with
      | nil => simp
      | cons _ l₂ => simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, zero_mul,
          zero_add]; exact ih l₂
  · induction l₁ generalizing l₂ with
    | nil => simp
    | cons _ l₁ ih =>
      cases l₂ with
      | nil => simp
      | cons _ l₂ => simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, mul_zero,
          zero_add]; exact ih l₂

private theorem bitInnerProd_succ {k : ℕ} (u v : Fin (k + 1) → Bool) :
    bitInnerProd u v =
      bitInnerProd (u ∘ Fin.castSucc) (v ∘ Fin.castSucc) +
        if u (Fin.last k) && v (Fin.last k) then 1 else 0 := by
  rw [bitInnerProd_eq_sum, bitInnerProd_eq_sum]
  exact Fin.sum_univ_castSucc _

/-- **Pascal inner-product binomial identity**: the dot product of `pascalList k u t` and
`pascalList k v t` equals `C(⟨u, v⟩, t)`. -/
theorem pascalList_zipWith_mul_sum : ∀ (k : ℕ) (u v : Fin k → Bool) (t : ℕ),
    (List.zipWith (· * ·) (pascalList k u t) (pascalList k v t)).sum =
      (bitInnerProd u v).choose t
  | k, u, v, 0 => by rw [pascalList_zero, pascalList_zero]; simp
  | 0, u, v, t + 1 => by
      have h0 : bitInnerProd u v = 0 := by rw [bitInnerProd_eq_sum]; simp
      rw [pascalList_zero_succ, pascalList_zero_succ, h0]; simp
  | k + 1, u, v, t + 1 => by
      rw [pascalList_succ_succ, pascalList_succ_succ]
      have hlen : (pascalList k (u ∘ Fin.castSucc) (t + 1)).length =
          (pascalList k (v ∘ Fin.castSucc) (t + 1)).length := by
        rw [pascalList_length, pascalList_length]
      rw [list_zipWith_append (· * ·) hlen, List.sum_append,
        pascalList_zipWith_mul_sum k (u ∘ Fin.castSucc) (v ∘ Fin.castSucc) (t + 1),
        bitInnerProd_succ]
      cases hu : u (Fin.last k) <;> cases hv : v (Fin.last k)
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_self, Nat.add_zero]
        have hz := (list_zipWith_mul_zero_sum (pascalList k (u ∘ Fin.castSucc) t)
          ((pascalList k (v ∘ Fin.castSucc) t).map fun _ => 0)).1
        rw [hz, Nat.add_zero]
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Nat.add_zero]
        have hz := (list_zipWith_mul_zero_sum (pascalList k (u ∘ Fin.castSucc) t)
          (pascalList k (v ∘ Fin.castSucc) t)).1
        simpa using hz
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Nat.add_zero]
        have hz := (list_zipWith_mul_zero_sum (pascalList k (u ∘ Fin.castSucc) t)
          (pascalList k (v ∘ Fin.castSucc) t)).2
        simpa using hz
      · simp only [↓reduceIte, Bool.and_self]
        have hmap : ∀ l : List ℕ, (l.map fun x => x) = l := List.map_id
        rw [hmap, hmap,
          pascalList_zipWith_mul_sum k (u ∘ Fin.castSucc) (v ∘ Fin.castSucc) t,
          Nat.choose_succ_succ, Nat.add_comm]

/-- Sum of `pascalList` products over `Fin (D.choose t)` equals `C(⟨u, v⟩, t)`. -/
theorem pascalList_fin_sum_eq_choose {D : ℕ} (u v : Fin D → Bool) (t : ℕ) :
    ∑ idx : Fin (D.choose t),
        ((pascalList D u t).getD idx.val 0 : ℤ) * ((pascalList D v t).getD idx.val 0 : ℤ) =
      ((bitInnerProd u v).choose t : ℤ) := by
  have hlenU : (pascalList D u t).length = D.choose t := pascalList_length D u t
  have hlenV : (pascalList D v t).length = D.choose t := pascalList_length D v t
  have hnat : ∀ (l₁ l₂ : List ℕ) (m : ℕ), l₁.length = m → l₂.length = m →
      ∑ idx : Fin m, l₁.getD idx.val 0 * l₂.getD idx.val 0 =
        (List.zipWith (· * ·) l₁ l₂).sum := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ m h1 h2
      cases l₂ with
      | nil =>
        have hm : m = 0 := by simpa using h1.symm
        subst hm; simp
      | cons _ _ => simp at h1 h2; omega
    | cons a l₁ ih =>
      intro l₂ m h1 h2
      cases l₂ with
      | nil => simp at h1 h2; omega
      | cons b l₂ =>
        cases m with
        | zero => simp at h1
        | succ m =>
          simp only [List.length_cons, Nat.succ.injEq] at h1 h2
          rw [Fin.sum_univ_succ, List.zipWith_cons_cons, List.sum_cons]
          congr 1
          exact ih l₂ m h1 h2
  have h1 := hnat (pascalList D u t) (pascalList D v t) (D.choose t) hlenU hlenV
  have h2 := pascalList_zipWith_mul_sum D u v t
  exact_mod_cast h1.trans h2

/-- Prefix offset `∑_{r < t} C(D, r)` of degree-`t` monomials in `pascalConcat`. -/
def pascalPrefixLen (D t : ℕ) : ℕ :=
  ∑ r ∈ Finset.range t, D.choose r

/-- Total number of degree-`≤ q` multilinear monomials `M_tot = ∑_{t=0}^q C(D, t)`. -/
def pascalTotalLen (D q : ℕ) : ℕ :=
  pascalPrefixLen D (q + 1)

/-- Base value `pascalPrefixLen D 0 = 0`. -/
theorem pascalPrefixLen_zero (D : ℕ) : pascalPrefixLen D 0 = 0 := by
  unfold pascalPrefixLen; simp

/-- Recurrence for `pascalPrefixLen`. -/
theorem pascalPrefixLen_succ (D t : ℕ) :
    pascalPrefixLen D (t + 1) = pascalPrefixLen D t + D.choose t := by
  unfold pascalPrefixLen; exact Finset.sum_range_succ _ t

/-- Explicit sum formula for `pascalTotalLen`. -/
theorem pascalTotalLen_eq (D q : ℕ) :
    pascalTotalLen D q = ∑ t ∈ Finset.range (q + 1), D.choose t := by
  rfl

/-- `pascalTotalLen D q ≥ 1` because `C(D, 0) = 1`. -/
theorem pascalTotalLen_pos (D q : ℕ) : 1 ≤ pascalTotalLen D q := by
  rw [pascalTotalLen_eq]
  have h0 : 0 ∈ Finset.range (q + 1) := Finset.mem_range.mpr (Nat.succ_pos q)
  have h1 := Finset.single_le_sum (f := fun t => D.choose t) (fun _ _ => Nat.zero_le _) h0
  simpa using h1

/-- Monotonicity of `pascalPrefixLen D t` in `t`. -/
theorem pascalPrefixLen_le_total (D q : ℕ) {t : ℕ} (ht : t ≤ q + 1) :
    pascalPrefixLen D t ≤ pascalTotalLen D q := by
  unfold pascalTotalLen pascalPrefixLen
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht) (fun _ _ _ => Nat.zero_le _)

/-- Flat concatenation of `pascalList D v t` for `t = 0, ..., q`. -/
def pascalConcat {D : ℕ} (v : Fin D → Bool) (q : ℕ) : List ℕ :=
  (List.range (q + 1)).flatMap fun t => pascalList D v t

/-- Exact length of `pascalConcat v q`. -/
theorem pascalConcat_length {D : ℕ} (v : Fin D → Bool) (q : ℕ) :
    (pascalConcat v q).length = pascalTotalLen D q := by
  unfold pascalConcat pascalTotalLen pascalPrefixLen
  have hgen : ∀ m : ℕ,
      ((List.range m).flatMap fun t => pascalList D v t).length =
        ∑ r ∈ Finset.range m, D.choose r := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, pascalList_length, Finset.sum_range_succ]
  exact hgen (q + 1)

/-- Lookup in `pascalConcat v q` at block `t ≤ q` and offset `idx < D.choose t`. -/
theorem pascalConcat_getD_block {D : ℕ} (v : Fin D → Bool) (q : ℕ)
    {t : ℕ} (ht : t ≤ q) {idx : ℕ} (hidx : idx < D.choose t) :
    (pascalConcat v q).getD (pascalPrefixLen D t + idx) 0 = (pascalList D v t).getD idx 0 := by
  have hgen : ∀ m : ℕ, t < m →
      ((List.range m).flatMap fun r => pascalList D v r).getD (pascalPrefixLen D t + idx) 0 =
        (pascalList D v t).getD idx 0 := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro htm
      have hlen_m : ((List.range m).flatMap fun r => pascalList D v r).length =
          pascalPrefixLen D m := by
        unfold pascalPrefixLen
        clear ih htm
        induction m with
        | zero => simp
        | succ m' ih' =>
          rw [List.range_succ, List.flatMap_append, List.length_append, ih', List.flatMap_cons,
            List.flatMap_nil, List.append_nil, pascalList_length, Finset.sum_range_succ]
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      by_cases hlt : t < m
      · have hpos : pascalPrefixLen D t + idx < pascalPrefixLen D m := by
          have h1 : pascalPrefixLen D (t + 1) ≤ pascalPrefixLen D m := by
            unfold pascalPrefixLen
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlt)
              (fun _ _ _ => Nat.zero_le _)
          rw [pascalPrefixLen_succ] at h1; omega
        rw [list_getD_of_lt _ _ (by rw [List.length_append, hlen_m]; omega),
          List.getElem_append_left (by omega), ← list_getD_of_lt _ _ (by omega)]
        exact ih hlt
      · have htm_eq : t = m := by omega
        subst htm_eq
        have hlen_t : (pascalList D v t).length = D.choose t := pascalList_length D v t
        rw [list_getD_of_lt _ _ (by rw [List.length_append, hlen_m, hlen_t]; omega),
          List.getElem_append_right (by omega)]
        have hsub : pascalPrefixLen D t + idx -
            ((List.range t).flatMap fun r => pascalList D v r).length = idx := by
          rw [hlen_m]; omega
        simp only [hsub]
        rw [list_getD_of_lt _ _ (by omega)]
  exact hgen (q + 1) (Nat.lt_succ_of_le ht)

/-- Weighted concatenation of `newtonCoeff a b q t · pascalList D v t` for `t = 0, ..., q`. -/
def pascalWeightedConcat {D : ℕ} (a b : ℤ) (q : ℕ) (v : Fin D → Bool) : List ℤ :=
  (List.range (q + 1)).flatMap fun t =>
    (pascalList D v t).map fun (x : ℕ) => newtonCoeff a b q t * (x : ℤ)

/-- Exact length of `pascalWeightedConcat a b q v`. -/
theorem pascalWeightedConcat_length {D : ℕ} (a b : ℤ) (q : ℕ) (v : Fin D → Bool) :
    (pascalWeightedConcat a b q v).length = pascalTotalLen D q := by
  unfold pascalWeightedConcat pascalTotalLen pascalPrefixLen
  have hgen : ∀ m : ℕ,
      ((List.range m).flatMap fun t =>
        (pascalList D v t).map fun (x : ℕ) => newtonCoeff a b q t * (x : ℤ)).length =
        ∑ r ∈ Finset.range m, D.choose r := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.length_map, pascalList_length,
        Finset.sum_range_succ]
  exact hgen (q + 1)

/-- Lookup in `pascalWeightedConcat a b q v` at block `t ≤ q` and offset `idx < D.choose t`. -/
theorem pascalWeightedConcat_getD_block {D : ℕ} (a b : ℤ) (q : ℕ) (v : Fin D → Bool)
    {t : ℕ} (ht : t ≤ q) {idx : ℕ} (hidx : idx < D.choose t) :
    (pascalWeightedConcat a b q v).getD (pascalPrefixLen D t + idx) 0 =
      newtonCoeff a b q t * ((pascalList D v t).getD idx 0 : ℤ) := by
  have hgen : ∀ m : ℕ, t < m →
      ((List.range m).flatMap fun r =>
          (pascalList D v r).map fun (x : ℕ) => newtonCoeff a b q r * (x : ℤ)).getD
          (pascalPrefixLen D t + idx) 0 =
        newtonCoeff a b q t * ((pascalList D v t).getD idx 0 : ℤ) := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro htm
      have hlen_m : ((List.range m).flatMap fun r =>
          (pascalList D v r).map fun (x : ℕ) => newtonCoeff a b q r * (x : ℤ)).length =
          pascalPrefixLen D m := by
        unfold pascalPrefixLen
        clear ih htm
        induction m with
        | zero => simp
        | succ m' ih' =>
          rw [List.range_succ, List.flatMap_append, List.length_append, ih', List.flatMap_cons,
            List.flatMap_nil, List.append_nil, List.length_map, pascalList_length,
            Finset.sum_range_succ]
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      by_cases hlt : t < m
      · have hpos : pascalPrefixLen D t + idx < pascalPrefixLen D m := by
          have h1 : pascalPrefixLen D (t + 1) ≤ pascalPrefixLen D m := by
            unfold pascalPrefixLen
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlt)
              (fun _ _ _ => Nat.zero_le _)
          rw [pascalPrefixLen_succ] at h1; omega
        rw [list_getD_of_lt _ _ (by rw [List.length_append, hlen_m]; omega),
          List.getElem_append_left (by omega), ← list_getD_of_lt _ _ (by omega)]
        exact ih hlt
      · have htm_eq : t = m := by omega
        subst htm_eq
        have hlen_t : (pascalList D v t).length = D.choose t := pascalList_length D v t
        rw [list_getD_of_lt _ _
              (by rw [List.length_append, hlen_m, List.length_map, hlen_t]; omega),
          List.getElem_append_right (by omega)]
        have hsub : pascalPrefixLen D t + idx -
            ((List.range t).flatMap fun r =>
              (pascalList D v r).map fun (x : ℕ) => newtonCoeff a b q r * (x : ℤ)).length =
            idx := by
          rw [hlen_m]; omega
        simp only [hsub, List.getElem_map]
        rw [list_getD_of_lt _ _ (by omega)]
  exact hgen (q + 1) (Nat.lt_succ_of_le ht)

/-- Thin left matrix `U : Fin N × Fin (pascalTotalLen D q) → ℤ` accumulating `s` weighted Pascal
vectors per group. -/
def pascalLeftMat {N s D : ℕ} (a b : ℤ) (q : ℕ)
    (grp : Fin N → Fin s → Fin D → Bool) :
    Matrix (Fin N) (Fin (pascalTotalLen D q)) ℤ :=
  fun i c => ∑ l : Fin s, (pascalWeightedConcat a b q (grp i l)).getD c.val 0

/-- Thin right matrix `V : Fin (pascalTotalLen D q) × Fin N → ℤ` placing `pascalConcat (Y j) q`
in column `j`. -/
def pascalRightMat {N D : ℕ} (q : ℕ) (Y : Fin N → Fin D → Bool) :
    Matrix (Fin (pascalTotalLen D q)) (Fin N) ℤ :=
  fun c j => ((pascalConcat (Y j) q).getD c.val 0 : ℤ)

/-- Block lookup for `pascalLeftMat` at degree `t ≤ q` and offset `idx < D.choose t`. -/
theorem pascalLeftMat_block {N s D : ℕ} (a b : ℤ) (q : ℕ)
    (grp : Fin N → Fin s → Fin D → Bool) (i : Fin N)
    {t : ℕ} (ht : t ≤ q) {idx : ℕ} (hidx : idx < D.choose t)
    (hc : pascalPrefixLen D t + idx < pascalTotalLen D q) :
    pascalLeftMat a b q grp i ⟨pascalPrefixLen D t + idx, hc⟩ =
      newtonCoeff a b q t *
        ((∑ l : Fin s, (pascalList D (grp i l) t).getD idx 0 : ℕ) : ℤ) := by
  unfold pascalLeftMat
  simp_rw [pascalWeightedConcat_getD_block a b q _ ht hidx, ← Finset.mul_sum, Nat.cast_sum]

/-- Block lookup for `pascalRightMat` at degree `t ≤ q` and offset `idx < D.choose t`. -/
theorem pascalRightMat_block {N D : ℕ} (q : ℕ) (Y : Fin N → Fin D → Bool) (j : Fin N)
    {t : ℕ} (ht : t ≤ q) {idx : ℕ} (hidx : idx < D.choose t)
    (hc : pascalPrefixLen D t + idx < pascalTotalLen D q) :
    pascalRightMat q Y ⟨pascalPrefixLen D t + idx, hc⟩ j =
      ((pascalList D (Y j) t).getD idx 0 : ℤ) := by
  unfold pascalRightMat
  rw [pascalConcat_getD_block _ q ht hidx]

private theorem sum_range_pascalPrefix {D : ℕ} (m : ℕ) (f : ℕ → ℤ) :
    ∑ c ∈ Finset.range (pascalPrefixLen D m), f c =
      ∑ t ∈ Finset.range m, ∑ idx ∈ Finset.range (D.choose t), f (pascalPrefixLen D t + idx) := by
  induction m with
  | zero => simp [pascalPrefixLen]
  | succ m ih =>
    rw [pascalPrefixLen_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- **Exact Pascal matrix-product identity**: `(pascalLeftMat a b q grp * pascalRightMat q Y) i j`
equals `∑ l : Fin s, (a * ⟨grp i l, Y j⟩ - b) ^ q`. -/
theorem pascalLeftMat_mul_pascalRightMat {N s D : ℕ} (a b : ℤ) (q : ℕ)
    (grp : Fin N → Fin s → Fin D → Bool) (Y : Fin N → Fin D → Bool) (i j : Fin N) :
    (pascalLeftMat a b q grp * pascalRightMat q Y) i j =
      ∑ l : Fin s, (a * (bitInnerProd (grp i l) (Y j) : ℤ) - b) ^ q := by
  rw [Matrix.mul_apply]
  have hfin : ∑ c : Fin (pascalTotalLen D q),
        pascalLeftMat a b q grp i c * pascalRightMat q Y c j =
      ∑ c ∈ Finset.range (pascalTotalLen D q),
        (∑ l : Fin s, (pascalWeightedConcat a b q (grp i l)).getD c 0) *
          ((pascalConcat (Y j) q).getD c 0 : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  rw [hfin]
  unfold pascalTotalLen
  rw [sum_range_pascalPrefix (q + 1)]
  have hblock : ∀ t ∈ Finset.range (q + 1),
      ∑ idx ∈ Finset.range (D.choose t),
        (∑ l : Fin s,
            (pascalWeightedConcat a b q (grp i l)).getD (pascalPrefixLen D t + idx) 0) *
          ((pascalConcat (Y j) q).getD (pascalPrefixLen D t + idx) 0 : ℤ) =
      ∑ l : Fin s, newtonCoeff a b q t * (((bitInnerProd (grp i l) (Y j)).choose t : ℕ) : ℤ) := by
    intro t ht
    have htq : t ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hpt : ∀ idx ∈ Finset.range (D.choose t),
        (∑ l : Fin s,
            (pascalWeightedConcat a b q (grp i l)).getD (pascalPrefixLen D t + idx) 0) *
          ((pascalConcat (Y j) q).getD (pascalPrefixLen D t + idx) 0 : ℤ) =
        ∑ l : Fin s, newtonCoeff a b q t *
          (((pascalList D (grp i l) t).getD idx 0 : ℤ) *
            ((pascalList D (Y j) t).getD idx 0 : ℤ)) := by
      intro idx hidx
      have hidx' : idx < D.choose t := Finset.mem_range.mp hidx
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [pascalWeightedConcat_getD_block a b q _ htq hidx',
        pascalConcat_getD_block _ q htq hidx', mul_assoc]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range, pascalList_fin_sum_eq_choose]
  rw [Finset.sum_congr rfl hblock, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => sum_newtonCoeff_mul_choose a b q _

/-- Exact OV specialization of `pascalLeftMat_mul_pascalRightMat`. -/
theorem pascalLeftMat_mul_ov {N s d : ℕ} (r q : ℕ)
    (grp : Fin N → Fin s → Fin d → Bool) (Y : Fin N → Fin d → Bool) (i j : Fin N) :
    (pascalLeftMat 1 (r : ℤ) q grp * pascalRightMat q Y) i j = ovGroupSumInt r q (grp i) (Y j) := by
  rw [pascalLeftMat_mul_pascalRightMat, ovGroupSumInt_eq_sum]
  simp only [one_mul]

/-- Exact CP specialization of `pascalLeftMat_mul_pascalRightMat`. -/
theorem pascalLeftMat_mul_cp {N s d : ℕ} (q : ℕ)
    (grp : Fin N → Fin s → Fin d → Bool) (Y : Fin N → Fin d → Bool) (i j : Fin N) :
    (pascalLeftMat 2 (d : ℤ) q (fun a l => cpPadX (grp a l)) *
        pascalRightMat q (fun b => cpPadY (Y b))) i j =
      cpGroupSumInt q (grp i) (Y j) := by
  rw [pascalLeftMat_mul_pascalRightMat, cpGroupSumInt_eq_sum]
  refine Finset.sum_congr rfl fun l _ => by rw [bitInnerProd_cpPad]

/-- Entry magnitude bound for `pascalLeftMat`. -/
theorem abs_pascalLeftMat_le {N s D : ℕ} (a b : ℤ) (q : ℕ)
    (grp : Fin N → Fin s → Fin D → Bool) (i : Fin N) (c : Fin (pascalTotalLen D q)) :
    |pascalLeftMat a b q grp i c| ≤ (s : ℤ) * (2 * |a| * (q : ℤ) + |b|) ^ q := by
  unfold pascalLeftMat
  have hmem : ∀ v : Fin D → Bool,
      |(pascalWeightedConcat a b q v).getD c.val 0| ≤ (2 * |a| * (q : ℤ) + |b|) ^ q := by
    intro v
    have hlt : c.val < (pascalWeightedConcat a b q v).length := by
      rw [pascalWeightedConcat_length]; exact c.isLt
    rw [list_getD_of_lt _ _ hlt]
    have hmem' : (pascalWeightedConcat a b q v)[c.val]'hlt ∈ pascalWeightedConcat a b q v :=
      List.getElem_mem hlt
    generalize (pascalWeightedConcat a b q v)[c.val]'hlt = z at hmem' ⊢
    unfold pascalWeightedConcat at hmem'
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hmem'
    obtain ⟨t, _, x, hx, rfl⟩ := hmem'
    have hx1 : x ≤ 1 := pascalList_le_one D v t x hx
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg x)]
    have hxZ : (x : ℤ) ≤ 1 := by exact_mod_cast hx1
    calc |newtonCoeff a b q t| * (x : ℤ)
        ≤ |newtonCoeff a b q t| * 1 :=
          mul_le_mul_of_nonneg_left hxZ (abs_nonneg _)
      _ = |newtonCoeff a b q t| := mul_one _
      _ ≤ (2 * |a| * (q : ℤ) + |b|) ^ q := abs_newtonCoeff_le a b q t
  calc |∑ l : Fin s, (pascalWeightedConcat a b q (grp i l)).getD c.val 0|
      ≤ ∑ l : Fin s, |(pascalWeightedConcat a b q (grp i l)).getD c.val 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin s, (2 * |a| * (q : ℤ) + |b|) ^ q := Finset.sum_le_sum fun l _ => hmem _
    _ = (s : ℤ) * (2 * |a| * (q : ℤ) + |b|) ^ q := by simp

/-- Entry magnitude bound for `pascalRightMat`. -/
theorem abs_pascalRightMat_le {N D : ℕ} (q : ℕ) (Y : Fin N → Fin D → Bool)
    (c : Fin (pascalTotalLen D q)) (j : Fin N) :
    |pascalRightMat q Y c j| ≤ 1 := by
  unfold pascalRightMat
  rw [abs_of_nonneg (Int.natCast_nonneg _)]
  have hlt : c.val < (pascalConcat (Y j) q).length := by rw [pascalConcat_length]; exact c.isLt
  rw [list_getD_of_lt _ _ hlt]
  have hmem := List.getElem_mem hlt
  unfold pascalConcat at hmem
  simp only [List.mem_flatMap, List.mem_range] at hmem
  obtain ⟨t, _, hx⟩ := hmem
  exact_mod_cast pascalList_le_one D (Y j) t _ hx

/-- Helper selecting the padded target vector for `mode = 0` (raw OV), `1` (`cpPadX`), or `2`
(`cpPadY`). -/
def modeVec {d : ℕ} (mode : ℕ) (v : Fin d → Bool) :
    Fin (if mode = 0 then d else d + d) → Bool :=
  if h0 : mode = 0 then
    fun k => v ⟨k.val, by simpa [h0] using k.isLt⟩
  else if mode = 1 then
    fun k => cpPadX v ⟨k.val, by simpa [h0] using k.isLt⟩
  else
    fun k => cpPadY v ⟨k.val, by simpa [h0] using k.isLt⟩

/-- Explicit value of `modeVec 0`. -/
theorem modeVec_zero {d : ℕ} (v : Fin d → Bool) (k : Fin d) :
    modeVec 0 v k = v k := by
  unfold modeVec; simp

/-- Explicit value of `modeVec 1`. -/
theorem modeVec_one {d : ℕ} (v : Fin d → Bool) (k : Fin (d + d)) :
    modeVec 1 v k = cpPadX v k := by
  unfold modeVec; simp

/-- Explicit value of `modeVec 2`. -/
theorem modeVec_two {d : ℕ} (v : Fin d → Bool) (k : Fin (d + d)) :
    modeVec 2 v k = cpPadY v k := by
  unfold modeVec; simp

end Papers.arxiv_2410_22477
