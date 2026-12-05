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

public import Papers.arxiv_2410_22477.WordRAMBridge
public import Mathlib.Algebra.MvPolynomial.Eval
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Factorization and Phase 1 Subroutines for Fast Polynomial Evaluation

This module provides the algebraic `MvPolynomial` factorization, flat Word-RAM input encoding
`polyEvalInput`, and realized `Memory.Prog` matrix-filling subroutines (`maxCoeffProg`,
`matchMaskProg`, `fillLeftProg`, `fillRightProg`) used by `FastPolyEval.lean` to prove Lemma 2.2
(`lem:fast_rect`, Williams 2014).

## Main definitions

* `boolToIntVec`: embeds `(a, b) ∈ {0,1}^D × {0,1}^D` into `Fin D ⊕ Fin D → ℤ`.
* `MonomialSpec`, `evalMonomialSpec`, `evalMonomialSpecs`: multilinear monomial representation.
* `polyLeftMatrix`, `polyRightMatrix`: `(N × M)` and `(M × N)` factorization matrices.
* `polyEvalInput`: flat Word-RAM encoding `[N, D, M] ++ monoms ++ A_pts ++ B_pts`.
* `maxCoeffProg`, `matchMaskProg`, `fillLeftProg`, `fillRightProg`: realized Phase 1 helpers.

## Main results

* `exists_monomialSpecs_of_mvPolynomial`: every `2D`-variate integer polynomial with `≤ M`
  monomials has an exact `M`-term `MonomialSpec` representation on `{0,1}^{2D}`.
* `evalMonomialSpecs_eq_matrix_mul`: matrix-product factorization of polynomial evaluation.
* `maxCoeffProg_spec`, `matchMaskProg_spec`, `fillLeftProg_spec`, `fillRightProg_spec`: exact
  specifications and cost bounds for the realized Phase 1 subroutines.
-/

public section

namespace Papers.arxiv_2410_22477

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage
open scoped BigOperators

/-! ### Canonical `MvPolynomial` Representation & Matrix Factorization -/

/-- Embeds a Boolean vector pair `(a, b) ∈ {0,1}^D × {0,1}^D` into `Fin D ⊕ Fin D → ℤ`. -/
def boolToIntVec {dim : ℕ} (a b : Fin dim → Bool) : Fin dim ⊕ Fin dim → ℤ :=
  Sum.elim (fun k => if a k then 1 else 0) (fun k => if b k then 1 else 0)

/-- Evaluation of `boolToIntVec` on left coordinates. -/
theorem boolToIntVec_inl {dim : ℕ} (a b : Fin dim → Bool) (k : Fin dim) :
    boolToIntVec a b (Sum.inl k) = if a k then 1 else 0 := by
  unfold boolToIntVec; rfl

/-- Evaluation of `boolToIntVec` on right coordinates. -/
theorem boolToIntVec_inr {dim : ℕ} (a b : Fin dim → Bool) (k : Fin dim) :
    boolToIntVec a b (Sum.inr k) = if b k then 1 else 0 := by
  unfold boolToIntVec; rfl

/-- A sparse multilinear monomial over `{0,1}^dim × {0,1}^dim` with integer coefficient `coeff` and
indicator variable masks `xMask, yMask : Fin dim → Bool`. -/
@[ext]
structure MonomialSpec (dim : ℕ) where
  /-- Integer coefficient of the monomial. -/ coeff : ℤ
  /-- Left-half variable indicator mask. -/ xMask : Fin dim → Bool
  /-- Right-half variable indicator mask. -/ yMask : Fin dim → Bool

/-- Evaluation of one multilinear monomial specification on `(a, b) ∈ {0,1}^dim × {0,1}^dim`. -/
def evalMonomialSpec {dim : ℕ} (ms : MonomialSpec dim) (a b : Fin dim → Bool) : ℤ :=
  if (∀ k : Fin dim, ms.xMask k = true → a k = true) ∧
      (∀ k : Fin dim, ms.yMask k = true → b k = true) then ms.coeff else 0

/-- Formula for `evalMonomialSpec`. -/
theorem evalMonomialSpec_eq {dim : ℕ} (ms : MonomialSpec dim) (a b : Fin dim → Bool) :
    evalMonomialSpec ms a b =
      if (∀ k : Fin dim, ms.xMask k = true → a k = true) ∧
        (∀ k : Fin dim, ms.yMask k = true → b k = true) then ms.coeff else 0 := by
  unfold evalMonomialSpec; rfl

/-- Evaluation of a family of `M` monomial specifications on `(a, b)`. -/
def evalMonomialSpecs {dim M : ℕ} (ms : Fin M → MonomialSpec dim) (a b : Fin dim → Bool) : ℤ :=
  ∑ t : Fin M, evalMonomialSpec (ms t) a b

/-- Formula for `evalMonomialSpecs`. -/
theorem evalMonomialSpecs_eq {dim M : ℕ} (ms : Fin M → MonomialSpec dim) (a b : Fin dim → Bool) :
    evalMonomialSpecs ms a b = ∑ t : Fin M, evalMonomialSpec (ms t) a b := by
  unfold evalMonomialSpecs; rfl

/-- Every `2 * dim`-variate integer polynomial `P : MvPolynomial (Fin dim ⊕ Fin dim) ℤ` with at most
`M` monomials and coefficient magnitudes `≤ A` admits an exact `M`-term `MonomialSpec dim`
representation on `{0,1}^dim × {0,1}^dim`. -/
theorem exists_monomialSpecs_of_mvPolynomial {dim M A : ℕ}
    (P : MvPolynomial (Fin dim ⊕ Fin dim) ℤ)
    (hcard : P.support.card ≤ M)
    (hcoeff : ∀ m, |P.coeff m| ≤ (A : ℤ)) :
    ∃ ms : Fin M → MonomialSpec dim,
      (∀ t, |(ms t).coeff| ≤ (A : ℤ)) ∧
      (∀ a b : Fin dim → Bool,
        evalMonomialSpecs ms a b = MvPolynomial.eval (boolToIntVec a b) P) := by
  classical
  let e : P.support ≃ Fin P.support.card :=
    (Fintype.equivFin P.support).trans (finCongr (Fintype.card_coe P.support))
  let emb : Fin P.support.card ↪ Fin M :=
    ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩,
      fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let toSpec : ((Fin dim ⊕ Fin dim) →₀ ℕ) → MonomialSpec dim := fun m =>
    { coeff := P.coeff m
      xMask := fun k => decide (0 < m (Sum.inl k))
      yMask := fun k => decide (0 < m (Sum.inr k)) }
  let ms : Fin M → MonomialSpec dim := fun t =>
    if ht : t.val < P.support.card then toSpec (e.symm ⟨t.val, ht⟩).1
    else ⟨0, fun _ => false, fun _ => false⟩
  refine ⟨ms, ?_, ?_⟩
  · intro t
    by_cases ht : t.val < P.support.card
    · simp only [ms, ht, ↓reduceDIte, toSpec]; exact hcoeff _
    · simp only [ms, ht, ↓reduceDIte, abs_zero]; exact Nat.cast_nonneg A
  · intro a b
    have hmonom : ∀ m : (Fin dim ⊕ Fin dim) →₀ ℕ,
        evalMonomialSpec (toSpec m) a b =
          P.coeff m * ∏ v ∈ m.support, boolToIntVec a b v ^ m v := by
      intro m
      have hprod : ∏ v ∈ m.support, boolToIntVec a b v ^ m v =
          if (∀ k : Fin dim, 0 < m (Sum.inl k) → a k = true) ∧
              (∀ k : Fin dim, 0 < m (Sum.inr k) → b k = true) then (1 : ℤ) else 0 := by
        by_cases hall : (∀ k : Fin dim, 0 < m (Sum.inl k) → a k = true) ∧
            (∀ k : Fin dim, 0 < m (Sum.inr k) → b k = true)
        · rw [ite_eq_left hall]
          refine Finset.prod_eq_one fun v hv => ?_
          have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
          cases v with
          | inl k => simp [boolToIntVec, hall.1 k hpos]
          | inr k => simp [boolToIntVec, hall.2 k hpos]
        · rw [ite_eq_right hall]
          have hex : ∃ v ∈ m.support, boolToIntVec a b v = 0 := by
            by_contra hno
            push Not at hno
            apply hall
            constructor
            · intro k hk
              have hmem : Sum.inl k ∈ m.support := Finsupp.mem_support_iff.mpr (by omega)
              have hne := hno (Sum.inl k) hmem
              cases hak : a k with
              | true => rfl
              | false => simp [boolToIntVec, hak] at hne
            · intro k hk
              have hmem : Sum.inr k ∈ m.support := Finsupp.mem_support_iff.mpr (by omega)
              have hne := hno (Sum.inr k) hmem
              cases hbk : b k with
              | true => rfl
              | false => simp [boolToIntVec, hbk] at hne
          obtain ⟨v, hv, hv0⟩ := hex
          have hpos : m v ≠ 0 := Finsupp.mem_support_iff.mp hv
          exact Finset.prod_eq_zero hv (by rw [hv0, zero_pow hpos])
      rw [hprod]
      simp only [evalMonomialSpec, toSpec, decide_eq_true_eq]
      split_ifs <;> ring
    rw [MvPolynomial.eval_eq, evalMonomialSpecs]
    have hsplit : ∑ t : Fin M, evalMonomialSpec (ms t) a b =
        ∑ t : Fin P.support.card, evalMonomialSpec (ms (emb t)) a b := by
      rw [← Finset.sum_map Finset.univ emb (fun t => evalMonomialSpec (ms t) a b)]
      refine (Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_).symm
      have hge : ¬(t.val < P.support.card) := by
        intro hlt
        apply ht
        exact Finset.mem_map.mpr ⟨⟨t.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp [ms, hge, evalMonomialSpec]
    have hmap : ∑ t : Fin P.support.card, evalMonomialSpec (ms (emb t)) a b =
        ∑ m : P.support, evalMonomialSpec (toSpec m.1) a b := by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hlt : (emb (e m)).val < P.support.card := (e m).isLt
      simp only [ms, hlt, ↓reduceDIte]
      have heq : (⟨(emb (e m)).val, hlt⟩ : Fin P.support.card) = e m := Fin.ext rfl
      rw [heq, Equiv.symm_apply_apply]
    have hfinset : ∑ m : P.support, evalMonomialSpec (toSpec m.1) a b =
        ∑ m ∈ P.support, evalMonomialSpec (toSpec m) a b :=
      Finset.sum_coe_sort P.support (fun m => evalMonomialSpec (toSpec m) a b)
    rw [hsplit, hmap, hfinset]
    exact Finset.sum_congr rfl fun m _ => hmonom m

/-- Left `(N × M)` factorization matrix: `(i, t)` holds `(ms t).coeff` if `A_pts i` satisfies the
`xMask` of monomial `t`, and `0` otherwise. -/
def polyLeftMatrix {N dim M : ℕ} (ms : Fin M → MonomialSpec dim)
    (A_pts : Fin N → Fin dim → Bool) : Matrix (Fin N) (Fin M) ℤ :=
  fun i t => if ∀ k : Fin dim, (ms t).xMask k = true → A_pts i k = true then (ms t).coeff else 0

/-- Entry formula for `polyLeftMatrix`. -/
theorem polyLeftMatrix_apply {N dim M : ℕ} (ms : Fin M → MonomialSpec dim)
    (A_pts : Fin N → Fin dim → Bool) (i : Fin N) (t : Fin M) :
    polyLeftMatrix ms A_pts i t =
      if ∀ k : Fin dim, (ms t).xMask k = true → A_pts i k = true then (ms t).coeff else 0 := by
  unfold polyLeftMatrix; rfl

/-- Right `(M × N)` factorization matrix: `(t, j)` holds `1` if `B_pts j` satisfies the `yMask` of
monomial `t`, and `0` otherwise. -/
def polyRightMatrix {N dim M : ℕ} (ms : Fin M → MonomialSpec dim)
    (B_pts : Fin N → Fin dim → Bool) : Matrix (Fin M) (Fin N) ℤ :=
  fun t j => if ∀ k : Fin dim, (ms t).yMask k = true → B_pts j k = true then 1 else 0

/-- Entry formula for `polyRightMatrix`. -/
theorem polyRightMatrix_apply {N dim M : ℕ} (ms : Fin M → MonomialSpec dim)
    (B_pts : Fin N → Fin dim → Bool) (t : Fin M) (j : Fin N) :
    polyRightMatrix ms B_pts t j =
      if ∀ k : Fin dim, (ms t).yMask k = true → B_pts j k = true then 1 else 0 := by
  unfold polyRightMatrix; rfl

/-- The `(i, j)` entry of `polyLeftMatrix ms A_pts * polyRightMatrix ms B_pts` equals
`evalMonomialSpecs ms (A_pts i) (B_pts j)`. -/
theorem evalMonomialSpecs_eq_matrix_mul {N dim M : ℕ} (ms : Fin M → MonomialSpec dim)
    (A_pts B_pts : Fin N → Fin dim → Bool) (i j : Fin N) :
    (polyLeftMatrix ms A_pts * polyRightMatrix ms B_pts) i j =
      evalMonomialSpecs ms (A_pts i) (B_pts j) := by
  simp only [Matrix.mul_apply, polyLeftMatrix, polyRightMatrix, evalMonomialSpecs, evalMonomialSpec,
    mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hx : ∀ k : Fin dim, (ms t).xMask k = true → A_pts i k = true <;>
    by_cases hy : ∀ k : Fin dim, (ms t).yMask k = true → B_pts j k = true
  · rw [ite_eq_left hy, ite_eq_left hx, ite_eq_left ⟨hx, hy⟩]
  · rw [ite_eq_right hy, ite_eq_right (fun h => hy h.2)]
  · rw [ite_eq_left hy, ite_eq_right hx, ite_eq_right (fun h => hx h.1)]
  · rw [ite_eq_right hy, ite_eq_right (fun h => hx h.1)]

/-! ### Flat Word-RAM Input Encoding & Access Lemmas -/

/-- Flat Word-RAM encoding of a batch polynomial evaluation instance:
`[N, dim, M] ++ monoms ++ A_pts ++ B_pts`, where each monomial occupies `1 + 2 * dim` words
(`[Signed.encode coeff] ++ xMask ++ yMask`) and each Boolean point occupies `dim` words (`0`/`1`).
-/
def polyEvalInput (N dim M : ℕ) (ms : Fin M → MonomialSpec dim)
    (A_pts B_pts : Fin N → Fin dim → Bool) : List ℕ :=
  [N, dim, M] ++
    ((List.finRange M).flatMap fun t =>
      [Signed.encode (ms t).coeff] ++
        (List.ofFn fun k : Fin dim => if (ms t).xMask k then 1 else 0) ++
        (List.ofFn fun k : Fin dim => if (ms t).yMask k then 1 else 0)) ++
    ((List.finRange N).flatMap fun i =>
      List.ofFn fun k : Fin dim => if A_pts i k then 1 else 0) ++
    ((List.finRange N).flatMap fun j =>
      List.ofFn fun k : Fin dim => if B_pts j k then 1 else 0)

private theorem flatMap_finRange_length {n L : ℕ} (f : Fin n → List ℕ)
    (hL : ∀ i, (f i).length = L) :
    ((List.finRange n).flatMap f).length = n * L := by
  rw [List.length_flatMap]
  have hmap : (List.finRange n).map (fun i => (f i).length) = List.replicate n L := by
    apply List.ext_getElem (by simp)
    intro idx h1 h2
    simp [hL]
  rw [hmap, List.sum_replicate, smul_eq_mul]

private theorem flatMap_finRange_getElem {n L : ℕ} (f : Fin n → List ℕ)
    (hL : ∀ i, (f i).length = L) (i : Fin n) (k : ℕ) (hk : k < L) :
    ((List.finRange n).flatMap f)[i.val * L + k]'(by
      rw [flatMap_finRange_length f hL]
      have hi : i.val + 1 ≤ n := i.isLt
      have h1 := Nat.mul_le_mul_right L hi
      rw [Nat.add_one_mul] at h1
      omega) = (f i)[k]'(by rw [hL]; exact hk) := by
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

/-- Exact length of `polyEvalInput N dim M ms A_pts B_pts`. -/
theorem polyEvalInput_length (N dim M : ℕ) (ms : Fin M → MonomialSpec dim)
    (A_pts B_pts : Fin N → Fin dim → Bool) :
    (polyEvalInput N dim M ms A_pts B_pts).length =
      3 + M * (1 + 2 * dim) + N * dim + N * dim := by
  simp only [polyEvalInput, List.length_append, List.length_cons, List.length_nil]
  rw [flatMap_finRange_length (L := 1 + 2 * dim) _ (fun _ => by simp; omega),
    flatMap_finRange_length (L := dim) _ (fun _ => by simp),
    flatMap_finRange_length (L := dim) _ (fun _ => by simp)]

/-- Every word in `polyEvalInput` fits in `W` bits once `max(N, dim, M, 2 * A + 1)` and length
fit. -/
theorem polyEvalInput_inputFits {W N dim M A : ℕ} (ms : Fin M → MonomialSpec dim)
    (A_pts B_pts : Fin N → Fin dim → Bool)
    (hcoeff : ∀ t, |(ms t).coeff| ≤ (A : ℤ))
    (hfit : Fits W ((polyEvalInput N dim M ms A_pts B_pts).length + N + dim + M + 2 * A + 4)) :
    InputFits W (polyEvalInput N dim M ms A_pts B_pts) := by
  refine ⟨hfit.of_le (by omega), fun v hv => ?_⟩
  simp only [polyEvalInput, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_finRange, true_and, List.mem_ofFn] at hv
  rcases hv with (((h1 | h2 | h3) | ⟨t, hm⟩) | ⟨i, k, rfl⟩) | ⟨j, k, rfl⟩
  · subst h1; exact hfit.of_le (by omega)
  · subst h2; exact hfit.of_le (by omega)
  · subst h3; exact hfit.of_le (by omega)
  · rcases hm with (hc | ⟨k, rfl⟩) | ⟨k, rfl⟩
    · subst hc
      have habs : (ms t).coeff.natAbs ≤ A := by
        have h := hcoeff t
        exact Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using h)
      have hle := Signed.encode_le_two_mul_add_one habs
      exact hfit.of_le (by omega)
    · split_ifs <;> exact hfit.of_le (by omega)
    · split_ifs <;> exact hfit.of_le (by omega)
  · split_ifs <;> exact hfit.of_le (by omega)
  · split_ifs <;> exact hfit.of_le (by omega)

private theorem mem_init_getElem {words : List ℕ} {idx : ℕ} (h : idx < words.length) :
    (Memory.State.init words).mem (idx + 1) = words[idx]'h := by
  change (Data.init (r := 0) words).mem (idx + 1) = _
  rw [Data.init_mem_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- Header words `getD 0/1/2` of `polyEvalInput` are `N`, `dim`, `M`. -/
theorem polyEvalInput_header (N dim M : ℕ) (ms : Fin M → MonomialSpec dim)
    (A_pts B_pts : Fin N → Fin dim → Bool) :
    (polyEvalInput N dim M ms A_pts B_pts).getD 0 0 = N ∧
    (polyEvalInput N dim M ms A_pts B_pts).getD 1 0 = dim ∧
    (polyEvalInput N dim M ms A_pts B_pts).getD 2 0 = M := by
  simp [polyEvalInput]

/-- Memory readback lemmas for `Memory.State.init (polyEvalInput N dim M ms A_pts B_pts)`. -/
theorem polyEvalInput_mem_readback (N dim M : ℕ) (ms : Fin M → MonomialSpec dim)
    (A_pts B_pts : Fin N → Fin dim → Bool) :
    let s := Memory.State.init (polyEvalInput N dim M ms A_pts B_pts)
    let stride := 1 + 2 * dim
    let aBase := 4 + M * stride
    let bBase := aBase + N * dim
    (∀ t : Fin M, s.mem (4 + t.val * stride) = Signed.encode (ms t).coeff) ∧
    (∀ (t : Fin M) (k : Fin dim),
      s.mem (4 + t.val * stride + 1 + k.val) = if (ms t).xMask k then 1 else 0) ∧
    (∀ (t : Fin M) (k : Fin dim),
      s.mem (4 + t.val * stride + 1 + dim + k.val) = if (ms t).yMask k then 1 else 0) ∧
    (∀ (i : Fin N) (k : Fin dim),
      s.mem (aBase + i.val * dim + k.val) = if A_pts i k then 1 else 0) ∧
    (∀ (j : Fin N) (k : Fin dim),
      s.mem (bBase + j.val * dim + k.val) = if B_pts j k then 1 else 0) := by
  dsimp only
  let stride := 1 + 2 * dim
  let monoms := (List.finRange M).flatMap fun t =>
    [Signed.encode (ms t).coeff] ++
      (List.ofFn fun k : Fin dim => if (ms t).xMask k then 1 else 0) ++
      (List.ofFn fun k : Fin dim => if (ms t).yMask k then 1 else 0)
  let aList := (List.finRange N).flatMap fun i =>
    List.ofFn fun k : Fin dim => if A_pts i k then 1 else 0
  let bList := (List.finRange N).flatMap fun j =>
    List.ofFn fun k : Fin dim => if B_pts j k then 1 else 0
  have hmlen : monoms.length = M * stride :=
    flatMap_finRange_length (L := stride) _ (fun _ => by simp [stride]; omega)
  have halen : aList.length = N * dim := flatMap_finRange_length (L := dim) _ (fun _ => by simp)
  have hblen : bList.length = N * dim := flatMap_finRange_length (L := dim) _ (fun _ => by simp)
  have hwords : polyEvalInput N dim M ms A_pts B_pts =
      [N, dim, M] ++ monoms ++ aList ++ bList := rfl
  have hlen : (polyEvalInput N dim M ms A_pts B_pts).length =
      3 + M * stride + N * dim + N * dim := by
    rw [hwords]
    simp only [List.length_append, List.length_cons, List.length_nil, hmlen, halen, hblen]
  have hmon_idx : ∀ (t : Fin M) (r : ℕ) (hr : r < stride),
      (Memory.State.init (polyEvalInput N dim M ms A_pts B_pts)).mem (4 + t.val * stride + r) =
        ([Signed.encode (ms t).coeff] ++
          (List.ofFn fun k : Fin dim => if (ms t).xMask k then 1 else 0) ++
          (List.ofFn fun k : Fin dim => if (ms t).yMask k then 1 else 0))[r]'(by
            simp; omega) := by
    intro t r hr
    have hlt1 : t.val * stride + r < M * stride := by
      have ht := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt t.isLt)
      rw [Nat.add_one_mul] at ht; omega
    have hlt : 3 + t.val * stride + r < (polyEvalInput N dim M ms A_pts B_pts).length := by omega
    rw [show 4 + t.val * stride + r = (3 + t.val * stride + r) + 1 by omega, mem_init_getElem hlt]
    simp only [hwords]
    rw [List.getElem_append_left (by simp [hmlen, halen]; omega),
      List.getElem_append_left (by simp [hmlen]; omega),
      List.getElem_append_right (by simp; omega)]
    have hsub : 3 + t.val * stride + r - [N, dim, M].length = t.val * stride + r := by simp; omega
    simp only [hsub]
    exact flatMap_finRange_getElem (L := stride) _ (fun _ => by simp [stride]; omega) t r hr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have h := hmon_idx t 0 (by omega)
    rw [Nat.add_zero] at h
    rw [h, List.getElem_append_left (by simp), List.getElem_append_left (by simp)]
    rfl
  · intro t k
    have h := hmon_idx t (1 + k.val) (by omega)
    rw [show 4 + t.val * stride + 1 + k.val = 4 + t.val * stride + (1 + k.val) by omega, h]
    rw [List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by simp)]
    simp
  · intro t k
    have h := hmon_idx t (1 + dim + k.val) (by omega)
    rw [show 4 + t.val * stride + 1 + dim + k.val = 4 + t.val * stride + (1 + dim + k.val) by omega,
      h]
    rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
    have hfin : (⟨1 + dim + k.val - ([Signed.encode (ms t).coeff] ++
        List.ofFn fun k : Fin dim => if (ms t).xMask k then 1 else 0).length, by
        simp; omega⟩ : Fin dim) = k := Fin.ext (by simp; omega)
    rw [hfin]
  · intro i k
    have hlt1 : i.val * dim + k.val < N * dim := by
      have hi := Nat.mul_le_mul_right dim (Nat.succ_le_of_lt i.isLt)
      rw [Nat.add_one_mul] at hi; omega
    have hlt : 3 + M * stride + i.val * dim + k.val <
        (polyEvalInput N dim M ms A_pts B_pts).length := by omega
    rw [show 4 + M * stride + i.val * dim + k.val =
        (3 + M * stride + i.val * dim + k.val) + 1 by omega, mem_init_getElem hlt]
    simp only [hwords]
    rw [List.getElem_append_left (by simp [hmlen, halen]; omega),
      List.getElem_append_right (by simp [hmlen]; omega)]
    have hsub : 3 + M * stride + i.val * dim + k.val - ([N, dim, M] ++ monoms).length =
        i.val * dim + k.val := by simp [hmlen]; omega
    simp only [hsub]
    simpa using flatMap_finRange_getElem (L := dim) (fun i => List.ofFn fun k : Fin dim =>
      if A_pts i k then 1 else 0) (fun _ => by simp) i k.val k.isLt
  · intro j k
    have hlt1 : j.val * dim + k.val < N * dim := by
      have hj := Nat.mul_le_mul_right dim (Nat.succ_le_of_lt j.isLt)
      rw [Nat.add_one_mul] at hj; omega
    have hlt : 3 + M * stride + N * dim + j.val * dim + k.val <
        (polyEvalInput N dim M ms A_pts B_pts).length := by omega
    rw [show 4 + M * stride + N * dim + j.val * dim + k.val =
        (3 + M * stride + N * dim + j.val * dim + k.val) + 1 by omega, mem_init_getElem hlt]
    simp only [hwords]
    rw [List.getElem_append_right (by simp [hmlen, halen]; omega)]
    have hsub : 3 + M * stride + N * dim + j.val * dim + k.val -
        ([N, dim, M] ++ monoms ++ aList).length = j.val * dim + k.val := by
      simp [hmlen, halen]; omega
    simp only [hsub]
    simpa using flatMap_finRange_getElem (L := dim) (fun j => List.ofFn fun k : Fin dim =>
      if B_pts j k then 1 else 0) (fun _ => by simp) j k.val k.isLt

/-! ### Realized `Memory.Prog` Subroutines for Phase 1 -/

/-! #### 1. `maxCoeffProg`: scans encoded coefficients to bound `A` -/

/-- One step scanning monomial `t`'s encoded coefficient word at `4 + t * stride`. -/
def maxCoeffStep (x : ℕ × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let stride := Prod.fst x
  let t := Prod.fst (Prod.snd x)
  let acc := Prod.snd (Prod.snd x)
  let v ← Memory.read (4 + t * stride)
  let acc' := if acc < v then v else acc
  pure (t + 1, acc')

/-- Safety predicate for `maxCoeffStep`. -/
abbrev MaxCoeffStepSafe (w : ℕ) (x : ℕ × (ℕ × ℕ)) (_ : Memory.State) : Prop :=
  let stride := Prod.fst x
  let t := Prod.fst (Prod.snd x)
  Fits w (4 + t * stride) ∧ Fits w (t + 1) ∧ Fits w 4

theorem maxCoeffStep_realizes :
    Realizes .exact maxCoeffStep
      (appendWords wordWords (appendWords wordWords wordWords))
      (appendWords wordWords wordWords)
      MaxCoeffStepSafe (fun _ _ => 0) := by
  unfold maxCoeffStep
  realize
  all_goals first
    | exact h.1
    | exact h.2.1

/-- Scan all `M` monomial coefficient encodings and return `(M, max_{t < M} mem (4 + t * stride))`.
-/
def maxCoeffProg (p : ℕ × ℕ) : Memory.Prog (ℕ × ℕ) :=
  iterate maxCoeffStep (Prod.snd p) (Prod.fst p) (0, 0)

/-- Safety predicate for `maxCoeffProg`. -/
abbrev MaxCoeffSafe (w : ℕ) (p : ℕ × ℕ) (s : Memory.State) : Prop :=
  iterationSafe maxCoeffStep MaxCoeffStepSafe w (Prod.snd p) (Prod.fst p) (0, 0) s

theorem maxCoeffProg_realizes :
    Realizes .exact maxCoeffProg (appendWords wordWords wordWords)
      (appendWords wordWords wordWords) MaxCoeffSafe (fun p _ => Prod.fst p) := by
  unfold maxCoeffProg
  realize [maxCoeffStep_realizes]
  · exact iterationSafe_imp h (fun _ => rfl) (fun _ _ hs => hs)

/-- Exact specification of `maxCoeffProg`. -/
theorem maxCoeffProg_spec {w : ℕ} (M stride U : ℕ) (s₀ : Memory.State)
    (hstr : 0 < stride)
    (hfr : 4 + M * stride ≤ s₀.frontier)
    (hU : ∀ t < M, s₀.mem (4 + t * stride) ≤ U)
    (hfit : Fits w (4 + M * stride + M + 4)) :
    MaxCoeffSafe w (M, stride) s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (maxCoeffProg (M, stride))) ∧
    memoryCost (maxCoeffProg (M, stride)) s₀ ≤ M ∧
    (Memory.spec 0).clientState s₀ (maxCoeffProg (M, stride)) = s₀ ∧
    (∀ t < M, s₀.mem (4 + t * stride) ≤ ((Memory.spec 0).clientResult s₀
      (maxCoeffProg (M, stride))).2) ∧
    ((Memory.spec 0).clientResult s₀ (maxCoeffProg (M, stride))).2 ≤ U := by
  let Inv : ℕ → ℕ × ℕ → Memory.State → Prop := fun k p s =>
    s₀ = s ∧ k = p.1 ∧ (∀ t < k, s₀.mem (4 + t * stride) ≤ p.2) ∧ p.2 ≤ U
  have hit := iterate_spec_full maxCoeffStep MaxCoeffStepSafe (fun _ _ => 0) stride 1 0 M Inv
    (fun k hk p s hinv => by
      rcases p with ⟨k', acc⟩
      rcases hinv with ⟨rfl, rfl, hmax, hleU⟩
      have hmul : (k + 1) * stride ≤ M * stride := Nat.mul_le_mul_right stride hk
      rw [Nat.add_one_mul] at hmul
      have haddr_lt : 4 + k * stride < s₀.frontier := by omega
      have hstep_eq : maxCoeffStep (stride, (k, acc)) =
          (Memory.read (4 + k * stride) >>= fun v =>
            pure (k + 1, if acc < v then v else acc)) := rfl
      refine ⟨⟨hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega),
        hfit.of_le (by omega)⟩, ?_, ?_, le_rfl, ?_⟩
      · rw [hstep_eq]
        exact validHistory_read_bind haddr_lt (validHistory_pure w _ _)
      · rw [hstep_eq, memoryCost_bind', memoryCost_read, memoryCost_pure]
      · rw [hstep_eq, StateTransitionSpec.clientResult_bind, clientResult_read, clientState_read,
          StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_bind,
          clientState_read, StateTransitionSpec.clientState_pure]
        refine ⟨rfl, rfl, fun t ht => ?_, ?_⟩
        · by_cases htk : t = k
          · subst htk; dsimp only; split_ifs <;> omega
          · have hprev := hmax t (by omega); dsimp only; split_ifs <;> omega
        · have hkU := hU k hk; dsimp only; split_ifs <;> omega)
    (0, 0) s₀ ⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), Nat.zero_le _⟩
  have hres := hit.2.2.2.2
  refine ⟨hit.1, hit.2.1, by simpa [maxCoeffProg] using hit.2.2.1, hres.1.symm, hres.2.2.1,
    hres.2.2.2⟩

/-! #### 2. `matchMaskProg`: checks `∀ k < dim, mem (maskAddr + k) = 1 → mem (vecAddr + k) = 1` -/

/-- One step checking coordinate `k` of a Boolean mask against a Boolean vector. -/
def matchMaskStep (x : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let maskAddr := Prod.fst (Prod.fst x)
  let vecAddr := Prod.snd (Prod.fst x)
  let k := Prod.fst (Prod.snd x)
  let ok := Prod.snd (Prod.snd x)
  let mk ← Memory.read (maskAddr + k)
  let vk ← Memory.read (vecAddr + k)
  let ok' := if mk = 1 then (if vk = 1 then ok else 0) else ok
  pure (k + 1, ok')

/-- Safety predicate for `matchMaskStep`. -/
abbrev MatchMaskStepSafe (w : ℕ) (x : (ℕ × ℕ) × (ℕ × ℕ)) (_ : Memory.State) : Prop :=
  let maskAddr := Prod.fst (Prod.fst x)
  let vecAddr := Prod.snd (Prod.fst x)
  let k := Prod.fst (Prod.snd x)
  Fits w (maskAddr + k) ∧ Fits w (vecAddr + k) ∧ Fits w (k + 1) ∧ Fits w 1

theorem matchMaskStep_realizes :
    Realizes .exact matchMaskStep
      (appendWords (appendWords wordWords wordWords) (appendWords wordWords wordWords))
      (appendWords wordWords wordWords)
      MatchMaskStepSafe (fun _ _ => 0) := by
  unfold matchMaskStep
  realize
  all_goals first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.2

/-- Check whether every coordinate `k < dim` with `mem (maskAddr + k) = 1` also satisfies
`mem (vecAddr + k) = 1`, returning `(dim, 1)` if so and `(dim, 0)` otherwise. -/
def matchMaskProg (p : ℕ × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  iterate matchMaskStep (Prod.snd p) (Prod.fst p) (0, 1)

/-- Safety predicate for `matchMaskProg`. -/
abbrev MatchMaskSafe (w : ℕ) (p : ℕ × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  Fits w 1 ∧ iterationSafe matchMaskStep MatchMaskStepSafe w (Prod.snd p) (Prod.fst p) (0, 1) s

theorem matchMaskProg_realizes :
    Realizes .exact matchMaskProg
      (appendWords wordWords (appendWords wordWords wordWords))
      (appendWords wordWords wordWords)
      MatchMaskSafe (fun p _ => Prod.fst p) := by
  unfold matchMaskProg
  realize [matchMaskStep_realizes]
  · exact h.1
  · exact iterationSafe_imp h.2 (fun _ => rfl) (fun _ _ hs => hs)

/-- Exact specification of `matchMaskProg`. -/
theorem matchMaskProg_spec {w : ℕ} (dim maskAddr vecAddr : ℕ) (s₀ : Memory.State)
    (hfr1 : maskAddr + dim ≤ s₀.frontier) (hfr2 : vecAddr + dim ≤ s₀.frontier)
    (hfit : Fits w (maskAddr + vecAddr + dim + 2)) :
    MatchMaskSafe w (dim, (maskAddr, vecAddr)) s₀ ∧
    (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (matchMaskProg (dim, (maskAddr, vecAddr)))) ∧
    memoryCost (matchMaskProg (dim, (maskAddr, vecAddr))) s₀ ≤ 2 * dim ∧
    (Memory.spec 0).clientState s₀ (matchMaskProg (dim, (maskAddr, vecAddr))) = s₀ ∧
    ((Memory.spec 0).clientResult s₀ (matchMaskProg (dim, (maskAddr, vecAddr)))).2 =
      if ∀ k < dim, s₀.mem (maskAddr + k) = 1 → s₀.mem (vecAddr + k) = 1 then 1 else 0 := by
  classical
  let Inv : ℕ → ℕ × ℕ → Memory.State → Prop := fun k p s =>
    s₀ = s ∧ k = p.1 ∧
    p.2 = if ∀ r < k, s₀.mem (maskAddr + r) = 1 → s₀.mem (vecAddr + r) = 1 then 1 else 0
  have hit := iterate_spec_full matchMaskStep MatchMaskStepSafe (fun _ _ => 0)
    (maskAddr, vecAddr) 2 0 dim Inv
    (fun k hk p s hinv => by
      rcases p with ⟨k', ok⟩
      rcases hinv with ⟨rfl, rfl, hok⟩
      have hstep_eq : matchMaskStep ((maskAddr, vecAddr), (k, ok)) =
          (Memory.read (maskAddr + k) >>= fun mk =>
            Memory.read (vecAddr + k) >>= fun vk =>
              pure (k + 1, if mk = 1 then (if vk = 1 then ok else 0) else ok)) := rfl
      refine ⟨⟨hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega),
        hfit.of_le (by dsimp only; omega), hfit.of_le (by omega)⟩, ?_, ?_, le_rfl, ?_⟩
      · rw [hstep_eq]
        exact validHistory_read_bind (by omega)
          (validHistory_read_bind (by omega) (validHistory_pure w _ _))
      · rw [hstep_eq, memoryCost_bind', memoryCost_read, memoryCost_bind', memoryCost_read,
          memoryCost_pure]
      · rw [hstep_eq, StateTransitionSpec.clientResult_bind, clientResult_read, clientState_read,
          StateTransitionSpec.clientResult_bind, clientResult_read, clientState_read,
          StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_bind,
          clientState_read, StateTransitionSpec.clientState_bind, clientState_read,
          StateTransitionSpec.clientState_pure]
        refine ⟨rfl, rfl, ?_⟩
        dsimp only at hok ⊢
        rw [hok]
        by_cases hprev : ∀ r < k, s₀.mem (maskAddr + r) = 1 → s₀.mem (vecAddr + r) = 1
        · by_cases hmk : s₀.mem (maskAddr + k) = 1
          · by_cases hvk : s₀.mem (vecAddr + k) = 1
            · have hall : ∀ r < k + 1, s₀.mem (maskAddr + r) = 1 → s₀.mem (vecAddr + r) = 1 :=
                fun r hr hm => if h : r = k then by subst h; exact hvk else hprev r (by omega) hm
              rw [ite_eq_left hprev, ite_eq_left hmk, ite_eq_left hvk, ite_eq_left hall]
            · have hnot : ¬∀ r < k + 1, s₀.mem (maskAddr + r) = 1 → s₀.mem (vecAddr + r) = 1 :=
                fun hall => hvk (hall k (Nat.lt_succ_self k) hmk)
              rw [ite_eq_left hmk, ite_eq_right hvk, ite_eq_right hnot]
          · have hall : ∀ r < k + 1, s₀.mem (maskAddr + r) = 1 → s₀.mem (vecAddr + r) = 1 :=
              fun r hr hm => if h : r = k then absurd (h ▸ hm) hmk else hprev r (by omega) hm
            rw [ite_eq_left hprev, ite_eq_right hmk, ite_eq_left hall]
        · have hnot : ¬∀ r < k + 1, s₀.mem (maskAddr + r) = 1 → s₀.mem (vecAddr + r) = 1 :=
            fun hall => hprev fun r hr => hall r (by omega)
          rw [ite_eq_right hprev, ite_eq_right hnot]
          split_ifs <;> rfl)
    (0, 1) s₀ ⟨rfl, rfl, by simp⟩
  have hmc : memoryCost (matchMaskProg (dim, (maskAddr, vecAddr))) s₀ ≤ 2 * dim := by
    have h1 := hit.2.2.1; rw [Nat.mul_comm] at h1; exact h1
  exact ⟨⟨hfit.of_le (by omega), hit.1⟩, hit.2.1, hmc, hit.2.2.2.2.1.symm, hit.2.2.2.2.2.2⟩

/-! #### 3. `fillLeftProg`: populates `padInnerLeft (polyLeftMatrix ms A_pts)` -/

/-- Environment for filling one row of the padded left matrix `X'`. -/
structure FillLeftRowEnv where
  /-- Half-dimension `dim`. -/ dim : ℕ
  /-- Number of active monomials `M`. -/ M : ℕ
  /-- Monomial table entry stride `2 * dim + 1`. -/ stride : ℕ
  /-- Address of the left vector `a_i`. -/ vecAddr : ℕ
  /-- Base address of row `i` in `X'`. -/ rowBase : ℕ

/-- Word encoding of `FillLeftRowEnv`. -/
word_enc_structure encFillLeftRowEnv : FillLeftRowEnv where
  dim : wordWords, M : wordWords, stride : wordWords, vecAddr : wordWords, rowBase : wordWords

/-- One inner step filling column `t` of row `i` of `X'`. -/
def fillLeftRowStep (x : FillLeftRowEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let t := Prod.snd x
  if t < env.M then
    let mAddr := 4 + t * env.stride
    let c ← Memory.read mAddr
    let res ← matchMaskProg (env.dim, (mAddr + 1, env.vecAddr))
    let val := if Prod.snd res = 1 then c else 0
    Memory.write (env.rowBase + t) val
    pure (t + 1)
  else
    Memory.write (env.rowBase + t) 0
    pure (t + 1)

/-- Safety predicate for `fillLeftRowStep`. -/
abbrev FillLeftRowStepSafe (w : ℕ) (x : FillLeftRowEnv × ℕ) (s : Memory.State) : Prop :=
  let env := Prod.fst x
  let t := Prod.snd x
  Fits w (env.rowBase + t) ∧ Fits w (t + 1) ∧
  (t < env.M →
    Fits w 4 ∧ Fits w (4 + t * env.stride + 1) ∧ Fits w 1 ∧
    MatchMaskSafe w (env.dim, (4 + t * env.stride + 1, env.vecAddr)) s)

theorem fillLeftRowStep_realizes :
    Realizes .exact fillLeftRowStep (appendWords encFillLeftRowEnv wordWords) wordWords
      FillLeftRowStepSafe (fun x _ => (Prod.fst x).dim) := by
  unfold fillLeftRowStep
  realize [matchMaskProg_realizes]
  all_goals first
    | exact h.1
    | exact h.2.1
    | (split_ifs <;> omega)
    | exact (h.2.2 ‹_›).2.1
    | exact (h.2.2 ‹_›).2.1.of_le (by omega)
    | simpa [clientState_read] using (h.2.2 ‹_›).2.2.2

/-- Environment for the outer loop of `fillLeftProg`. -/
structure FillLeftEnv where
  /-- Number of left vectors `N`. -/ N : ℕ
  /-- Half-dimension `dim`. -/ dim : ℕ
  /-- Number of active monomials `M`. -/ M : ℕ
  /-- Padded inner dimension `4 ^ m`. -/ d4 : ℕ
  /-- Monomial table entry stride `2 * dim + 1`. -/ stride : ℕ
  /-- Base address of `A` input points. -/ aBase : ℕ
  /-- Base address of the padded left matrix `X'`. -/ xBase : ℕ

/-- Word encoding of `FillLeftEnv`. -/
word_enc_structure encFillLeftEnv : FillLeftEnv where
  N : wordWords, dim : wordWords, M : wordWords, d4 : wordWords,
  stride : wordWords, aBase : wordWords, xBase : wordWords

/-- One outer step of `fillLeftProg`: fill row `i` of `X'`. -/
def fillLeftOuterStep (x : FillLeftEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let i := Prod.snd x
  let _ ← iterate fillLeftRowStep
    ⟨env.dim, env.M, env.stride, env.aBase + i * env.dim, env.xBase + i * env.d4⟩ env.d4 0
  pure (i + 1)

/-- Safety predicate for `fillLeftOuterStep`. -/
abbrev FillLeftOuterStepSafe (w : ℕ) (x : FillLeftEnv × ℕ) (s : Memory.State) : Prop :=
  let env := Prod.fst x
  let i := Prod.snd x
  Fits w (env.aBase + i * env.dim) ∧ Fits w (env.xBase + i * env.d4) ∧ Fits w (i + 1) ∧
  iterationSafe fillLeftRowStep FillLeftRowStepSafe w
    ⟨env.dim, env.M, env.stride, env.aBase + i * env.dim, env.xBase + i * env.d4⟩ env.d4 0 s

theorem fillLeftOuterStep_realizes :
    Realizes .exact fillLeftOuterStep (appendWords encFillLeftEnv wordWords) wordWords
      FillLeftOuterStepSafe (fun x _ => (Prod.fst x).d4 * ((Prod.fst x).dim + 1)) := by
  unfold fillLeftOuterStep
  realize [fillLeftRowStep_realizes]
  all_goals first
    | exact h.2.2.1
    | exact iterationSafe_imp h.2.2.2 (fun _ => rfl) (fun _ _ hs => ⟨h.1, h.2.1, hs⟩)
    | (have hwk : ∀ m a s,
          iterationWork fillLeftRowStep (fun _ _ => d.1.dim)
            ⟨d.1.dim, d.1.M, d.1.stride, d.1.aBase + d.2 * d.1.dim,
              d.1.xBase + d.2 * d.1.d4⟩ m a s = m * (d.1.dim + 1) := by
        intro m; induction m with
        | zero => intro _ _; simp [iterationWork]
        | succ m ih => intro a s; simp only [iterationWork, ih]; ring
       rw [hwk])

/-- Populate `[xBase, xBase + N * d4)` with the row-major signed encodings of
`padInnerLeft (polyLeftMatrix ms A_pts)`. -/
def fillLeftProg (env : FillLeftEnv) : Memory.Prog ℕ :=
  iterate fillLeftOuterStep env env.N 0

/-- Safety predicate for `fillLeftProg`. -/
abbrev FillLeftSafe (w : ℕ) (env : FillLeftEnv) (s : Memory.State) : Prop :=
  iterationSafe fillLeftOuterStep FillLeftOuterStepSafe w env env.N 0 s

theorem fillLeftProg_realizes :
    Realizes .exact fillLeftProg encFillLeftEnv wordWords
      FillLeftSafe (fun env _ => env.N * (env.d4 * (env.dim + 1) + 1)) := by
  unfold fillLeftProg
  realize [fillLeftOuterStep_realizes]
  · exact iterationSafe_imp h (fun _ => rfl) (fun _ _ hs => hs)
  · have hwk : ∀ m a s,
        iterationWork fillLeftOuterStep (fun x _ => (Prod.fst x).d4 * ((Prod.fst x).dim + 1))
          d m a s = m * (d.d4 * (d.dim + 1) + 1) := by
      intro m; induction m with
      | zero => intro _ _; simp [iterationWork]
      | succ m ih => intro a s; simp only [iterationWork, ih]; ring
    dsimp only; rw [hwk]

/-- Exact specification of `fillLeftProg`. -/
theorem fillLeftProg_spec {w N dim M m : ℕ} (ms : Fin M → MonomialSpec dim)
    (A_pts : Fin N → Fin dim → Bool) (xBase : ℕ) (s₀ : Memory.State)
    (hdisj : 4 + M * (1 + 2 * dim) + N * dim ≤ xBase)
    (hfr : xBase + N * D m ≤ s₀.frontier)
    (hcoeff_mem : ∀ t : Fin M, s₀.mem (4 + t.val * (1 + 2 * dim)) = Signed.encode (ms t).coeff)
    (hxmask_mem : ∀ (t : Fin M) (k : Fin dim),
      s₀.mem (4 + t.val * (1 + 2 * dim) + 1 + k.val) = if (ms t).xMask k then 1 else 0)
    (ha_mem : ∀ (i : Fin N) (k : Fin dim),
      s₀.mem (4 + M * (1 + 2 * dim) + i.val * dim + k.val) = if A_pts i k then 1 else 0)
    (hc_fit : ∀ t : Fin M, Fits w (Signed.encode (ms t).coeff))
    (hfit : Fits w (xBase + N * D m + 2 * (4 + M * (1 + 2 * dim) + N * dim) + N + D m + dim + 6)) :
    let env : FillLeftEnv := ⟨N, dim, M, D m, 1 + 2 * dim, 4 + M * (1 + 2 * dim), xBase⟩
    FillLeftSafe w env s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (fillLeftProg env)) ∧
    memoryCost (fillLeftProg env) s₀ ≤ N * (D m * (2 * dim + 2)) ∧
    let s' := (Memory.spec 0).clientState s₀ (fillLeftProg env)
    s'.frontier = s₀.frontier ∧
    (∀ a, a < xBase ∨ xBase + N * D m ≤ a → s'.mem a = s₀.mem a) ∧
    (∀ (i : Fin N) (k : Fin (D m)),
      s'.mem (xBase + i.val * D m + k.val) =
        Signed.encode (padInnerLeft (D' := D m) (polyLeftMatrix ms A_pts) i k)) := by
  dsimp only
  let env : FillLeftEnv := ⟨N, dim, M, D m, 1 + 2 * dim, 4 + M * (1 + 2 * dim), xBase⟩
  let InvOuter : ℕ → ℕ → Memory.State → Prop := fun iDone iCur s =>
    iDone = iCur ∧ s.frontier = s₀.frontier ∧
    (∀ a, a < xBase ∨ xBase + N * D m ≤ a → s.mem a = s₀.mem a) ∧
    (∀ i < iDone, ∀ (hi : i < N) (k : Fin (D m)),
      s.mem (xBase + i * D m + k.val) =
        Signed.encode (padInnerLeft (D' := D m) (polyLeftMatrix ms A_pts) ⟨i, hi⟩ k))
  have houter := iterate_spec_full fillLeftOuterStep FillLeftOuterStepSafe
    (fun x _ => (Prod.fst x).d4 * ((Prod.fst x).dim + 1))
    env (D m * (2 * dim + 2)) (D m * (dim + 1)) N InvOuter
    (fun i hi iCur s ⟨rfl, hsfr, hsout, hsfill⟩ => by
      have hiD : (i + 1) * dim ≤ N * dim := Nat.mul_le_mul_right dim hi
      rw [Nat.add_one_mul] at hiD
      have hiDm : (i + 1) * D m ≤ N * D m := Nat.mul_le_mul_right (D m) hi
      rw [Nat.add_one_mul] at hiDm
      let rowEnv : FillLeftRowEnv :=
        ⟨dim, M, 1 + 2 * dim, 4 + M * (1 + 2 * dim) + i * dim, xBase + i * D m⟩
      let InvInner : ℕ → ℕ → Memory.State → Prop := fun tDone tCur t =>
        tDone = tCur ∧ t.frontier = s₀.frontier ∧
        (∀ a, a < xBase ∨ xBase + N * D m ≤ a → t.mem a = s₀.mem a) ∧
        (∀ i' < i, ∀ (hi' : i' < N) (k : Fin (D m)),
          t.mem (xBase + i' * D m + k.val) =
            Signed.encode (padInnerLeft (D' := D m) (polyLeftMatrix ms A_pts) ⟨i', hi'⟩ k)) ∧
        (∀ t' < tDone, ∀ (ht' : t' < D m),
          t.mem (xBase + i * D m + t') =
            Signed.encode (padInnerLeft (D' := D m) (polyLeftMatrix ms A_pts) ⟨i, hi⟩ ⟨t', ht'⟩))
      have hinner := iterate_spec_full fillLeftRowStep FillLeftRowStepSafe
        (fun x _ => (Prod.fst x).dim) rowEnv (2 * dim + 2) dim (D m) InvInner
        (fun t ht tCur tSt ⟨rfl, htfr, htout, htprev, htcur⟩ => by
          by_cases htM : t < M
          · have htStr : (t + 1) * (1 + 2 * dim) ≤ M * (1 + 2 * dim) :=
              Nat.mul_le_mul_right (1 + 2 * dim) htM
            rw [Nat.add_one_mul] at htStr
            have hmAddr_lt : 4 + t * (1 + 2 * dim) < xBase := by omega
            have hmm := matchMaskProg_spec dim (4 + t * (1 + 2 * dim) + 1)
              (4 + M * (1 + 2 * dim) + i * dim) tSt
              (by rw [htfr]; omega) (by rw [htfr]; omega) (hfit.of_le (by omega))
            have hc_val : tSt.mem (4 + t * (1 + 2 * dim)) = Signed.encode (ms ⟨t, htM⟩).coeff := by
              rw [htout _ (Or.inl hmAddr_lt)]; exact hcoeff_mem ⟨t, htM⟩
            have hmask_iff : (∀ k < dim, tSt.mem (4 + t * (1 + 2 * dim) + 1 + k) = 1 →
                  tSt.mem (4 + M * (1 + 2 * dim) + i * dim + k) = 1) ↔
                (∀ k : Fin dim, (ms ⟨t, htM⟩).xMask k = true → A_pts ⟨i, hi⟩ k = true) := by
              constructor
              · intro h k hk
                have h1 : tSt.mem (4 + t * (1 + 2 * dim) + 1 + k.val) = 1 := by
                  rw [htout _ (Or.inl (by omega)), hxmask_mem ⟨t, htM⟩ k, hk]; rfl
                have h2 := h k.val k.isLt h1
                rw [htout _ (Or.inl (by omega)), ha_mem ⟨i, hi⟩ k] at h2
                cases hak : A_pts ⟨i, hi⟩ k with
                | true => rfl
                | false => simp [hak] at h2
              · intro h k hk h1
                rw [htout _ (Or.inl (by omega)), hxmask_mem ⟨t, htM⟩ ⟨k, hk⟩] at h1
                have hxm : (ms ⟨t, htM⟩).xMask ⟨k, hk⟩ = true := by
                  cases hx : (ms ⟨t, htM⟩).xMask ⟨k, hk⟩ with
                  | true => rfl
                  | false => simp [hx] at h1
                rw [htout _ (Or.inl (by omega)), ha_mem ⟨i, hi⟩ ⟨k, hk⟩, h ⟨k, hk⟩ hxm]; rfl
            have hstep_eq : fillLeftRowStep (rowEnv, t) =
                (Memory.read (4 + t * (1 + 2 * dim)) >>= fun c =>
                  matchMaskProg (dim, (4 + t * (1 + 2 * dim) + 1,
                    4 + M * (1 + 2 * dim) + i * dim)) >>= fun res =>
                    Memory.write (xBase + i * D m + t) (if res.2 = 1 then c else 0) >>=
                      fun _ => pure (t + 1)) := by
              simp only [fillLeftRowStep, rowEnv, ite_eq_left htM]
            have hval_eq : (if ((Memory.spec 0).clientResult tSt
                  (matchMaskProg (dim, (4 + t * (1 + 2 * dim) + 1,
                    4 + M * (1 + 2 * dim) + i * dim)))).2 = 1
                then tSt.mem (4 + t * (1 + 2 * dim)) else 0) =
                Signed.encode (padInnerLeft (D' := D m) (polyLeftMatrix ms A_pts)
                  ⟨i, hi⟩ ⟨t, ht⟩) := by
              rw [hmm.2.2.2.2, hc_val, padInnerLeft_apply_lt _ _ _ htM]
              dsimp only [polyLeftMatrix]
              by_cases hall : ∀ k : Fin dim, (ms ⟨t, htM⟩).xMask k = true → A_pts ⟨i, hi⟩ k = true
              · have h1 := hmask_iff.mpr hall; rw [ite_eq_left h1, ite_eq_left hall]; rfl
              · have h0 : ¬∀ k < dim, tSt.mem (4 + t * (1 + 2 * dim) + 1 + k) = 1 →
                    tSt.mem (4 + M * (1 + 2 * dim) + i * dim + k) = 1 :=
                  fun h => hall (hmask_iff.mp h)
                rw [ite_eq_right h0, ite_eq_right hall]; rfl
            refine ⟨⟨hfit.of_le (by dsimp only [rowEnv]; omega),
                hfit.of_le (by dsimp only; omega),
                fun _ => ⟨hfit.of_le (by omega), hfit.of_le (by dsimp only [rowEnv]; omega),
                  hfit.of_le (by omega), hmm.1⟩⟩, ?_, ?_, le_rfl, ?_⟩
            · rw [hstep_eq]
              refine validHistory_read_bind (by omega) ?_
              refine validHistory_bind_step hmm.2.1 ?_
              rw [hmm.2.2.2.1]
              have hval_fit : Fits w (if ((Memory.spec 0).clientResult tSt
                    (matchMaskProg (dim, (4 + t * (1 + 2 * dim) + 1,
                      4 + M * (1 + 2 * dim) + i * dim)))).2 = 1
                  then tSt.mem (4 + t * (1 + 2 * dim)) else 0) := by
                rw [hc_val]
                split_ifs
                · exact hc_fit ⟨t, htM⟩
                · exact fits_zero w
              exact validHistory_write_bind (by omega) hval_fit (validHistory_pure w _ _)
            · rw [hstep_eq, memoryCost_bind', memoryCost_read, clientState_read,
                memoryCost_bind', clientState_width 0, hmm.2.2.2.1, memoryCost_bind',
                memoryCost_write, memoryCost_pure]
              have := hmm.2.2.1; omega
            · rw [hstep_eq, StateTransitionSpec.clientResult_bind, clientResult_read,
                clientState_read, StateTransitionSpec.clientResult_bind, hmm.2.2.2.1,
                StateTransitionSpec.clientResult_bind, clientState_write,
                StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_bind,
                clientResult_read, clientState_read, StateTransitionSpec.clientState_bind,
                hmm.2.2.2.1, StateTransitionSpec.clientState_bind, clientState_write,
                StateTransitionSpec.clientState_pure, hval_eq]
              refine ⟨rfl, htfr, fun a ha => ?_, fun i' hi' hi'N k => ?_, fun t' ht' ht'D => ?_⟩
              · simp only [Function.update_of_ne (show a ≠ xBase + i * D m + t by omega)]
                exact htout a ha
              · have hne : xBase + i' * D m + k.val ≠ xBase + i * D m + t := by
                  have h1 := Nat.mul_le_mul_right (D m) hi'
                  rw [Nat.add_one_mul] at h1; omega
                simp only [Function.update_of_ne hne]; exact htprev i' hi' hi'N k
              · by_cases hteq : t' = t
                · subst hteq; simp only [Function.update_self]
                · simp only [Function.update_of_ne (show xBase + i * D m + t' ≠
                    xBase + i * D m + t by omega)]
                  exact htcur t' (by omega) ht'D
          · have hstep_eq : fillLeftRowStep (rowEnv, t) =
                (Memory.write (xBase + i * D m + t) 0 >>= fun _ => pure (t + 1)) := by
              simp only [fillLeftRowStep, rowEnv, ite_eq_right htM]
            have hpad0 : Signed.encode (padInnerLeft (D' := D m) (polyLeftMatrix ms A_pts)
                ⟨i, hi⟩ ⟨t, ht⟩) = 0 := by
              rw [padInnerLeft_apply_ge _ _ _ htM]; rfl
            refine ⟨⟨hfit.of_le (by dsimp only [rowEnv]; omega),
                hfit.of_le (by dsimp only; omega), fun h => absurd h htM⟩, ?_, ?_, le_rfl, ?_⟩
            · rw [hstep_eq]
              exact validHistory_write_bind (by omega) (fits_zero w) (validHistory_pure w _ _)
            · rw [hstep_eq, memoryCost_bind', memoryCost_write, memoryCost_pure]; omega
            · rw [hstep_eq, StateTransitionSpec.clientResult_bind, clientState_write,
                StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_bind,
                clientState_write, StateTransitionSpec.clientState_pure]
              refine ⟨rfl, htfr, fun a ha => ?_, fun i' hi' hi'N k => ?_, fun t' ht' ht'D => ?_⟩
              · simp only [Function.update_of_ne (show a ≠ xBase + i * D m + t by omega)]
                exact htout a ha
              · have hne : xBase + i' * D m + k.val ≠ xBase + i * D m + t := by
                  have h1 := Nat.mul_le_mul_right (D m) hi'
                  rw [Nat.add_one_mul] at h1; omega
                simp only [Function.update_of_ne hne]; exact htprev i' hi' hi'N k
              · by_cases hteq : t' = t
                · subst hteq; simp only [Function.update_self, hpad0]
                · simp only [Function.update_of_ne (show xBase + i * D m + t' ≠
                    xBase + i * D m + t by omega)]
                  exact htcur t' (by omega) ht'D)
        0 s ⟨rfl, hsfr, hsout, hsfill, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      have hbody_eq : fillLeftOuterStep (env, i) =
          (iterate fillLeftRowStep rowEnv (D m) 0 >>= fun _ => pure (i + 1)) := rfl
      refine ⟨⟨hfit.of_le (by dsimp only [env]; omega), hfit.of_le (by dsimp only [env]; omega),
          hfit.of_le (by omega), hinner.1⟩, ?_, ?_, le_rfl, ?_⟩
      · rw [hbody_eq]; exact validHistory_bind_step hinner.2.1 (validHistory_pure w _ _)
      · rw [hbody_eq, memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact hinner.2.2.1
      · rw [hbody_eq, StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
          StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_pure]
        obtain ⟨_, hfr', hout', hprev', hcur'⟩ := hinner.2.2.2.2
        refine ⟨rfl, hfr', hout', fun i' hi' hi'N k => ?_⟩
        by_cases hieq : i' = i
        · subst hieq; exact hcur' k.val k.isLt k.isLt
        · exact hprev' i' (by omega) hi'N k)
    0 s₀ ⟨rfl, rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨_, hfr', hout', hfill'⟩ := houter.2.2.2.2
  exact ⟨houter.1, houter.2.1, houter.2.2.1, hfr', hout',
    fun i k => hfill' i.val i.isLt i.isLt k⟩

/-! #### 4. `fillRightProg`: populates `padInnerRight (polyRightMatrix ms B_pts)` -/

/-- Environment for filling one active row `t < M` of the padded right matrix `Y'`. -/
structure FillRightRowEnv where
  /-- Half-dimension `dim`. -/ dim : ℕ
  /-- Address of the right mask `yMask` for monomial `t`. -/ maskAddr : ℕ
  /-- Base address of `B` input points. -/ bBase : ℕ
  /-- Base address of row `t` in `Y'`. -/ rowBase : ℕ

/-- Word encoding of `FillRightRowEnv`. -/
word_enc_structure encFillRightRowEnv : FillRightRowEnv where
  dim : wordWords, maskAddr : wordWords, bBase : wordWords, rowBase : wordWords

/-- One inner step filling column `j` of row `t < M` of `Y'`: writes `Signed.encode 1 = 2` if
`B_pts j` matches `yMask`, else `0`. -/
def fillRightRowStep (x : FillRightRowEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let j := Prod.snd x
  let res ← matchMaskProg (env.dim, (env.maskAddr, env.bBase + j * env.dim))
  let val := if Prod.snd res = 1 then 2 else 0
  Memory.write (env.rowBase + j) val
  pure (j + 1)

/-- Safety predicate for `fillRightRowStep`. -/
abbrev FillRightRowStepSafe (w : ℕ) (x : FillRightRowEnv × ℕ) (s : Memory.State) : Prop :=
  let env := Prod.fst x
  let j := Prod.snd x
  Fits w (env.bBase + j * env.dim) ∧ Fits w (env.rowBase + j) ∧ Fits w (j + 1) ∧ Fits w 2 ∧
  MatchMaskSafe w (env.dim, (env.maskAddr, env.bBase + j * env.dim)) s

theorem fillRightRowStep_realizes :
    Realizes .exact fillRightRowStep (appendWords encFillRightRowEnv wordWords) wordWords
      FillRightRowStepSafe (fun x _ => (Prod.fst x).dim) := by
  unfold fillRightRowStep
  realize [matchMaskProg_realizes]
  all_goals first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.2.1
    | exact h.2.2.2.1.of_le (by decide)
    | exact h.2.2.2.2

/-- Environment for the outer loop of `fillRightProg`. -/
structure FillRightEnv where
  /-- Number of right vectors `N`. -/ N : ℕ
  /-- Half-dimension `dim`. -/ dim : ℕ
  /-- Number of active monomials `M`. -/ M : ℕ
  /-- Padded inner dimension `4 ^ m`. -/ d4 : ℕ
  /-- Monomial table entry stride `2 * dim + 1`. -/ stride : ℕ
  /-- Base address of `B` input points. -/ bBase : ℕ
  /-- Base address of the padded right matrix `Y'`. -/ yBase : ℕ

/-- Word encoding of `FillRightEnv`. -/
word_enc_structure encFillRightEnv : FillRightEnv where
  N : wordWords, dim : wordWords, M : wordWords, d4 : wordWords,
  stride : wordWords, bBase : wordWords, yBase : wordWords

/-- One outer step of `fillRightProg`: fill row `t` of `Y'` (active if `t < M`, zero if `t ≥ M`).
-/
def fillRightOuterStep (x : FillRightEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let t := Prod.snd x
  let rowBase := env.yBase + t * env.N
  if t < env.M then
    let maskAddr := 4 + t * env.stride + 1 + env.dim
    let _ ← iterate fillRightRowStep ⟨env.dim, maskAddr, env.bBase, rowBase⟩ env.N 0
    pure (t + 1)
  else
    let _ ← zeroFillProg (rowBase, env.N)
    pure (t + 1)

/-- Safety predicate for `fillRightOuterStep`. -/
abbrev FillRightOuterStepSafe (w : ℕ) (x : FillRightEnv × ℕ) (s : Memory.State) : Prop :=
  let env := Prod.fst x
  let t := Prod.snd x
  let rowBase := env.yBase + t * env.N
  Fits w rowBase ∧ Fits w (t + 1) ∧
  (t < env.M →
    Fits w 4 ∧ Fits w (4 + t * env.stride + 1 + env.dim) ∧
    iterationSafe fillRightRowStep FillRightRowStepSafe w
      ⟨env.dim, 4 + t * env.stride + 1 + env.dim, env.bBase, rowBase⟩ env.N 0 s) ∧
  (¬t < env.M → ZeroFillSafe w (rowBase, env.N) s)

theorem fillRightOuterStep_realizes :
    Realizes .exact fillRightOuterStep (appendWords encFillRightEnv wordWords) wordWords
      FillRightOuterStepSafe (fun x _ => (Prod.fst x).N * ((Prod.fst x).dim + 1)) := by
  unfold fillRightOuterStep
  realize [fillRightRowStep_realizes, zeroFillProg_realizes]
  all_goals first
    | exact h.1
    | exact h.2.1
    | exact iterationSafe_imp (h.2.2.1 ‹_›).2.2 (fun _ => rfl)
        (fun _ _ hs => ⟨(h.2.2.1 ‹_›).2.1, h.1, hs⟩)
    | exact h.2.2.2 ‹_›
    | (split_ifs
       · have hwk : ∀ m a s,
             iterationWork fillRightRowStep (fun _ _ => d.1.dim)
               ⟨d.1.dim, 4 + d.2 * d.1.stride + 1 + d.1.dim, d.1.bBase,
                 d.1.yBase + d.2 * d.1.N⟩ m a s = m * (d.1.dim + 1) := by
           intro m; induction m with
           | zero => intro _ _; simp [iterationWork]
           | succ m ih => intro a s; simp only [iterationWork, ih]; ring
         rw [hwk]
       · exact Nat.le_mul_of_pos_right d.1.N (Nat.succ_pos d.1.dim))

/-- Populate `[yBase, yBase + d4 * N)` with the row-major signed encodings of
`padInnerRight (polyRightMatrix ms B_pts)`. -/
def fillRightProg (env : FillRightEnv) : Memory.Prog ℕ :=
  iterate fillRightOuterStep env env.d4 0

/-- Safety predicate for `fillRightProg`. -/
abbrev FillRightSafe (w : ℕ) (env : FillRightEnv) (s : Memory.State) : Prop :=
  iterationSafe fillRightOuterStep FillRightOuterStepSafe w env env.d4 0 s

theorem fillRightProg_realizes :
    Realizes .exact fillRightProg encFillRightEnv wordWords
      FillRightSafe (fun env _ => env.d4 * (env.N * (env.dim + 1) + 1)) := by
  unfold fillRightProg
  realize [fillRightOuterStep_realizes]
  · exact iterationSafe_imp h (fun _ => rfl) (fun _ _ hs => hs)
  · have hwk : ∀ m a s,
        iterationWork fillRightOuterStep (fun x _ => (Prod.fst x).N * ((Prod.fst x).dim + 1))
          d m a s = m * (d.N * (d.dim + 1) + 1) := by
      intro m; induction m with
      | zero => intro _ _; simp [iterationWork]
      | succ m ih => intro a s; simp only [iterationWork, ih]; ring
    dsimp only; rw [hwk]

/-- Exact specification of `fillRightProg`. -/
theorem fillRightProg_spec {w N dim M m : ℕ} (ms : Fin M → MonomialSpec dim)
    (B_pts : Fin N → Fin dim → Bool) (yBase : ℕ) (s₀ : Memory.State)
    (hdisj : 4 + M * (1 + 2 * dim) + 2 * (N * dim) ≤ yBase)
    (hfr : yBase + D m * N ≤ s₀.frontier)
    (hymask_mem : ∀ (t : Fin M) (k : Fin dim),
      s₀.mem (4 + t.val * (1 + 2 * dim) + 1 + dim + k.val) = if (ms t).yMask k then 1 else 0)
    (hb_mem : ∀ (j : Fin N) (k : Fin dim),
      s₀.mem (4 + M * (1 + 2 * dim) + N * dim + j.val * dim + k.val) = if B_pts j k then 1 else 0)
    (hfit : Fits w (yBase + D m * N + 2 * (4 + M * (1 + 2 * dim) + 2 * (N * dim)) +
      D m + N + dim + 6)) :
    let env : FillRightEnv := ⟨N, dim, M, D m, 1 + 2 * dim, 4 + M * (1 + 2 * dim) + N * dim, yBase⟩
    FillRightSafe w env s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (fillRightProg env)) ∧
    memoryCost (fillRightProg env) s₀ ≤ D m * (N * (2 * dim + 1)) ∧
    let s' := (Memory.spec 0).clientState s₀ (fillRightProg env)
    s'.frontier = s₀.frontier ∧
    (∀ a, a < yBase ∨ yBase + D m * N ≤ a → s'.mem a = s₀.mem a) ∧
    (∀ (k : Fin (D m)) (j : Fin N),
      s'.mem (yBase + k.val * N + j.val) =
        Signed.encode (padInnerRight (D' := D m) (polyRightMatrix ms B_pts) k j)) := by
  dsimp only
  let env : FillRightEnv := ⟨N, dim, M, D m, 1 + 2 * dim, 4 + M * (1 + 2 * dim) + N * dim, yBase⟩
  let InvOuter : ℕ → ℕ → Memory.State → Prop := fun tDone tCur s =>
    tDone = tCur ∧ s.frontier = s₀.frontier ∧
    (∀ a, a < yBase ∨ yBase + D m * N ≤ a → s.mem a = s₀.mem a) ∧
    (∀ t < tDone, ∀ (ht : t < D m) (j : Fin N),
      s.mem (yBase + t * N + j.val) =
        Signed.encode (padInnerRight (D' := D m) (polyRightMatrix ms B_pts) ⟨t, ht⟩ j))
  have houter := iterate_spec_full fillRightOuterStep FillRightOuterStepSafe
    (fun x _ => (Prod.fst x).N * ((Prod.fst x).dim + 1))
    env (N * (2 * dim + 1)) (N * (dim + 1)) (D m) InvOuter
    (fun t ht tCur s ⟨rfl, hsfr, hsout, hsfill⟩ => by
      have htN : (t + 1) * N ≤ D m * N := Nat.mul_le_mul_right N ht
      rw [Nat.add_one_mul] at htN
      by_cases htM : t < M
      · have htStr : (t + 1) * (1 + 2 * dim) ≤ M * (1 + 2 * dim) :=
          Nat.mul_le_mul_right (1 + 2 * dim) htM
        rw [Nat.add_one_mul] at htStr
        let maskAddr := 4 + t * (1 + 2 * dim) + 1 + dim
        let rowEnv : FillRightRowEnv :=
          ⟨dim, maskAddr, 4 + M * (1 + 2 * dim) + N * dim, yBase + t * N⟩
        let InvInner : ℕ → ℕ → Memory.State → Prop := fun jDone jCur st =>
          jDone = jCur ∧ st.frontier = s₀.frontier ∧
          (∀ a, a < yBase ∨ yBase + D m * N ≤ a → st.mem a = s₀.mem a) ∧
          (∀ t' < t, ∀ (ht' : t' < D m) (j : Fin N),
            st.mem (yBase + t' * N + j.val) =
              Signed.encode (padInnerRight (D' := D m) (polyRightMatrix ms B_pts) ⟨t', ht'⟩ j)) ∧
          (∀ j' < jDone, ∀ (hj' : j' < N),
            st.mem (yBase + t * N + j') =
              Signed.encode (padInnerRight (D' := D m) (polyRightMatrix ms B_pts)
                ⟨t, ht⟩ ⟨j', hj'⟩))
        have hinner := iterate_spec_full fillRightRowStep FillRightRowStepSafe
          (fun x _ => (Prod.fst x).dim) rowEnv (2 * dim + 1) dim N InvInner
          (fun j hj jCur st ⟨rfl, hstfr, hstout, hstprev, hstcur⟩ => by
            have hjD : (j + 1) * dim ≤ N * dim := Nat.mul_le_mul_right dim hj
            rw [Nat.add_one_mul] at hjD
            have hmm := matchMaskProg_spec dim maskAddr
              (4 + M * (1 + 2 * dim) + N * dim + j * dim) st
              (by dsimp only [maskAddr]; rw [hstfr]; omega)
              (by rw [hstfr]; omega) (hfit.of_le (by dsimp only [maskAddr]; omega))
            have hmask_iff : (∀ k < dim, st.mem (maskAddr + k) = 1 →
                  st.mem (4 + M * (1 + 2 * dim) + N * dim + j * dim + k) = 1) ↔
                (∀ k : Fin dim, (ms ⟨t, htM⟩).yMask k = true → B_pts ⟨j, hj⟩ k = true) := by
              constructor
              · intro h k hk
                have h1 : st.mem (maskAddr + k.val) = 1 := by
                  rw [hstout _ (Or.inl (by dsimp only [maskAddr]; omega)),
                    hymask_mem ⟨t, htM⟩ k, hk]; rfl
                have h2 := h k.val k.isLt h1
                rw [hstout _ (Or.inl (by omega)), hb_mem ⟨j, hj⟩ k] at h2
                cases hbk : B_pts ⟨j, hj⟩ k with
                | true => rfl
                | false => simp [hbk] at h2
              · intro h k hk h1
                rw [hstout _ (Or.inl (by dsimp only [maskAddr]; omega)),
                  hymask_mem ⟨t, htM⟩ ⟨k, hk⟩] at h1
                have hym : (ms ⟨t, htM⟩).yMask ⟨k, hk⟩ = true := by
                  cases hy : (ms ⟨t, htM⟩).yMask ⟨k, hk⟩ with
                  | true => rfl
                  | false => simp [hy] at h1
                rw [hstout _ (Or.inl (by omega)), hb_mem ⟨j, hj⟩ ⟨k, hk⟩, h ⟨k, hk⟩ hym]; rfl
            have hstep_eq : fillRightRowStep (rowEnv, j) =
                (matchMaskProg (dim, (maskAddr,
                    4 + M * (1 + 2 * dim) + N * dim + j * dim)) >>= fun res =>
                  Memory.write (yBase + t * N + j) (if res.2 = 1 then 2 else 0) >>=
                    fun _ => pure (j + 1)) := rfl
            have hval_eq : (if ((Memory.spec 0).clientResult st
                  (matchMaskProg (dim, (maskAddr,
                    4 + M * (1 + 2 * dim) + N * dim + j * dim)))).2 = 1 then 2 else 0) =
                Signed.encode (padInnerRight (D' := D m) (polyRightMatrix ms B_pts)
                  ⟨t, ht⟩ ⟨j, hj⟩) := by
              rw [hmm.2.2.2.2, padInnerRight_apply_lt _ _ _ htM]
              dsimp only [polyRightMatrix]
              by_cases hall : ∀ k : Fin dim, (ms ⟨t, htM⟩).yMask k = true → B_pts ⟨j, hj⟩ k = true
              · have h1 := hmask_iff.mpr hall; rw [ite_eq_left h1, ite_eq_left hall]; rfl
              · have h0 : ¬∀ k < dim, st.mem (maskAddr + k) = 1 →
                    st.mem (4 + M * (1 + 2 * dim) + N * dim + j * dim + k) = 1 :=
                  fun h => hall (hmask_iff.mp h)
                rw [ite_eq_right h0, ite_eq_right hall]; rfl
            refine ⟨⟨hfit.of_le (by dsimp only [rowEnv]; omega),
                hfit.of_le (by dsimp only [rowEnv]; omega),
                hfit.of_le (by dsimp only; omega), hfit.of_le (by omega), hmm.1⟩,
              ?_, ?_, le_rfl, ?_⟩
            · rw [hstep_eq]
              refine validHistory_bind_step hmm.2.1 ?_
              rw [hmm.2.2.2.1]
              have hval_fit : Fits w (if ((Memory.spec 0).clientResult st
                  (matchMaskProg (dim, (maskAddr,
                    4 + M * (1 + 2 * dim) + N * dim + j * dim)))).2 = 1 then 2 else 0) := by
                split_ifs <;> exact hfit.of_le (by omega)
              exact validHistory_write_bind (by omega) hval_fit (validHistory_pure w _ _)
            · rw [hstep_eq, memoryCost_bind', clientState_width 0, hmm.2.2.2.1,
                memoryCost_bind', memoryCost_write, memoryCost_pure]
              have := hmm.2.2.1; omega
            · rw [hstep_eq, StateTransitionSpec.clientResult_bind, hmm.2.2.2.1,
                StateTransitionSpec.clientResult_bind, clientState_write,
                StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_bind,
                hmm.2.2.2.1, StateTransitionSpec.clientState_bind, clientState_write,
                StateTransitionSpec.clientState_pure, hval_eq]
              refine ⟨rfl, hstfr, fun a ha => ?_, fun t' ht' ht'D j' => ?_,
                fun j' hj' hj'N => ?_⟩
              · simp only [Function.update_of_ne (show a ≠ yBase + t * N + j by omega)]
                exact hstout a ha
              · have hne : yBase + t' * N + j'.val ≠ yBase + t * N + j := by
                  have h1 := Nat.mul_le_mul_right N ht'
                  rw [Nat.add_one_mul] at h1; omega
                simp only [Function.update_of_ne hne]; exact hstprev t' ht' ht'D j'
              · by_cases hjeq : j' = j
                · subst hjeq; simp only [Function.update_self]
                · simp only [Function.update_of_ne (show yBase + t * N + j' ≠
                    yBase + t * N + j by omega)]
                  exact hstcur j' (by omega) hj'N)
          0 s ⟨rfl, hsfr, hsout, hsfill, fun _ h => absurd h (Nat.not_lt_zero _)⟩
        have hbody_eq : fillRightOuterStep (env, t) =
            (iterate fillRightRowStep rowEnv N 0 >>= fun _ => pure (t + 1)) := by
          simp only [fillRightOuterStep, env, ite_eq_left htM]; rfl
        refine ⟨⟨hfit.of_le (by dsimp only [env]; omega), hfit.of_le (by omega),
            fun _ => ⟨hfit.of_le (by omega), hfit.of_le (by dsimp only [env]; omega), hinner.1⟩,
            fun h => absurd htM h⟩, ?_, ?_, le_rfl, ?_⟩
        · rw [hbody_eq]; exact validHistory_bind_step hinner.2.1 (validHistory_pure w _ _)
        · rw [hbody_eq, memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact hinner.2.2.1
        · rw [hbody_eq, StateTransitionSpec.clientResult_bind,
            StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_pure,
            StateTransitionSpec.clientState_pure]
          obtain ⟨_, hfr', hout', hprev', hcur'⟩ := hinner.2.2.2.2
          refine ⟨rfl, hfr', hout', fun t' ht' ht'D j => ?_⟩
          by_cases hteq : t' = t
          · subst hteq; exact hcur' j.val j.isLt j.isLt
          · exact hprev' t' (by omega) ht'D j
      · have hzf := zeroFillProg_spec (yBase + t * N) N s (by rw [hsfr]; omega)
          (hfit.of_le (by omega))
        have hbody_eq : fillRightOuterStep (env, t) =
            (zeroFillProg (yBase + t * N, N) >>= fun _ => pure (t + 1)) := by
          simp only [fillRightOuterStep, env, ite_eq_right htM]
        refine ⟨⟨hfit.of_le (by dsimp only [env]; omega), hfit.of_le (by omega),
            fun h => absurd h htM, fun _ => hzf.1⟩, ?_, ?_, le_rfl, ?_⟩
        · rw [hbody_eq]; exact validHistory_bind_step hzf.2.1 (validHistory_pure w _ _)
        · rw [hbody_eq, memoryCost_bind', memoryCost_pure, Nat.add_zero]
          have h1 := hzf.2.2.1
          have h2 : N ≤ N * (2 * dim + 1) := Nat.le_mul_of_pos_right N (Nat.succ_pos _)
          omega
        · rw [hbody_eq, StateTransitionSpec.clientResult_bind,
            StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_pure,
            StateTransitionSpec.clientState_pure]
          obtain ⟨hfr', hout', hzero'⟩ := hzf.2.2.2
          refine ⟨rfl, hfr'.trans hsfr, fun a ha => ?_, fun t' ht' ht'D j => ?_⟩
          · rw [hout' a (by rcases ha with h | h <;> [left; right] <;> omega)]
            exact hsout a ha
          · by_cases hteq : t' = t
            · subst hteq
              rw [hzero' j.val j.isLt, padInnerRight_apply_ge _ _ _ htM]; rfl
            · have hne : yBase + t' * N + j.val < yBase + t * N := by
                have h1 := Nat.mul_le_mul_right N (show t' + 1 ≤ t by omega)
                rw [Nat.add_one_mul] at h1; omega
              rw [hout' _ (Or.inl hne)]
              exact hsfill t' (by omega) ht'D j)
    0 s₀ ⟨rfl, rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨_, hfr', hout', hfill'⟩ := houter.2.2.2.2
  exact ⟨houter.1, houter.2.1, houter.2.2.1, hfr', hout',
    fun k j => hfill' k.val k.isLt k.isLt j⟩

end Papers.arxiv_2410_22477
