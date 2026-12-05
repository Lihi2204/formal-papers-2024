module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranjal Jain, Shuo Li, "On the Partial Sum
   of Subword-Counting Sequences", arXiv:2411.09819 (v1), https://arxiv.org/abs/2411.09819.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import PaperLib.Combinatorics.Words.SubwordPoset
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Basic Definitions for Subword-Counting Sequences

This module defines the ordinary binary expansion of natural numbers, the scattered subword
counting function `s`, the asymptotic cancellation properties *Property P* and *Property Q*,
and the auxiliary word transformations `S`, `T`, orbits, matrices `M₀`, `M₁`, `M`, and
partial-sum vectors `vec`, `partialSumVec`.

## Main declarations

- `Papers.arxiv_2411_09819.binWord`: ordinary binary expansion without leading zeros for
  positive integers, and `[false]` for `0`.
- `Papers.arxiv_2411_09819.subwordCount`, `Papers.arxiv_2411_09819.s`: scattered subword
  multiplicity (proved equal to `Fintype.card (SubwordEmbedding ...)`).
- `Papers.arxiv_2411_09819.s_append_false_two_mul`,
  `Papers.arxiv_2411_09819.s_append_true_two_mul`: binary splitting recurrences for `s`.
- `Papers.arxiv_2411_09819.PropertyP`, `Papers.arxiv_2411_09819.PropertyQ`: power-saving
  asymptotic cancellation properties.
- `Papers.arxiv_2411_09819.bracket`, `Papers.arxiv_2411_09819.S`, `Papers.arxiv_2411_09819.T`,
  `Papers.arxiv_2411_09819.orbit`, `Papers.arxiv_2411_09819.M₀`,
  `Papers.arxiv_2411_09819.M₁`, `Papers.arxiv_2411_09819.M`,
  `Papers.arxiv_2411_09819.vec`, `Papers.arxiv_2411_09819.partialSumVec`: associated matrix
  and vector framework.

## Source correspondence

Formalizes the definitions and basic identities from Sections 1, 2, and 4 of `arXiv:2411.09819v1`
(`subwords-counting.tex`, including equations (1)–(3), (9)–(10), and (15)).
-/

namespace Papers.arxiv_2411_09819

public section

open Filter

/-! ### Ordinary binary expansion -/

/-- Ordinary binary expansion of a natural number as a MSB-first list of bits:
`[false]` for `0`, and the leading-zero-free base-`2` expansion for `n ≥ 1`. -/
def binWord (n : ℕ) : List Bool :=
  if n = 0 then [false] else (Nat.digits 2 n).reverse.map (· == 1)

@[simp]
lemma binWord_zero : binWord 0 = [false] := by rfl

@[simp]
lemma binWord_one : binWord 1 = [true] := by
  simp [binWord]

lemma binWord_eq_digits {n : ℕ} (hn : n ≠ 0) :
    binWord n = (Nat.digits 2 n).reverse.map (· == 1) := by
  simp [binWord, hn]

lemma binWord_two_mul {n : ℕ} (hn : 1 ≤ n) :
    binWord (2 * n) = binWord n ++ [false] := by
  have hn0 : n ≠ 0 := by omega
  have h2n0 : 2 * n ≠ 0 := by omega
  rw [binWord_eq_digits h2n0, binWord_eq_digits hn0]
  have hd : Nat.digits 2 (2 * n) = 0 :: Nat.digits 2 n := by
    rw [Nat.digits_def' (by omega) (by omega)]
    simp [Nat.mul_div_right _ (by omega : 0 < 2)]
  rw [hd, List.reverse_cons, List.map_append]
  rfl

lemma binWord_two_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    binWord (2 * n + 1) = binWord n ++ [true] := by
  have hn0 : n ≠ 0 := by omega
  have h2n1 : 2 * n + 1 ≠ 0 := by omega
  rw [binWord_eq_digits h2n1, binWord_eq_digits hn0]
  have hd : Nat.digits 2 (2 * n + 1) = 1 :: Nat.digits 2 n := by
    rw [Nat.digits_def' (by omega) (by omega)]
    have hmod : (2 * n + 1) % 2 = 1 := by omega
    have hdiv : (2 * n + 1) / 2 = n := by omega
    rw [hmod, hdiv]
  rw [hd, List.reverse_cons, List.map_append]
  rfl

lemma binWord_ne_nil (n : ℕ) : binWord n ≠ [] := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [binWord_eq_digits hn]
    simp [Nat.digits_ne_nil_iff_ne_zero.mpr hn]

/-! ### Scattered subword counting -/

/-- Number of occurrences of `w` as a scattered subword (subsequence) of `t`. -/
def subwordCount : List Bool → List Bool → ℕ
  | [], _ => 1
  | _ :: _, [] => 0
  | a :: w, b :: t =>
    subwordCount (a :: w) t + if a = b then subwordCount w t else 0

@[simp]
lemma subwordCount_nil_left (t : List Bool) : subwordCount [] t = 1 := by
  cases t <;> rfl

@[simp]
lemma subwordCount_cons_nil (a : Bool) (w : List Bool) : subwordCount (a :: w) [] = 0 := by rfl

lemma subwordCount_cons_cons (a b : Bool) (w t : List Bool) :
    subwordCount (a :: w) (b :: t) =
      subwordCount (a :: w) t + if a = b then subwordCount w t else 0 := by rfl

lemma subwordCount_eq_zero_of_lt {w t : List Bool} (h : t.length < w.length) :
    subwordCount w t = 0 := by
  induction t generalizing w with
  | nil =>
    cases w with
    | nil => simp at h
    | cons a w => rfl
  | cons b t ih =>
    cases w with
    | nil => simp at h
    | cons a w =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at h
      rw [subwordCount_cons_cons, ih (by simp; omega)]
      split_ifs
      · simp [ih h]
      · simp

lemma subwordCount_append_singleton (w t : List Bool) (a b : Bool) :
    subwordCount (w ++ [a]) (t ++ [b]) =
      subwordCount (w ++ [a]) t + if a = b then subwordCount w t else 0 := by
  induction t generalizing w with
  | nil =>
    cases w with
    | nil =>
      simp only [List.nil_append, subwordCount_cons_cons, subwordCount_cons_nil,
        subwordCount_nil_left, zero_add]
    | cons c w' =>
      simp only [List.cons_append, List.nil_append, subwordCount_cons_cons,
        subwordCount_cons_nil, zero_add]
      split_ifs with h1 h2
      · subst h1; exact subwordCount_eq_zero_of_lt (by simp)
      · exact subwordCount_eq_zero_of_lt (by simp)
      · rfl
      · rfl
  | cons d t ih =>
    cases w with
    | nil =>
      simp only [List.nil_append, List.cons_append, subwordCount_cons_cons,
        subwordCount_nil_left]
      have hih := ih []
      simp only [List.nil_append, subwordCount_nil_left] at hih
      rw [hih]
      split_ifs <;> omega
    | cons c w' =>
      have h1 := ih (c :: w')
      have h2 := ih w'
      simp only [List.cons_append] at h1 ⊢
      rw [subwordCount_cons_cons, subwordCount_cons_cons, subwordCount_cons_cons, h1, h2]
      split_ifs <;> omega

private def finPredSubword {a b : Bool} {w t : List Bool}
    (e : SubwordEmbedding (Subword.toSubword (a :: w)) (Subword.toSubword (b :: t)))
    (h0 : (e ⟨0, by simp⟩).val ≠ 0) :
    SubwordEmbedding (Subword.toSubword (a :: w)) (Subword.toSubword t) :=
  { toOrderEmbedding := OrderEmbedding.ofStrictMono
      (fun i ↦ ⟨(e i).val - 1, by
        have hlt : (e i).val < t.length + 1 := by simpa using (e i).isLt
        have hle : (e ⟨0, by simp⟩).val ≤ (e i).val :=
          e.toOrderEmbedding.monotone (Fin.le_def.mpr (Nat.zero_le _))
        simp; omega⟩)
      (fun i j hij ↦ by
        have hlt : (e i).val < (e j).val := e.strictMono hij
        have hle : (e ⟨0, by simp⟩).val ≤ (e i).val :=
          e.toOrderEmbedding.monotone (Fin.le_def.mpr (Nat.zero_le _))
        change (e i).val - 1 < (e j).val - 1
        omega)
    get_eq := fun i ↦ by
      have hget := e.getElem_val_apply i
      have hle : (e ⟨0, by simp⟩).val ≤ (e i).val :=
        e.toOrderEmbedding.monotone (Fin.le_def.mpr (Nat.zero_le _))
      simp only [Subword.ofSubword_toSubword] at hget ⊢
      change t[(e i).val - 1]'_ = (a :: w)[i.val]'_
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : (e i).val ≠ 0) with ⟨m, hm⟩
      simp only [hm, List.getElem_cons_succ] at hget ⊢
      exact hget }

private def finTailSubword {a b : Bool} {w t : List Bool}
    (e : SubwordEmbedding (Subword.toSubword (a :: w)) (Subword.toSubword (b :: t))) :
    SubwordEmbedding (Subword.toSubword w) (Subword.toSubword t) :=
  { toOrderEmbedding := OrderEmbedding.ofStrictMono
      (fun i ↦
        have hlenW : (Subword.toSubword w).length = w.length := Subword.length_toSubword w
        have hlenAW : (Subword.toSubword (a :: w)).length = w.length + 1 :=
          Subword.length_toSubword (a :: w)
        have hlenT : (Subword.toSubword t).length = t.length := Subword.length_toSubword t
        have hlenBT : (Subword.toSubword (b :: t)).length = t.length + 1 :=
          Subword.length_toSubword (b :: t)
        have hi1 : i.val + 1 < (Subword.toSubword (a :: w)).length := by
          have := i.isLt; omega
        ⟨(e ⟨i.val + 1, hi1⟩).val - 1, by
          have hbound := (e ⟨i.val + 1, hi1⟩).isLt
          have hlt : (e ⟨0, by omega⟩).val < (e ⟨i.val + 1, hi1⟩).val :=
            e.strictMono (Fin.lt_def.mpr (Nat.zero_lt_succ _))
          omega⟩)
      (fun i j hij ↦ by
        have hlenW : (Subword.toSubword w).length = w.length := Subword.length_toSubword w
        have hlenAW : (Subword.toSubword (a :: w)).length = w.length + 1 :=
          Subword.length_toSubword (a :: w)
        have hi1 : i.val + 1 < (Subword.toSubword (a :: w)).length := by have := i.isLt; omega
        have hj1 : j.val + 1 < (Subword.toSubword (a :: w)).length := by have := j.isLt; omega
        have hi0 : (e ⟨0, by omega⟩).val < (e ⟨i.val + 1, hi1⟩).val :=
          e.strictMono (Fin.lt_def.mpr (Nat.zero_lt_succ _))
        have hij' : (e ⟨i.val + 1, hi1⟩).val < (e ⟨j.val + 1, hj1⟩).val :=
          e.strictMono (Fin.lt_def.mpr (Nat.add_lt_add_right hij 1))
        change (e ⟨i.val + 1, hi1⟩).val - 1 < (e ⟨j.val + 1, hj1⟩).val - 1
        omega)
    get_eq := fun i ↦ by
      have hlenW : (Subword.toSubword w).length = w.length := Subword.length_toSubword w
      have hlenAW : (Subword.toSubword (a :: w)).length = w.length + 1 :=
        Subword.length_toSubword (a :: w)
      have hi1 : i.val + 1 < (Subword.toSubword (a :: w)).length := by have := i.isLt; omega
      have hget := e.getElem_val_apply ⟨i.val + 1, hi1⟩
      have hi0 : (e ⟨0, by omega⟩).val < (e ⟨i.val + 1, hi1⟩).val :=
        e.strictMono (Fin.lt_def.mpr (Nat.zero_lt_succ _))
      simp only [Subword.ofSubword_toSubword] at hget ⊢
      change t[(e ⟨i.val + 1, hi1⟩).val - 1]'_ = w[i.val]'_
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : (e ⟨i.val + 1, hi1⟩).val ≠ 0) with ⟨m, hm⟩
      simp only [hm, List.getElem_cons_succ] at hget ⊢
      exact hget }

private def finShiftSubword {a b : Bool} {w t : List Bool}
    (e : SubwordEmbedding (Subword.toSubword (a :: w)) (Subword.toSubword t)) :
    SubwordEmbedding (Subword.toSubword (a :: w)) (Subword.toSubword (b :: t)) :=
  { toOrderEmbedding := OrderEmbedding.ofStrictMono
      (fun i ↦
        have hlenT : (Subword.toSubword t).length = t.length := Subword.length_toSubword t
        have hlenBT : (Subword.toSubword (b :: t)).length = t.length + 1 :=
          Subword.length_toSubword (b :: t)
        ⟨(e i).val + 1, by have := (e i).isLt; omega⟩)
      (fun i j hij ↦ by
        change (e i).val + 1 < (e j).val + 1
        exact Nat.add_lt_add_right (e.strictMono hij) 1)
    get_eq := fun i ↦ by
      have hget := e.getElem_val_apply i
      simp only [Subword.ofSubword_toSubword] at hget ⊢
      change (b :: t)[(e i).val + 1]'_ = (a :: w)[i.val]'_
      simpa using hget }

private def finConsSubword {a b : Bool} {w t : List Bool} (hab : a = b)
    (e : SubwordEmbedding (Subword.toSubword w) (Subword.toSubword t)) :
    SubwordEmbedding (Subword.toSubword (a :: w)) (Subword.toSubword (b :: t)) :=
  { toOrderEmbedding := OrderEmbedding.ofStrictMono
      (fun i ↦
        have hlenW : (Subword.toSubword w).length = w.length := Subword.length_toSubword w
        have hlenAW : (Subword.toSubword (a :: w)).length = w.length + 1 :=
          Subword.length_toSubword (a :: w)
        have hlenT : (Subword.toSubword t).length = t.length := Subword.length_toSubword t
        have hlenBT : (Subword.toSubword (b :: t)).length = t.length + 1 :=
          Subword.length_toSubword (b :: t)
        if hi : i.val = 0 then ⟨0, by omega⟩
        else
          have hi' : i.val - 1 < (Subword.toSubword w).length := by have := i.isLt; omega
          ⟨(e ⟨i.val - 1, hi'⟩).val + 1, by have := (e ⟨i.val - 1, hi'⟩).isLt; omega⟩)
      (fun i j hij ↦ by
        have hlenW : (Subword.toSubword w).length = w.length := Subword.length_toSubword w
        have hlenAW : (Subword.toSubword (a :: w)).length = w.length + 1 :=
          Subword.length_toSubword (a :: w)
        have hijv : i.val < j.val := hij
        by_cases hi : i.val = 0
        · have hj : j.val ≠ 0 := by omega
          simp only [hi, hj, ↓reduceDIte]
          exact Fin.lt_def.mpr (Nat.zero_lt_succ _)
        · have hj : j.val ≠ 0 := by omega
          simp only [hi, hj, ↓reduceDIte]
          have hi' : i.val - 1 < (Subword.toSubword w).length := by have := i.isLt; omega
          have hj' : j.val - 1 < (Subword.toSubword w).length := by have := j.isLt; omega
          have hlt : (⟨i.val - 1, hi'⟩ : Fin (Subword.toSubword w).length) < ⟨j.val - 1, hj'⟩ := by
            change i.val - 1 < j.val - 1
            omega
          exact Fin.lt_def.mpr (Nat.add_lt_add_right (e.strictMono hlt) 1))
    get_eq := fun i ↦ by
      have hlenW : (Subword.toSubword w).length = w.length := Subword.length_toSubword w
      have hlenAW : (Subword.toSubword (a :: w)).length = w.length + 1 :=
        Subword.length_toSubword (a :: w)
      simp only [Subword.ofSubword_toSubword]
      by_cases hi : i.val = 0
      · change (b :: t)[(if hi' : i.val = 0 then (⟨0, _⟩ : Fin _) else _).val]'_ = (a :: w)[i.val]'_
        simp only [hi, ↓reduceDIte, List.getElem_cons_zero]
        exact hab.symm
      · have hi' : i.val - 1 < (Subword.toSubword w).length := by have := i.isLt; omega
        change (b :: t)[(if hi0 : i.val = 0 then (⟨0, _⟩ : Fin _)
          else ⟨(e ⟨i.val - 1, hi'⟩).val + 1, _⟩).val]'_ = (a :: w)[i.val]'_
        simp only [hi, ↓reduceDIte]
        rcases Nat.exists_eq_succ_of_ne_zero hi with ⟨m, hm⟩
        have hm' : m < (Subword.toSubword w).length := by omega
        have hget := e.getElem_val_apply ⟨m, hm'⟩
        simp only [Subword.ofSubword_toSubword] at hget
        simp only [List.getElem_cons_succ, hm]
        exact hget }

private def embStepEquiv (a b : Bool) (w t : List Bool) :
    SubwordEmbedding (Subword.toSubword (a :: w)) (Subword.toSubword (b :: t)) ≃
      SubwordEmbedding (Subword.toSubword (a :: w)) (Subword.toSubword t) ⊕
        (PLift (a = b) × SubwordEmbedding (Subword.toSubword w) (Subword.toSubword t)) where
  toFun e :=
    if h0 : (e ⟨0, by simp⟩).val = 0 then
      Sum.inr (⟨by
        have hget := e.getElem_val_apply ⟨0, by simp⟩
        simp only [Subword.ofSubword_toSubword, h0, List.getElem_cons_zero] at hget
        exact hget.symm⟩, finTailSubword e)
    else
      Sum.inl (finPredSubword e h0)
  invFun s :=
    match s with
    | Sum.inl e => finShiftSubword e
    | Sum.inr (⟨hab⟩, e) => finConsSubword hab e
  left_inv e := by
    ext i
    have hlenW : (Subword.toSubword w).length = w.length := Subword.length_toSubword w
    have hlenAW : (Subword.toSubword (a :: w)).length = w.length + 1 :=
      Subword.length_toSubword (a :: w)
    by_cases h0 : (e ⟨0, by simp⟩).val = 0
    · simp only [h0, ↓reduceDIte]
      change (finConsSubword _ (finTailSubword e) i).val = (e i).val
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, by simp⟩ := Fin.ext hi
        subst hi0
        change (0 : ℕ) = (e ⟨0, by simp⟩).val
        omega
      · have hi0 : (e ⟨0, by omega⟩).val < (e i).val :=
          e.strictMono (show (⟨0, by omega⟩ : Fin (Subword.toSubword (a :: w)).length) < i from
            by change 0 < i.val; omega)
        have hi' : i.val - 1 < (Subword.toSubword w).length := by have := i.isLt; omega
        have hi1 : i.val - 1 + 1 < (Subword.toSubword (a :: w)).length := by omega
        have heq : (⟨i.val - 1 + 1, hi1⟩ : Fin (Subword.toSubword (a :: w)).length) = i :=
          Fin.ext (by simp; omega)
        change (if hi0' : i.val = 0 then (⟨0, _⟩ : Fin _)
          else ⟨(e ⟨i.val - 1 + 1, hi1⟩).val - 1 + 1, _⟩).val = (e i).val
        simp only [hi, ↓reduceDIte]
        rw [heq]
        omega
    · simp only [h0, ↓reduceDIte]
      have hle : (e ⟨0, by simp⟩).val ≤ (e i).val :=
        e.toOrderEmbedding.monotone (Fin.le_def.mpr (Nat.zero_le _))
      change (e i).val - 1 + 1 = (e i).val
      omega
  right_inv s := by
    rcases s with e | ⟨⟨hab⟩, e⟩
    · have hne : (finShiftSubword (b := b) e ⟨0, by simp⟩).val ≠ 0 := by
        change (e ⟨0, by simp⟩).val + 1 ≠ 0; omega
      simp only [hne, ↓reduceDIte, Sum.inl.injEq]
      ext i
      change (e i).val + 1 - 1 = (e i).val
      omega
    · have h0 : (finConsSubword hab e ⟨0, by simp⟩).val = 0 := rfl
      simp only [h0, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, true_and]
      ext i
      change (e ⟨i.val + 1 - 1, _⟩).val + 1 - 1 = (e i).val
      have hfin : (⟨i.val + 1 - 1, by
          have := i.isLt; omega⟩ : Fin (Subword.toSubword w).length) = i :=
        Fin.ext (by simp)
      rw [hfin]
      omega

/-- `subwordCount w t` equals the number of order-preserving subword embeddings of `w` into `t`. -/
theorem subwordCount_eq_card_subwordEmbedding (w t : List Bool) :
    subwordCount w t =
      Fintype.card (SubwordEmbedding (Subword.toSubword w) (Subword.toSubword t)) := by
  induction t generalizing w with
  | nil =>
    cases w with
    | nil =>
      rw [subwordCount_nil_left, eq_comm, Fintype.card_eq_one_iff]
      refine ⟨SubwordEmbedding.refl (Subword.toSubword []), fun e ↦ ?_⟩
      ext i; exact Fin.elim0 (by simpa using i)
    | cons a w =>
      rw [subwordCount_cons_nil, eq_comm, Fintype.card_eq_zero_iff]
      refine ⟨fun e ↦ Fin.elim0 (by simpa using e ⟨0, by simp⟩)⟩
  | cons b t ih =>
    cases w with
    | nil =>
      rw [subwordCount_nil_left, eq_comm, Fintype.card_eq_one_iff]
      refine ⟨⟨⟨⟨fun i ↦ Fin.elim0 (by simpa using i), fun i ↦ Fin.elim0 (by simpa using i)⟩,
        fun {i} ↦ Fin.elim0 (by simpa using i)⟩, fun i ↦ Fin.elim0 (by simpa using i)⟩, fun e ↦ ?_⟩
      ext i; exact Fin.elim0 (by simpa using i)
    | cons a w =>
      rw [subwordCount_cons_cons, Fintype.card_congr (embStepEquiv a b w t), Fintype.card_sum,
        ← ih (a :: w)]
      congr 1
      split_ifs with hab
      · rw [ih w]
        exact (Fintype.card_congr
          { toFun := fun x ↦ x.2
            invFun := fun e ↦ (⟨hab⟩, e)
            left_inv := fun ⟨⟨_⟩, _⟩ ↦ rfl
            right_inv := fun _ ↦ rfl }).symm
      · rw [eq_comm, Fintype.card_eq_zero_iff]
        exact ⟨fun x ↦ hab x.1.down⟩

/-- `s w n` is the number of occurrences of `w` as a scattered subword of the ordinary binary
expansion of `n`. -/
def s (w : List Bool) (n : ℕ) : ℕ :=
  subwordCount w (binWord n)

lemma s_def (w : List Bool) (n : ℕ) : s w n = subwordCount w (binWord n) := by rfl

@[simp]
lemma s_nil (n : ℕ) : s [] n = 1 := by
  simp [s]

@[simp]
lemma s_zero_false : s [false] 0 = 1 := by decide

@[simp]
lemma s_zero_true : s [true] 0 = 0 := by decide

@[simp]
lemma s_one_false : s [false] 1 = 0 := by decide

@[simp]
lemma s_one_true : s [true] 1 = 1 := by decide

lemma s_zero_of_two_le {w : List Bool} (hw : 2 ≤ w.length) : s w 0 = 0 := by
  rw [s_def, binWord_zero]
  exact subwordCount_eq_zero_of_lt (by simp; omega)

lemma s_one_of_two_le {w : List Bool} (hw : 2 ≤ w.length) : s w 1 = 0 := by
  rw [s_def, binWord_one]
  exact subwordCount_eq_zero_of_lt (by simp; omega)

/-- Introduction example: `s_{10}(26) = 5`. -/
lemma s_10_26 : s [true, false] 26 = 5 := by decide

/-- First recurrence in equation (2): `s_{w0}(2n) = s_{w0}(n) + s_w(n)` for `n ≥ 1`. -/
theorem s_append_false_two_mul (w : List Bool) {n : ℕ} (hn : 1 ≤ n) :
    s (w ++ [false]) (2 * n) = s (w ++ [false]) n + s w n := by
  simp [s, binWord_two_mul hn, subwordCount_append_singleton]

/-- Second recurrence in equation (2): `s_{w0}(2n+1) = s_{w0}(n)` for `n ≥ 1`. -/
theorem s_append_false_two_mul_add_one (w : List Bool) {n : ℕ} (hn : 1 ≤ n) :
    s (w ++ [false]) (2 * n + 1) = s (w ++ [false]) n := by
  simp [s, binWord_two_mul_add_one hn, subwordCount_append_singleton]

/-- First recurrence in equation (3): `s_{w1}(2n) = s_{w1}(n)` for `n ≥ 1`. -/
theorem s_append_true_two_mul (w : List Bool) {n : ℕ} (hn : 1 ≤ n) :
    s (w ++ [true]) (2 * n) = s (w ++ [true]) n := by
  simp [s, binWord_two_mul hn, subwordCount_append_singleton]

/-- Second recurrence in equation (3): `s_{w1}(2n+1) = s_{w1}(n) + s_w(n)` for `n ≥ 1`. -/
theorem s_append_true_two_mul_add_one (w : List Bool) {n : ℕ} (hn : 1 ≤ n) :
    s (w ++ [true]) (2 * n + 1) = s (w ++ [true]) n + s w n := by
  simp [s, binWord_two_mul_add_one hn, subwordCount_append_singleton]

/-! ### Property P -/

/-- A binary word `w` satisfies *Property P* (equation (1)) if there exists `ε > 0` such that
`∑_{n=0}^N (-1)^{s_w(n)} = O(N^{1 - ε})`. -/
def PropertyP (w : List Bool) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), ((-1 : ℝ) ^ s w n)) =O[atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (1 - ε)

lemma propertyP_iff (w : List Bool) :
    PropertyP w ↔
      ∃ ε : ℝ, 0 < ε ∧
        (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), ((-1 : ℝ) ^ s w n)) =O[atTop]
          fun N : ℕ ↦ (N : ℝ) ^ (1 - ε) := by rfl

/-! ### Fixed-length binary words, logical operations, `S`, `T`, and orbits -/

/-- Componentwise XOR of fixed-length binary words. -/
def wordXor {ℓ : ℕ} (u v : Fin ℓ → Bool) : Fin ℓ → Bool :=
  fun i ↦ xor (u i) (v i)

@[simp]
lemma wordXor_apply {ℓ : ℕ} (u v : Fin ℓ → Bool) (i : Fin ℓ) :
    wordXor u v i = xor (u i) (v i) := by rfl

/-- Componentwise bitwise negation of a fixed-length binary word. -/
def wordNot {ℓ : ℕ} (u : Fin ℓ → Bool) : Fin ℓ → Bool :=
  fun i ↦ !(u i)

@[simp]
lemma wordNot_apply {ℓ : ℕ} (u : Fin ℓ → Bool) (i : Fin ℓ) :
    wordNot u i = !(u i) := by rfl

/-- The all-zero binary word `0^ℓ`. -/
def allZero (ℓ : ℕ) : Fin ℓ → Bool :=
  fun _ ↦ false

@[simp]
lemma allZero_apply (ℓ : ℕ) (i : Fin ℓ) : allZero ℓ i = false := by rfl

/-- The special word `0^{ℓ-1} 1` (for `ℓ ≥ 1`), with `true` only at the last coordinate. -/
def unitLast {ℓ : ℕ} : Fin ℓ → Bool :=
  fun i ↦ decide (i.val + 1 = ℓ)

@[simp]
lemma unitLast_apply {ℓ : ℕ} (i : Fin ℓ) :
    unitLast i = decide (i.val + 1 = ℓ) := by rfl

lemma wordXor_comm {ℓ : ℕ} (u v : Fin ℓ → Bool) : wordXor u v = wordXor v u := by
  ext i; exact Bool.xor_comm (u i) (v i)

@[simp]
lemma wordXor_assoc {ℓ : ℕ} (u v w : Fin ℓ → Bool) :
    wordXor (wordXor u v) w = wordXor u (wordXor v w) := by
  ext i; exact Bool.xor_assoc (u i) (v i) (w i)

@[simp]
lemma wordXor_self {ℓ : ℕ} (u : Fin ℓ → Bool) : wordXor u u = allZero ℓ := by
  ext i; simp

@[simp]
lemma wordXor_allZero {ℓ : ℕ} (u : Fin ℓ → Bool) : wordXor u (allZero ℓ) = u := by
  ext i; simp

@[simp]
lemma allZero_wordXor {ℓ : ℕ} (u : Fin ℓ → Bool) : wordXor (allZero ℓ) u = u := by
  ext i; simp

@[simp]
lemma wordNot_wordNot {ℓ : ℕ} (u : Fin ℓ → Bool) : wordNot (wordNot u) = u := by
  ext i; simp

/-- Convert a list of bits to a fixed-length binary word indexed by `Fin w.length`. -/
def ofList (w : List Bool) : Fin w.length → Bool :=
  fun i ↦ w[i]

@[simp]
lemma ofList_apply (w : List Bool) (i : Fin w.length) : ofList w i = w[i] := by rfl

@[simp]
lemma list_ofFn_ofList (w : List Bool) : List.ofFn (ofList w) = w := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [ofList]

/-- The bracket function `\begin{bmatrix} w \\ u \end{bmatrix}(n) ∈ {0, 1}` defined as
`∑_{i=1}^ℓ u_i · s_{w_1…w_i}(n) mod 2`. -/
def bracket {ℓ : ℕ} (w u : Fin ℓ → Bool) (n : ℕ) : ℕ :=
  (∑ i : Fin ℓ, if u i then s ((List.ofFn w).take (i.val + 1)) n else 0) % 2

lemma bracket_def {ℓ : ℕ} (w u : Fin ℓ → Bool) (n : ℕ) :
    bracket w u n =
      (∑ i : Fin ℓ, if u i then s ((List.ofFn w).take (i.val + 1)) n else 0) % 2 := by rfl

lemma bracket_lt_two {ℓ : ℕ} (w u : Fin ℓ → Bool) (n : ℕ) : bracket w u n < 2 :=
  Nat.mod_lt _ (by omega)

lemma bracket_unitLast {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (w : Fin ℓ → Bool) (n : ℕ) :
    bracket w unitLast n = s (List.ofFn w) n % 2 := by
  rw [bracket_def]
  have hsum :
      (∑ i : Fin ℓ, if unitLast i then s ((List.ofFn w).take (i.val + 1)) n else 0) =
        s (List.ofFn w) n := by
    rw [Finset.sum_eq_single ⟨ℓ - 1, by omega⟩]
    · have htake : (List.ofFn w).take ℓ = List.ofFn w :=
        List.take_of_length_le (by simp)
      simp [unitLast, Nat.sub_add_cancel hℓ, htake]
    · intro i _ hi
      have hne : i.val + 1 ≠ ℓ := by
        intro heq
        apply hi
        apply Fin.ext
        change i.val = ℓ - 1
        omega
      simp [unitLast, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]

/-- The word transformation `S_a(w) : {0,1}^ℓ → {0,1}^ℓ` from equation (10). -/
def S {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) : Fin ℓ → Bool :=
  fun i ↦
    if h : i.val + 1 < ℓ then
      xor ((w ⟨i.val + 1, h⟩ == a) && u ⟨i.val + 1, h⟩) (u i)
    else
      u i

lemma S_apply {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) (i : Fin ℓ) :
    S a w u i =
      if h : i.val + 1 < ℓ then
        xor ((w ⟨i.val + 1, h⟩ == a) && u ⟨i.val + 1, h⟩) (u i)
      else
        u i := by rfl

lemma S_apply_lt {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) {i : Fin ℓ} (h : i.val + 1 < ℓ) :
    S a w u i = xor ((w ⟨i.val + 1, h⟩ == a) && u ⟨i.val + 1, h⟩) (u i) := by
  simp [S, h]

lemma S_apply_last {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) {i : Fin ℓ} (h : i.val + 1 = ℓ) :
    S a w u i = u i := by
  simp [S, show ¬ (i.val + 1 < ℓ) by omega]

/-- The carry bit `T_a(w)(u) ∈ {0,1}` from equation (10): `true` iff `w_1 = a` and
`u_1 = 1`. -/
def T {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) : Bool :=
  if h : 0 < ℓ then (w ⟨0, h⟩ == a) && u ⟨0, h⟩ else false

lemma T_def {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) :
    T a w u = if h : 0 < ℓ then (w ⟨0, h⟩ == a) && u ⟨0, h⟩ else false := by rfl

lemma T_eq_of_pos {ℓ : ℕ} (hℓ : 0 < ℓ) (a : Bool) (w u : Fin ℓ → Bool) :
    T a w u = ((w ⟨0, hℓ⟩ == a) && u ⟨0, hℓ⟩) := by
  simp [T, hℓ]

/-- Composition `S_h(w) = S_{h_1}(w) ∘ ⋯ ∘ S_{h_r}(w)` for a word `h ∈ {0,1}^*`. -/
def SWord {ℓ : ℕ} : List Bool → (Fin ℓ → Bool) → (Fin ℓ → Bool) → (Fin ℓ → Bool)
  | [], _, u => u
  | a :: h, w, u => S a w (SWord h w u)

@[simp]
lemma SWord_nil {ℓ : ℕ} (w u : Fin ℓ → Bool) : SWord [] w u = u := by rfl

@[simp]
lemma SWord_cons {ℓ : ℕ} (a : Bool) (h : List Bool) (w u : Fin ℓ → Bool) :
    SWord (a :: h) w u = S a w (SWord h w u) := by rfl

lemma SWord_singleton {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) :
    SWord [a] w u = S a w u := by rfl

lemma SWord_append {ℓ : ℕ} (h₁ h₂ : List Bool) (w u : Fin ℓ → Bool) :
    SWord (h₁ ++ h₂) w u = SWord h₁ w (SWord h₂ w u) := by
  induction h₁ with
  | nil => rfl
  | cons a h₁ ih => simp [ih]

lemma SWord_replicate {ℓ : ℕ} (k : ℕ) (a : Bool) (w u : Fin ℓ → Bool) :
    SWord (List.replicate k a) w u = (S a w)^[k] u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, SWord_cons, ih, Function.iterate_succ_apply']

/-- Cocycle parity `T_h(w)(u)` accumulated along `S_h(w)`: equals `T_a(w)(u)` on single letters
and tracks the sign in matrix products `M_{h_r} ⋯ M_{h_1}`. -/
def TWord {ℓ : ℕ} : List Bool → (Fin ℓ → Bool) → (Fin ℓ → Bool) → Bool
  | [], _, _ => false
  | a :: h, w, u => xor (T a w (SWord h w u)) (TWord h w u)

@[simp]
lemma TWord_nil {ℓ : ℕ} (w u : Fin ℓ → Bool) : TWord [] w u = false := by rfl

@[simp]
lemma TWord_cons {ℓ : ℕ} (a : Bool) (h : List Bool) (w u : Fin ℓ → Bool) :
    TWord (a :: h) w u = xor (T a w (SWord h w u)) (TWord h w u) := by rfl

lemma TWord_singleton {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) :
    TWord [a] w u = T a w u := by
  simp

lemma TWord_append {ℓ : ℕ} (h₁ h₂ : List Bool) (w u : Fin ℓ → Bool) :
    TWord (h₁ ++ h₂) w u = xor (TWord h₁ w (SWord h₂ w u)) (TWord h₂ w u) := by
  induction h₁ with
  | nil => simp
  | cons a h₁ ih =>
    simp only [List.cons_append, TWord_cons, SWord_append, ih, Bool.xor_assoc]

/-! ### Orbit, associated matrices, and partial-sum vectors -/

/-- The orbit `\mathcal{O}_w(u) = \{ S_h(w)(u) \mid h \in \{0,1\}^* \}` as a `Finset`. -/
noncomputable def orbit {ℓ : ℕ} (w u : Fin ℓ → Bool) : Finset (Fin ℓ → Bool) := by
  classical
  exact { u' : Fin ℓ → Bool | ∃ h : List Bool, SWord h w u = u' }.toFinset

lemma mem_orbit {ℓ : ℕ} {w u u' : Fin ℓ → Bool} :
    u' ∈ orbit w u ↔ ∃ h : List Bool, SWord h w u = u' := by
  classical
  simp [orbit]

@[simp]
lemma self_mem_orbit {ℓ : ℕ} (w u : Fin ℓ → Bool) : u ∈ orbit w u :=
  mem_orbit.mpr ⟨[], rfl⟩

lemma SWord_mem_orbit {ℓ : ℕ} (w u : Fin ℓ → Bool) (h : List Bool) :
    SWord h w u ∈ orbit w u :=
  mem_orbit.mpr ⟨h, rfl⟩

lemma S_mem_orbit {ℓ : ℕ} {w u u' : Fin ℓ → Bool} (a : Bool) (hu' : u' ∈ orbit w u) :
    S a w u' ∈ orbit w u := by
  rcases mem_orbit.mp hu' with ⟨h, rfl⟩
  exact mem_orbit.mpr ⟨a :: h, rfl⟩

lemma orbit_nonempty {ℓ : ℕ} (w u : Fin ℓ → Bool) : (orbit w u).Nonempty :=
  ⟨u, self_mem_orbit w u⟩

/-- The associated matrix `M_a(w, u)` indexed by `orbit w u`, with entry `(-1)^{T_a(w)(u')}`
at `(u', S_a(w)(u'))` and `0` elsewhere. -/
noncomputable def MBit {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) :
    Matrix (orbit w u) (orbit w u) ℂ := by
  classical
  exact fun u' u'' ↦ if S a w u'.1 = u''.1 then if T a w u'.1 then (-1 : ℂ) else 1 else 0

/-- The associated matrix `M_0(w, u)`. -/
noncomputable def M₀ {ℓ : ℕ} (w u : Fin ℓ → Bool) : Matrix (orbit w u) (orbit w u) ℂ :=
  MBit false w u

/-- The associated matrix `M_1(w, u)`. -/
noncomputable def M₁ {ℓ : ℕ} (w u : Fin ℓ → Bool) : Matrix (orbit w u) (orbit w u) ℂ :=
  MBit true w u

/-- The associated sum matrix `M(w, u) = M_0(w, u) + M_1(w, u)`. -/
noncomputable def M {ℓ : ℕ} (w u : Fin ℓ → Bool) : Matrix (orbit w u) (orbit w u) ℂ :=
  M₀ w u + M₁ w u

lemma MBit_apply {ℓ : ℕ} (a : Bool) (w u : Fin ℓ → Bool) (u' u'' : orbit w u) :
    MBit a w u u' u'' =
      if S a w u'.1 = u''.1 then if T a w u'.1 then (-1 : ℂ) else 1 else 0 := by
  classical
  rfl

lemma M₀_eq {ℓ : ℕ} (w u : Fin ℓ → Bool) : M₀ w u = MBit false w u := by rfl

lemma M₁_eq {ℓ : ℕ} (w u : Fin ℓ → Bool) : M₁ w u = MBit true w u := by rfl

lemma M_eq {ℓ : ℕ} (w u : Fin ℓ → Bool) : M w u = M₀ w u + M₁ w u := by rfl

/-- The column vector `v(w, u)(n) ∈ ℂ^{\mathcal{O}_w(u)}` whose `u'`-th entry is
`(-1)^{\begin{bmatrix} w \\ u' \end{bmatrix}(n)}`. -/
noncomputable def vec {ℓ : ℕ} (w u : Fin ℓ → Bool) (n : ℕ) : EuclideanSpace ℂ (orbit w u) :=
  (EuclideanSpace.equiv (orbit w u) ℂ).symm fun u' ↦ (-1 : ℂ) ^ bracket w u'.1 n

@[simp]
lemma vec_apply {ℓ : ℕ} (w u : Fin ℓ → Bool) (n : ℕ) (u' : orbit w u) :
    vec w u n u' = (-1 : ℂ) ^ bracket w u'.1 n := by rfl

/-- The partial-sum vector `V(w, u)(N) = ∑_{n=0}^N v(w, u)(n)` in `EuclideanSpace ℂ (orbit w u)`. -/
noncomputable def partialSumVec {ℓ : ℕ} (w u : Fin ℓ → Bool) (N : ℕ) :
    EuclideanSpace ℂ (orbit w u) :=
  ∑ n ∈ Finset.range (N + 1), vec w u n

lemma partialSumVec_def {ℓ : ℕ} (w u : Fin ℓ → Bool) (N : ℕ) :
    partialSumVec w u N = ∑ n ∈ Finset.range (N + 1), vec w u n := by rfl

@[simp]
lemma partialSumVec_apply {ℓ : ℕ} (w u : Fin ℓ → Bool) (N : ℕ) (u' : orbit w u) :
    partialSumVec w u N u' = ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ bracket w u'.1 n := by
  simp [partialSumVec]

/-- A pair `(w, u)` satisfies *Property Q* (equation (15)) if there exists `ε > 0` such that
`‖V(w, u)(N)‖ = O(N^{1 - ε})`. -/
def PropertyQ {ℓ : ℕ} (w u : Fin ℓ → Bool) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    (fun N : ℕ ↦ partialSumVec w u N) =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 - ε)

lemma propertyQ_iff {ℓ : ℕ} (w u : Fin ℓ → Bool) :
    PropertyQ w u ↔
      ∃ ε : ℝ, 0 < ε ∧
        (fun N : ℕ ↦ partialSumVec w u N) =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 - ε) := by rfl

end

end Papers.arxiv_2411_09819
