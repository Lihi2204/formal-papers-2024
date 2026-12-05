module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Donato, "Improved Asymptotic Runtime
   of Gotzmann's Decomposition", arXiv:2405.12886, https://arxiv.org/abs/2405.12886. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12886.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2405_12886.DiscreteDerivatives

/-!
# Naive Recovery Algorithm and Complexity Analysis (Section 2)

This module formalizes Section 2 (`main.tex:53-92`) of `arXiv:2405.12886`:

## Main definitions

- `nonIncrSeqs m n`: enumerates all non-increasing sequences of length `m` with entries in
  `{1, ..., n}` (`main.tex:57`).
- `ratChoose z k`, `evalGotzmannAt lam x`, `evalList p n`, `generateDataPoints p`,
  `compare lam pdata`: computable binomial evaluation, data-point generation, and interpolation
  comparison subroutines (`main.tex:58-59`).
- `naiveCandidates n rmax`, `naiveRecover p rmax`: **Algorithm 1** (`main.tex:63-84`).
- `compareCost`, `naiveActualBinomCost`, `naiveWorstBinomCost`, `naiveLoopTotalCost`: exact
  binomial-evaluation and total loop cost models parameterized by `cb : ℤ → ℕ → ℕ`
  (`main.tex:87-91`).

## Main results

- `mem_nonIncrSeqs_iff`, `nodup_nonIncrSeqs`, `nonIncrSeqsEquivWeakComp`,
  `length_nonIncrSeqs`, `length_nonIncrSeqs_le`: characterization, weak-composition bijection,
  exact cardinality `choose (n + m - 1) m`, and upper bound `≤ choose (n + m + 1) m`
  (`main.tex:89`).
- `compare_eq_true_iff`, `naiveRecover_sound`, `naiveRecover_complete`,
  `naiveRecover_limitation`: soundness, bounded completeness, and the `r_max` limitation of
  Algorithm 1 (`main.tex:63-86`).
- `compareCost_le_naiveActualBinomCost_of_some`, `naiveWorstBinomCost_loop_le`,
  `naiveLoopTotalCost_le`: exact lower/upper complexity bounds matching `main.tex:87-91, 220`.
-/

public section

namespace Papers.arxiv_2405_12886

open Polynomial

/-! ## Non-Increasing Sequences and Weak Compositions (`main.tex:57, 89`) -/

/-- `nonIncrSeqs m n` enumerates all non-increasing sequences of length `m` with entries in
`{1, ..., n}` (`main.tex:57`). -/
def nonIncrSeqs : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | _ + 1, 0 => []
  | m + 1, n + 1 =>
      ((nonIncrSeqs m (n + 1)).map ((n + 1) :: ·)) ++ nonIncrSeqs (m + 1) n

/-- Membership characterization for `nonIncrSeqs m n`. -/
theorem mem_nonIncrSeqs_iff :
    ∀ (m n : ℕ) (s : List ℕ),
      s ∈ nonIncrSeqs m n ↔
        s.length = m ∧ s.Pairwise (· ≥ ·) ∧ ∀ a ∈ s, 1 ≤ a ∧ a ≤ n := by
  intro m n
  induction k : m + n using Nat.strong_induction_on generalizing m n with
  | ind k ih =>
    intro s
    cases m with
    | zero =>
      simp only [nonIncrSeqs, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨rfl, List.Pairwise.nil, by simp⟩
      · rintro ⟨hlen, -, -⟩; exact List.eq_nil_of_length_eq_zero hlen
    | succ m =>
      cases n with
      | zero =>
        simp only [nonIncrSeqs, List.not_mem_nil, false_iff, not_and]
        intro hlen _ hmem
        cases s with
        | nil => simp at hlen
        | cons a t =>
          have ha := hmem a (List.mem_cons_self ..)
          omega
      | succ n =>
        simp only [nonIncrSeqs, List.mem_append, List.mem_map]
        have h1 := ih (m + (n + 1)) (by omega) m (n + 1) rfl
        have h2 := ih ((m + 1) + n) (by omega) (m + 1) n rfl
        constructor
        · rintro (⟨t, ht, rfl⟩ | hs)
          · rcases (h1 t).mp ht with ⟨ht_len, ht_pw, ht_mem⟩
            refine ⟨by simp [ht_len], List.pairwise_cons.mpr ⟨fun b hb ↦ (ht_mem b hb).2, ht_pw⟩,
              fun a ha ↦ ?_⟩
            rcases List.mem_cons.mp ha with rfl | hat
            · omega
            · exact ht_mem a hat
          · rcases (h2 s).mp hs with ⟨hs_len, hs_pw, hs_mem⟩
            exact ⟨hs_len, hs_pw,
              fun a ha ↦ ⟨(hs_mem a ha).1, (hs_mem a ha).2.trans (Nat.le_succ n)⟩⟩
        · rintro ⟨hlen, hpw, hmem⟩
          cases s with
          | nil => simp at hlen
          | cons a t =>
            have ha := hmem a (List.mem_cons_self ..)
            have hpw' := List.pairwise_cons.mp hpw
            by_cases han : a = n + 1
            · subst han
              refine Or.inl ⟨t, (h1 t).mpr ⟨by simp at hlen; omega, hpw'.2,
                fun b hb ↦ hmem b (List.mem_cons_of_mem _ hb)⟩, rfl⟩
            · refine Or.inr ((h2 (a :: t)).mpr ⟨hlen, hpw, fun b hb ↦ ?_⟩)
              rcases List.mem_cons.mp hb with rfl | hbt
              · omega
              · have hba : b ≤ a := hpw'.1 b hbt
                have hb1 := (hmem b (List.mem_cons_of_mem _ hbt)).1
                omega

/-- `nonIncrSeqs m n` has no duplicate elements. -/
theorem nodup_nonIncrSeqs : ∀ (m n : ℕ), (nonIncrSeqs m n).Nodup := by
  intro m n
  induction k : m + n using Nat.strong_induction_on generalizing m n with
  | ind k ih =>
    cases m with
    | zero => simp [nonIncrSeqs]
    | succ m =>
      cases n with
      | zero => simp [nonIncrSeqs]
      | succ n =>
        simp only [nonIncrSeqs, List.nodup_append]
        refine ⟨(ih (m + (n + 1)) (by omega) m (n + 1) rfl).map (fun _ _ h ↦ (List.cons.inj h).2),
          ih ((m + 1) + n) (by omega) (m + 1) n rfl, ?_⟩
        intro s hs₁ t hs₂ hst
        subst hst
        rcases List.mem_map.mp hs₁ with ⟨u, -, rfl⟩
        have hmem := ((mem_nonIncrSeqs_iff (m + 1) n _).mp hs₂).2.2 (n + 1) (List.mem_cons_self ..)
        omega

/-- Exact cardinality of `nonIncrSeqs m n` for `n ≥ 1`: `choose (n + m - 1) m`
(stars-and-bars / weak compositions of `m` into `n` parts, `main.tex:89`). -/
theorem length_nonIncrSeqs : ∀ (m n : ℕ), 1 ≤ n →
    (nonIncrSeqs m n).length = (n + m - 1).choose m := by
  intro m n
  induction k : m + n using Nat.strong_induction_on generalizing m n with
  | ind k ih =>
    intro hn
    cases m with
    | zero => simp [nonIncrSeqs]
    | succ m =>
      cases n with
      | zero => omega
      | succ n =>
        cases n with
        | zero =>
          simp only [nonIncrSeqs, List.length_append, List.length_map, List.length_nil, add_zero]
          rw [ih (m + 1) (by omega) m 1 rfl (by omega)]
          simp
        | succ n =>
          rw [nonIncrSeqs, List.length_append, List.length_map]
          rw [ih (m + (n + 2)) (by omega) m (n + 2) rfl (by omega),
            ih ((m + 1) + (n + 1)) (by omega) (m + 1) (n + 1) rfl (by omega)]
          have h1 : n + 2 + m - 1 = n + m + 1 := by omega
          have h2 : n + 1 + (m + 1) - 1 = n + m + 1 := by omega
          have h3 : n + 2 + (m + 1) - 1 = n + m + 2 := by omega
          rw [h1, h2, h3, Nat.choose_succ_succ' (n + m + 1) m]

/-- Paper's upper bound (`main.tex:89`): `|nonIncrSeqs m n| ≤ choose (n + m + 1) m` for `1 ≤ n`. -/
theorem length_nonIncrSeqs_le {m n : ℕ} (hn : 1 ≤ n) :
    (nonIncrSeqs m n).length ≤ (n + m + 1).choose m := by
  rw [length_nonIncrSeqs m n hn]
  exact Nat.choose_le_choose m (by omega)

private theorem sum_count_eq_length (n : ℕ) {s : List ℕ} (hs : ∀ a ∈ s, 1 ≤ a ∧ a ≤ n) :
    ∑ i : Fin n, s.count (i.val + 1) = s.length := by
  induction s with
  | nil => simp
  | cons a t ih =>
    have ha := hs a (List.mem_cons_self ..)
    have ht : ∀ b ∈ t, 1 ≤ b ∧ b ≤ n := fun b hb ↦ hs b (List.mem_cons_of_mem a hb)
    let i₀ : Fin n := ⟨a - 1, by omega⟩
    have hsplit : ∀ i : Fin n,
        (a :: t).count (i.val + 1) = (if i = i₀ then 1 else 0) + t.count (i.val + 1) := by
      intro i
      rw [List.count_cons]
      by_cases hi : i = i₀
      · subst hi
        have heq : a = i₀.val + 1 := by dsimp [i₀]; omega
        simp [heq, Nat.add_comm]
      · have hne : a ≠ i.val + 1 := by
          intro h
          apply hi
          apply Fin.ext
          dsimp [i₀]
          omega
        simp [hi, hne]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i₀ (fun _ ↦ 1)]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [ih ht, List.length_cons, Nat.add_comm]

private def fromWeakComp : (n : ℕ) → (Fin n → ℕ) → List ℕ
  | 0, _ => []
  | n + 1, c =>
      List.replicate (c (Fin.last n)) (n + 1) ++ fromWeakComp n (fun i ↦ c i.castSucc)

private theorem fromWeakComp_mem_range : ∀ (n : ℕ) (c : Fin n → ℕ) (a : ℕ),
    a ∈ fromWeakComp n c → 1 ≤ a ∧ a ≤ n
  | 0, _, _, ha => by simp [fromWeakComp] at ha
  | n + 1, c, a, ha => by
    simp only [fromWeakComp, List.mem_append] at ha
    rcases ha with h1 | h2
    · rw [List.eq_of_mem_replicate h1]; omega
    · have := fromWeakComp_mem_range n (fun i ↦ c i.castSucc) a h2; omega

private theorem fromWeakComp_pairwise : ∀ (n : ℕ) (c : Fin n → ℕ),
    (fromWeakComp n c).Pairwise (· ≥ ·)
  | 0, _ => List.Pairwise.nil
  | n + 1, c => by
    simp only [fromWeakComp, List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
      fromWeakComp_pairwise n (fun i ↦ c i.castSucc), fun a ha b hb ↦ ?_⟩
    rw [List.eq_of_mem_replicate ha]
    have := fromWeakComp_mem_range n (fun i ↦ c i.castSucc) b hb
    omega

private theorem fromWeakComp_length : ∀ (n : ℕ) (c : Fin n → ℕ),
    (fromWeakComp n c).length = ∑ i : Fin n, c i
  | 0, _ => by simp [fromWeakComp]
  | n + 1, c => by
    simp only [fromWeakComp, List.length_append, List.length_replicate]
    rw [fromWeakComp_length n (fun i ↦ c i.castSucc), Fin.sum_univ_castSucc, Nat.add_comm]

private theorem fromWeakComp_count : ∀ (n : ℕ) (c : Fin n → ℕ) (i : Fin n),
    (fromWeakComp n c).count (i.val + 1) = c i
  | 0, _, i => Fin.elim0 i
  | n + 1, c, i => by
    simp only [fromWeakComp, List.count_append]
    refine Fin.lastCases ?_ ?_ i
    · have h0 : (fromWeakComp n (fun j ↦ c j.castSucc)).count (n + 1) = 0 :=
        List.count_eq_zero.mpr fun hmem ↦ by
          have := fromWeakComp_mem_range n (fun j ↦ c j.castSucc) (n + 1) hmem
          omega
      simp [h0]
    · intro j
      simp only [Fin.val_castSucc]
      have h0 : (List.replicate (c (Fin.last n)) (n + 1)).count (j.val + 1) = 0 :=
        List.count_eq_zero.mpr fun h ↦ by have := List.eq_of_mem_replicate h; omega
      rw [h0, zero_add]
      exact fromWeakComp_count n (fun k ↦ c k.castSucc) j

private theorem split_top_of_nonIncr {n : ℕ} {s : List ℕ}
    (hpw : s.Pairwise (· ≥ ·)) (hmem : ∀ a ∈ s, 1 ≤ a ∧ a ≤ n + 1) :
    ∃ t : List ℕ,
      s = List.replicate (s.count (n + 1)) (n + 1) ++ t ∧
      t.Pairwise (· ≥ ·) ∧
      ∀ a ∈ t, 1 ≤ a ∧ a ≤ n := by
  induction s with
  | nil => exact ⟨[], by simp, List.Pairwise.nil, by simp⟩
  | cons a rest ih =>
    have ha := hmem a (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have hrest_mem : ∀ b ∈ rest, 1 ≤ b ∧ b ≤ n + 1 :=
      fun b hb ↦ hmem b (List.mem_cons_of_mem a hb)
    by_cases han : a = n + 1
    · subst han
      obtain ⟨t, ht_eq, ht_pw, ht_mem⟩ := ih hpw'.2 hrest_mem
      refine ⟨t, ?_, ht_pw, ht_mem⟩
      rw [List.count_cons_self, List.replicate_succ, List.cons_append, ← ht_eq]
    · have hle : ∀ b ∈ a :: rest, 1 ≤ b ∧ b ≤ n := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hbrest
        · omega
        · have := hpw'.1 b hbrest
          have := hrest_mem b hbrest
          omega
      have hcnt0 : (a :: rest).count (n + 1) = 0 :=
        List.count_eq_zero.mpr fun h ↦ by have := hle (n + 1) h; omega
      exact ⟨a :: rest, by simp [hcnt0], hpw, hle⟩

private theorem fromWeakComp_count_inv : ∀ (n : ℕ) (s : List ℕ),
    s.Pairwise (· ≥ ·) → (∀ a ∈ s, 1 ≤ a ∧ a ≤ n) →
      fromWeakComp n (fun i : Fin n ↦ s.count (i.val + 1)) = s
  | 0, s, _, hmem => by
    cases s with
    | nil => rfl
    | cons a _ => have := hmem a (List.mem_cons_self ..); omega
  | n + 1, s, hpw, hmem => by
    obtain ⟨t, ht_eq, ht_pw, ht_mem⟩ := split_top_of_nonIncr hpw hmem
    have hcnt_t : ∀ i : Fin n, s.count (i.val + 1) = t.count (i.val + 1) := by
      intro i
      rw [ht_eq, List.count_append]
      have h0 : (List.replicate (s.count (n + 1)) (n + 1)).count (i.val + 1) = 0 :=
        List.count_eq_zero.mpr fun h ↦ by have := List.eq_of_mem_replicate h; omega
      rw [h0, zero_add]
    simp only [fromWeakComp, Fin.val_last, Fin.val_castSucc]
    have htail : fromWeakComp n (fun i : Fin n ↦ s.count (i.val + 1)) = t := by
      rw [show (fun i : Fin n ↦ s.count (i.val + 1)) = fun i : Fin n ↦ t.count (i.val + 1) from
        funext hcnt_t]
      exact fromWeakComp_count_inv n t ht_pw ht_mem
    rw [htail, ← ht_eq]

/-- Explicit bijection between `nonIncrSeqs m n` and weak compositions of `m` into `n` parts
`x₁ + ... + x_n = m`, mapping each sequence to its multiplicity vector (`main.tex:89`). -/
def nonIncrSeqsEquivWeakComp (m n : ℕ) :
    {s : List ℕ // s ∈ nonIncrSeqs m n} ≃ {c : Fin n → ℕ // ∑ i : Fin n, c i = m} where
  toFun s :=
    ⟨fun i ↦ s.1.count (i.val + 1), by
      have hs := (mem_nonIncrSeqs_iff m n s.1).mp s.2
      rw [sum_count_eq_length n hs.2.2, hs.1]⟩
  invFun c :=
    ⟨fromWeakComp n c.1, (mem_nonIncrSeqs_iff m n _).mpr
      ⟨by rw [fromWeakComp_length, c.2], fromWeakComp_pairwise n c.1,
        fromWeakComp_mem_range n c.1⟩⟩
  left_inv s := by
    apply Subtype.ext
    have hs := (mem_nonIncrSeqs_iff m n s.1).mp s.2
    exact fromWeakComp_count_inv n s.1 hs.2.1 hs.2.2
  right_inv c := by
    apply Subtype.ext
    funext i
    exact fromWeakComp_count n c.1 i

/-! ## Computable Binomial Evaluation, Data Points, and `compare` (`main.tex:58-59`) -/

/-- Computable falling-factorial binomial coefficient `choose z k` over `ℚ` for `z : ℤ`, `k : ℕ`. -/
def ratChoose (z : ℤ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => ratChoose z k * ((z - (k : ℤ) : ℤ) : ℚ) / ((k + 1 : ℕ) : ℚ)

/-- `ratChoose z k` agrees with `(binomialPoly ℚ k).eval (z : ℚ)`. -/
theorem ratChoose_eq_eval_binomialPoly (z : ℤ) : ∀ k : ℕ,
    ratChoose z k = (binomialPoly ℚ k).eval (z : ℚ)
  | 0 => by simp [ratChoose]
  | k + 1 => by
    rw [ratChoose, ratChoose_eq_eval_binomialPoly z k, eval_binomialPoly, eval_binomialPoly,
      descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast, Nat.factorial_succ, Nat.cast_mul]
    have hk : ((k.factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    push_cast
    field_simp

/-- Every `ratChoose z k` is an integer cast to `ℚ` (`main.tex:138`). -/
theorem ratChoose_int (z : ℤ) (k : ℕ) : ∃ m : ℤ, ratChoose z k = (m : ℚ) := by
  rw [ratChoose_eq_eval_binomialPoly]
  exact binomialPoly_int_valued k z

/-- Direct computable evaluation of the Gotzmann polynomial of `lam` at `x : ℕ`. -/
def evalGotzmannAt (lam : List ℕ) (x : ℕ) : ℚ :=
  ((List.finRange lam.length).map fun i ↦
    ratChoose ((x : ℤ) + (lam.get i : ℤ) - ((i.val + 1 : ℕ) : ℤ)) (lam.get i - 1)).sum

/-- `evalGotzmannAt lam x` equals `(gotzmannPoly lam).eval (x : ℚ)`. -/
theorem evalGotzmannAt_eq_eval_gotzmannPoly (lam : List ℕ) (x : ℕ) :
    evalGotzmannAt lam x = (gotzmannPoly lam).eval (x : ℚ) := by
  rw [evalGotzmannAt, gotzmannPoly_eq_sum, Polynomial.eval_finsetSum, Fin.sum_univ_def]
  change ((List.finRange lam.length).map _).sum =
    ((List.finRange lam.length).map fun i : Fin lam.length ↦
      (gotzmannTerm (lam.get i) i.val).eval (x : ℚ)).sum
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  rw [ratChoose_eq_eval_binomialPoly, eval_gotzmannTerm]
  congr 1
  push_cast
  ring

/-- Evaluates a polynomial `p ∈ ℚ[X]` at `[0, 1, ..., n]` (`main.tex:58, 184`). -/
noncomputable def evalList (p : ℚ[X]) (n : ℕ) : List ℚ :=
  (List.range (n + 1)).map fun x : ℕ ↦ p.eval (x : ℚ)

/-- Length of `evalList p n` is `n + 1`. -/
@[simp]
theorem length_evalList (p : ℚ[X]) (n : ℕ) : (evalList p n).length = n + 1 := by
  simp [evalList]

/-- Element access for `evalList p n`. -/
theorem getElem_evalList (p : ℚ[X]) (n i : ℕ) (hi : i < (evalList p n).length) :
    (evalList p n)[i] = p.eval (i : ℚ) := by
  simp [evalList]

/-- Membership characterization for `evalList p n`. -/
theorem mem_evalList_iff (p : ℚ[X]) (n : ℕ) (x : ℚ) :
    x ∈ evalList p n ↔ ∃ j < n + 1, p.eval (j : ℚ) = x := by
  simp [evalList]

/-- `generateDataPoints p` produces `[p(0), p(1), ..., p(deg(p))]` (`main.tex:58`). -/
noncomputable def generateDataPoints (p : ℚ[X]) : List ℚ :=
  evalList p p.natDegree

/-- Length of `generateDataPoints p` is `p.natDegree + 1`. -/
@[simp]
theorem length_generateDataPoints (p : ℚ[X]) :
    (generateDataPoints p).length = p.natDegree + 1 := by
  simp [generateDataPoints]

/-- `compare lam pdata` returns `true` iff the Gotzmann polynomial of `lam` matches `pdata` at
`0, 1, ..., pdata.length - 1` (`main.tex:59`). -/
def compare (lam : List ℕ) (pdata : List ℚ) : Bool :=
  ((List.range pdata.length).map (evalGotzmannAt lam)) == pdata

/-- Exact polynomial-interpolation characterization of `compare` (`main.tex:54, 59`):
whenever `deg(gotzmannPoly lam) ≤ deg(p)`, `compare lam (generateDataPoints p) = true` iff
`p = gotzmannPoly lam`. -/
theorem compare_eq_true_iff {p : ℚ[X]} {lam : List ℕ}
    (hdeg : (gotzmannPoly lam).natDegree ≤ p.natDegree) :
    compare lam (generateDataPoints p) = true ↔ p = gotzmannPoly lam := by
  simp only [compare, beq_iff_eq, length_generateDataPoints]
  rw [generateDataPoints, evalList]
  constructor
  · intro h
    refine eq_of_natDegree_le_of_eval_range_eq le_rfl hdeg fun j hj ↦ ?_
    have hget := congrArg (fun l : List ℚ ↦ l[j]?) h
    simp only [List.getElem?_map, List.getElem?_range (Finset.mem_range.mp hj),
      Option.map_some, Option.some.injEq] at hget
    rw [← evalGotzmannAt_eq_eval_gotzmannPoly, hget]
  · rintro rfl
    refine List.map_congr_left fun x _ ↦ evalGotzmannAt_eq_eval_gotzmannPoly lam x

/-! ## Algorithm 1: Naive Recovery Algorithm (`main.tex:63-86`) -/

/-- Exact ordered list of candidate partitions searched by Algorithm 1 (`main.tex:69-82`):
first `[n + 1]`, then `(n + 1) :: s` for `j = 1, ..., rmax - 1` and `s ∈ nonIncrSeqs j (n + 1)`. -/
def naiveCandidates (n rmax : ℕ) : List (List ℕ) :=
  [n + 1] :: ((List.range (rmax - 1)).flatMap fun k ↦
    (nonIncrSeqs (k + 1) (n + 1)).map ((n + 1) :: ·))

/-- Membership characterization for `naiveCandidates n rmax` (for `1 ≤ rmax`). -/
theorem mem_naiveCandidates_iff {n rmax : ℕ} (hrmax : 1 ≤ rmax) (lam : List ℕ) :
    lam ∈ naiveCandidates n rmax ↔
      ∃ hne : lam ≠ [],
        IsGotzmannPartition lam ∧ lam.head hne = n + 1 ∧ lam.length ≤ rmax := by
  simp only [naiveCandidates, List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro (rfl | ⟨k, hk, s, hs, rfl⟩)
    · exact ⟨List.cons_ne_nil _ _,
        isGotzmannPartition_cons.mpr ⟨by omega, by simp, isGotzmannPartition_nil⟩, rfl, hrmax⟩
    · rcases (mem_nonIncrSeqs_iff (k + 1) (n + 1) s).mp hs with ⟨hslen, hspw, hsmem⟩
      refine ⟨List.cons_ne_nil _ _,
        isGotzmannPartition_cons.mpr ⟨by omega, fun b hb ↦ (hsmem b hb).2,
          (isGotzmannPartition_iff s).mpr ⟨hspw, fun b hb ↦ (hsmem b hb).1⟩⟩,
        rfl, by simp [hslen]; omega⟩
  · rintro ⟨hne, hlam, hhead, hlen⟩
    cases lam with
    | nil => exact absurd rfl hne
    | cons a s =>
      simp only [List.head_cons] at hhead
      subst hhead
      cases s with
      | nil => exact Or.inl rfl
      | cons b t =>
        have hcons := isGotzmannPartition_cons.mp hlam
        have hsG := (isGotzmannPartition_iff (b :: t)).mp hcons.2.2
        refine Or.inr ⟨t.length, by simp at hlen; omega, b :: t, ?_, rfl⟩
        exact (mem_nonIncrSeqs_iff (t.length + 1) (n + 1) (b :: t)).mpr
          ⟨rfl, hsG.1, fun c hc ↦ ⟨hsG.2 c hc, hcons.2.1 c hc⟩⟩

/-- **Algorithm 1** (`main.tex:63-84`): Naive Recovery Algorithm.
Searches `naiveCandidates p.natDegree rmax` and returns the first partition matching
`generateDataPoints p` via `compare`. -/
noncomputable def naiveRecover (p : ℚ[X]) (rmax : ℕ) : Option (List ℕ) :=
  let pdata := generateDataPoints p
  (naiveCandidates p.natDegree rmax).find? fun lam ↦ compare lam pdata

/-- Soundness of Algorithm 1 (`main.tex:63-85`): if `1 ≤ rmax` and `naiveRecover p rmax = some lam`,
then `lam` is a valid Gotzmann partition of length `≤ rmax` with `p = gotzmannPoly lam`. -/
theorem naiveRecover_sound {p : ℚ[X]} {rmax : ℕ} {lam : List ℕ} (hrmax : 1 ≤ rmax)
    (h : naiveRecover p rmax = some lam) :
    IsGotzmannPartition lam ∧ lam.length ≤ rmax ∧ p = gotzmannPoly lam := by
  rw [naiveRecover] at h
  have hmem := List.mem_of_find?_eq_some h
  have hcmp := List.find?_some h
  rcases (mem_naiveCandidates_iff hrmax lam).mp hmem with ⟨hne, hlam, hhead, hlen⟩
  have hdeg : (gotzmannPoly lam).natDegree = p.natDegree := by
    have hlead := gotzmannPoly_leading_data hlam hne
    rw [hlead.2.1, hhead]
    omega
  exact ⟨hlam, hlen, (compare_eq_true_iff hdeg.le).mp hcmp⟩

/-- Bounded completeness of Algorithm 1 (`main.tex:67, 86`): for any nonempty Gotzmann partition
`lam` with `lam.length ≤ rmax`, `naiveRecover (gotzmannPoly lam) rmax = some lam`. -/
theorem naiveRecover_complete {lam : List ℕ} {rmax : ℕ}
    (hlam : IsGotzmannPartition lam) (hne : lam ≠ []) (hlen : lam.length ≤ rmax) :
    naiveRecover (gotzmannPoly lam) rmax = some lam := by
  have hrmax : 1 ≤ rmax := by
    cases lam with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen; omega
  have hlead := gotzmannPoly_leading_data hlam hne
  have ha1 : 1 ≤ lam.head hne := ((isGotzmannPartition_iff lam).mp hlam).2 _ (List.head_mem hne)
  have hmem : lam ∈ naiveCandidates (gotzmannPoly lam).natDegree rmax :=
    (mem_naiveCandidates_iff hrmax lam).mpr
      ⟨hne, hlam, by rw [hlead.2.1]; omega, hlen⟩
  have hcmp : compare lam (generateDataPoints (gotzmannPoly lam)) = true :=
    (compare_eq_true_iff le_rfl).mpr rfl
  have hex : (naiveRecover (gotzmannPoly lam) rmax).isSome := by
    rw [naiveRecover, List.find?_isSome]
    exact ⟨lam, hmem, hcmp⟩
  rcases Option.isSome_iff_exists.mp hex with ⟨mu, hmu⟩
  have hsound := naiveRecover_sound hrmax hmu
  have heq : lam = mu := gotzmannPoly_injective hlam hsound.1 hsound.2.2
  rwa [← heq] at hmu

/-- Limitation witness for Algorithm 1 (`main.tex:86`): for any user-supplied bound `rmax ≥ 1`,
the constant Hilbert polynomial `p = rmax + 1 = gotzmannPoly (replicate (rmax + 1) 1)` cannot be
recovered by `naiveRecover p rmax`. -/
theorem naiveRecover_limitation {rmax : ℕ} (hrmax : 1 ≤ rmax) :
    let lam := List.replicate (rmax + 1) 1
    let p : ℚ[X] := C ((rmax + 1 : ℕ) : ℚ)
    IsGotzmannPartition lam ∧ p = gotzmannPoly lam ∧ naiveRecover p rmax = none := by
  intro lam p
  have hlam : IsGotzmannPartition lam :=
    (isGotzmannPartition_iff lam).mpr ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
      fun a ha ↦ by rw [List.eq_of_mem_replicate ha]⟩
  have hp : p = gotzmannPoly lam := by
    rw [gotzmannPoly_eq_sum]
    have hterm : ∀ i : Fin lam.length, gotzmannTerm (lam.get i) i.val = 1 := by
      intro i
      have hget : lam.get i = 1 := by simp [lam]
      rw [hget]
      refine eq_of_eval_nat_eq fun x ↦ ?_
      rw [eval_gotzmannTerm]
      simp
    simp_rw [hterm]
    simp [p, lam]
  refine ⟨hlam, hp, ?_⟩
  cases hres : naiveRecover p rmax with
  | none => rfl
  | some mu =>
    exfalso
    have hsound := naiveRecover_sound hrmax hres
    have heq : lam = mu := gotzmannPoly_injective hlam hsound.1 (hp.symm.trans hsound.2.2)
    have hlen : lam.length ≤ rmax := heq ▸ hsound.2.1
    simp [lam] at hlen

/-! ## Complexity Analysis of Algorithm 1 (`main.tex:87-91`) -/

/-- Exact binomial-coefficient cost of `compare lam pdata` for a polynomial of degree `d`,
parameterized by the cost `cb n k` of computing `choose n k` (`main.tex:87-88`):
`∑_{x=0}^d ∑_{i=1}^{|lam|} cb (x + lam_i - i) (lam_i - 1)`. -/
def compareCost (cb : ℤ → ℕ → ℕ) (d : ℕ) (lam : List ℕ) : ℕ :=
  ∑ x ∈ Finset.range (d + 1),
    ∑ i : Fin lam.length,
      cb ((x : ℤ) + (lam.get i : ℤ) - ((i.val + 1 : ℕ) : ℤ)) (lam.get i - 1)

/-- Explicit sum formula for `compareCost`. -/
theorem compareCost_eq_sum (cb : ℤ → ℕ → ℕ) (d : ℕ) (lam : List ℕ) :
    compareCost cb d lam =
      ∑ x ∈ Finset.range (d + 1),
        ∑ i : Fin lam.length,
          cb ((x : ℤ) + (lam.get i : ℤ) - ((i.val + 1 : ℕ) : ℤ)) (lam.get i - 1) := by
  rfl

/-- `compareCost` vanishes on the empty partition `[]`. -/
@[simp]
theorem compareCost_nil (cb : ℤ → ℕ → ℕ) (d : ℕ) : compareCost cb d [] = 0 := by
  simp [compareCost]

/-- Under unit binomial cost (`cb = 1`), `compareCost` equals `(d + 1) * lam.length`. -/
theorem compareCost_const (d : ℕ) (lam : List ℕ) :
    compareCost (fun _ _ ↦ 1) d lam = (d + 1) * lam.length := by
  simp [compareCost]

/-- Exact binomial-coefficient cost accumulated while scanning a candidate list until the first
matching partition (or exhaustion of the list). -/
def naiveScanBinomCost (cb : ℤ → ℕ → ℕ) (d : ℕ) (pdata : List ℚ) : List (List ℕ) → ℕ
  | [] => 0
  | lam :: rest =>
      compareCost cb d lam + if compare lam pdata then 0 else naiveScanBinomCost cb d pdata rest

/-- Exact binomial-coefficient cost incurred by Algorithm 1 on input `(p, rmax)`. -/
noncomputable def naiveActualBinomCost (cb : ℤ → ℕ → ℕ) (p : ℚ[X]) (rmax : ℕ) : ℕ :=
  naiveScanBinomCost cb p.natDegree (generateDataPoints p) (naiveCandidates p.natDegree rmax)

/-- Worst-case binomial-coefficient cost of Algorithm 1 (scanning all candidates in
`naiveCandidates n rmax`). -/
def naiveWorstBinomCost (cb : ℤ → ℕ → ℕ) (n rmax : ℕ) : ℕ :=
  ((naiveCandidates n rmax).map (compareCost cb n)).sum

private theorem naiveScanBinomCost_le_sum (cb : ℤ → ℕ → ℕ) (d : ℕ) (pdata : List ℚ)
    (l : List (List ℕ)) :
    naiveScanBinomCost cb d pdata l ≤ (l.map (compareCost cb d)).sum := by
  induction l with
  | nil => simp [naiveScanBinomCost]
  | cons lam rest ih =>
    simp only [naiveScanBinomCost, List.map_cons, List.sum_cons]
    split_ifs <;> omega

/-- The actual binomial cost of Algorithm 1 is bounded by its worst-case cost. -/
theorem naiveActualBinomCost_le_worst (cb : ℤ → ℕ → ℕ) (p : ℚ[X]) (rmax : ℕ) :
    naiveActualBinomCost cb p rmax ≤ naiveWorstBinomCost cb p.natDegree rmax :=
  naiveScanBinomCost_le_sum cb p.natDegree (generateDataPoints p)
    (naiveCandidates p.natDegree rmax)

private theorem compareCost_le_naiveScanBinomCost_of_find? (cb : ℤ → ℕ → ℕ) (d : ℕ)
    (pdata : List ℚ) (l : List (List ℕ)) {lam : List ℕ}
    (h : l.find? (fun mu ↦ compare mu pdata) = some lam) :
    compareCost cb d lam ≤ naiveScanBinomCost cb d pdata l := by
  induction l with
  | nil => simp at h
  | cons mu rest ih =>
    simp only [List.find?_cons] at h
    simp only [naiveScanBinomCost]
    cases hcmp : compare mu pdata
    · simp only [hcmp, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have := ih h
      omega
    · simp only [hcmp, ↓reduceIte, Option.some.injEq] at h ⊢
      subst h
      omega

/-- Whenever Algorithm 1 recovers `lam`, it pays at least `compareCost cb p.natDegree lam`
(`main.tex:220`). -/
theorem compareCost_le_naiveActualBinomCost_of_some (cb : ℤ → ℕ → ℕ) {p : ℚ[X]} {rmax : ℕ}
    {lam : List ℕ} (h : naiveRecover p rmax = some lam) :
    compareCost cb p.natDegree lam ≤ naiveActualBinomCost cb p rmax :=
  compareCost_le_naiveScanBinomCost_of_find? cb p.natDegree (generateDataPoints p)
    (naiveCandidates p.natDegree rmax) h

private theorem list_sum_map_le_mul {α : Type*} (l : List α) (f : α → ℕ) (M : ℕ)
    (hM : ∀ x ∈ l, f x ≤ M) :
    (l.map f).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hx : f x ≤ M := hM x (List.mem_cons_self ..)
    have ht : (t.map f).sum ≤ t.length * M :=
      ih fun y hy ↦ hM y (List.mem_cons_of_mem x hy)
    nlinarith

/-- Loop portion (`j = 1, ..., rmax - 1`) of Algorithm 1's worst-case binomial-evaluation cost. -/
def naiveLoopBinomCost (cb : ℤ → ℕ → ℕ) (n rmax : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 (rmax - 1),
    ((nonIncrSeqs j (n + 1)).map fun s ↦ compareCost cb n ((n + 1) :: s)).sum

/-- Total loop cost of Algorithm 1 (combining candidate generation `j * |nonIncrSeqs j (n + 1)|`
and `compareCost` across `j = 1, ..., rmax - 1`, `main.tex:89-91`). -/
def naiveLoopTotalCost (cb : ℤ → ℕ → ℕ) (n rmax : ℕ) : ℕ :=
  (∑ j ∈ Finset.Icc 1 (rmax - 1), j * (nonIncrSeqs j (n + 1)).length) +
    naiveLoopBinomCost cb n rmax

private theorem list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun x ↦ (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Decomposition of `naiveWorstBinomCost` into the initial `[n + 1]` check plus the `j = 1..rmax-1`
loop (`main.tex:69-82`). -/
theorem naiveWorstBinomCost_eq (cb : ℤ → ℕ → ℕ) (n rmax : ℕ) :
    naiveWorstBinomCost cb n rmax =
      compareCost cb n [n + 1] + naiveLoopBinomCost cb n rmax := by
  simp only [naiveWorstBinomCost, naiveCandidates, List.map_cons, List.sum_cons,
    List.map_flatMap, List.map_map, naiveLoopBinomCost]
  congr 1
  rw [list_sum_flatMap]
  have hsum : ∀ (m : ℕ) (f : ℕ → ℕ),
      ((List.range m).map f).sum = ∑ k ∈ Finset.range m, f k := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp
  rw [hsum]
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro k₁ _ k₂ _ h; omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _
    rfl

/-- **Worst-case binomial complexity bound of Algorithm 1** (`main.tex:90-91`):
given any per-size upper bound `M j` on `compareCost cb n ((n + 1) :: s)` for
`s ∈ nonIncrSeqs j (n + 1)`, the loop binomial cost satisfies
`naiveLoopBinomCost cb n rmax ≤ ∑ j ∈ Icc 1 (rmax - 1), j * choose (n + j + 2) j * M j`. -/
theorem naiveLoopBinomCost_le (cb : ℤ → ℕ → ℕ) (n rmax : ℕ) (M : ℕ → ℕ)
    (hM : ∀ j ∈ Finset.Icc 1 (rmax - 1),
      ∀ s ∈ nonIncrSeqs j (n + 1), compareCost cb n ((n + 1) :: s) ≤ M j) :
    naiveLoopBinomCost cb n rmax ≤
      ∑ j ∈ Finset.Icc 1 (rmax - 1), j * (n + j + 2).choose j * M j := by
  rw [naiveLoopBinomCost]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have h1 := list_sum_map_le_mul (nonIncrSeqs j (n + 1))
    (fun s ↦ compareCost cb n ((n + 1) :: s)) (M j) (hM j hj)
  have hlen : (nonIncrSeqs j (n + 1)).length ≤ (n + j + 2).choose j := by
    have h := length_nonIncrSeqs_le (m := j) (n := n + 1) (by omega)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  have h2 : (nonIncrSeqs j (n + 1)).length * M j ≤ (n + j + 2).choose j * M j :=
    Nat.mul_le_mul_right (M j) hlen
  have h3 : (n + j + 2).choose j * M j ≤ j * (n + j + 2).choose j * M j := by
    calc (n + j + 2).choose j * M j = 1 * (n + j + 2).choose j * M j := by ring
      _ ≤ j * (n + j + 2).choose j * M j :=
          Nat.mul_le_mul_right (M j) (Nat.mul_le_mul_right _ hj1)
  exact h1.trans (h2.trans h3)

/-- **Combined worst-case complexity bound of Algorithm 1** (`main.tex:89-91`):
combining weak-composition generation and `compare` calls, if `1 ≤ M j` bounds `compareCost` at
size `j + 1`, then
`naiveLoopTotalCost cb n rmax ≤ 2 * ∑ j ∈ Icc 1 (rmax - 1), j * choose (n + j + 2) j * M j`. -/
theorem naiveLoopTotalCost_le (cb : ℤ → ℕ → ℕ) (n rmax : ℕ) (M : ℕ → ℕ)
    (hM_pos : ∀ j ∈ Finset.Icc 1 (rmax - 1), 1 ≤ M j)
    (hM : ∀ j ∈ Finset.Icc 1 (rmax - 1),
      ∀ s ∈ nonIncrSeqs j (n + 1), compareCost cb n ((n + 1) :: s) ≤ M j) :
    naiveLoopTotalCost cb n rmax ≤
      2 * ∑ j ∈ Finset.Icc 1 (rmax - 1), j * (n + j + 2).choose j * M j := by
  rw [naiveLoopTotalCost, two_mul]
  refine Nat.add_le_add ?_ (naiveLoopBinomCost_le cb n rmax M hM)
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hlen : (nonIncrSeqs j (n + 1)).length ≤ (n + j + 2).choose j := by
    have h := length_nonIncrSeqs_le (m := j) (n := n + 1) (by omega)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  have h1 : j * (nonIncrSeqs j (n + 1)).length ≤ j * (n + j + 2).choose j :=
    Nat.mul_le_mul_left j hlen
  have h2 : j * (n + j + 2).choose j ≤ j * (n + j + 2).choose j * M j :=
    Nat.le_mul_of_pos_right _ (hM_pos j hj)
  exact h1.trans h2

/-- Under unit binomial cost (`cb = 1`), the exact worst-case binomial cost of Algorithm 1 is
`(n + 1) + ∑_{j=1}^{rmax-1} choose (n + j) j * (n + 1) * (j + 1)`. -/
theorem naiveWorstBinomCost_const (n rmax : ℕ) :
    naiveWorstBinomCost (fun _ _ ↦ 1) n rmax =
      (n + 1) + ∑ j ∈ Finset.Icc 1 (rmax - 1), (n + j).choose j * ((n + 1) * (j + 1)) := by
  rw [naiveWorstBinomCost_eq, compareCost_const, List.length_singleton, mul_one, naiveLoopBinomCost]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst : ∀ s ∈ nonIncrSeqs j (n + 1),
      compareCost (fun _ _ ↦ 1) n ((n + 1) :: s) = (n + 1) * (j + 1) := by
    intro s hs
    rw [compareCost_const, List.length_cons, ((mem_nonIncrSeqs_iff j (n + 1) s).mp hs).1]
  rw [List.map_congr_left hconst, List.map_const', List.sum_replicate, smul_eq_mul,
    length_nonIncrSeqs j (n + 1) (by omega)]
  have hsub : n + 1 + j - 1 = n + j := by omega
  rw [hsub]

end Papers.arxiv_2405_12886
