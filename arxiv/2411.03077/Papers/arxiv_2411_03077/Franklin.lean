module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Carlson, Brian Hopkins, James A.
   Sellers, "Enumeration modulo 4 of overpartitions wherein only even parts can be overlined",
   arXiv:2411.03077, https://arxiv.org/abs/2411.03077, DOI:
   https://doi.org/10.47443/dml.2024.130. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03077.Defs

/-!
# Euler's Pentagonal Number Theorem, Franklin's Involution, and Legendre's Identity

Formal power series formulation of Euler's pentagonal number theorem in terms of
$\omega_m = m(3m + 1)/2$, explicit construction of Franklin's exceptional pentagonal partitions and
Ferrers-diagram involution on distinct-part partitions, combinatorial derivation of Legendre's
parity-difference identity for $q^e(n) - q^o(n)$, worked examples, and complete modulo-$4$ interval
characterizations of the exceptional pentagonal partitions, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_03077.hasSum_omega_pentagonalSeries`,
  `Papers.arxiv_2411_03077.tprod_one_sub_X_pow_eq_tsum_omega`:
  Euler's pentagonal number theorem $\prod_{i \ge 1} (1 - X^i) = \sum_{j \in \mathbb{Z}} (-1)^j
  X^{\omega_j}$ in `PowerSeries.WithPiTopology`.
- `Papers.arxiv_2411_03077.franklinExceptional`,
  `Papers.arxiv_2411_03077.franklinExceptional_mem_distincts`,
  `Papers.arxiv_2411_03077.card_parts_franklinExceptional`,
  `Papers.arxiv_2411_03077.even_card_parts_franklinExceptional_iff`,
  `Papers.arxiv_2411_03077.neg_one_pow_card_parts_franklinExceptional`:
  Franklin's exceptional distinct-part partition of $\omega_m$ (`(2t, \dots, t + 1)` for
  $m = t \ge 0$ and `(2t - 1, \dots, t)` for $m = -t < 0$) and its length and parity properties.
- `Papers.arxiv_2411_03077.franklinSlope`, `Papers.arxiv_2411_03077.franklinMap`,
  `Papers.arxiv_2411_03077.franklinMap_mem_distincts`,
  `Papers.arxiv_2411_03077.franklinMap_involutive`,
  `Papers.arxiv_2411_03077.franklinMap_franklinMap`,
  `Papers.arxiv_2411_03077.franklinMap_franklinExceptional`,
  `Papers.arxiv_2411_03077.franklinMap_eq_self_iff`,
  `Papers.arxiv_2411_03077.franklinMap_ne_self_of_not_omega`,
  `Papers.arxiv_2411_03077.card_parts_franklinMap_of_ne`,
  `Papers.arxiv_2411_03077.even_card_parts_franklinMap_iff_of_ne`:
  Franklin's Ferrers-diagram involution on `Nat.Partition.distincts n`, its fixed-point
  characterization at `franklinExceptional m`, and its unit length change away from fixed points.
- `Papers.arxiv_2411_03077.qeCount_sub_qoCount_omega`,
  `Papers.arxiv_2411_03077.qeCount_sub_qoCount_of_not_omega`,
  `Papers.arxiv_2411_03077.qeCount_sub_qoCount`:
  combinatorial proof of Legendre's identity $q^e(n) - q^o(n) = (-1)^m$ when $n = \omega_m$ and
  $0$ otherwise.
- `Papers.arxiv_2411_03077.franklinMap_fourteen_example`,
  `Papers.arxiv_2411_03077.sort_parts_franklinExceptional_neg_three`,
  `Papers.arxiv_2411_03077.sort_parts_franklinExceptional_two`,
  `Papers.arxiv_2411_03077.qeCount_nine_and_qoCount_nine`,
  `Papers.arxiv_2411_03077.franklin_exceptional_interval_discrepancy_at_zero`,
  `Papers.arxiv_2411_03077.parts_franklinExceptional_four_mul_of_nonneg`,
  `Papers.arxiv_2411_03077.parts_franklinExceptional_four_mul_of_neg`,
  `Papers.arxiv_2411_03077.parts_franklinExceptional_four_mul_add_one_of_nonneg`,
  `Papers.arxiv_2411_03077.parts_franklinExceptional_four_mul_add_one_of_neg`,
  `Papers.arxiv_2411_03077.parts_franklinExceptional_four_mul_add_two_of_nonneg`,
  `Papers.arxiv_2411_03077.parts_franklinExceptional_four_mul_add_two_of_neg`,
  `Papers.arxiv_2411_03077.parts_franklinExceptional_four_mul_add_three_of_nonneg`,
  `Papers.arxiv_2411_03077.parts_franklinExceptional_four_mul_add_three_of_neg`:
  worked examples and repaired interval parametrizations for $\omega_{4k + r}$.

## Source correspondence

Source file: `main.tex` (arXiv:2411.03077v1):

- §2.1 `\eqref{penteq}` (lines 190–194): `hasSum_omega_pentagonalSeries`,
  `tprod_one_sub_X_pow_eq_tsum_omega`.
- §2.1 `\eqref{legeq}` (lines 194–198): `qeCount_sub_qoCount_omega`,
  `qeCount_sub_qoCount_of_not_omega`, `qeCount_sub_qoCount`, and $q^e(9) = q^o(9) = 4$
  (`qeCount_nine_and_qoCount_nine`).
- §2.1, Figure 1, and Table 2 (lines 199–236): `franklinExceptional`, `franklinSlope`,
  `franklinMap`, `franklinMap_involutive`, `franklinMap_eq_self_iff`, `(6, 5, 3) \mapsto
  (5, 4, 3, 2)` (`franklinMap_fourteen_example`), $\omega_{-3} = 12$ with unpaired partition
  `(5, 4, 3)` (`sort_parts_franklinExceptional_neg_three`), and $\omega_2 = 7$ with unpaired
  partition `(4, 3)` (`sort_parts_franklinExceptional_two`).
- §4, proof of Theorem 4 (lines 471–475): interval characterizations of `franklinExceptional`
  for indices $4k$, $4k + 1$, $4k + 2$, and $4k + 3$.

## Formalization Notes

In `main.tex` (arXiv:2411.03077v1), §4, proof of Theorem 4
(lines 472–474), the inline list descriptions of Franklin's exceptional partition of $\omega_m$ for
$m = 4k + r$ omit negation on negative-$k$ endpoints (`(8k - 1, \dots, 4k)` and
`(8k + 1, \dots, 4k + 1)` for $k < 0$, which evaluate to negative integers at $k = -1$) and shift
endpoints on $\omega_{4k + 2}$ and $\omega_{4k + 3}$ (`(8k + 4, \dots, 4k + 2)` or
`(8k + 5, \dots, 4k + 3)`, and `(8k + 6, \dots, 4k + 3)` or `(8k + 7, \dots, 4k + 4)`, whose sums
at $k = 0$ do not equal $\omega_2 = 7$ or $\omega_3 = 15$). This is witnessed by
`franklin_exceptional_interval_discrepancy_at_zero`, and the exact intervals for all $4k + r$
($0 \le k$ and $k < 0$) are given by `parts_franklinExceptional_four_mul_*`. The statement and
conclusion of Theorem 4 are unaffected because in every case `franklinExceptional (4 * k + r)` is
the unique fixed point of `franklinMap` on `Nat.Partition.distincts (omega (4 * k + r))`.
-/

@[expose] public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2411_03077

/-! ### Euler's Pentagonal Number Theorem -/

/-- Euler's pentagonal number series indexed via $\omega_j = j(3j + 1)/2$ converges in
`PowerSeries.WithPiTopology` to `PowerSeries.pentagonalSeries R`. -/
theorem hasSum_omega_pentagonalSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun j : ℤ ↦ (j.negOnePow : R⟦X⟧) * PowerSeries.X ^ omega j)
      (PowerSeries.pentagonalSeries R) := by
  refine (((Equiv.neg ℤ).hasSum_iff (f := fun k : ℤ ↦
    (k.negOnePow : R⟦X⟧) * PowerSeries.X ^ pentagonal k)).mpr
      (PowerSeries.WithPiTopology.hasSum_pentagonalSeries R)).congr_fun fun j ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Equiv.neg_apply, Int.negOnePow_neg, ← omega_eq_pentagonal_neg]

/-- Formal power series identity $\prod_{i \ge 1} (1 - X^i) = \sum_{j \in \mathbb{Z}} (-1)^j
X^{\omega_j}$ over any Hausdorff topological commutative ring `R`. -/
theorem tprod_one_sub_X_pow_eq_tsum_omega (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    (∏' i : ℕ, (1 - PowerSeries.X ^ (i + 1) : R⟦X⟧)) =
      ∑' j : ℤ, (j.negOnePow : R⟦X⟧) * PowerSeries.X ^ omega j := by
  rw [PowerSeries.WithPiTopology.tprod_one_sub_X_pow,
    (hasSum_omega_pentagonalSeries R).tsum_eq]

/-! ### Strictly Decreasing Contiguous Intervals and List Helpers -/

private def ofList (n : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = n) :
    Nat.Partition n where
  parts := l
  parts_pos ha := hl _ (Multiset.mem_coe.mp ha)
  parts_sum := (Multiset.sum_coe l).trans hs

private theorem sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

private theorem eq_rec_of_parts_eq {a b : ℕ} {p : Nat.Partition a} {q : Nat.Partition b}
    (h : b = a) (hp : p.parts = q.parts) : p = h ▸ q := by
  subst h; exact Nat.Partition.ext hp

/-- Strictly decreasing contiguous list `[a + m - 1, ..., a]` of length `m` ending at `a`. -/
private def countdown (a : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => (a + k) :: countdown a k

private theorem length_countdown (a m : ℕ) : (countdown a m).length = m := by
  induction m with | zero => rfl | succ _ ih => simp [countdown, ih]

private theorem mem_countdown {a m x : ℕ} : x ∈ countdown a m ↔ a ≤ x ∧ x < a + m := by
  induction m with
  | zero => simp [countdown]
  | succ _ ih => simp only [countdown, List.mem_cons, ih]; omega

private theorem pairwise_gt_countdown (a m : ℕ) : (countdown a m).Pairwise (· > ·) := by
  induction m with
  | zero => simp [countdown]
  | succ _ ih =>
    exact List.pairwise_cons.mpr ⟨fun _ hy ↦ by have := mem_countdown.mp hy; omega, ih⟩

private theorem nodup_countdown (a m : ℕ) : (countdown a m).Nodup :=
  (pairwise_gt_countdown a m).imp fun h ↦ Nat.ne_of_gt h

private theorem getLastD_countdown_succ (a k : ℕ) : (countdown a (k + 1)).getLastD 0 = a := by
  induction k with
  | zero => rfl
  | succ j ih => exact ih

private theorem two_mul_sum_countdown (a m : ℕ) :
    2 * (countdown a m).sum + m = m * (2 * a + m) := by
  induction m with | zero => simp [countdown] | succ _ ih => simp [countdown]; linarith

private theorem coe_countdown_eq_Icc_val (a b : ℕ) :
    ((countdown a (b + 1 - a) : List ℕ) : Multiset ℕ) = (Finset.Icc a b).val := by
  refine ((Multiset.coe_nodup.mpr (nodup_countdown a _)).ext (Finset.Icc a b).nodup).mpr fun x ↦ ?_
  rw [Multiset.mem_coe, mem_countdown, Finset.mem_val, Finset.mem_Icc]; omega

private theorem sort_Icc_val (a b : ℕ) :
    (Finset.Icc a b).val.sort (· ≥ ·) = countdown a (b + 1 - a) := by
  rw [← coe_countdown_eq_Icc_val]
  exact sort_coe_of_pairwise ((pairwise_gt_countdown a _).imp fun h ↦ Nat.le_of_lt h)

private theorem two_mul_sum_Icc_val (a b : ℕ) :
    2 * (Finset.Icc a b).val.sum + (b + 1 - a) = (b + 1 - a) * (2 * a + (b + 1 - a)) := by
  rw [← coe_countdown_eq_Icc_val, Multiset.sum_coe]
  exact two_mul_sum_countdown a (b + 1 - a)

/-! ### Franklin's Exceptional Pentagonal Partitions -/

private theorem franklinExceptional_pos (m : ℤ) :
    ∀ a ∈ (if 0 ≤ m then (Finset.Icc (m.toNat + 1) (2 * m.toNat)).val
      else (Finset.Icc (-m).toNat (2 * (-m).toNat - 1)).val), 0 < a := by
  intro a ha
  split_ifs at ha <;> { have := Finset.mem_Icc.mp (Finset.mem_val.mp ha); omega }

private theorem franklinExceptional_sum (m : ℤ) :
    (if 0 ≤ m then (Finset.Icc (m.toNat + 1) (2 * m.toNat)).val
      else (Finset.Icc (-m).toNat (2 * (-m).toNat - 1)).val).sum = omega m := by
  have h2 := two_mul_natCast_omega m
  split_ifs with hm
  · set t := m.toNat
    have hmt : (t : ℤ) = m := Int.toNat_of_nonneg hm
    have hsum := two_mul_sum_Icc_val (t + 1) (2 * t)
    rw [show 2 * t + 1 - (t + 1) = t by omega] at hsum
    have hsumZ : 2 * ((Finset.Icc (t + 1) (2 * t)).val.sum : ℤ) + (t : ℤ) =
        (t : ℤ) * (2 * ((t : ℤ) + 1) + (t : ℤ)) := by exact_mod_cast hsum
    rw [hmt] at hsumZ
    exact Int.ofNat.inj (by linarith : ((Finset.Icc (t + 1) (2 * t)).val.sum : ℤ) = omega m)
  · set t := (-m).toNat
    have hmt : (t : ℤ) = -m := Int.toNat_of_nonneg (by omega)
    have hsum := two_mul_sum_Icc_val t (2 * t - 1)
    rw [show 2 * t - 1 + 1 - t = t by omega] at hsum
    have hsumZ : 2 * ((Finset.Icc t (2 * t - 1)).val.sum : ℤ) + (t : ℤ) =
        (t : ℤ) * (2 * (t : ℤ) + (t : ℤ)) := by exact_mod_cast hsum
    have hprod : (t : ℤ) * (2 * (t : ℤ) + (t : ℤ)) - (t : ℤ) = m * (3 * m + 1) := by
      rw [hmt]; ring
    exact Int.ofNat.inj (by linarith : ((Finset.Icc t (2 * t - 1)).val.sum : ℤ) = omega m)

/-- Franklin's exceptional distinct-part partition of the generalized pentagonal number `omega m`:
when `0 ≤ m` (with `t = m.toNat`), its parts are `2t, 2t - 1, ..., t + 1`; when `m < 0` (with
`t = (-m).toNat`), its parts are `2t - 1, 2t - 2, ..., t`. -/
def franklinExceptional (m : ℤ) : Nat.Partition (omega m) where
  parts :=
    if 0 ≤ m then (Finset.Icc (m.toNat + 1) (2 * m.toNat)).val
    else (Finset.Icc (-m).toNat (2 * (-m).toNat - 1)).val
  parts_pos ha := by exact franklinExceptional_pos m _ ha
  parts_sum := by exact franklinExceptional_sum m

/-- Definitional unfolding of the parts of `franklinExceptional`. -/
theorem parts_franklinExceptional_def (m : ℤ) :
    (franklinExceptional m).parts =
      if 0 ≤ m then (Finset.Icc (m.toNat + 1) (2 * m.toNat)).val
      else (Finset.Icc (-m).toNat (2 * (-m).toNat - 1)).val :=
  rfl

/-- For `0 ≤ m`, the parts of `franklinExceptional m` are `(Finset.Icc (m.toNat + 1)
(2 * m.toNat)).val`. -/
theorem parts_franklinExceptional_of_nonneg {m : ℤ} (hm : 0 ≤ m) :
    (franklinExceptional m).parts = (Finset.Icc (m.toNat + 1) (2 * m.toNat)).val := by
  rw [parts_franklinExceptional_def]; split_ifs; rfl

/-- For `m < 0`, the parts of `franklinExceptional m` are `(Finset.Icc (-m).toNat
(2 * (-m).toNat - 1)).val`. -/
theorem parts_franklinExceptional_of_neg {m : ℤ} (hm : m < 0) :
    (franklinExceptional m).parts = (Finset.Icc (-m).toNat (2 * (-m).toNat - 1)).val := by
  rw [parts_franklinExceptional_def]; split_ifs <;> first | rfl | omega

/-- At `m = 0`, `franklinExceptional 0` has empty parts multiset. -/
@[simp]
theorem parts_franklinExceptional_zero : (franklinExceptional 0).parts = 0 := by
  rw [parts_franklinExceptional_of_nonneg le_rfl]; rfl

/-- Every `franklinExceptional m` is a distinct-part partition of `omega m`. -/
theorem franklinExceptional_mem_distincts (m : ℤ) :
    franklinExceptional m ∈ Nat.Partition.distincts (omega m) := by
  rw [Nat.Partition.distincts, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [parts_franklinExceptional_def]; split_ifs <;> exact (Finset.Icc _ _).nodup

/-- The number of parts of `franklinExceptional m` is `m.natAbs`. -/
@[simp]
theorem card_parts_franklinExceptional (m : ℤ) :
    (franklinExceptional m).parts.card = m.natAbs := by
  rw [parts_franklinExceptional_def]
  split_ifs with hm
  · change (Finset.Icc (m.toNat + 1) (2 * m.toNat)).card = m.natAbs; rw [Nat.card_Icc]; omega
  · change (Finset.Icc (-m).toNat (2 * (-m).toNat - 1)).card = m.natAbs; rw [Nat.card_Icc]; omega

/-- The length of `franklinExceptional m` is even if and only if `m` is even. -/
theorem even_card_parts_franklinExceptional_iff (m : ℤ) :
    Even (franklinExceptional m).parts.card ↔ Even m := by
  rw [card_parts_franklinExceptional, Int.natAbs_even]

/-- The length parity sign `(-1) ^ #(franklinExceptional m).parts` equals `(m.negOnePow : ℤ)`. -/
theorem neg_one_pow_card_parts_franklinExceptional (m : ℤ) :
    (-1 : ℤ) ^ (franklinExceptional m).parts.card = (m.negOnePow : ℤ) := by
  rw [card_parts_franklinExceptional]
  have h := Int.coe_negOnePow ℤ m
  rw [Int.cast_id] at h
  exact h.symm

/-! ### List-Level Ferrers-Diagram Slope and Franklin Involution -/

private def IsStrictDecPos (l : List ℕ) : Prop :=
  l.Pairwise (· > ·) ∧ ∀ a ∈ l, 0 < a

private theorem isStrictDecPos_sort_of_mem_distincts {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Nat.Partition.distincts n) : IsStrictDecPos (p.parts.sort (· ≥ ·)) := by
  have hnodup : (p.parts.sort (· ≥ ·)).Nodup := by
    rw [← Multiset.coe_nodup, Multiset.sort_eq]; simpa [Nat.Partition.distincts] using hp
  have hge := Multiset.pairwise_sort p.parts (· ≥ ·)
  exact ⟨(hge.and hnodup).imp fun h ↦ Nat.lt_of_le_of_ne h.1 h.2.symm,
    fun _ ha ↦ p.parts_pos (Multiset.mem_sort (· ≥ ·) |>.mp ha)⟩

private def slopeLen : List ℕ → ℕ
  | [] => 0
  | [_] => 1
  | a :: c :: rest => if a = c + 1 then 1 + slopeLen (c :: rest) else 1

private theorem one_le_slopeLen_of_ne_nil {l : List ℕ} (hl : l ≠ []) : 1 ≤ slopeLen l := by
  rcases l with _ | ⟨a, _ | ⟨c, rest⟩⟩
  · exact absurd rfl hl
  · exact le_rfl
  · simp only [slopeLen]; split_ifs <;> omega

private theorem slopeLen_le_length (l : List ℕ) : slopeLen l ≤ l.length := by
  induction l with
  | nil => simp [slopeLen]
  | cons a rest ih =>
    rcases rest with _ | ⟨c, rest'⟩
    · simp [slopeLen]
    · simp only [slopeLen, List.length_cons] at ih ⊢; split_ifs <;> omega

private theorem slopeLen_le_slopeLen_append (l t : List ℕ) :
    slopeLen l ≤ slopeLen (l ++ t) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    rcases rest with _ | ⟨c, rest'⟩
    · exact one_le_slopeLen_of_ne_nil (by simp)
    · have hih : slopeLen (c :: rest') ≤ slopeLen (c :: (rest' ++ t)) := ih
      simp only [List.cons_append, slopeLen]; split_ifs <;> omega

private theorem le_slopeLen_of_le_length_of_le_append {l t : List ℕ} {k : ℕ}
    (hlen : k ≤ l.length) (happ : k ≤ slopeLen (l ++ t)) : k ≤ slopeLen l := by
  induction l generalizing k with
  | nil => simp [Nat.eq_zero_of_le_zero hlen]
  | cons a rest ih =>
    rcases rest with _ | ⟨c, rest'⟩
    · simp only [List.length_singleton] at hlen; simpa [slopeLen] using hlen
    · simp only [List.cons_append, slopeLen] at happ ⊢
      split_ifs at happ ⊢ with hstep
      · rcases k with _ | k'
        · exact Nat.zero_le _
        · have happ' : k' ≤ slopeLen ((c :: rest') ++ t) := by
            simpa only [List.cons_append] using (by omega : k' ≤ slopeLen (c :: (rest' ++ t)))
          have hih := ih (by simp at hlen; omega) happ'
          omega
      · exact happ

private theorem slopeLen_countdown (a m : ℕ) : slopeLen (countdown a m) = m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rcases k with _ | j
    · rfl
    · change slopeLen ((a + (j + 1)) :: (a + j) :: countdown a j) = j + 2
      rw [slopeLen]; split_ifs <;> [ (change 1 + slopeLen (countdown a (j + 1)) = j + 2; omega);
        omega ]

private theorem eq_countdown_of_slopeLen_eq_length {l : List ℕ} (h : slopeLen l = l.length) :
    l = countdown (l.getLastD 0) l.length := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rcases rest with _ | ⟨c, rest'⟩
    · simp [countdown]
    · simp only [slopeLen, List.length_cons] at h
      split_ifs at h with hstep
      · have heq := ih (by simp; omega)
        have hhead : c = (c :: rest').getLastD 0 + rest'.length := by
          simpa [countdown] using congrArg List.head? heq
        change a :: c :: rest' = ((c :: rest').getLastD 0 + (rest'.length + 1)) ::
          countdown ((c :: rest').getLastD 0) (rest'.length + 1)
        simp only [List.length_cons] at heq
        rw [← heq]; congr 1; omega
      · omega

private theorem le_slopeLen_iff_diag_nat (l : List ℕ) (s : ℕ) :
    s ≤ slopeLen l ↔
      s ≤ l.length ∧ ∀ (i : ℕ) (hi : i < l.length) (h0 : 0 < l.length),
        i < s → l[i]'hi + i = l[0]'h0 := by
  induction l generalizing s with
  | nil => simp [slopeLen]
  | cons a rest ih =>
    rcases rest with _ | ⟨c, rest'⟩
    · simp only [slopeLen, List.length_singleton]
      refine ⟨fun hs ↦ ⟨hs, fun i hi _ _ ↦ ?_⟩, And.left⟩
      rcases i with _ | i; · rfl
      omega
    · rcases s with _ | s'
      · simp
      · simp only [slopeLen]
        split_ifs with hstep
        · rw [Nat.add_comm 1 (slopeLen (c :: rest')), Nat.add_le_add_iff_right, ih s']
          constructor
          · rintro ⟨hs_len, hdiag⟩
            refine ⟨by simp; omega, fun i hi _ his ↦ ?_⟩
            rcases i with _ | j
            · simp
            · have hj : j < (c :: rest').length := by simp at hi; omega
              have hrec := hdiag j hj (by simp) (by omega)
              change (c :: rest')[j]'hj + (j + 1) = a
              change (c :: rest')[j]'hj + j = c at hrec
              omega
          · rintro ⟨hs_len, hdiag⟩
            refine ⟨by simp at hs_len; omega, fun j hj _ hjs ↦ ?_⟩
            have hj1 : j + 1 < (a :: c :: rest').length := by
              simp only [List.length_cons] at hj ⊢; omega
            have hrec := hdiag (j + 1) hj1 (by simp) (by omega)
            change (c :: rest')[j]'hj + j = c
            change (c :: rest')[j]'hj + (j + 1) = a at hrec
            omega
        · constructor
          · intro hs
            have hs0 : s' = 0 := by omega
            subst hs0
            refine ⟨by simp, fun i _ _ his ↦ ?_⟩
            rcases i with _ | _; · rfl
            omega
          · rintro ⟨_, hdiag⟩
            by_contra! hs_pos
            have h1 := hdiag 1 (by simp) (by simp) (by omega)
            change c + 1 = a at h1
            exact hstep h1.symm

private def addFirst : ℕ → List ℕ → List ℕ
  | 0, l => l
  | _, [] => []
  | k + 1, a :: rest => (a + 1) :: addFirst k rest

private def subFirst : ℕ → List ℕ → List ℕ
  | 0, l => l
  | _, [] => []
  | k + 1, a :: rest => (a - 1) :: subFirst k rest

private theorem addFirst_nil (k : ℕ) : addFirst k [] = [] := by cases k <;> rfl

private theorem addFirst_ne_nil (k : ℕ) {l : List ℕ} (hl : l ≠ []) : addFirst k l ≠ [] := by
  rcases l with _ | ⟨a, rest⟩; · exact absurd rfl hl
  cases k <;> simp [addFirst]

private theorem take_map_add_append_drop (k : ℕ) (l : List ℕ) :
    (l.take k).map (· + 1) ++ l.drop k = addFirst k l := by
  induction k generalizing l with
  | zero => rfl
  | succ j ih =>
    rcases l with _ | ⟨a, rest⟩; · rfl
    simp only [List.take_succ_cons, List.map_cons, List.drop_succ_cons, List.cons_append,
      addFirst, ih rest]

private theorem take_map_sub_append_drop (k : ℕ) (l : List ℕ) :
    (l.take k).map (· - 1) ++ l.drop k = subFirst k l := by
  induction k generalizing l with
  | zero => rfl
  | succ j ih =>
    rcases l with _ | ⟨a, rest⟩; · rfl
    simp only [List.take_succ_cons, List.map_cons, List.drop_succ_cons, List.cons_append,
      subFirst, ih rest]

private theorem length_addFirst (k : ℕ) (l : List ℕ) : (addFirst k l).length = l.length := by
  induction k generalizing l with
  | zero => rfl
  | succ _ ih => rcases l with _ | ⟨_, _⟩ <;> simp [addFirst, ih]

private theorem length_subFirst (k : ℕ) (l : List ℕ) : (subFirst k l).length = l.length := by
  induction k generalizing l with
  | zero => rfl
  | succ _ ih => rcases l with _ | ⟨_, _⟩ <;> simp [subFirst, ih]

private theorem sum_addFirst {k : ℕ} {l : List ℕ} (hk : k ≤ l.length) :
    (addFirst k l).sum = l.sum + k := by
  induction k generalizing l with
  | zero => simp [addFirst]
  | succ j ih =>
    rcases l with _ | ⟨a, rest⟩; · simp at hk
    have hih := ih (l := rest) (by simp at hk; omega)
    simp only [addFirst, List.sum_cons, hih]; omega

private theorem sum_subFirst {k : ℕ} {l : List ℕ} (hk : k ≤ l.length)
    (hpos : ∀ a ∈ l, 0 < a) : (subFirst k l).sum + k = l.sum := by
  induction k generalizing l with
  | zero => simp [subFirst]
  | succ j ih =>
    rcases l with _ | ⟨a, rest⟩; · simp at hk
    have ha : 0 < a := hpos a List.mem_cons_self
    have hih := ih (l := rest) (by simp at hk; omega)
      (fun b hb ↦ hpos b (List.mem_cons_of_mem a hb))
    simp only [subFirst, List.sum_cons]; omega

private theorem subFirst_addFirst (k : ℕ) (l : List ℕ) : subFirst k (addFirst k l) = l := by
  induction k generalizing l with
  | zero => rfl
  | succ _ ih => rcases l with _ | ⟨_, _⟩ <;> simp [addFirst, subFirst, ih]

private theorem addFirst_subFirst (k : ℕ) {l : List ℕ} (hpos : ∀ a ∈ l, 0 < a) :
    addFirst k (subFirst k l) = l := by
  induction k generalizing l with
  | zero => rfl
  | succ j ih =>
    rcases l with _ | ⟨a, rest⟩; · rfl
    have ha : 0 < a := hpos a List.mem_cons_self
    simp only [subFirst, addFirst, ih (fun b hb ↦ hpos b (List.mem_cons_of_mem a hb))]
    congr 1; omega

private theorem mem_addFirst_le {k : ℕ} {l : List ℕ} {x : ℕ} (hx : x ∈ addFirst k l) :
    ∃ y ∈ l, x = y ∨ x = y + 1 := by
  induction k generalizing l x with
  | zero => exact ⟨x, hx, Or.inl rfl⟩
  | succ j ih =>
    rcases l with _ | ⟨a, rest⟩; · simp [addFirst] at hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨a, List.mem_cons_self, Or.inr rfl⟩
    · obtain ⟨y, hy, hyx⟩ := ih hx'; exact ⟨y, List.mem_cons_of_mem a hy, hyx⟩

private theorem mem_subFirst_le {k : ℕ} {l : List ℕ} {x : ℕ} (hx : x ∈ subFirst k l) :
    ∃ y ∈ l, x = y ∨ x = y - 1 := by
  induction k generalizing l x with
  | zero => exact ⟨x, hx, Or.inl rfl⟩
  | succ j ih =>
    rcases l with _ | ⟨a, rest⟩; · simp [subFirst] at hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨a, List.mem_cons_self, Or.inr rfl⟩
    · obtain ⟨y, hy, hyx⟩ := ih hx'; exact ⟨y, List.mem_cons_of_mem a hy, hyx⟩

private theorem pairwise_gt_addFirst (k : ℕ) {l : List ℕ} (hl : l.Pairwise (· > ·)) :
    (addFirst k l).Pairwise (· > ·) := by
  induction k generalizing l with
  | zero => exact hl
  | succ j ih =>
    rcases l with _ | ⟨a, rest⟩; · simp [addFirst]
    rw [List.pairwise_cons] at hl
    refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, ih hl.2⟩
    obtain ⟨y, hy, hxy | hxy⟩ := mem_addFirst_le hx <;> { have := hl.1 y hy; omega }

private theorem isStrictDecPos_addFirst (k : ℕ) {l : List ℕ} (hl : IsStrictDecPos l) :
    IsStrictDecPos (addFirst k l) := by
  refine ⟨pairwise_gt_addFirst k hl.1, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, hxy | hxy⟩ := mem_addFirst_le hx <;> { have := hl.2 y hy; omega }

private theorem slopeLen_addFirst {k : ℕ} {l : List ℕ} (hl : l.Pairwise (· > ·))
    (hk1 : 1 ≤ k) (hks : k ≤ slopeLen l) : slopeLen (addFirst k l) = k := by
  induction k generalizing l with
  | zero => omega
  | succ j ih =>
    rcases j with _ | j'
    · rcases l with _ | ⟨a, _ | ⟨c, rest⟩⟩
      · simp [slopeLen] at hks
      · rfl
      · rw [List.pairwise_cons] at hl; have := hl.1 c List.mem_cons_self
        change slopeLen ((a + 1) :: c :: rest) = 1; rw [slopeLen]; split_ifs <;> omega
    · rcases l with _ | ⟨a, _ | ⟨c, rest⟩⟩
      · simp [slopeLen] at hks
      · simp [slopeLen] at hks
      · simp only [slopeLen] at hks
        split_ifs at hks with hstep
        · rw [List.pairwise_cons] at hl
          have hih := ih hl.2 (by omega) (by omega)
          change slopeLen ((a + 1) :: (c + 1) :: addFirst j' rest) = j' + 2
          rw [slopeLen]
          split_ifs
          · change 1 + slopeLen (addFirst (j' + 1) (c :: rest)) = j' + 2; omega
          · omega
        · omega

private theorem getLastD_cons_of_ne_nil {x : ℕ} {m : List ℕ} (hm : m ≠ []) :
    (x :: m).getLastD 0 = m.getLastD 0 := by
  rcases m with _ | ⟨_, _⟩; · exact absurd rfl hm
  rfl

private theorem getLastD_addFirst_ge {k : ℕ} {l : List ℕ} (hl : l ≠ []) :
    l.getLastD 0 ≤ (addFirst k l).getLastD 0 := by
  induction k generalizing l with
  | zero => exact le_rfl
  | succ j ih =>
    rcases l with _ | ⟨a, _ | ⟨c, rest'⟩⟩
    · exact absurd rfl hl
    · simp [addFirst, addFirst_nil]
    · change (c :: rest').getLastD 0 ≤ ((a + 1) :: addFirst j (c :: rest')).getLastD 0
      rw [getLastD_cons_of_ne_nil (addFirst_ne_nil j (List.cons_ne_nil c rest'))]
      exact ih (List.cons_ne_nil c rest')

private theorem getLastD_addFirst_length {l : List ℕ} (hl : l ≠ []) :
    (addFirst l.length l).getLastD 0 = l.getLastD 0 + 1 := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a rest ih =>
    rcases rest with _ | ⟨c, rest'⟩; · rfl
    change ((a + 1) :: addFirst (c :: rest').length (c :: rest')).getLastD 0 =
      (c :: rest').getLastD 0 + 1
    rw [getLastD_cons_of_ne_nil (addFirst_ne_nil _ (List.cons_ne_nil c rest'))]
    exact ih (List.cons_ne_nil c rest')

private theorem pairwise_gt_subFirst_slopeLen {l : List ℕ} (hl : IsStrictDecPos l) :
    (subFirst (slopeLen l) l).Pairwise (· > ·) := by
  rcases hl with ⟨hpw, hpos⟩
  induction l with
  | nil => simp [slopeLen, subFirst]
  | cons a rest ih =>
    rcases rest with _ | ⟨c, rest'⟩; · simp [slopeLen, subFirst]
    rw [List.pairwise_cons] at hpw
    have hac : a > c := hpw.1 c List.mem_cons_self
    have hcpos : 0 < c := hpos c (List.mem_cons_of_mem a List.mem_cons_self)
    simp only [slopeLen]
    split_ifs with hstep
    · have hih := ih hpw.2 (fun x hx ↦ hpos x (List.mem_cons_of_mem a hx))
      have hs1 : 1 ≤ slopeLen (c :: rest') := one_le_slopeLen_of_ne_nil (by simp)
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : slopeLen (c :: rest') ≠ 0)
      rw [Nat.add_comm 1 (slopeLen (c :: rest')), hk]
      rw [hk] at hih
      change ((c - 1) :: subFirst k rest').Pairwise (· > ·) at hih
      change ((a - 1) :: (c - 1) :: subFirst k rest').Pairwise (· > ·)
      rw [List.pairwise_cons] at hih ⊢
      refine ⟨fun y hy ↦ ?_, List.pairwise_cons.mpr hih⟩
      rcases List.mem_cons.mp hy with rfl | hy' <;> [omega; { have := hih.1 y hy'; omega }]
    · change ((a - 1) :: c :: rest').Pairwise (· > ·)
      refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, hpw.2⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · rw [List.pairwise_cons] at hpw; have := hpw.2.1 y hy'; omega

private theorem slopeLen_le_slopeLen_subFirst {l : List ℕ} (hl : IsStrictDecPos l) :
    slopeLen l ≤ slopeLen (subFirst (slopeLen l) l) := by
  rcases hl with ⟨hpw, hpos⟩
  induction l with
  | nil => simp [slopeLen, subFirst]
  | cons a rest ih =>
    rcases rest with _ | ⟨c, rest'⟩; · simp [slopeLen, subFirst]
    rw [List.pairwise_cons] at hpw
    have hcpos : 0 < c := hpos c (List.mem_cons_of_mem a List.mem_cons_self)
    simp only [slopeLen]
    split_ifs with hstep
    · have hih := ih hpw.2 (fun x hx ↦ hpos x (List.mem_cons_of_mem a hx))
      have hs1 : 1 ≤ slopeLen (c :: rest') := one_le_slopeLen_of_ne_nil (by simp)
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : slopeLen (c :: rest') ≠ 0)
      rw [Nat.add_comm 1 (slopeLen (c :: rest')), hk]
      rw [hk] at hih
      change k + 1 + 1 ≤ slopeLen ((a - 1) :: (c - 1) :: subFirst k rest')
      rw [slopeLen]
      split_ifs
      · change k + 1 + 1 ≤ 1 + slopeLen (subFirst (k + 1) (c :: rest')); omega
      · omega
    · exact one_le_slopeLen_of_ne_nil (by simp [subFirst])

private theorem subFirst_append_of_le {k : ℕ} {r t : List ℕ} (hk : k ≤ r.length) :
    subFirst k (r ++ t) = subFirst k r ++ t := by
  induction k generalizing r with
  | zero => rfl
  | succ j ih =>
    rcases r with _ | ⟨a, rest⟩; · simp at hk
    simp [subFirst, ih (r := rest) (by simp at hk; omega)]

private theorem dropLast_append_getLastD {l : List ℕ} (hl : l ≠ []) :
    l.dropLast ++ [l.getLastD 0] = l := by
  have heq : l.getLastD 0 = l.getLast hl := by
    rw [List.getLastD_eq_getLast? (a := 0), List.getLast?_eq_some_getLast hl]; rfl
  rw [heq]; exact List.dropLast_append_getLast hl

private theorem getLastD_mem {l : List ℕ} (hl : l ≠ []) : l.getLastD 0 ∈ l := by
  have h : l.getLastD 0 ∈ l.dropLast ++ [l.getLastD 0] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  rwa [dropLast_append_getLastD hl] at h

private theorem gt_getLastD_of_mem_dropLast {l : List ℕ} (hpw : l.Pairwise (· > ·))
    (hl : l ≠ []) {y : ℕ} (hy : y ∈ l.dropLast) : l.getLastD 0 < y := by
  rw [← dropLast_append_getLastD hl, List.pairwise_append] at hpw
  exact hpw.2.2 y hy (l.getLastD 0) (List.mem_singleton_self _)

private def isFranklinExceptionalList (l : List ℕ) : Bool :=
  let s := slopeLen l
  let b := l.getLastD 0
  let k := l.length
  l.isEmpty || (s == k && (b == k || b == k + 1))

private theorem isFranklinExceptionalList_eq_true_iff (l : List ℕ) :
    isFranklinExceptionalList l = true ↔
      l = [] ∨
        (slopeLen l = l.length ∧ (l.getLastD 0 = l.length ∨ l.getLastD 0 = l.length + 1)) := by
  simp [isFranklinExceptionalList, Bool.or_eq_true, Bool.and_eq_true]

private def franklinListMap (l : List ℕ) : List ℕ :=
  if isFranklinExceptionalList l then l
  else
    let s := slopeLen l
    let b := l.getLastD 0
    if b ≤ s then addFirst b l.dropLast
    else subFirst s l ++ [s]

private theorem franklinListMap_of_false {l : List ℕ} (h : isFranklinExceptionalList l = false) :
    franklinListMap l =
      if l.getLastD 0 ≤ slopeLen l then addFirst (l.getLastD 0) l.dropLast
      else subFirst (slopeLen l) l ++ [slopeLen l] := by
  unfold franklinListMap; rw [h]; rfl

private theorem franklinListMap_of_true {l : List ℕ} (h : isFranklinExceptionalList l = true) :
    franklinListMap l = l := by
  unfold franklinListMap; rw [h]; rfl

private theorem franklinListMap_caseA_props {l : List ℕ} (hl : IsStrictDecPos l)
    (hexc : isFranklinExceptionalList l = false) (hle : l.getLastD 0 ≤ slopeLen l) :
    let b := l.getLastD 0
    let l' := addFirst b l.dropLast
    l ≠ [] ∧ 1 ≤ b ∧ b ≤ l.dropLast.length ∧ b ≤ slopeLen l.dropLast ∧
      IsStrictDecPos l' ∧ l'.sum = l.sum ∧ l'.length + 1 = l.length ∧
      isFranklinExceptionalList l' = false ∧ slopeLen l' < l'.getLastD 0 ∧
      subFirst (slopeLen l') l' ++ [slopeLen l'] = l := by
  have hexc' : ¬ (l = [] ∨ (slopeLen l = l.length ∧
      (l.getLastD 0 = l.length ∨ l.getLastD 0 = l.length + 1))) := by
    rw [← isFranklinExceptionalList_eq_true_iff, hexc]; decide
  push Not at hexc'
  rcases hexc' with ⟨hne, hnot_exc⟩
  set b := l.getLastD 0
  set r := l.dropLast
  have hb_pos : 1 ≤ b := hl.2 b (getLastD_mem hne)
  have hslen : slopeLen l ≤ l.length := slopeLen_le_length l
  have hb_lt_len : b < l.length := by
    rcases Nat.lt_or_eq_of_le (hle.trans hslen) with hlt | heq; · exact hlt
    exfalso; exact (hnot_exc (by omega)).1 heq
  have hl_split : r ++ [b] = l := dropLast_append_getLastD hne
  have hr_len : r.length + 1 = l.length := by simpa using congrArg List.length hl_split
  have hb_le_r : b ≤ r.length := by omega
  have hr_ne : r ≠ [] := fun hr0 ↦ by simp [hr0] at hb_le_r; omega
  have hr_pw : r.Pairwise (· > ·) := by
    have hpw := hl.1; rw [← hl_split, List.pairwise_append] at hpw; exact hpw.1
  have hr_strict : IsStrictDecPos r :=
    ⟨hr_pw, fun x hx ↦ hl.2 x (by rw [← hl_split]; exact List.mem_append_left _ hx)⟩
  have hb_le_sr : b ≤ slopeLen r :=
    le_slopeLen_of_le_length_of_le_append hb_le_r (by rwa [hl_split])
  have hl'_len : (addFirst b r).length = r.length := length_addFirst b r
  have hl'_sum : (addFirst b r).sum = l.sum := by
    have h1 := sum_addFirst hb_le_r
    have h2 := congrArg List.sum hl_split
    simp only [List.sum_append, List.sum_singleton] at h2; omega
  have hsl' : slopeLen (addFirst b r) = b := slopeLen_addFirst hr_pw hb_pos hb_le_sr
  have hc_gt_b : b < r.getLastD 0 := gt_getLastD_of_mem_dropLast hl.1 hne (getLastD_mem hr_ne)
  have hb'_ge_c : r.getLastD 0 ≤ (addFirst b r).getLastD 0 := getLastD_addFirst_ge hr_ne
  have hl'_not_exc : isFranklinExceptionalList (addFirst b r) = false := by
    rw [Bool.eq_false_iff, Ne, isFranklinExceptionalList_eq_true_iff]
    rintro (hl'_nil | ⟨hs_eq, hb'_eq⟩)
    · have : (addFirst b r).length = 0 := by simp [hl'_nil]
      omega
    · have hb'_val : (addFirst b r).getLastD 0 = r.getLastD 0 + 1 := by
        rw [show b = r.length by omega]; exact getLastD_addFirst_length hr_ne
      omega
  refine ⟨hne, hb_pos, hb_le_r, hb_le_sr, isStrictDecPos_addFirst b hr_strict, hl'_sum,
    by omega, hl'_not_exc, by omega, ?_⟩
  rw [hsl', subFirst_addFirst, hl_split]

private theorem franklinListMap_caseB_props {l : List ℕ} (hl : IsStrictDecPos l)
    (hexc : isFranklinExceptionalList l = false) (hlt : slopeLen l < l.getLastD 0) :
    let s := slopeLen l
    let l' := subFirst s l ++ [s]
    l ≠ [] ∧ 1 ≤ s ∧ IsStrictDecPos l' ∧ l'.sum = l.sum ∧ l'.length = l.length + 1 ∧
      isFranklinExceptionalList l' = false ∧ l'.getLastD 0 ≤ slopeLen l' ∧
      addFirst (l'.getLastD 0) l'.dropLast = l := by
  have hexc' : ¬ (l = [] ∨ (slopeLen l = l.length ∧
      (l.getLastD 0 = l.length ∨ l.getLastD 0 = l.length + 1))) := by
    rw [← isFranklinExceptionalList_eq_true_iff, hexc]; decide
  push Not at hexc'
  rcases hexc' with ⟨hne, hnot_exc⟩
  set s := slopeLen l
  set b := l.getLastD 0
  have hs1 : 1 ≤ s := one_le_slopeLen_of_ne_nil hne
  have hslen : s ≤ l.length := slopeLen_le_length l
  have hgt_s : ∀ x ∈ subFirst s l, s < x := by
    intro x hx
    rcases Nat.lt_or_eq_of_le hslen with hs_lt | hs_eq
    · set r := l.dropLast
      have hl_split : r ++ [b] = l := dropLast_append_getLastD hne
      have hr_len : r.length + 1 = l.length := by simpa using congrArg List.length hl_split
      rw [← hl_split, subFirst_append_of_le (by omega), List.mem_append] at hx
      rcases hx with hxr | hxb
      · obtain ⟨y, hy, _ | _⟩ := mem_subFirst_le hxr <;>
          { have := gt_getLastD_of_mem_dropLast hl.1 hne hy; omega }
      · simp only [List.mem_singleton] at hxb; omega
    · have hb_ge : s + 2 ≤ b := by have := hnot_exc hs_eq; omega
      obtain ⟨y, hy, _ | _⟩ := mem_subFirst_le hx <;>
        · rw [← dropLast_append_getLastD hne, List.mem_append] at hy
          rcases hy with hyr | hyb
          · have := gt_getLastD_of_mem_dropLast hl.1 hne hyr; omega
          · simp only [List.mem_singleton] at hyb; omega
  have hl'_pw : (subFirst s l ++ [s]).Pairwise (· > ·) :=
    List.pairwise_append.mpr ⟨pairwise_gt_subFirst_slopeLen hl, List.pairwise_singleton _ _,
      fun x hx _ hy ↦ (List.mem_singleton.mp hy) ▸ hgt_s x hx⟩
  have hl'_pos : ∀ x ∈ subFirst s l ++ [s], 0 < x := fun x hx ↦ by
    rcases List.mem_append.mp hx with hx1 | hx2
    · have := hgt_s x hx1; omega
    · simp only [List.mem_singleton] at hx2; omega
  have hl'_len : (subFirst s l ++ [s]).length = l.length + 1 := by simp [length_subFirst]
  have hb'_eq : (subFirst s l ++ [s]).getLastD 0 = s := by simp
  have hl'_not_exc : isFranklinExceptionalList (subFirst s l ++ [s]) = false := by
    rw [Bool.eq_false_iff, Ne, isFranklinExceptionalList_eq_true_iff]
    rintro (hl'_nil | ⟨_, hb'_exc⟩)
    · have : (subFirst s l ++ [s]).length = 0 := by simp [hl'_nil]
      omega
    · omega
  refine ⟨hne, hs1, ⟨hl'_pw, hl'_pos⟩, by simp [sum_subFirst hslen hl.2], hl'_len, hl'_not_exc,
    by rw [hb'_eq]
       exact (slopeLen_le_slopeLen_subFirst hl).trans (slopeLen_le_slopeLen_append _ _),
    ?_⟩
  rw [hb'_eq, List.dropLast_concat]
  exact addFirst_subFirst s hl.2

private theorem franklinListMap_strictDecPos {l : List ℕ} (hl : IsStrictDecPos l) :
    IsStrictDecPos (franklinListMap l) := by
  rcases h : isFranklinExceptionalList l with _ | _
  · rw [franklinListMap_of_false h]
    split_ifs with hle
    · exact (franklinListMap_caseA_props hl h hle).2.2.2.2.1
    · exact (franklinListMap_caseB_props hl h (not_le.mp hle)).2.2.1
  · rw [franklinListMap_of_true h]; exact hl

private theorem franklinListMap_sum {l : List ℕ} (hl : IsStrictDecPos l) :
    (franklinListMap l).sum = l.sum := by
  rcases h : isFranklinExceptionalList l with _ | _
  · rw [franklinListMap_of_false h]
    split_ifs with hle
    · exact (franklinListMap_caseA_props hl h hle).2.2.2.2.2.1
    · exact (franklinListMap_caseB_props hl h (not_le.mp hle)).2.2.2.1
  · rw [franklinListMap_of_true h]

private theorem franklinListMap_involutive {l : List ℕ} (hl : IsStrictDecPos l) :
    franklinListMap (franklinListMap l) = l := by
  rcases h : isFranklinExceptionalList l with _ | _
  · rw [franklinListMap_of_false h]
    split_ifs with hle
    · obtain ⟨_, _, _, _, _, _, _, hnot', hlt', hinv⟩ := franklinListMap_caseA_props hl h hle
      rw [franklinListMap_of_false hnot']
      split_ifs
      · exfalso; omega
      · exact hinv
    · obtain ⟨_, _, _, _, _, hnot', hle', hinv⟩ :=
        franklinListMap_caseB_props hl h (not_le.mp hle)
      rw [franklinListMap_of_false hnot']
      split_ifs
      exact hinv
  · rw [franklinListMap_of_true h, franklinListMap_of_true h]

private theorem franklinListMap_eq_self_iff {l : List ℕ} (hl : IsStrictDecPos l) :
    franklinListMap l = l ↔ isFranklinExceptionalList l = true := by
  refine ⟨fun heq ↦ ?_, franklinListMap_of_true⟩
  rcases h : isFranklinExceptionalList l with _ | _
  · exfalso
    rw [franklinListMap_of_false h] at heq
    split_ifs at heq with hle
    · have hlen := (franklinListMap_caseA_props hl h hle).2.2.2.2.2.2.1; rw [heq] at hlen; omega
    · have hlen := (franklinListMap_caseB_props hl h (not_le.mp hle)).2.2.2.2.1
      rw [heq] at hlen; omega
  · rfl

/-! ### Franklin's Involution on `Nat.Partition.distincts n` -/

/-- Length of the connected rightmost diagonal starting at the top row of the Ferrers diagram of
`p`, defined on `l = p.parts.sort (· ≥ ·)` as the largest `s ≤ l.length` such that each of the
first `s` rows satisfies `l[i] + i = l[0]`. -/
def franklinSlope {n : ℕ} (p : Nat.Partition n) : ℕ :=
  let l := p.parts.sort (· ≥ ·)
  ((Finset.range (l.length + 1)).filter fun s ↦
    ∀ (i : Fin l.length) (h0 : 0 < l.length), i.1 < s → l[i] + i.1 = l[0]'h0).max' ⟨0, by simp⟩

/-- Definitional unfolding of `franklinSlope`. -/
theorem franklinSlope_def {n : ℕ} (p : Nat.Partition n) :
    franklinSlope p =
      let l := p.parts.sort (· ≥ ·)
      ((Finset.range (l.length + 1)).filter fun s ↦
        ∀ (i : Fin l.length) (h0 : 0 < l.length), i.1 < s → l[i] + i.1 = l[0]'h0).max'
          ⟨0, by simp⟩ :=
  rfl

private theorem franklinSlope_eq_slopeLen {n : ℕ} (p : Nat.Partition n) :
    franklinSlope p = slopeLen (p.parts.sort (· ≥ ·)) := by
  rw [franklinSlope_def]
  set l := p.parts.sort (· ≥ ·)
  refine le_antisymm (Finset.max'_le _ _ _ fun s hs ↦ ?_) (Finset.le_max' _ _ ?_)
  · rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hs
    exact (le_slopeLen_iff_diag_nat l s).mpr ⟨hs.1, fun i hi h0 his ↦ hs.2 ⟨i, hi⟩ h0 his⟩
  · rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    have hd := (le_slopeLen_iff_diag_nat l (slopeLen l)).mp le_rfl
    exact ⟨hd.1, fun i h0 his ↦ hd.2 i.1 i.2 h0 his⟩

/-- Ferrers-diagram rightmost-diagonal characterization of `franklinSlope p`: for
`l = p.parts.sort (· ≥ ·)`, `s ≤ franklinSlope p` holds if and only if `s ≤ l.length` and each of
the first `s` rows satisfies `l[i] + i = l[0]`. -/
theorem le_franklinSlope_iff {n : ℕ} (p : Nat.Partition n) (s : ℕ) :
    s ≤ franklinSlope p ↔
      s ≤ (p.parts.sort (· ≥ ·)).length ∧
        ∀ (i : Fin (p.parts.sort (· ≥ ·)).length)
          (h0 : 0 < (p.parts.sort (· ≥ ·)).length),
          i.1 < s → (p.parts.sort (· ≥ ·))[i] + i.1 = (p.parts.sort (· ≥ ·))[0]'h0 := by
  rw [franklinSlope_eq_slopeLen, le_slopeLen_iff_diag_nat]
  exact ⟨fun h ↦ ⟨h.1, fun i h0 his ↦ h.2 i.1 i.2 h0 his⟩,
    fun h ↦ ⟨h.1, fun i hi h0 his ↦ h.2 ⟨i, hi⟩ h0 his⟩⟩

private theorem franklinMap_parts_eq_franklinListMap {n : ℕ} (p : Nat.Partition n) :
    (let l := p.parts.sort (· ≥ ·)
     let s := franklinSlope p
     let b := l.getLastD 0
     let k := l.length
     if l.isEmpty || (s == k && (b == k || b == k + 1)) then l
     else if b ≤ s then (l.dropLast.take b).map (· + 1) ++ l.dropLast.drop b
     else (l.take s).map (· - 1) ++ l.drop s ++ [s]) =
      franklinListMap (p.parts.sort (· ≥ ·)) := by
  dsimp only
  rw [franklinSlope_eq_slopeLen, take_map_add_append_drop, take_map_sub_append_drop]; rfl

/-- Franklin's Ferrers-diagram involution on `Nat.Partition n`: on `Nat.Partition.distincts n` it
moves the smallest row onto the rightmost top diagonal when `b ≤ franklinSlope p` and moves the
rightmost top diagonal to a new smallest row when `franklinSlope p < b` (fixing the exceptional
pentagonal configurations), while acting as the identity outside `Nat.Partition.distincts n`. -/
def franklinMap {n : ℕ} (p : Nat.Partition n) : Nat.Partition n :=
  if hp : p ∈ Nat.Partition.distincts n then
    let l := p.parts.sort (· ≥ ·)
    let s := franklinSlope p
    let b := l.getLastD 0
    let k := l.length
    let l' :=
      if l.isEmpty || (s == k && (b == k || b == k + 1)) then l
      else if b ≤ s then (l.dropLast.take b).map (· + 1) ++ l.dropLast.drop b
      else (l.take s).map (· - 1) ++ l.drop s ++ [s]
    ⟨(l' : Multiset ℕ),
      by
        intro a ha
        rw [Multiset.mem_coe, show l' = franklinListMap (p.parts.sort (· ≥ ·)) from
          franklinMap_parts_eq_franklinListMap p] at ha
        exact (franklinListMap_strictDecPos (isStrictDecPos_sort_of_mem_distincts hp)).2 a ha,
      by
        rw [Multiset.sum_coe, show l' = franklinListMap (p.parts.sort (· ≥ ·)) from
          franklinMap_parts_eq_franklinListMap p,
          franklinListMap_sum (isStrictDecPos_sort_of_mem_distincts hp)]
        exact Nat.Partition.sum_sort_parts p⟩
  else p

/-- Definitional unfolding of the parts of `franklinMap p` when `p ∈ Nat.Partition.distincts n`. -/
theorem parts_franklinMap_of_mem_distincts {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Nat.Partition.distincts n) :
    (franklinMap p).parts =
      ((let l := p.parts.sort (· ≥ ·)
        let s := franklinSlope p
        let b := l.getLastD 0
        let k := l.length
        if l.isEmpty || (s == k && (b == k || b == k + 1)) then l
        else if b ≤ s then (l.dropLast.take b).map (· + 1) ++ l.dropLast.drop b
        else (l.take s).map (· - 1) ++ l.drop s ++ [s] : List ℕ) : Multiset ℕ) := by
  unfold franklinMap
  rw [dite_eq_left_of_eq_true (eq_true hp)]

private theorem sort_parts_franklinMap_of_mem_distincts {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Nat.Partition.distincts n) :
    (franklinMap p).parts.sort (· ≥ ·) = franklinListMap (p.parts.sort (· ≥ ·)) := by
  rw [parts_franklinMap_of_mem_distincts hp, franklinMap_parts_eq_franklinListMap]
  exact sort_coe_of_pairwise
    ((franklinListMap_strictDecPos (isStrictDecPos_sort_of_mem_distincts hp)).1.imp
      fun h ↦ Nat.le_of_lt h)

/-- Outside `Nat.Partition.distincts n`, `franklinMap` acts as the identity. -/
theorem franklinMap_of_notMem_distincts {n : ℕ} {p : Nat.Partition n}
    (hp : p ∉ Nat.Partition.distincts n) : franklinMap p = p := by
  unfold franklinMap
  exact dite_eq_right_of_eq_false (eq_false hp)

/-- `franklinMap` maps `Nat.Partition.distincts n` into `Nat.Partition.distincts n`. -/
theorem franklinMap_mem_distincts {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Nat.Partition.distincts n) : franklinMap p ∈ Nat.Partition.distincts n := by
  rw [Nat.Partition.distincts, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [← (franklinMap p).parts.sort_eq (· ≥ ·), Multiset.coe_nodup,
    sort_parts_franklinMap_of_mem_distincts hp]
  exact (franklinListMap_strictDecPos (isStrictDecPos_sort_of_mem_distincts hp)).1.imp
    fun h ↦ Nat.ne_of_gt h

/-- `franklinMap` is an involution on `Nat.Partition n`. -/
theorem franklinMap_involutive (n : ℕ) : Function.Involutive (franklinMap (n := n)) := by
  intro p
  by_cases hp : p ∈ Nat.Partition.distincts n
  · apply Nat.Partition.sort_parts_injective; dsimp only
    rw [sort_parts_franklinMap_of_mem_distincts (franklinMap_mem_distincts hp),
      sort_parts_franklinMap_of_mem_distincts hp]
    exact franklinListMap_involutive (isStrictDecPos_sort_of_mem_distincts hp)
  · rw [franklinMap_of_notMem_distincts hp, franklinMap_of_notMem_distincts hp]

/-- Applying `franklinMap` twice returns the original partition. -/
@[simp]
theorem franklinMap_franklinMap {n : ℕ} (p : Nat.Partition n) :
    franklinMap (franklinMap p) = p :=
  franklinMap_involutive n p

/-- Every exceptional pentagonal partition `franklinExceptional m` is fixed by `franklinMap`. -/
theorem franklinMap_franklinExceptional (m : ℤ) :
    franklinMap (franklinExceptional m) = franklinExceptional m := by
  have hp := franklinExceptional_mem_distincts m
  apply Nat.Partition.sort_parts_injective; dsimp only
  rw [sort_parts_franklinMap_of_mem_distincts hp,
    (franklinListMap_eq_self_iff (isStrictDecPos_sort_of_mem_distincts hp)).mpr]
  rw [isFranklinExceptionalList_eq_true_iff, parts_franklinExceptional_def]
  split_ifs with hm
  · rcases eq_or_lt_of_le hm with rfl | hmpos
    · exact Or.inl (by simp)
    · right
      set t := m.toNat
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : t ≠ 0)
      rw [sort_Icc_val, show 2 * t + 1 - (t + 1) = t by omega, hk, slopeLen_countdown,
        length_countdown, getLastD_countdown_succ]
      exact ⟨rfl, Or.inr (by omega)⟩
  · right
    set t := (-m).toNat
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : t ≠ 0)
    rw [sort_Icc_val, show 2 * t - 1 + 1 - t = t by omega, hk, slopeLen_countdown,
      length_countdown, getLastD_countdown_succ]
    exact ⟨rfl, Or.inl rfl⟩

/-- On `Nat.Partition.distincts n`, `franklinMap p = p` holds if and only if `n = omega m` for
some integer `m` and `p` is the corresponding exceptional partition `franklinExceptional m`. -/
theorem franklinMap_eq_self_iff {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Nat.Partition.distincts n) :
    franklinMap p = p ↔ ∃ m : ℤ, ∃ h : omega m = n, p = h ▸ franklinExceptional m := by
  constructor
  · intro heq
    rcases eq_or_ne (p.parts.sort (· ≥ ·)) [] with hl_nil | hne
    · have hparts : p.parts = (franklinExceptional 0).parts := by
        rw [← p.parts.sort_eq (· ≥ ·), hl_nil, parts_franklinExceptional_zero]; rfl
      have hn0 : omega 0 = n := by
        rw [← (franklinExceptional 0).parts_sum, ← hparts, p.parts_sum]
      exact ⟨0, hn0, eq_rec_of_parts_eq hn0 hparts⟩
    · have hsort : franklinListMap (p.parts.sort (· ≥ ·)) = p.parts.sort (· ≥ ·) := by
        rw [← sort_parts_franklinMap_of_mem_distincts hp, heq]
      have hexc :=
        (franklinListMap_eq_self_iff (isStrictDecPos_sort_of_mem_distincts hp)).mp hsort
      rw [isFranklinExceptionalList_eq_true_iff] at hexc
      rcases hexc with hl_nil | ⟨hsl, hlast⟩
      · exact absurd hl_nil hne
      · set k := (p.parts.sort (· ≥ ·)).length
        have hk1 : 1 ≤ k := List.length_pos_of_ne_nil hne
        have hl_cd : p.parts.sort (· ≥ ·) = countdown ((p.parts.sort (· ≥ ·)).getLastD 0) k :=
          eq_countdown_of_slopeLen_eq_length hsl
        rcases hlast with hbk | hbk1
        · set m : ℤ := -(k : ℤ)
          have hparts : p.parts = (franklinExceptional m).parts := by
            rw [parts_franklinExceptional_of_neg (by omega), show (-m).toNat = k by omega,
              ← p.parts.sort_eq (· ≥ ·), hl_cd, hbk,
              ← coe_countdown_eq_Icc_val k (2 * k - 1), show 2 * k - 1 + 1 - k = k by omega]
          have hn : omega m = n := by
            rw [← (franklinExceptional m).parts_sum, ← hparts, p.parts_sum]
          exact ⟨m, hn, eq_rec_of_parts_eq hn hparts⟩
        · set m : ℤ := (k : ℤ)
          have hparts : p.parts = (franklinExceptional m).parts := by
            rw [parts_franklinExceptional_of_nonneg (by omega), show m.toNat = k by omega,
              ← p.parts.sort_eq (· ≥ ·), hl_cd, hbk1,
              ← coe_countdown_eq_Icc_val (k + 1) (2 * k), show 2 * k + 1 - (k + 1) = k by omega]
          have hn : omega m = n := by
            rw [← (franklinExceptional m).parts_sum, ← hparts, p.parts_sum]
          exact ⟨m, hn, eq_rec_of_parts_eq hn hparts⟩
  · rintro ⟨m, hn, hp_eq⟩
    cases hn; rw [hp_eq]; exact franklinMap_franklinExceptional m

/-- When `n` is not a generalized pentagonal number, `franklinMap` has no fixed points on
`Nat.Partition.distincts n`. -/
theorem franklinMap_ne_self_of_not_omega {n : ℕ} (hn : ¬ ∃ m : ℤ, n = omega m)
    {p : Nat.Partition n} (hp : p ∈ Nat.Partition.distincts n) : franklinMap p ≠ p := by
  intro heq
  obtain ⟨m, hm, _⟩ := (franklinMap_eq_self_iff hp).mp heq
  exact hn ⟨m, hm.symm⟩

/-- For every non-fixed partition `p ∈ Nat.Partition.distincts n`, `franklinMap` changes the
number of parts by `±1`. -/
theorem card_parts_franklinMap_of_ne {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Nat.Partition.distincts n) (hne : franklinMap p ≠ p) :
    (franklinMap p).parts.card = p.parts.card + 1 ∨
      p.parts.card = (franklinMap p).parts.card + 1 := by
  have hl := isStrictDecPos_sort_of_mem_distincts hp
  have hnot_exc : isFranklinExceptionalList (p.parts.sort (· ≥ ·)) = false := by
    rw [Bool.eq_false_iff, Ne, ← franklinListMap_eq_self_iff hl]
    intro hlist; apply hne; apply Nat.Partition.sort_parts_injective; dsimp only
    rw [sort_parts_franklinMap_of_mem_distincts hp, hlist]
  rw [← Multiset.length_sort (s := (franklinMap p).parts) (r := (· ≥ ·)),
    ← Multiset.length_sort (s := p.parts) (r := (· ≥ ·)),
    sort_parts_franklinMap_of_mem_distincts hp, franklinListMap_of_false hnot_exc]
  split_ifs with hle
  · exact Or.inr (franklinListMap_caseA_props hl hnot_exc hle).2.2.2.2.2.2.1.symm
  · exact Or.inl (franklinListMap_caseB_props hl hnot_exc (not_le.mp hle)).2.2.2.2.1

/-- Away from fixed points in `Nat.Partition.distincts n`, `franklinMap` reverses length parity. -/
theorem even_card_parts_franklinMap_iff_of_ne {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Nat.Partition.distincts n) (hne : franklinMap p ≠ p) :
    Even (franklinMap p).parts.card ↔ Odd p.parts.card := by
  rcases card_parts_franklinMap_of_ne hp hne with h1 | h2
  · rw [h1, Nat.even_add_one, Nat.not_even_iff_odd]
  · rw [h2, Nat.odd_add_one, Nat.not_odd_iff_even]

/-! ### Combinatorial Proof of Legendre's Identity -/

/-- On `Nat.Partition.distincts (omega m)`, `franklinExceptional m` is the unique fixed point of
`franklinMap`. -/
theorem franklinMap_eq_self_iff_franklinExceptional {m : ℤ}
    {p : Nat.Partition (omega m)} (hp : p ∈ Nat.Partition.distincts (omega m)) :
    franklinMap p = p ↔ p = franklinExceptional m := by
  rw [franklinMap_eq_self_iff hp]
  refine ⟨?_, fun h ↦ h ▸ ⟨m, rfl, rfl⟩⟩
  rintro ⟨m', hm', hp'⟩
  have heq : m' = m := omega_injective hm'
  subst heq
  rwa [Subsingleton.elim hm' rfl] at hp'

private theorem card_erase_evenLengthDistincts_eq_oddLengthDistincts (m : ℤ) :
    ((evenLengthDistincts (omega m)).erase (franklinExceptional m)).card =
      ((oddLengthDistincts (omega m)).erase (franklinExceptional m)).card := by
  refine Finset.card_bij (fun p _ ↦ franklinMap p) ?_
    (fun _ _ _ _ h ↦ (franklinMap_involutive _).injective h) ?_
  · intro p hp
    rw [Finset.mem_erase, mem_evenLengthDistincts] at hp
    rcases hp with ⟨hp_ne, hp_dist, hp_even⟩
    have hne := mt (franklinMap_eq_self_iff_franklinExceptional hp_dist).mp hp_ne
    have himg_ne : franklinMap p ≠ franklinExceptional m := fun himg ↦ hp_ne <| by
      simpa [franklinMap_franklinExceptional] using congrArg franklinMap himg
    have himg_odd : Odd (franklinMap p).parts.card := by
      rwa [← Nat.not_even_iff_odd, even_card_parts_franklinMap_iff_of_ne hp_dist hne,
        Nat.not_odd_iff_even]
    exact Finset.mem_erase.mpr
      ⟨himg_ne, mem_oddLengthDistincts.mpr ⟨franklinMap_mem_distincts hp_dist, himg_odd⟩⟩
  · intro q hq
    rw [Finset.mem_erase, mem_oddLengthDistincts] at hq
    rcases hq with ⟨hq_ne, hq_dist, hq_odd⟩
    have hne := mt (franklinMap_eq_self_iff_franklinExceptional hq_dist).mp hq_ne
    have himg_ne : franklinMap q ≠ franklinExceptional m := fun himg ↦ hq_ne <| by
      simpa [franklinMap_franklinExceptional] using congrArg franklinMap himg
    exact ⟨franklinMap q, Finset.mem_erase.mpr ⟨himg_ne, mem_evenLengthDistincts.mpr
      ⟨franklinMap_mem_distincts hq_dist,
        (even_card_parts_franklinMap_iff_of_ne hq_dist hne).mpr hq_odd⟩⟩,
      franklinMap_franklinMap q⟩

/-- Legendre's identity at a generalized pentagonal number:
$q^e(\omega_m) - q^o(\omega_m) = (-1)^m$. -/
theorem qeCount_sub_qoCount_omega (m : ℤ) :
    (qeCount (omega m) : ℤ) - qoCount (omega m) = (m.negOnePow : ℤ) := by
  rw [qeCount_def, qoCount_def, ← neg_one_pow_card_parts_franklinExceptional]
  have herase := card_erase_evenLengthDistincts_eq_oddLengthDistincts m
  have hdist := franklinExceptional_mem_distincts m
  rcases Nat.even_or_odd (franklinExceptional m).parts.card with hev | hodd
  · have hmem_e : franklinExceptional m ∈ evenLengthDistincts (omega m) :=
      mem_evenLengthDistincts.mpr ⟨hdist, hev⟩
    have hnot_o : franklinExceptional m ∉ oddLengthDistincts (omega m) := by
      rw [mem_oddLengthDistincts, not_and, Nat.not_odd_iff_even]; exact fun _ ↦ hev
    have := Finset.card_erase_add_one hmem_e
    rw [Finset.erase_eq_of_notMem hnot_o] at herase
    rw [hev.neg_one_pow]; omega
  · have hmem_o : franklinExceptional m ∈ oddLengthDistincts (omega m) :=
      mem_oddLengthDistincts.mpr ⟨hdist, hodd⟩
    have hnot_e : franklinExceptional m ∉ evenLengthDistincts (omega m) := by
      rw [mem_evenLengthDistincts, not_and, Nat.not_even_iff_odd]; exact fun _ ↦ hodd
    have := Finset.card_erase_add_one hmem_o
    rw [Finset.erase_eq_of_notMem hnot_e] at herase
    rw [hodd.neg_one_pow]; omega

/-- Legendre's identity away from generalized pentagonal numbers: when `n` is not of the form
`omega m`, $q^e(n) - q^o(n) = 0$. -/
theorem qeCount_sub_qoCount_of_not_omega {n : ℕ} (hn : ¬ ∃ m : ℤ, n = omega m) :
    (qeCount n : ℤ) - qoCount n = 0 := by
  suffices hcard : qeCount n = qoCount n by omega
  rw [qeCount_def, qoCount_def]
  refine Finset.card_bij (fun p _ ↦ franklinMap p) ?_
    (fun _ _ _ _ h ↦ (franklinMap_involutive n).injective h) ?_
  · intro p hp
    rw [mem_evenLengthDistincts] at hp
    have hne := franklinMap_ne_self_of_not_omega hn hp.1
    have hodd : Odd (franklinMap p).parts.card := by
      rw [← Nat.not_even_iff_odd, even_card_parts_franklinMap_iff_of_ne hp.1 hne,
        Nat.not_odd_iff_even]
      exact hp.2
    exact mem_oddLengthDistincts.mpr ⟨franklinMap_mem_distincts hp.1, hodd⟩
  · intro q hq
    rw [mem_oddLengthDistincts] at hq
    have hne := franklinMap_ne_self_of_not_omega hn hq.1
    exact ⟨franklinMap q, mem_evenLengthDistincts.mpr ⟨franklinMap_mem_distincts hq.1,
      (even_card_parts_franklinMap_iff_of_ne hq.1 hne).mpr hq.2⟩, franklinMap_franklinMap q⟩

/-- Full combinatorial statement of Legendre's identity for all `n : ℕ`:
$q^e(n) - q^o(n)$ equals `(-1)^m` if `n = omega m` and `0` otherwise. -/
theorem qeCount_sub_qoCount (n : ℕ) :
    (qeCount n : ℤ) - qoCount n =
      if h : ∃ m : ℤ, n = omega m then (h.choose.negOnePow : ℤ) else 0 := by
  split_ifs with h
  · set m := h.choose
    rw [h.choose_spec, qeCount_sub_qoCount_omega]
  · exact qeCount_sub_qoCount_of_not_omega h

/-! ### Worked Examples and Modulo-4 Exceptional Interval Characterizations -/

/-- Franklin's involution on `Nat.Partition.distincts 14` pairs the partition `(6, 5, 3)` with
`(5, 4, 3, 2)`. -/
theorem franklinMap_fourteen_example :
    ∃ p ∈ Nat.Partition.distincts 14,
      p.parts.sort (· ≥ ·) = [6, 5, 3] ∧
        (franklinMap p).parts.sort (· ≥ ·) = [5, 4, 3, 2] := by
  let p : Nat.Partition 14 := ofList 14 [6, 5, 3] (by decide) rfl
  have hp_sort : p.parts.sort (· ≥ ·) = [6, 5, 3] := sort_coe_of_pairwise (by decide)
  have hp_dist : p ∈ Nat.Partition.distincts 14 := by
    simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]; decide
  refine ⟨p, hp_dist, hp_sort, ?_⟩
  rw [sort_parts_franklinMap_of_mem_distincts hp_dist, hp_sort]; decide

/-- Exact evaluation $\omega_{-3} = 12$. -/
theorem omega_neg_three : omega (-3) = 12 := by have := two_mul_natCast_omega (-3); omega

/-- The exceptional partition `franklinExceptional (-3)` of $\omega_{-3} = 12$ has sorted parts
`[5, 4, 3]`. -/
theorem sort_parts_franklinExceptional_neg_three :
    (franklinExceptional (-3)).parts.sort (· ≥ ·) = [5, 4, 3] := by
  rw [parts_franklinExceptional_of_neg (by omega), sort_Icc_val]; decide

/-- Exact evaluation $\omega_2 = 7$. -/
theorem omega_two : omega 2 = 7 := by have := two_mul_natCast_omega 2; omega

/-- Exact evaluation $\omega_3 = 15$. -/
theorem omega_three : omega 3 = 15 := by have := two_mul_natCast_omega 3; omega

/-- The exceptional partition `franklinExceptional 2` of $\omega_2 = 7$ has sorted parts
`[4, 3]`. -/
theorem sort_parts_franklinExceptional_two :
    (franklinExceptional 2).parts.sort (· ≥ ·) = [4, 3] := by
  rw [parts_franklinExceptional_of_nonneg (by omega), sort_Icc_val]; decide

private theorem image_sort_parts_distincts_nine :
    (Nat.Partition.distincts 9).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[9], [8, 1], [7, 2], [6, 3], [6, 2, 1], [5, 4], [5, 3, 1], [4, 3, 2]} := by
  ext w
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hpw, hpos⟩ := isStrictDecPos_sort_of_mem_distincts hp
    have hsum : (p.parts.sort (· ≥ ·)).sum = 9 := Nat.Partition.sum_sort_parts p
    generalize p.parts.sort (· ≥ ·) = l at hpw hpos hsum ⊢
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> simp_all <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      exact ⟨ofList 9 _ (by decide) rfl,
        by simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
           decide,
        sort_coe_of_pairwise (by decide)⟩

/-- Exact evaluations $q^e(9) = 4$ and $q^o(9) = 4$. -/
theorem qeCount_nine_and_qoCount_nine : qeCount 9 = 4 ∧ qoCount 9 = 4 := by
  have hcard : ∀ (P : List ℕ → Prop) [DecidablePred P],
      ((Nat.Partition.distincts 9).filter (fun p ↦ P (p.parts.sort (· ≥ ·)))).card =
        (((Nat.Partition.distincts 9).image (fun p ↦ p.parts.sort (· ≥ ·))).filter P).card := by
    intro P _
    rw [Finset.filter_image,
      Finset.card_image_of_injective _ (Nat.Partition.sort_parts_injective (n := 9))]
  have hqe : qeCount 9 =
      (((Nat.Partition.distincts 9).image (fun p ↦ p.parts.sort (· ≥ ·))).filter
        (fun l ↦ Even l.length)).card := by
    rw [qeCount_def, evenLengthDistincts_def, ← hcard (fun l ↦ Even l.length)]
    exact congrArg Finset.card (Finset.filter_congr fun p _ ↦ by rw [Multiset.length_sort])
  have hqo : qoCount 9 =
      (((Nat.Partition.distincts 9).image (fun p ↦ p.parts.sort (· ≥ ·))).filter
        (fun l ↦ Odd l.length)).card := by
    rw [qoCount_def, oddLengthDistincts_def, ← hcard (fun l ↦ Odd l.length)]
    exact congrArg Finset.card (Finset.filter_congr fun p _ ↦ by rw [Multiset.length_sort])
  rw [hqe, hqo, image_sort_parts_distincts_nine]; decide

/-- Concrete witness that at $k = 0$ the intervals $[4k + 2, 8k + 4]$ and $[4k + 3, 8k + 5]$ do
not sum to $\omega_{4k + 2}$, the intervals $[4k + 3, 8k + 6]$ and $[4k + 4, 8k + 7]$ do not sum
to $\omega_{4k + 3}$, and at $k = -1$ the expressions $8k - 1$ and $8k + 1$ are negative. -/
theorem franklin_exceptional_interval_discrepancy_at_zero :
    (∑ j ∈ Finset.Icc (4 * 0 + 2) (8 * 0 + 4), j ≠ omega (4 * 0 + 2)) ∧
      (∑ j ∈ Finset.Icc (4 * 0 + 3) (8 * 0 + 5), j ≠ omega (4 * 0 + 2)) ∧
      (∑ j ∈ Finset.Icc (4 * 0 + 3) (8 * 0 + 6), j ≠ omega (4 * 0 + 3)) ∧
      (∑ j ∈ Finset.Icc (4 * 0 + 4) (8 * 0 + 7), j ≠ omega (4 * 0 + 3)) ∧
      (8 * (-1 : ℤ) - 1 < 0) ∧
      (8 * (-1 : ℤ) + 1 < 0) := by
  rw [show omega (4 * 0 + 2) = 7 from omega_two, show omega (4 * 0 + 3) = 15 from omega_three]
  decide

/-- For `0 ≤ k`, the parts of `franklinExceptional (4 * k)` form the interval
`[4 * k.toNat + 1, 8 * k.toNat]` (empty when `k = 0`). -/
theorem parts_franklinExceptional_four_mul_of_nonneg {k : ℤ} (hk : 0 ≤ k) :
    (franklinExceptional (4 * k)).parts = (Finset.Icc (4 * k.toNat + 1) (8 * k.toNat)).val := by
  rw [parts_franklinExceptional_of_nonneg (by omega),
    show (4 * k).toNat + 1 = 4 * k.toNat + 1 by omega,
    show 2 * (4 * k).toNat = 8 * k.toNat by omega]

/-- For `k < 0`, the parts of `franklinExceptional (4 * k)` form the interval
`[(-4 * k).toNat, (-8 * k - 1).toNat]`. -/
theorem parts_franklinExceptional_four_mul_of_neg {k : ℤ} (hk : k < 0) :
    (franklinExceptional (4 * k)).parts =
      (Finset.Icc (-4 * k).toNat (-8 * k - 1).toNat).val := by
  rw [parts_franklinExceptional_of_neg (by omega),
    show (-(4 * k)).toNat = (-4 * k).toNat by omega,
    show 2 * (-4 * k).toNat - 1 = (-8 * k - 1).toNat by omega]

/-- For `0 ≤ k`, the parts of `franklinExceptional (4 * k + 1)` form the interval
`[4 * k.toNat + 2, 8 * k.toNat + 2]`. -/
theorem parts_franklinExceptional_four_mul_add_one_of_nonneg {k : ℤ} (hk : 0 ≤ k) :
    (franklinExceptional (4 * k + 1)).parts =
      (Finset.Icc (4 * k.toNat + 2) (8 * k.toNat + 2)).val := by
  rw [parts_franklinExceptional_of_nonneg (by omega),
    show (4 * k + 1).toNat + 1 = 4 * k.toNat + 2 by omega,
    show 2 * (4 * k + 1).toNat = 8 * k.toNat + 2 by omega]

/-- For `k < 0`, the parts of `franklinExceptional (4 * k + 1)` form the interval
`[(-4 * k - 1).toNat, (-8 * k - 3).toNat]`. -/
theorem parts_franklinExceptional_four_mul_add_one_of_neg {k : ℤ} (hk : k < 0) :
    (franklinExceptional (4 * k + 1)).parts =
      (Finset.Icc (-4 * k - 1).toNat (-8 * k - 3).toNat).val := by
  rw [parts_franklinExceptional_of_neg (by omega),
    show (-(4 * k + 1)).toNat = (-4 * k - 1).toNat by omega,
    show 2 * (-4 * k - 1).toNat - 1 = (-8 * k - 3).toNat by omega]

/-- For `0 ≤ k`, the parts of `franklinExceptional (4 * k + 2)` form the interval
`[4 * k.toNat + 3, 8 * k.toNat + 4]`. -/
theorem parts_franklinExceptional_four_mul_add_two_of_nonneg {k : ℤ} (hk : 0 ≤ k) :
    (franklinExceptional (4 * k + 2)).parts =
      (Finset.Icc (4 * k.toNat + 3) (8 * k.toNat + 4)).val := by
  rw [parts_franklinExceptional_of_nonneg (by omega),
    show (4 * k + 2).toNat + 1 = 4 * k.toNat + 3 by omega,
    show 2 * (4 * k + 2).toNat = 8 * k.toNat + 4 by omega]

/-- For `k < 0`, the parts of `franklinExceptional (4 * k + 2)` form the interval
`[(-4 * k - 2).toNat, (-8 * k - 5).toNat]`. -/
theorem parts_franklinExceptional_four_mul_add_two_of_neg {k : ℤ} (hk : k < 0) :
    (franklinExceptional (4 * k + 2)).parts =
      (Finset.Icc (-4 * k - 2).toNat (-8 * k - 5).toNat).val := by
  rw [parts_franklinExceptional_of_neg (by omega),
    show (-(4 * k + 2)).toNat = (-4 * k - 2).toNat by omega,
    show 2 * (-4 * k - 2).toNat - 1 = (-8 * k - 5).toNat by omega]

/-- For `0 ≤ k`, the parts of `franklinExceptional (4 * k + 3)` form the interval
`[4 * k.toNat + 4, 8 * k.toNat + 6]`. -/
theorem parts_franklinExceptional_four_mul_add_three_of_nonneg {k : ℤ} (hk : 0 ≤ k) :
    (franklinExceptional (4 * k + 3)).parts =
      (Finset.Icc (4 * k.toNat + 4) (8 * k.toNat + 6)).val := by
  rw [parts_franklinExceptional_of_nonneg (by omega),
    show (4 * k + 3).toNat + 1 = 4 * k.toNat + 4 by omega,
    show 2 * (4 * k + 3).toNat = 8 * k.toNat + 6 by omega]

/-- For `k < 0`, the parts of `franklinExceptional (4 * k + 3)` form the interval
`[(-4 * k - 3).toNat, (-8 * k - 7).toNat]`. -/
theorem parts_franklinExceptional_four_mul_add_three_of_neg {k : ℤ} (hk : k < 0) :
    (franklinExceptional (4 * k + 3)).parts =
      (Finset.Icc (-4 * k - 3).toNat (-8 * k - 7).toNat).val := by
  rw [parts_franklinExceptional_of_neg (by omega),
    show (-(4 * k + 3)).toNat = (-4 * k - 3).toNat by omega,
    show 2 * (-4 * k - 3).toNat - 1 = (-8 * k - 7).toNat by omega]

end Papers.arxiv_2411_03077
