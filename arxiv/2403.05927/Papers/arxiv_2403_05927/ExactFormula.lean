module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meysam Miralaei, Ali Mohammadian, Behruz
   Tayfeh-Rezaie, "Bootstrap percolation on the Hamming graphs", arXiv:2403.05927,
   https://arxiv.org/abs/2403.05927, DOI: https://doi.org/10.1016/j.disc.2025.114713. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_05927/README.md.
-/

public import Papers.arxiv_2403_05927.BinomialIdentities
public import Papers.arxiv_2403_05927.BoundaryFormula
public import Papers.arxiv_2403_05927.ColoringExtension
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SimpleGraph.EdgeBootstrap

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Formula for Edge Bootstrap Percolation on Hamming Graphs

This module formalizes the main exact formula Theorem `\ref{sigmaT2}` (`\eqref{sigmasigma}`)
and Remark 3.7 of Miralaei--Mohammadian--Tayfeh-Rezaie (`arXiv:2403.05927`):

- `Papers.arxiv_2403_05927.recA`: the auxiliary recurrence $a_n(s, t)$ defined in
  `\eqref{return-an}`, together with the mixing identity `recA_mix` (`\eqref{mix}`).
- `Papers.arxiv_2403_05927.sum_recA_choose_eq_simplexSumNat`: the iterated expansion
  `\eqref{sigma:mex}` relating $\sum_{i=0}^{r-1} a_n(r, i)\binom{d}{i}$ to `simplexSumNat`.
- `Papers.arxiv_2403_05927.edgeBootstrapNumber_uniformHammingGraph_eq_sum_recA` and
  `Papers.arxiv_2403_05927.edgeBootstrapNumber_uniformHammingGraph_exact`:
  `\eqref{a_n}` and Theorem `\ref{sigmaT2}` (`\eqref{sigmasigma}`), proving that for
  $n \ge 2$ and $0 \le r \le (n - 1)d$,
  $$m_e(K_n^d, r) = \sum_{i_1=0}^{r-1} \cdots \sum_{i_{n-1}=0}^{r-i_1-\cdots-i_{n-2}-1}
    (r - i_1 - \cdots - i_{n-1})\binom{d}{i_1}\binom{i_1}{i_2}\cdots\binom{i_{n-2}}{i_{n-1}}.$$
- `Papers.arxiv_2403_05927.edgeBootstrapNumber_uniformHammingGraph_two` and
  `Papers.arxiv_2403_05927.edgeBootstrapNumber_hypercubeGraph`: Remark 3.7 ($n = 2$),
  establishing $m_e(K_2^d, r) = m_e(Q_d, r) = \sum_{i=0}^{r} (r - i)\binom{d}{i}$ for
  $0 \le r \le d$.

## Source correspondence

Corresponds to `main.tex`:
- Theorem `\ref{sigmaT2}` (`\eqref{sigmasigma}`, lines 188--194 and 685--792):
  `recA`, `recA_mix` (`\eqref{mix}`), `sum_recA_choose_eq_simplexSumNat` (`\eqref{sigma:mex}`),
  `edgeBootstrapNumber_uniformHammingGraph_eq_sum_recA` (`\eqref{a_n}`),
  `edgeBootstrapNumber_uniformHammingGraph_exact`.
- Remark 3.7 (lines 796--800):
  `edgeBootstrapNumber_uniformHammingGraph_two`, `edgeBootstrapNumber_hypercubeGraph`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2403_05927

section AuxiliaryRecurrence

/-- Auxiliary recurrence $a_n(s, t)$ defined by $a_n(s, 0) = s$ and
$a_n(s, t + 1) = \sum_{i=1}^{\min\{s-(t+1), n-1\}} a_n(s - i, t)$. -/
def recA (n : ℕ) : ℕ → ℕ → ℕ
  | s, 0 => s
  | s, t + 1 => ∑ i ∈ Finset.Icc 1 (min (s - (t + 1)) (n - 1)), recA n (s - i) t

/-- Base value `recA n s 0 = s`. -/
@[simp]
theorem recA_zero (n s : ℕ) : recA n s 0 = s := by rfl

/-- Step recurrence for `recA n s (t + 1)`. -/
@[simp]
theorem recA_succ (n s t : ℕ) :
    recA n s (t + 1) = ∑ i ∈ Finset.Icc 1 (min (s - (t + 1)) (n - 1)), recA n (s - i) t := by
  rfl

/-- Base value of `recA` at `n = 1, t = 0`. -/
theorem recA_one_zero (s : ℕ) : recA 1 s 0 = s := by rfl

/-- Vanishing of `recA` at `n = 1` for `t + 1`. -/
theorem recA_one_succ (s t : ℕ) : recA 1 s (t + 1) = 0 := by
  rw [recA_succ]
  simp

/-- Closed form of `recA` at `n = 1`: `recA 1 s t = if t = 0 then s else 0`. -/
@[simp]
theorem recA_one_eq (s t : ℕ) : recA 1 s t = if t = 0 then s else 0 := by
  cases t with
  | zero => simp
  | succ t => simp

/-- Mixing recurrence for $a_n(s, t)$: for `2 ≤ n`, `1 ≤ s`, and `t ≤ s - 1`,
$$a_n(s, t) = \sum_{i=0}^{s - t - 1} a_{n-1}(s - t, i)\binom{t}{i}.$$ -/
theorem recA_mix (n s t : ℕ) (hn : 2 ≤ n) (hs : 1 ≤ s) (ht : t ≤ s - 1) :
    recA n s t = ∑ i ∈ Finset.range (s - t), recA (n - 1) (s - t) i * t.choose i := by
  induction t generalizing s with
  | zero =>
    rw [recA_zero, Nat.sub_zero, Finset.sum_eq_single 0]
    · simp
    · intro i _ hi0
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi0)]
    · intro h0
      exact (h0 (Finset.mem_range.mpr hs)).elim
  | succ t ih =>
    have hst : t + 2 ≤ s := by omega
    let u : ℕ := s - (t + 1)
    have hu_pos : 1 ≤ u := by omega
    have hmin_ge : 1 ≤ min u (n - 1) := le_min hu_pos (by omega)
    rw [recA_succ]
    change ∑ i ∈ Finset.Icc 1 (min u (n - 1)), recA n (s - i) t =
      ∑ j ∈ Finset.range u, recA (n - 1) u j * (t + 1).choose j
    have hih : ∑ i ∈ Finset.Icc 1 (min u (n - 1)), recA n (s - i) t =
        ∑ i ∈ Finset.Icc 1 (min u (n - 1)),
          ∑ j ∈ Finset.range (s - i - t), recA (n - 1) (s - i - t) j * t.choose j := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_mem := Finset.mem_Icc.mp hi
      have hsi_le : i ≤ u := hi_mem.2.trans (min_le_left _ _)
      exact ih (s - i) (by omega) (by omega)
    rw [hih]
    have hIcc_split :
        Finset.Icc 1 (min u (n - 1)) = insert 1 (Finset.Icc 2 (min u (n - 1))) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc_split, Finset.sum_insert (by simp)]
    have hsu1 : s - 1 - t = u := by omega
    rw [hsu1]
    have hswap :
        ∑ i ∈ Finset.Icc 2 (min u (n - 1)),
          ∑ j ∈ Finset.range (s - i - t), recA (n - 1) (s - i - t) j * t.choose j =
        ∑ j ∈ Finset.range (u - 1), recA (n - 1) u (j + 1) * t.choose j := by
      have hsub1 : ∀ i ∈ Finset.Icc 2 (min u (n - 1)),
          ∑ j ∈ Finset.range (s - i - t), recA (n - 1) (s - i - t) j * t.choose j =
            ∑ j ∈ Finset.range (u - 1),
              if j < s - i - t then recA (n - 1) (s - i - t) j * t.choose j else 0 := by
        intro i hi
        have hi_mem := Finset.mem_Icc.mp hi
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j
        simp only [Finset.mem_range, Finset.mem_filter]
        omega
      rw [Finset.sum_congr rfl hsub1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < u - 1 := Finset.mem_range.mp hj
      have hinner :
          (∑ i ∈ Finset.Icc 2 (min u (n - 1)),
              if j < s - i - t then recA (n - 1) (s - i - t) j * t.choose j else 0) =
            ∑ i ∈ Finset.Icc 2 (min (u - j) (n - 1)),
              recA (n - 1) (s - i - t) j * t.choose j := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext i
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [hinner, ← Finset.sum_mul]
      have hshift :
          ∑ i ∈ Finset.Icc 2 (min (u - j) (n - 1)), recA (n - 1) (s - i - t) j =
            recA (n - 1) u (j + 1) := by
        rw [recA_succ]
        refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
        · intro i hi
          have hi' := Finset.mem_Icc.mp hi
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro i₁ hi₁ i₂ hi₂ heq
          have h1 := Finset.mem_Icc.mp hi₁
          have h2 := Finset.mem_Icc.mp hi₂
          omega
        · intro i' hi'
          have hi'' := Finset.mem_Icc.mp hi'
          exact ⟨i' + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi
          have hi' := Finset.mem_Icc.mp hi
          have hsi : s - i - t = u - (i - 1) := by omega
          rw [hsi]
      rw [hshift]
    rw [hswap]
    have hrange_u : Finset.range u = Finset.range ((u - 1) + 1) := by congr 1; omega
    conv_lhs => lhs; rw [hrange_u, Finset.sum_range_succ']
    conv_rhs => rw [hrange_u, Finset.sum_range_succ']
    have hadd_sum :
        (∑ j ∈ Finset.range (u - 1), recA (n - 1) u (j + 1) * t.choose (j + 1)) +
          recA (n - 1) u 0 * t.choose 0 +
          ∑ j ∈ Finset.range (u - 1), recA (n - 1) u (j + 1) * t.choose j =
        (∑ j ∈ Finset.range (u - 1), recA (n - 1) u (j + 1) * (t + 1).choose (j + 1)) +
          recA (n - 1) u 0 * (t + 1).choose 0 := by
      have hgroup :
          (∑ j ∈ Finset.range (u - 1), recA (n - 1) u (j + 1) * t.choose (j + 1)) +
            ∑ j ∈ Finset.range (u - 1), recA (n - 1) u (j + 1) * t.choose j =
          ∑ j ∈ Finset.range (u - 1), recA (n - 1) u (j + 1) * (t + 1).choose (j + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← mul_add, add_comm (t.choose (j + 1)) (t.choose j), Nat.choose_succ_succ]
      rw [Nat.choose_zero_right, Nat.choose_zero_right]
      linarith
    exact hadd_sum

end AuxiliaryRecurrence

section IteratedExpansion

private lemma simplexSumNat_const_mul (c r k : ℕ) (f : (Fin k → ℕ) → ℕ) :
    c * simplexSumNat r k f = simplexSumNat r k (fun x ↦ c * f x) := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    simp only [simplexSumNat_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact ih (r - i) _

/-- Iterated simplex expansion of $\sum_{i=0}^{r-1} a_n(r, i)\binom{d}{i}$: for `1 ≤ n` and
any `r, d : ℕ`,
$$\sum_{i=0}^{r-1} a_n(r, i)\binom{d}{i} =
  \sum_{i_1=0}^{r-1}\cdots\sum_{i_{n-1}=0}^{r-i_1-\cdots-i_{n-2}-1}
  (r - i_1 - \cdots - i_{n-1})\binom{d}{i_1}\binom{i_1}{i_2}\cdots\binom{i_{n-2}}{i_{n-1}}.$$ -/
theorem sum_recA_choose_eq_simplexSumNat (n r d : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range r, recA n r i * d.choose i =
      simplexSumNat r (n - 1) (fun x ↦ (r - ∑ j, x j) * chainBinom d x) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  induction k generalizing r d with
  | zero =>
    simp only [zero_add, simplexSumNat_zero, Fintype.sum_empty, tsub_zero, chainBinom_zero,
      mul_one]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi0
        simp [hi0]
      · intro h0
        exact (h0 (Finset.mem_range.mpr hr)).elim
  | succ k ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · rw [simplexSumNat_succ]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hir : i ≤ r - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
      rw [recA_mix (k + 2) r i (by omega) hr hir, Finset.sum_mul]
      have hk_eq : k + 2 - 1 = k + 1 := by omega
      rw [hk_eq]
      have hswap :
          ∑ j ∈ Finset.range (r - i), (recA (k + 1) (r - i) j * i.choose j) * d.choose i =
            d.choose i * ∑ j ∈ Finset.range (r - i), recA (k + 1) (r - i) j * i.choose j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hswap, ih (r - i) i (by omega), simplexSumNat_const_mul]
      refine congrArg (simplexSumNat (r - i) k) (funext fun g ↦ ?_)
      have hsum : ∑ j, Fin.cons i g j = i + ∑ j, g j := Fin.sum_univ_succ (Fin.cons i g)
      have hcb : chainBinom d (Fin.cons i g) = d.choose i * chainBinom i g := by
        rw [chainBinom_succ]
        rfl
      rw [hsum, hcb, ← Nat.sub_sub]
      ring

private lemma simplexSum_natSub_mul_eq (r : ℕ) :
    ∀ (k : ℕ) (f : (Fin k → ℕ) → ℕ),
      simplexSum r k (fun x ↦ ((r - ∑ j, x j : ℕ) : ℤ) * (f x : ℤ)) =
        simplexSum r k (fun x ↦ ((r : ℤ) - ∑ j, (x j : ℤ)) * (f x : ℤ))
  | 0, f => by simp
  | k + 1, f => by
    simp only [simplexSum_succ]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hir : i ≤ r := (Finset.mem_range.mp hi).le
    have hri : ((r - i : ℕ) : ℤ) = (r : ℤ) - (i : ℤ) := by omega
    have h1 :
        (fun g : Fin k → ℕ ↦
            ((r - ∑ j, Fin.cons i g j : ℕ) : ℤ) * (f (Fin.cons i g) : ℤ)) =
          fun g ↦ (((r - i) - ∑ j, g j : ℕ) : ℤ) * (f (Fin.cons i g) : ℤ) := by
      ext g
      rw [Fin.sum_univ_succ]
      simp [Nat.sub_sub]
    have h2 :
        (fun g : Fin k → ℕ ↦
            ((r : ℤ) - ∑ j, (Fin.cons (α := fun _ ↦ ℕ) i g j : ℤ)) * (f (Fin.cons i g) : ℤ)) =
          fun g ↦ (((r - i : ℕ) : ℤ) - ∑ j, (g j : ℤ)) * (f (Fin.cons i g) : ℤ) := by
      ext g
      rw [Fin.sum_univ_succ]
      simp [hri, sub_sub]
    rw [h1, h2]
    exact simplexSum_natSub_mul_eq (r - i) k (fun g ↦ f (Fin.cons i g))

/-- Integer version of `sum_recA_choose_eq_simplexSumNat`, obtained via
`natCast_simplexSumNat`. -/
theorem sum_recA_choose_eq_simplexSum (n r d : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range r, (recA n r i : ℤ) * (d.choose i : ℤ) =
      simplexSum r (n - 1) (fun x ↦ ((r : ℤ) - ∑ j, (x j : ℤ)) * (chainBinom d x : ℤ)) := by
  have hnat := congrArg (Nat.cast : ℕ → ℤ) (sum_recA_choose_eq_simplexSumNat n r d hn)
  push_cast at hnat
  rw [hnat, natCast_simplexSumNat]
  simpa [Nat.cast_mul] using
    simplexSum_natSub_mul_eq r (n - 1) (fun x ↦ chainBinom d x)

end IteratedExpansion

section BoundReplacement

/-- If any entry `x j` of `x : Fin k → ℕ` strictly exceeds `d`, then `chainBinom d x = 0`. -/
theorem chainBinom_eq_zero_of_lt {d : ℕ} :
    ∀ {k : ℕ} {x : Fin k → ℕ} {j : Fin k}, d < x j → chainBinom d x = 0
  | 0, _, j, _ => j.elim0
  | k + 1, x, j, hj => by
    rw [chainBinom_succ]
    cases j using Fin.cases with
    | zero => rw [Nat.choose_eq_zero_of_lt hj, zero_mul]
    | succ j' =>
      by_cases h0 : d < x 0
      · rw [Nat.choose_eq_zero_of_lt h0, zero_mul]
      · have hlt : x 0 < x j'.succ := lt_of_le_of_lt (Nat.le_of_not_lt h0) hj
        rw [chainBinom_eq_zero_of_lt (d := x 0) (k := k) (x := fun l ↦ x l.succ) (j := j') hlt,
          mul_zero]

private lemma simplexSumNat_zero_left :
    ∀ (k : ℕ) (f : (Fin k → ℕ) → ℕ), 1 ≤ k → simplexSumNat 0 k f = 0
  | 0, _, hk => by omega
  | k + 1, f, _ => by simp [simplexSumNat_succ]

private lemma simplexSumNat_eq_iteratedSumIcc_range_aux (d : ℕ) :
    ∀ (m s : ℕ) (f : (Fin (m + 1) → ℕ) → ℕ),
      (∀ x j, d < x j → f x = 0) →
      (simplexSumNat s (m + 1) f : ℤ) =
        iteratedSumIcc d m (fun g ↦
          ∑ i_last ∈ Finset.range (s - ∑ j, g j),
            (f (Fin.snoc g i_last) : ℤ))
  | 0, s, f, _ => by
    simp only [simplexSumNat_succ, simplexSumNat_zero, iteratedSumIcc_zero, Fintype.sum_empty,
      tsub_zero, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    ext j
    rw [Fin.eq_zero j]
    rfl
  | m + 1, s, f, hf => by
    rw [simplexSumNat_succ, iteratedSumIcc_succ]
    have hstep :
        (∑ i ∈ Finset.range s,
            simplexSumNat (s - i) (m + 1) (fun g ↦ f (Fin.cons i g)) : ℤ) =
          ∑ i ∈ Finset.Icc 0 d,
            (simplexSumNat (s - i) (m + 1) (fun g ↦ f (Fin.cons i g)) : ℤ) := by
      have hleft :
          ∑ i ∈ Finset.range s,
              (simplexSumNat (s - i) (m + 1) (fun g ↦ f (Fin.cons i g)) : ℤ) =
            ∑ i ∈ Finset.range s ∪ Finset.Icc 0 d,
              (simplexSumNat (s - i) (m + 1) (fun g ↦ f (Fin.cons i g)) : ℤ) := by
        refine Finset.sum_subset Finset.subset_union_left fun i hi hnot ↦ ?_
        have hmem : i ∈ Finset.Icc 0 d := (Finset.mem_union.mp hi).resolve_left hnot
        have his : s ≤ i := Nat.not_lt.mp (Finset.mem_range.not.mp hnot)
        have _ := hmem
        rw [Nat.sub_eq_zero_of_le his, simplexSumNat_zero_left (m + 1) _ (Nat.succ_pos m)]
        rfl
      have hright :
          ∑ i ∈ Finset.Icc 0 d,
              (simplexSumNat (s - i) (m + 1) (fun g ↦ f (Fin.cons i g)) : ℤ) =
            ∑ i ∈ Finset.range s ∪ Finset.Icc 0 d,
              (simplexSumNat (s - i) (m + 1) (fun g ↦ f (Fin.cons i g)) : ℤ) := by
        refine Finset.sum_subset Finset.subset_union_right fun i hi hnot ↦ ?_
        rw [Finset.mem_Icc, not_and, not_le] at hnot
        have hdi : d < i := hnot (Nat.zero_le i)
        have hsim : simplexSumNat (s - i) (m + 1) (fun g ↦ f (Fin.cons i g)) = 0 := by
          rw [simplexSumNat_eq_sum_filter (Nat.succ_pos m)]
          exact Finset.sum_eq_zero fun g _ ↦ hf (Fin.cons i g) 0 (by simpa using hdi)
        rw [hsim]
        rfl
      exact hleft.trans hright.symm
    rw [Nat.cast_sum, hstep]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [simplexSumNat_eq_iteratedSumIcc_range_aux d m (s - i) (fun g ↦ f (Fin.cons i g))
      (fun g j hj ↦ hf (Fin.cons i g) j.succ (by simpa using hj))]
    refine congrArg (iteratedSumIcc d m) (funext fun g ↦ ?_)
    have hsum : s - i - ∑ j, g j = s - ∑ j, Fin.cons i g j := by
      rw [Fin.sum_univ_succ, Fin.cons_zero, Nat.sub_sub]
      rfl
    rw [hsum]
    refine Finset.sum_congr rfl fun i_last _ ↦ ?_
    have hsnoc : Fin.cons (α := fun _ ↦ ℕ) i (Fin.snoc g i_last) =
        Fin.snoc (α := fun _ ↦ ℕ) (Fin.cons (α := fun _ ↦ ℕ) i g) i_last := by
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp [Fin.snoc]
      · intro j'
        refine Fin.cases ?_ ?_ j'
        · simp [Fin.snoc]
        · intro l
          rw [Fin.snoc_castSucc, Fin.cons_succ, Fin.castSucc_succ, Fin.cons_succ,
            Fin.snoc_castSucc]
    rw [hsnoc]

/-- Bound-replacement identity: for `2 ≤ n`, replacing the first `n - 2` upper bounds
$r - i_1 - \cdots - i_{k-1} - 1$ in the iterated simplex sum with `d` leaves the weighted
sum unchanged. -/
theorem simplexSumNat_chainBinom_eq_iteratedSumIcc_range (n d r : ℕ) (hn : 2 ≤ n) :
    (simplexSumNat r (n - 1) (fun x ↦ (r - ∑ j, x j) * chainBinom d x) : ℤ) =
      iteratedSumIcc d (n - 2) (fun g ↦
        ∑ i_last ∈ Finset.range (r - ∑ j, g j),
          ((r : ℤ) - ∑ j, (g j : ℤ) - (i_last : ℤ)) *
            (chainBinom d (Fin.snoc g i_last) : ℤ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm1 : m + 2 - 1 = m + 1 := by omega
  have hm2 : m + 2 - 2 = m := by omega
  rw [hm1, hm2]
  have haux := simplexSumNat_eq_iteratedSumIcc_range_aux d m r
    (fun x ↦ (r - ∑ j, x j) * chainBinom d x)
    (fun x j hj ↦ by rw [chainBinom_eq_zero_of_lt hj, mul_zero])
  rw [haux, iteratedSumIcc_eq_sum_piFinset, iteratedSumIcc_eq_sum_piFinset]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun i_last hi ↦ ?_
  have hlt : i_last < r - ∑ j, g j := Finset.mem_range.mp hi
  have hsum : ∑ j, Fin.snoc g i_last j = (∑ j, g j) + i_last := by
    rw [Fin.sum_univ_castSucc]
    simp [Fin.snoc]
  have hcast : ((r - ∑ j, Fin.snoc g i_last j : ℕ) : ℤ) =
      (r : ℤ) - ∑ j, (g j : ℤ) - (i_last : ℤ) := by
    rw [hsum]
    have hle : (∑ j, g j) + i_last ≤ r := by omega
    have := Int.ofNat_sub hle
    push_cast [Nat.cast_sum] at this
    linarith
  push_cast
  rw [hcast]

end BoundReplacement

section ExactFormula

private lemma gapG_eq_one_of_le (n d r : ℕ) (hn : 2 ≤ n) (hr : r ≤ (n - 1) * d) :
    gapG n (d + 1) r = 1 := by
  have hzn : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hle_z : (r : ℤ) ≤ ((n : ℤ) - 1) * (d : ℤ) := by
    have h1 : (r : ℤ) ≤ (((n - 1) * d : ℕ) : ℤ) := by exact_mod_cast hr
    rw [Nat.cast_mul, hzn] at h1
    exact h1
  have hf : gapF n (d + 1) r ≤ -1 := by
    rw [gapF_apply]
    push_cast
    linarith
  rw [gapG_def]
  split_ifs with h1 h2
  · rfl
  · have hfeq : gapF n (d + 1) r = -1 := by omega
    rw [hfeq]
    norm_num
  · omega

/-- Single-sum expansion of edge bootstrap percolation via `recA`: for `2 ≤ n` and
`r ≤ (n - 1) * d`, $m_e(K_n^d, r) = \sum_{j=0}^{r-1} a_n(r, j)\binom{d}{j}$. -/
theorem edgeBootstrapNumber_uniformHammingGraph_eq_sum_recA
    (n d r : ℕ) (hn : 2 ≤ n) (hhi : r ≤ (n - 1) * d) :
    (uniformHammingGraph d n).edgeBootstrapNumber r =
      ∑ j ∈ Finset.range r, recA n r j * d.choose j := by
  induction d generalizing r with
  | zero =>
    obtain rfl : r = 0 := by omega
    simp
  | succ d ih =>
    rcases le_or_gt r ((n - 1) * d) with hr_lo | hr_hi
    · rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · simp
      · have hrec :=
          edgeBootstrapNumber_uniformHammingGraph_eq n (d + 1) r (by omega) (Nat.succ_pos d)
        have hg := gapG_eq_one_of_le n d r hn hr_lo
        rw [hrec, hg, Nat.add_sub_cancel]
        have hchoose1 : (1 : ℕ).choose 2 = 0 := by decide
        rw [hchoose1, zero_mul, add_zero]
        have hih :
            ∑ i ∈ Finset.range n, (uniformHammingGraph d n).edgeBootstrapNumber (r - i) =
              ∑ i ∈ Finset.range n,
                ∑ j ∈ Finset.range (r - i), recA n (r - i) j * d.choose j := by
          refine Finset.sum_congr rfl fun i _ ↦ ih (r - i) (by omega)
        rw [hih]
        have hr_split :
            Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
          ext i
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
          omega
        rw [hr_split, Finset.sum_insert (by simp), Nat.sub_zero]
        have hswap :
            ∑ i ∈ Finset.Icc 1 (n - 1),
                ∑ j ∈ Finset.range (r - i), recA n (r - i) j * d.choose j =
              ∑ j ∈ Finset.range (r - 1), recA n r (j + 1) * d.choose j := by
          have hsub1 : ∀ i ∈ Finset.Icc 1 (n - 1),
              ∑ j ∈ Finset.range (r - i), recA n (r - i) j * d.choose j =
                ∑ j ∈ Finset.range (r - 1),
                  if j < r - i then recA n (r - i) j * d.choose j else 0 := by
            intro i hi
            have hi' := Finset.mem_Icc.mp hi
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext j
            simp only [Finset.mem_range, Finset.mem_filter]
            omega
          rw [Finset.sum_congr rfl hsub1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_lt : j < r - 1 := Finset.mem_range.mp hj
          have hinner :
              (∑ i ∈ Finset.Icc 1 (n - 1),
                  if j < r - i then recA n (r - i) j * d.choose j else 0) =
                ∑ i ∈ Finset.Icc 1 (min (r - (j + 1)) (n - 1)),
                  recA n (r - i) j * d.choose j := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext i
            simp only [Finset.mem_filter, Finset.mem_Icc]
            omega
          rw [hinner, ← Finset.sum_mul, ← recA_succ]
        rw [hswap]
        have hrange_r : Finset.range r = Finset.range ((r - 1) + 1) := by congr 1; omega
        conv_lhs => lhs; rw [hrange_r, Finset.sum_range_succ']
        conv_rhs => rw [hrange_r, Finset.sum_range_succ']
        have hcombine :
            (∑ j ∈ Finset.range (r - 1), recA n r (j + 1) * d.choose (j + 1)) +
              recA n r 0 * d.choose 0 +
              ∑ j ∈ Finset.range (r - 1), recA n r (j + 1) * d.choose j =
            (∑ j ∈ Finset.range (r - 1), recA n r (j + 1) * (d + 1).choose (j + 1)) +
              recA n r 0 * (d + 1).choose 0 := by
          have hgroup :
              (∑ j ∈ Finset.range (r - 1), recA n r (j + 1) * d.choose (j + 1)) +
                ∑ j ∈ Finset.range (r - 1), recA n r (j + 1) * d.choose j =
              ∑ j ∈ Finset.range (r - 1), recA n r (j + 1) * (d + 1).choose (j + 1) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← mul_add, add_comm (d.choose (j + 1)) (d.choose j), Nat.choose_succ_succ]
          rw [Nat.choose_zero_right, Nat.choose_zero_right]
          linarith
        exact hcombine
    · have hbd := two_mul_edgeBootstrapNumber_uniformHammingGraph_boundary_int n (d + 1) r hn
        (by simpa using hr_hi.le) hhi
      have hlo_int : ((n : ℤ) - 1) * (((d + 1 : ℕ) : ℤ) - 1) + 1 ≤ (r : ℤ) := by
        have hzn : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
        have h1 : (((n - 1) * d + 1 : ℕ) : ℤ) ≤ (r : ℤ) := by
          exact_mod_cast Nat.succ_le_of_lt hr_hi
        push_cast at h1 ⊢
        rw [hzn] at h1
        linarith
      have hsub := simplex_weighted_chainBinom_eq_sub n (d + 1) r hn
      have hfrac := two_mul_sum_weighted_chainBinom_eq n (d + 1) r hn
      have htail := sum_tail_weighted_chainBinom_eq n (d + 1) r hn hlo_int hhi
      have hm_eq :
          ((uniformHammingGraph (d + 1) n).edgeBootstrapNumber r : ℤ) =
            (simplexSumNat r (n - 1)
              (fun x ↦ (r - ∑ j, x j) * chainBinom (d + 1) x) : ℤ) := by
        linarith
      have hm_nat :
          (uniformHammingGraph (d + 1) n).edgeBootstrapNumber r =
            simplexSumNat r (n - 1) (fun x ↦ (r - ∑ j, x j) * chainBinom (d + 1) x) :=
        Int.ofNat.inj hm_eq
      rw [hm_nat, ← sum_recA_choose_eq_simplexSumNat n r (d + 1) (by omega)]

/-- **Exact formula for edge bootstrap percolation on Hamming graphs**: for `2 ≤ n` and
`0 ≤ r ≤ (n - 1) * d`,
$$m_e(K_n^d, r) = \sum_{i_1=0}^{r-1} \sum_{i_2=0}^{r-i_1-1} \cdots
  \sum_{i_{n-1}=0}^{r-i_1-\cdots-i_{n-2}-1}
  (r - i_1 - \cdots - i_{n-1})\binom{d}{i_1}\binom{i_1}{i_2}\cdots\binom{i_{n-2}}{i_{n-1}}.$$ -/
theorem edgeBootstrapNumber_uniformHammingGraph_exact
    (n d r : ℕ) (hn : 2 ≤ n) (hhi : r ≤ (n - 1) * d) :
    (uniformHammingGraph d n).edgeBootstrapNumber r =
      simplexSumNat r (n - 1) (fun x ↦ (r - ∑ j, x j) * chainBinom d x) := by
  rw [edgeBootstrapNumber_uniformHammingGraph_eq_sum_recA n d r hn hhi,
    sum_recA_choose_eq_simplexSumNat n r d (by omega)]

end ExactFormula

section Remark37

/-- **Binary Hamming graph ($n = 2$) exact formula**: for `r ≤ d`,
$$m_e(K_2^d, r) = \sum_{i=0}^{r} (r - i)\binom{d}{i}.$$ -/
theorem edgeBootstrapNumber_uniformHammingGraph_two (d r : ℕ) (hr : r ≤ d) :
    (uniformHammingGraph d 2).edgeBootstrapNumber r =
      ∑ i ∈ Finset.range (r + 1), (r - i) * d.choose i := by
  rw [edgeBootstrapNumber_uniformHammingGraph_exact 2 d r (by omega) (by simpa using hr)]
  rw [show (2 - 1 : ℕ) = 1 by decide, simplexSumNat_succ]
  have hterm :
      ∑ i ∈ Finset.range r,
          simplexSumNat (r - i) 0
            (fun g ↦ (r - ∑ j, Fin.cons i g j) * chainBinom d (Fin.cons i g)) =
        ∑ i ∈ Finset.range r, (r - i) * d.choose i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [chainBinom_succ, chainBinom_zero]
  rw [hterm, Finset.sum_range_succ, Nat.sub_self, zero_mul, add_zero]

/-- **$d$-dimensional hypercube $Q_d$ exact formula**: for `r ≤ d`,
$$m_e(Q_d, r) = \sum_{i=0}^{r} (r - i)\binom{d}{i}.$$ -/
theorem edgeBootstrapNumber_hypercubeGraph (d r : ℕ) (hr : r ≤ d) :
    (hypercubeGraph d).edgeBootstrapNumber r =
      ∑ i ∈ Finset.range (r + 1), (r - i) * d.choose i := by
  rw [← Iso.edgeBootstrapNumber_eq (uniformHammingGraphTwoIsoHypercubeGraph d) r]
  exact edgeBootstrapNumber_uniformHammingGraph_two d r hr

end Remark37

end Papers.arxiv_2403_05927
