module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo M. G. Vila, Eric C. Kerrigan, Paul
   Bruce, "Tight Bounds on Polynomials and Its Application to Dynamic Optimization Problems",
   arXiv:2403.07707 (v4), https://arxiv.org/abs/2403.07707, DOI:
   https://doi.org/10.1109/TAC.2026.3678437. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_07707.BernsteinBounds

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Order.Basic

/-!
# Finite Tightly Bounded Partitions for Monotonic Polynomials

Existence of finite partitions of a compact interval $[t_a, t_b]$ into sub-intervals on each of
which a given univariate monotonic, antitonic, or piecewise-monotonic polynomial is tightly bounded
by its Bernstein coefficients.

## Main declarations

- `Papers.arxiv_2403_07707.IntervalPartition`: finite strictly increasing partition of
  $[t_a, t_b]$ with `empty`, `single`, and `append` constructors.
- `Papers.arxiv_2403_07707.exists_right_tightlyBoundedOn`,
  `Papers.arxiv_2403_07707.exists_left_tightlyBoundedOn`: local small-step tightness on
  sufficiently short right and left sub-intervals of a monotonicity interval.
- `Papers.arxiv_2403_07707.exists_finite_partition_tightlyBoundedOn_of_monotoneOn`,
  `Papers.arxiv_2403_07707.exists_finite_partition_tightlyBoundedOn_of_antitoneOn`: Theorem 1
  for non-decreasing and non-increasing polynomials on $[t_a, t_b]$.
- `Papers.arxiv_2403_07707.exists_finite_partition_tightlyBoundedOn_of_piecewiseMonotone`:
  extension of Theorem 1 to piecewise-monotonic polynomials on $[t_a, t_b]$.

## Source correspondence

From `brief.tex` (`arXiv:2403.07707v4`, Section II-C):
- Theorem 1: `exists_finite_partition_tightlyBoundedOn_of_monotoneOn`,
  `exists_finite_partition_tightlyBoundedOn_of_antitoneOn`, and
  `exists_finite_partition_tightlyBoundedOn_of_piecewiseMonotone`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_07707

open Polynomial
open scoped Polynomial

section PartitionStructure

/-- A finite partition $t_a = \tau_0 < \tau_1 < \dots < \tau_N = t_b$ of a compact interval
$[t_a, t_b]$ into $N$ sub-intervals. When $t_a = t_b$, $N = 0$ gives the degenerate zero-interval
partition. -/
structure IntervalPartition (t_a t_b : ℝ) where
  /-- Number of sub-intervals in the partition. -/
  numIntervals : ℕ
  /-- Strictly increasing partition nodes $\tau_0 < \tau_1 < \dots < \tau_N$. -/
  nodes : Fin (numIntervals + 1) → ℝ
  /-- Strict monotonicity of the partition nodes. -/
  strictMono : StrictMono nodes
  /-- Left endpoint matches $t_a$. -/
  left_eq : nodes 0 = t_a
  /-- Right endpoint matches $t_b$. -/
  right_eq : nodes (Fin.last numIntervals) = t_b

attribute [nolint defsWithUnderscore] IntervalPartition.numIntervals IntervalPartition.nodes

/-- Degenerate zero-interval partition of $[a, a]$. -/
@[expose, nolint defsWithUnderscore]
def IntervalPartition.empty (a : ℝ) : IntervalPartition a a where
  numIntervals := 0
  nodes := fun _ ↦ a
  strictMono := fun i j hij ↦ by
    have : i = j := Fin.ext (by omega)
    subst this
    exact (lt_irrefl _ hij).elim
  left_eq := rfl
  right_eq := rfl

@[simp]
lemma IntervalPartition.empty_numIntervals (a : ℝ) :
    (IntervalPartition.empty a).numIntervals = 0 := rfl

@[simp]
lemma IntervalPartition.empty_nodes (a : ℝ) (i : Fin 1) :
    (IntervalPartition.empty a).nodes i = a := rfl

/-- Single-interval partition $[a, b]$ for $a < b$. -/
@[expose, nolint defsWithUnderscore]
def IntervalPartition.single {a b : ℝ} (hab : a < b) : IntervalPartition a b where
  numIntervals := 1
  nodes := ![a, b]
  strictMono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  left_eq := rfl
  right_eq := rfl

@[simp]
lemma IntervalPartition.single_numIntervals {a b : ℝ} (hab : a < b) :
    (IntervalPartition.single hab).numIntervals = 1 := rfl

@[simp]
lemma IntervalPartition.single_nodes {a b : ℝ} (hab : a < b) :
    (IntervalPartition.single hab).nodes = ![a, b] := rfl

/-- Concatenation of a partition of $[a, b]$ with a partition of $[b, c]$ into a partition of
$[a, c]$. -/
@[expose, nolint defsWithUnderscore]
def IntervalPartition.append {a b c : ℝ} (P₁ : IntervalPartition a b)
    (P₂ : IntervalPartition b c) : IntervalPartition a c where
  numIntervals := P₁.numIntervals + P₂.numIntervals
  nodes := fun idx ↦
    if h : idx.1 ≤ P₁.numIntervals then
      P₁.nodes ⟨idx.1, Nat.lt_succ_of_le h⟩
    else
      P₂.nodes ⟨idx.1 - P₁.numIntervals, by omega⟩
  strictMono := by
    intro i j hij
    dsimp only
    split_ifs with hi hj hj
    · exact P₁.strictMono (Fin.mk_lt_mk.mpr hij)
    · have hle : P₁.nodes ⟨i.1, Nat.lt_succ_of_le hi⟩ ≤ b := calc
        P₁.nodes ⟨i.1, Nat.lt_succ_of_le hi⟩ ≤ P₁.nodes (Fin.last P₁.numIntervals) :=
          P₁.strictMono.monotone (Fin.le_last _)
        _ = b := P₁.right_eq
      have hlt : b < P₂.nodes ⟨j.1 - P₁.numIntervals, by omega⟩ := calc
        b = P₂.nodes 0 := P₂.left_eq.symm
        _ < P₂.nodes ⟨j.1 - P₁.numIntervals, by omega⟩ :=
          P₂.strictMono (Fin.mk_lt_mk.mpr (show (0 : ℕ) < j.1 - P₁.numIntervals by omega))
      exact lt_of_le_of_lt hle hlt
    · omega
    · exact P₂.strictMono (Fin.mk_lt_mk.mpr (by omega))
  left_eq := by
    simp [P₁.left_eq]
  right_eq := by
    by_cases h0 : P₂.numIntervals = 0
    · have hbc : b = c := calc
        b = P₂.nodes 0 := P₂.left_eq.symm
        _ = P₂.nodes (Fin.last P₂.numIntervals) := by congr 1; ext; simp [h0]
        _ = c := P₂.right_eq
      dsimp only [Fin.last]
      rw [dite_eq_left (by omega : P₁.numIntervals + P₂.numIntervals ≤ P₁.numIntervals)]
      have hidx : (⟨P₁.numIntervals + P₂.numIntervals, by omega⟩ : Fin (P₁.numIntervals + 1)) =
          Fin.last P₁.numIntervals := Fin.ext (by simp [h0])
      rw [hidx, P₁.right_eq, hbc]
    · dsimp only [Fin.last]
      rw [dite_eq_right (by omega : ¬ (P₁.numIntervals + P₂.numIntervals ≤ P₁.numIntervals))]
      have hidx : (⟨P₁.numIntervals + P₂.numIntervals - P₁.numIntervals, by omega⟩ :
          Fin (P₂.numIntervals + 1)) = Fin.last P₂.numIntervals :=
        Fin.ext (by dsimp [Fin.last]; omega)
      rw [hidx, P₂.right_eq]

@[simp]
lemma IntervalPartition.append_numIntervals {a b c : ℝ} (P₁ : IntervalPartition a b)
    (P₂ : IntervalPartition b c) :
    (P₁.append P₂).numIntervals = P₁.numIntervals + P₂.numIntervals := rfl

lemma IntervalPartition.append_nodes {a b c : ℝ} (P₁ : IntervalPartition a b)
    (P₂ : IntervalPartition b c) (idx : Fin ((P₁.append P₂).numIntervals + 1)) :
    (P₁.append P₂).nodes idx =
      if h : idx.1 ≤ P₁.numIntervals then
        P₁.nodes ⟨idx.1, Nat.lt_succ_of_le h⟩
      else
        P₂.nodes ⟨idx.1 - P₁.numIntervals, by
          have hlt : idx.1 < P₁.numIntervals + P₂.numIntervals + 1 := idx.isLt
          omega⟩ := rfl

/-- Every sub-interval of `P₁.append P₂` comes either from `P₁` or from `P₂`. -/
theorem IntervalPartition.append_subinterval_mem {a b c : ℝ} (P₁ : IntervalPartition a b)
    (P₂ : IntervalPartition b c) (i : Fin (P₁.append P₂).numIntervals) :
    (∃ i₁ : Fin P₁.numIntervals,
      (P₁.append P₂).nodes i.castSucc = P₁.nodes i₁.castSucc ∧
        (P₁.append P₂).nodes i.succ = P₁.nodes i₁.succ) ∨
    (∃ i₂ : Fin P₂.numIntervals,
      (P₁.append P₂).nodes i.castSucc = P₂.nodes i₂.castSucc ∧
        (P₁.append P₂).nodes i.succ = P₂.nodes i₂.succ) := by
  by_cases hi : i.1 < P₁.numIntervals
  · left
    refine ⟨⟨i.1, hi⟩, ?_, ?_⟩
    · dsimp only [IntervalPartition.append]
      exact dite_eq_left (Nat.le_of_lt hi)
    · simp only [IntervalPartition.append, Fin.succ]
      rw [dite_eq_left (Nat.succ_le_of_lt hi)]
  · right
    have hi2 : i.1 - P₁.numIntervals < P₂.numIntervals := by
      have := i.2
      dsimp [IntervalPartition.append] at this
      omega
    refine ⟨⟨i.1 - P₁.numIntervals, hi2⟩, ?_, ?_⟩
    · by_cases heq : i.1 = P₁.numIntervals
      · dsimp only [IntervalPartition.append]
        rw [dite_eq_left (by change i.1 ≤ P₁.numIntervals; omega)]
        have hidx : (⟨i.castSucc.1, Nat.lt_succ_of_le (by change i.1 ≤ P₁.numIntervals; omega)⟩ :
            Fin (P₁.numIntervals + 1)) = Fin.last P₁.numIntervals :=
          Fin.ext (by change i.1 = P₁.numIntervals; omega)
        have hnode :
            P₁.nodes ⟨i.castSucc.1, Nat.lt_succ_of_le (by change i.1 ≤ P₁.numIntervals; omega)⟩ =
              P₁.nodes (Fin.last P₁.numIntervals) := congrArg P₁.nodes hidx
        have hidx2 : (⟨i.1 - P₁.numIntervals, hi2⟩ : Fin P₂.numIntervals).castSucc = 0 :=
          Fin.ext (by change i.1 - P₁.numIntervals = 0; omega)
        exact hnode.trans (P₁.right_eq.trans
          (P₂.left_eq.symm.trans (congrArg P₂.nodes hidx2.symm)))
      · dsimp only [IntervalPartition.append]
        exact dite_eq_right (by change ¬ (i.1 ≤ P₁.numIntervals); omega)
    · simp only [IntervalPartition.append, Fin.succ]
      rw [dite_eq_right (by omega : ¬ (i.1 + 1 ≤ P₁.numIntervals))]
      congr 1
      ext
      dsimp only
      omega

end PartitionStructure

section SmallStepTightness

/-- Scaled translation coefficient identity: for $q(t) = p(a + t)$ and $h = b - a$, the $k$-th
coefficient of $p(a + (b - a)X)$ equals $q_k h^k$. -/
private lemma coeff_comp_affine_eq_shift_mul_pow (p : ℝ[X]) (a b : ℝ) (k : ℕ) :
    (p.comp (Polynomial.C a + Polynomial.C (b - a) * Polynomial.X)).coeff k =
      (p.comp (Polynomial.C a + Polynomial.X)).coeff k * (b - a) ^ k := by
  have hcomp : Polynomial.C a + Polynomial.C (b - a) * Polynomial.X =
      (Polynomial.C a + Polynomial.X).comp (Polynomial.C (b - a) * Polynomial.X) := by
    simp [Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp]
  rw [hcomp, ← Polynomial.comp_assoc]
  set q := p.comp (Polynomial.C a + Polynomial.X)
  rw [Polynomial.comp_C_mul_X_coeff]

/-- Evaluation of $q(t) = p(a + t)$ at $t$ equals $p(a + t)$. -/
private lemma eval_shift_poly (p : ℝ[X]) (a t : ℝ) :
    (p.comp (Polynomial.C a + Polynomial.X)).eval t = p.eval (a + t) := by
  simp [Polynomial.eval_comp]

/-- Degree bound for $q(t) = p(a + t)$. -/
private lemma natDegree_shift_poly_le {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) (a : ℝ) :
    (p.comp (Polynomial.C a + Polynomial.X)).natDegree ≤ n := by
  have hlin : (Polynomial.C a + Polynomial.X).natDegree ≤ 1 := by compute_degree!
  calc (p.comp (Polynomial.C a + Polynomial.X)).natDegree
      ≤ p.natDegree * (Polynomial.C a + Polynomial.X).natDegree := Polynomial.natDegree_comp_le
    _ ≤ n * 1 := Nat.mul_le_mul hp hlin
    _ = n := Nat.mul_one n

/-- For a polynomial $q \in \mathbb{R}[X]$ of degree $\le n$ that is non-decreasing on $[0, L]$
with $L > 0$, the lowest-degree nonzero positive-index coefficient $q_{k_0}$ ($1 \le k_0 \le n$)
must be strictly positive. -/
private lemma first_nonzero_coeff_pos_of_monotoneOn {n : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ n)
    {L : ℝ} (hL : 0 < L) (hmono : MonotoneOn (fun t ↦ q.eval t) (Set.Icc 0 L))
    {k₀ : ℕ} (hk₀1 : 1 ≤ k₀) (hk₀n : k₀ ≤ n) (hk₀_ne : q.coeff k₀ ≠ 0)
    (hbefore : ∀ k, 1 ≤ k → k < k₀ → q.coeff k = 0) :
    0 < q.coeff k₀ := by
  by_contra hle
  push Not at hle
  have hneg : q.coeff k₀ < 0 := lt_of_le_of_ne hle hk₀_ne
  have hc₁ : 0 < (-q.coeff k₀) / 2 := by linarith
  let tail : Fin (n - k₀) → ℝ := fun r ↦ -q.coeff (k₀ + 1 + r.1)
  obtain ⟨t₀, ht₀, ht₀_prop⟩ := exists_threshold_geometric_poly_nonneg hc₁ tail
  set t : ℝ := min L t₀
  have ht_pos : 0 < t := lt_min hL ht₀.1
  have ht_le_L : t ≤ L := min_le_left _ _
  have ht_le_t₀ : t ≤ t₀ := min_le_right _ _
  have hgeom := ht₀_prop t ⟨ht_pos, ht_le_t₀⟩
  have heval_diff : q.eval t - q.eval 0 =
      t ^ (k₀ - 1) *
        (q.coeff k₀ * t + ∑ r : Fin (n - k₀), q.coeff (k₀ + 1 + r.1) * t ^ (r.1 + 2)) := by
    have hq0 : q.eval 0 = q.coeff 0 := (Polynomial.coeff_zero_eq_eval_zero q).symm
    rw [hq0, q.eval_eq_sum_range' (Nat.lt_succ_of_le hq)]
    have hsplit : ∑ k ∈ Finset.range (n + 1), q.coeff k * t ^ k =
        q.coeff 0 + ∑ k ∈ Finset.Ico 1 (n + 1), q.coeff k * t ^ k := by
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
      simp
    have hsplit2 : ∑ k ∈ Finset.Ico 1 (n + 1), q.coeff k * t ^ k =
        ∑ k ∈ Finset.Ico k₀ (n + 1), q.coeff k * t ^ k := by
      symm
      refine Finset.sum_subset (Finset.Ico_subset_Ico_left hk₀1) fun k hk hnot ↦ ?_
      rw [Finset.mem_Ico] at hk hnot
      have hlt : k < k₀ := by omega
      rw [hbefore k hk.1 hlt, zero_mul]
    rw [hsplit, hsplit2, add_sub_cancel_left]
    have hico : ∑ k ∈ Finset.Ico k₀ (n + 1), q.coeff k * t ^ k =
        q.coeff k₀ * t ^ k₀ + ∑ r : Fin (n - k₀), q.coeff (k₀ + 1 + r.1) * t ^ (k₀ + 1 + r.1) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (a := k₀) (b := n + 1) (Nat.lt_succ_of_le hk₀n)
        (fun k ↦ q.coeff k * t ^ k)]
      congr 1
      refine Finset.sum_bij (fun k hk ↦ (⟨k - (k₀ + 1), by
          rw [Finset.mem_Ico] at hk; omega⟩ : Fin (n - k₀)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          rw [Finset.mem_Ico] at hk₁ hk₂
          have hval := congrArg Fin.val h
          dsimp only at hval
          omega)
        (fun r _ ↦ ⟨k₀ + 1 + r.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
          Fin.ext (by dsimp only; omega)⟩)
        (fun k hk ↦ by
          rw [Finset.mem_Ico] at hk
          dsimp only
          have hk_eq : k₀ + 1 + (k - (k₀ + 1)) = k := by omega
          rw [hk_eq])
    rw [hico, mul_add, Finset.mul_sum]
    have hpow0 : t ^ (k₀ - 1) * (q.coeff k₀ * t) = q.coeff k₀ * t ^ k₀ := by
      calc t ^ (k₀ - 1) * (q.coeff k₀ * t)
          = q.coeff k₀ * (t ^ (k₀ - 1) * t) := by ring
        _ = q.coeff k₀ * t ^ ((k₀ - 1) + 1) := by rw [← pow_succ]
        _ = q.coeff k₀ * t ^ k₀ := by congr 2; omega
    rw [hpow0]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hexp : (k₀ - 1) + (r.1 + 2) = k₀ + 1 + r.1 := by omega
    calc q.coeff (k₀ + 1 + r.1) * t ^ (k₀ + 1 + r.1)
        = q.coeff (k₀ + 1 + r.1) * t ^ ((k₀ - 1) + (r.1 + 2)) := by rw [hexp]
      _ = q.coeff (k₀ + 1 + r.1) * (t ^ (k₀ - 1) * t ^ (r.1 + 2)) := by rw [pow_add]
      _ = t ^ (k₀ - 1) * (q.coeff (k₀ + 1 + r.1) * t ^ (r.1 + 2)) := by ring
  have hsum_neg : q.coeff k₀ * t +
      ∑ r : Fin (n - k₀), q.coeff (k₀ + 1 + r.1) * t ^ (r.1 + 2) < 0 := by
    have hneg_sum : ∑ r : Fin (n - k₀), tail r * t ^ (r.1 + 2) =
        -(∑ r : Fin (n - k₀), q.coeff (k₀ + 1 + r.1) * t ^ (r.1 + 2)) := by
      simp [tail, Finset.sum_neg_distrib]
    rw [hneg_sum] at hgeom
    nlinarith
  have hlt_eval : q.eval t < q.eval 0 := by
    have hprod : t ^ (k₀ - 1) *
        (q.coeff k₀ * t + ∑ r : Fin (n - k₀), q.coeff (k₀ + 1 + r.1) * t ^ (r.1 + 2)) < 0 :=
      mul_neg_of_pos_of_neg (pow_pos ht_pos _) hsum_neg
    linarith [heval_diff]
  have hle_eval : q.eval 0 ≤ q.eval t :=
    hmono ⟨le_rfl, hL.le⟩ ⟨ht_pos.le, ht_le_L⟩ ht_pos.le
  linarith

/-- Splitting a sum over `Fin (n + 1)` into its `0` term and `Finset.Ico 1 (n + 1)`. -/
private lemma sum_fin_eq_Ico {n : ℕ} (f : ℕ → ℝ) :
    (∑ k : Fin (n + 1), f k.1) = f 0 + ∑ k ∈ Finset.Ico 1 (n + 1), f k := by
  rw [Fin.sum_univ_eq_sum_range, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]

/-- Right-endpoint small-step tightness: if $p \in \mathbb{R}[X]$ has degree $\le n$ and is
non-decreasing on $[a, b_{\max}]$ with $a < b_{\max}$, there exists $\delta > 0$ such that $p$ is
tightly bounded by its degree-$n$ Bernstein coefficients on $[a, b]$ for every
$b \in (a, \min(b_{\max}, a + \delta)]$. -/
theorem exists_right_tightlyBoundedOn {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n)
    {a b_max : ℝ} (hab : a < b_max) (hmono : MonotoneOn (fun t ↦ p.eval t) (Set.Icc a b_max)) :
    ∃ δ > 0, ∀ b ∈ Set.Ioc a (min b_max (a + δ)), IsTightlyBoundedOn n p a b := by
  let q := p.comp (Polynomial.C a + Polynomial.X)
  have hq_deg : q.natDegree ≤ n := natDegree_shift_poly_le hp a
  have hq_mono : MonotoneOn (fun t ↦ q.eval t) (Set.Icc 0 (b_max - a)) := by
    intro t₁ ht₁ t₂ ht₂ ht12
    simp only [q, eval_shift_poly]
    exact hmono ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
      ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩ (by linarith)
  have hq0 : p.eval a = q.coeff 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [q, Polynomial.eval_comp]
  let S : Finset ℕ := (Finset.Icc 1 n).filter (fun k ↦ q.coeff k ≠ 0)
  by_cases hS : S.Nonempty
  · set k₀ := S.min' hS
    have hk₀_mem : k₀ ∈ S := Finset.min'_mem S hS
    rw [Finset.mem_filter, Finset.mem_Icc] at hk₀_mem
    have hk₀1 : 1 ≤ k₀ := hk₀_mem.1.1
    have hk₀n : k₀ ≤ n := hk₀_mem.1.2
    have hk₀_ne : q.coeff k₀ ≠ 0 := hk₀_mem.2
    have hbefore : ∀ k, 1 ≤ k → k < k₀ → q.coeff k = 0 := by
      intro k hk1 hlt
      by_contra hne
      have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, by omega⟩, hne⟩
      exact not_lt_of_ge (Finset.min'_le S k hkS) hlt
    have hk₀_pos : 0 < q.coeff k₀ :=
      first_nonzero_coeff_pos_of_monotoneOn hq_deg (sub_pos.mpr hab) hq_mono hk₀1 hk₀n hk₀_ne
        hbefore
    have hleft_step : ∀ j : Fin (n + 1), ∃ δ₀ > 0, ∀ h ∈ Set.Ioc (0 : ℝ) δ₀,
        intervalBernsteinCoeff n p a (a + h) 0 ≤ intervalBernsteinCoeff n p a (a + h) j := by
      intro j
      by_cases hjk₀ : k₀ ≤ j.1
      · have hBpos : 0 < bernsteinCoeffMatrix n j ⟨k₀, Nat.lt_succ_of_le hk₀n⟩ :=
          bernsteinCoeffMatrix_pos_of_le hjk₀
        have hc₁ : 0 < bernsteinCoeffMatrix n j ⟨k₀, Nat.lt_succ_of_le hk₀n⟩ * q.coeff k₀ :=
          mul_pos hBpos hk₀_pos
        let tail : Fin (n - k₀) → ℝ := fun r ↦
          bernsteinCoeffMatrix n j ⟨k₀ + 1 + r.1, by omega⟩ * q.coeff (k₀ + 1 + r.1)
        obtain ⟨h₀, hh₀, hh₀_prop⟩ := exists_threshold_geometric_poly_nonneg hc₁ tail
        refine ⟨h₀, hh₀.1, fun h hh ↦ ?_⟩
        rw [intervalBernsteinCoeff_zero hp a (a + h), hq0, intervalBernsteinCoeff_def,
          Matrix.mulVec, dotProduct]
        let f : ℕ → ℝ := fun k ↦
          if hk : k < n + 1 then bernsteinCoeffMatrix n j ⟨k, hk⟩ * (q.coeff k * h ^ k) else 0
        have hrew : (∑ k : Fin (n + 1), bernsteinCoeffMatrix n j k *
            (p.comp (C a + C (a + h - a) * X)).coeff k.1) = ∑ k : Fin (n + 1), f k.1 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [f]
          rw [dite_eq_left k.2, coeff_comp_affine_eq_shift_mul_pow, add_sub_cancel_left]
        have hterm0 : ∑ k : Fin (n + 1), f k.1 =
            q.coeff 0 + ∑ k ∈ Finset.Ico k₀ (n + 1), f k := by
          rw [sum_fin_eq_Ico]
          have hf0 : f 0 = q.coeff 0 := by simp [f]
          rw [hf0]
          congr 1
          symm
          refine Finset.sum_subset (Finset.Ico_subset_Ico_left hk₀1) fun k hk hnot ↦ ?_
          rw [Finset.mem_Ico] at hk hnot
          simp [f, hbefore k hk.1 (by omega)]
        rw [hrew, hterm0]
        suffices hnonneg : 0 ≤ ∑ k ∈ Finset.Ico k₀ (n + 1), f k by linarith
        have hfactor : ∑ k ∈ Finset.Ico k₀ (n + 1), f k =
            h ^ (k₀ - 1) * (bernsteinCoeffMatrix n j ⟨k₀, Nat.lt_succ_of_le hk₀n⟩ * q.coeff k₀ * h +
              ∑ r : Fin (n - k₀), tail r * h ^ (r.1 + 2)) := by
          rw [Finset.sum_eq_sum_Ico_succ_bot (a := k₀) (b := n + 1) (Nat.lt_succ_of_le hk₀n) f,
            mul_add, Finset.mul_sum]
          have hfk₀ : f k₀ = bernsteinCoeffMatrix n j ⟨k₀, Nat.lt_succ_of_le hk₀n⟩ *
              (q.coeff k₀ * h ^ k₀) := by
            dsimp only [f]
            exact dite_eq_left (Nat.lt_succ_of_le hk₀n)
          have hfirst : h ^ (k₀ - 1) *
              (bernsteinCoeffMatrix n j ⟨k₀, Nat.lt_succ_of_le hk₀n⟩ * q.coeff k₀ * h) = f k₀ := by
            rw [hfk₀]
            calc h ^ (k₀ - 1) *
                  (bernsteinCoeffMatrix n j ⟨k₀, Nat.lt_succ_of_le hk₀n⟩ * q.coeff k₀ * h)
                = bernsteinCoeffMatrix n j ⟨k₀, Nat.lt_succ_of_le hk₀n⟩ *
                    (q.coeff k₀ * (h ^ (k₀ - 1) * h)) := by ring
              _ = bernsteinCoeffMatrix n j ⟨k₀, Nat.lt_succ_of_le hk₀n⟩ *
                    (q.coeff k₀ * h ^ ((k₀ - 1) + 1)) := by rw [← pow_succ]
              _ = bernsteinCoeffMatrix n j ⟨k₀, Nat.lt_succ_of_le hk₀n⟩ *
                    (q.coeff k₀ * h ^ k₀) := by congr 3; omega
          rw [hfirst]
          congr 1
          refine Finset.sum_bij (fun k hk ↦ (⟨k - (k₀ + 1), by
              rw [Finset.mem_Ico] at hk; omega⟩ : Fin (n - k₀)))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun k₁ hk₁ k₂ hk₂ h ↦ by
              rw [Finset.mem_Ico] at hk₁ hk₂
              have hval := congrArg Fin.val h
              dsimp only at hval
              omega)
            (fun r _ ↦ ⟨k₀ + 1 + r.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
              Fin.ext (by dsimp only; omega)⟩)
            (fun k hk ↦ ?_)
          rw [Finset.mem_Ico] at hk
          dsimp only [f, tail]
          rw [dite_eq_left hk.2]
          have hk_eq : k₀ + 1 + (k - (k₀ + 1)) = k := by omega
          have hexp : (k₀ - 1) + (k - (k₀ + 1) + 2) = k := by omega
          simp only [hk_eq]
          calc bernsteinCoeffMatrix n j ⟨k, hk.2⟩ * (q.coeff k * h ^ k)
              = bernsteinCoeffMatrix n j ⟨k, hk.2⟩ *
                  (q.coeff k * h ^ ((k₀ - 1) + (k - (k₀ + 1) + 2))) := by rw [hexp]
            _ = bernsteinCoeffMatrix n j ⟨k, hk.2⟩ *
                  (q.coeff k * (h ^ (k₀ - 1) * h ^ (k - (k₀ + 1) + 2))) := by rw [pow_add]
            _ = h ^ (k₀ - 1) * (bernsteinCoeffMatrix n j ⟨k, hk.2⟩ *
                  q.coeff k * h ^ (k - (k₀ + 1) + 2)) := by ring
        rw [hfactor]
        exact mul_nonneg (pow_nonneg hh.1.le _) (hh₀_prop h hh)
      · refine ⟨1, zero_lt_one, fun h _ ↦ ?_⟩
        rw [intervalBernsteinCoeff_zero hp a (a + h), hq0, intervalBernsteinCoeff_def,
          Matrix.mulVec, dotProduct]
        let f : ℕ → ℝ := fun k ↦
          if hk : k < n + 1 then bernsteinCoeffMatrix n j ⟨k, hk⟩ * (q.coeff k * h ^ k) else 0
        have hrew : (∑ k : Fin (n + 1), bernsteinCoeffMatrix n j k *
            (p.comp (C a + C (a + h - a) * X)).coeff k.1) = ∑ k : Fin (n + 1), f k.1 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [f]
          rw [dite_eq_left k.2, coeff_comp_affine_eq_shift_mul_pow, add_sub_cancel_left]
        rw [hrew, sum_fin_eq_Ico]
        have hf0 : f 0 = q.coeff 0 := by simp [f]
        have hzero : ∑ k ∈ Finset.Ico 1 (n + 1), f k = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [Finset.mem_Ico] at hk
          by_cases hkk₀ : k < k₀
          · simp [f, hbefore k hk.1 hkk₀]
          · have hjk : j.1 < k := by omega
            have hB0 : bernsteinCoeffMatrix n j ⟨k, hk.2⟩ = 0 :=
              bernsteinCoeffMatrix_apply_of_gt (j := j) (k := ⟨k, hk.2⟩) hjk
            simp [f, hB0]
        rw [hf0, hzero, add_zero]
    have hright_step : ∀ j : Fin (n + 1), ∃ δ₁ > 0, ∀ h ∈ Set.Ioc (0 : ℝ) δ₁,
        intervalBernsteinCoeff n p a (a + h) j ≤
          intervalBernsteinCoeff n p a (a + h) (Fin.last n) := by
      intro j
      by_cases hjn : j.1 < n
      · have hBlt : bernsteinCoeffMatrix n j ⟨k₀, Nat.lt_succ_of_le hk₀n⟩ < 1 :=
          bernsteinCoeffMatrix_lt_one hjn hk₀1
        have hc₁ : 0 < (1 - bernsteinCoeffMatrix n j ⟨k₀, Nat.lt_succ_of_le hk₀n⟩) * q.coeff k₀ :=
          mul_pos (sub_pos.mpr hBlt) hk₀_pos
        let tail : Fin (n - k₀) → ℝ := fun r ↦
          (1 - bernsteinCoeffMatrix n j ⟨k₀ + 1 + r.1, by omega⟩) * q.coeff (k₀ + 1 + r.1)
        obtain ⟨h₁, hh₁, hh₁_prop⟩ := exists_threshold_geometric_poly_nonneg hc₁ tail
        refine ⟨h₁, hh₁.1, fun h hh ↦ ?_⟩
        simp only [intervalBernsteinCoeff_def, Matrix.mulVec, dotProduct]
        let g : ℕ → ℝ := fun k ↦
          if hk : k < n + 1 then (1 - bernsteinCoeffMatrix n j ⟨k, hk⟩) * (q.coeff k * h ^ k)
          else 0
        suffices hdiff : 0 ≤ ∑ k : Fin (n + 1), g k.1 by
          have hsub : (∑ k : Fin (n + 1), bernsteinCoeffMatrix n (Fin.last n) k *
                (p.comp (C a + C (a + h - a) * X)).coeff k.1) -
              (∑ k : Fin (n + 1), bernsteinCoeffMatrix n j k *
                (p.comp (C a + C (a + h - a) * X)).coeff k.1) =
              ∑ k : Fin (n + 1), g k.1 := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            dsimp only [g]
            rw [dite_eq_left k.2, bernsteinCoeffMatrix_last_row, one_mul,
              coeff_comp_affine_eq_shift_mul_pow, add_sub_cancel_left]
            ring
          linarith
        rw [sum_fin_eq_Ico]
        have hg0 : g 0 = 0 := by simp [g]
        rw [hg0, zero_add]
        have hico : ∑ k ∈ Finset.Ico 1 (n + 1), g k = ∑ k ∈ Finset.Ico k₀ (n + 1), g k := by
          symm
          refine Finset.sum_subset (Finset.Ico_subset_Ico_left hk₀1) fun k hk hnot ↦ ?_
          rw [Finset.mem_Ico] at hk hnot
          simp [g, hbefore k hk.1 (by omega)]
        rw [hico]
        have hfactor : ∑ k ∈ Finset.Ico k₀ (n + 1), g k =
            h ^ (k₀ - 1) * ((1 - bernsteinCoeffMatrix n j ⟨k₀, Nat.lt_succ_of_le hk₀n⟩) *
              q.coeff k₀ * h + ∑ r : Fin (n - k₀), tail r * h ^ (r.1 + 2)) := by
          rw [Finset.sum_eq_sum_Ico_succ_bot (a := k₀) (b := n + 1) (Nat.lt_succ_of_le hk₀n) g,
            mul_add, Finset.mul_sum]
          have hgk₀ : g k₀ = (1 - bernsteinCoeffMatrix n j ⟨k₀, Nat.lt_succ_of_le hk₀n⟩) *
              (q.coeff k₀ * h ^ k₀) := by
            dsimp only [g]
            exact dite_eq_left (Nat.lt_succ_of_le hk₀n)
          have hfirst : h ^ (k₀ - 1) *
              ((1 - bernsteinCoeffMatrix n j ⟨k₀, Nat.lt_succ_of_le hk₀n⟩) * q.coeff k₀ * h) =
              g k₀ := by
            rw [hgk₀]
            calc h ^ (k₀ - 1) *
                  ((1 - bernsteinCoeffMatrix n j ⟨k₀, Nat.lt_succ_of_le hk₀n⟩) * q.coeff k₀ * h)
                = (1 - bernsteinCoeffMatrix n j ⟨k₀, Nat.lt_succ_of_le hk₀n⟩) *
                    (q.coeff k₀ * (h ^ (k₀ - 1) * h)) := by ring
              _ = (1 - bernsteinCoeffMatrix n j ⟨k₀, Nat.lt_succ_of_le hk₀n⟩) *
                    (q.coeff k₀ * h ^ ((k₀ - 1) + 1)) := by rw [← pow_succ]
              _ = (1 - bernsteinCoeffMatrix n j ⟨k₀, Nat.lt_succ_of_le hk₀n⟩) *
                    (q.coeff k₀ * h ^ k₀) := by congr 3; omega
          rw [hfirst]
          congr 1
          refine Finset.sum_bij (fun k hk ↦ (⟨k - (k₀ + 1), by
              rw [Finset.mem_Ico] at hk; omega⟩ : Fin (n - k₀)))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun k₁ hk₁ k₂ hk₂ h ↦ by
              rw [Finset.mem_Ico] at hk₁ hk₂
              have hval := congrArg Fin.val h
              dsimp only at hval
              omega)
            (fun r _ ↦ ⟨k₀ + 1 + r.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
              Fin.ext (by dsimp only; omega)⟩)
            (fun k hk ↦ ?_)
          rw [Finset.mem_Ico] at hk
          dsimp only [g, tail]
          rw [dite_eq_left hk.2]
          have hk_eq : k₀ + 1 + (k - (k₀ + 1)) = k := by omega
          have hexp : (k₀ - 1) + (k - (k₀ + 1) + 2) = k := by omega
          simp only [hk_eq]
          calc (1 - bernsteinCoeffMatrix n j ⟨k, hk.2⟩) * (q.coeff k * h ^ k)
              = (1 - bernsteinCoeffMatrix n j ⟨k, hk.2⟩) *
                  (q.coeff k * h ^ ((k₀ - 1) + (k - (k₀ + 1) + 2))) := by rw [hexp]
            _ = (1 - bernsteinCoeffMatrix n j ⟨k, hk.2⟩) *
                  (q.coeff k * (h ^ (k₀ - 1) * h ^ (k - (k₀ + 1) + 2))) := by rw [pow_add]
            _ = h ^ (k₀ - 1) * ((1 - bernsteinCoeffMatrix n j ⟨k, hk.2⟩) *
                  q.coeff k * h ^ (k - (k₀ + 1) + 2)) := by ring
        rw [hfactor]
        exact mul_nonneg (pow_nonneg hh.1.le _) (hh₁_prop h hh)
      · have hj_val : j.1 = n := by have := j.2; omega
        have hjeq : j = Fin.last n := Fin.ext hj_val
        subst hjeq
        exact ⟨1, zero_lt_one, fun _ _ ↦ le_rfl⟩
    choose δ₀ hδ₀_pos hδ₀_prop using hleft_step
    choose δ₁ hδ₁_pos hδ₁_prop using hright_step
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ min (δ₀ j) (δ₁ j))
    have hδ_pos : 0 < δ :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ lt_min (hδ₀_pos j) (hδ₁_pos j)
    refine ⟨δ, hδ_pos, fun b hb ↦ ?_⟩
    have hba : 0 < b - a := sub_pos.mpr hb.1
    have hb_eq : b = a + (b - a) := (add_sub_cancel a b).symm
    rw [hb_eq]
    refine isTightlyBoundedOn_of_endpoint_bounds hp fun j ↦ ?_
    have hle_j : b - a ≤ min (δ₀ j) (δ₁ j) :=
      le_trans (by linarith [hb.2, min_le_right b_max (a + δ)])
        (Finset.inf'_le (fun j ↦ min (δ₀ j) (δ₁ j)) (Finset.mem_univ j))
    exact ⟨hδ₀_prop j (b - a) ⟨hba, le_trans hle_j (min_le_left _ _)⟩,
      hδ₁_prop j (b - a) ⟨hba, le_trans hle_j (min_le_right _ _)⟩⟩
  · refine ⟨1, zero_lt_one, fun b hb ↦ ?_⟩
    have hconst : ∀ k, 1 ≤ k → q.coeff k = 0 := by
      intro k hk1
      by_cases hkn : k ≤ n
      · by_contra hne
        exact hS ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkn⟩, hne⟩⟩
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq_deg (by omega))
    have hval : ∀ t : ℝ, q.eval t = q.coeff 0 := by
      intro t
      rw [q.eval_eq_sum_range' (Nat.lt_succ_of_le hq_deg),
        Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
      have hzero : ∑ k ∈ Finset.Ico 1 (n + 1), q.coeff k * t ^ k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [hconst k (Finset.mem_Ico.mp hk).1, zero_mul]
      simp [hzero]
    have hpa : p.eval a = q.coeff 0 := hq0
    have hpb : p.eval b = q.coeff 0 := by
      have : b = a + (b - a) := (add_sub_cancel a b).symm
      rw [this, ← eval_shift_poly p a (b - a), hval]
    intro j
    have hβ : intervalBernsteinCoeff n p a b j = q.coeff 0 := by
      rw [intervalBernsteinCoeff_def, Matrix.mulVec, dotProduct]
      let f : ℕ → ℝ := fun k ↦
        if hk : k < n + 1 then bernsteinCoeffMatrix n j ⟨k, hk⟩ * (q.coeff k * (b - a) ^ k) else 0
      have hrew : (∑ k : Fin (n + 1), bernsteinCoeffMatrix n j k *
          (p.comp (C a + C (b - a) * X)).coeff k.1) = ∑ k : Fin (n + 1), f k.1 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [f]
        rw [dite_eq_left k.2, coeff_comp_affine_eq_shift_mul_pow]
      rw [hrew, sum_fin_eq_Ico]
      have hf0 : f 0 = q.coeff 0 := by simp [f]
      have hzero : ∑ k ∈ Finset.Ico 1 (n + 1), f k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk_mem := Finset.mem_Ico.mp hk
          simp [f, hconst k hk_mem.1]
      rw [hf0, hzero, add_zero]
    rw [hβ, hpa, hpb, min_self, max_self]
    exact ⟨le_rfl, le_rfl⟩

/-- Uniqueness of Bernstein coefficients: if two degree-$n$ Bernstein coefficient vectors
produce identical evaluations on $\mathbb{R}$, they are equal. -/
private lemma bernsteinEval_injective {n : ℕ} {α β : Fin (n + 1) → ℝ}
    (h : ∀ s : ℝ, bernsteinEval n α s = bernsteinEval n β s) :
    α = β := by
  let P : ℝ[X] := ∑ j : Fin (n + 1),
    Polynomial.C ((α j - β j) * (n.choose j.1 : ℝ)) * Polynomial.X ^ j.1
  have hP_eval : ∀ u : ℝ, 0 < u → P.eval u = 0 := by
    intro u hu
    have h1u : (0 : ℝ) < 1 + u := by linarith
    have hs : bernsteinEval n α (u / (1 + u)) - bernsteinEval n β (u / (1 + u)) = 0 :=
      sub_eq_zero.mpr (h (u / (1 + u)))
    have hmul : (1 + u) ^ n *
        (bernsteinEval n α (u / (1 + u)) - bernsteinEval n β (u / (1 + u))) = 0 := by
      rw [hs, mul_zero]
    have h1sub : 1 - u / (1 + u) = 1 / (1 + u) := by
      field_simp [h1u.ne']
      ring
    have hpoly : (1 + u) ^ n *
        (bernsteinEval n α (u / (1 + u)) - bernsteinEval n β (u / (1 + u))) = P.eval u := by
      simp only [P, bernsteinEval_apply, bernsteinPolynomial, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_natCast, Polynomial.eval_sub, Polynomial.eval_one, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjn : j.1 ≤ n := Nat.lt_succ_iff.mp j.2
      rw [h1sub, div_pow, one_div, inv_pow]
      have hpow_split : (1 + u) ^ n = (1 + u) ^ j.1 * (1 + u) ^ (n - j.1) := by
        rw [← pow_add, Nat.add_sub_of_le hjn]
      rw [hpow_split]
      have hp1 : (1 + u) ^ j.1 ≠ 0 := pow_ne_zero _ h1u.ne'
      have hp2 : (1 + u) ^ (n - j.1) ≠ 0 := pow_ne_zero _ h1u.ne'
      field_simp [hp1, hp2]
    rw [← hpoly, hmul]
  have hP_zero : P = 0 := by
    by_contra hne
    have hsub : Set.Ioi (0 : ℝ) ⊆ (P.roots.toFinset : Set ℝ) := by
      intro u hu
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
      exact hP_eval u hu
    have hinf_Ioi : (Set.Ioi (0 : ℝ)).Infinite :=
      Set.infinite_of_injective_forall_mem
        (f := fun k : ℕ ↦ (k : ℝ) + 1)
        (fun k m hkm ↦ Nat.cast_injective (add_right_cancel hkm))
        (fun k ↦ Set.mem_Ioi.mpr (by positivity))
    exact absurd (Finset.finite_toSet P.roots.toFinset) (Set.Infinite.mono hsub hinf_Ioi)
  funext j
  have hcoeff := congrArg (fun q : ℝ[X] ↦ q.coeff j.1) hP_zero
  dsimp only [P] at hcoeff
  have hsum_coeff : ∀ (s : Finset (Fin (n + 1))) (g : Fin (n + 1) → ℝ[X]),
      (∑ i ∈ s, g i).coeff j.1 = ∑ i ∈ s, (g i).coeff j.1 := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha]
  rw [hsum_coeff, Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single j] at hcoeff
  · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one,
      mul_eq_zero] at hcoeff
    have hch : (n.choose j.1 : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp j.2)).ne'
    exact sub_eq_zero.mp (hcoeff.resolve_right hch)
  · intro i _ hij
    have hne_val : j.1 ≠ i.1 := fun hval ↦ hij (Fin.ext hval.symm)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (fun h ↦ absurd h hne_val),
      mul_zero]
  · intro hj_mem
    exact absurd (Finset.mem_univ j) hj_mem

/-- Reflection invariance of `intervalBernsteinCoeff`: negating and reflecting $p$ across $0$
reverses and negates the Bernstein coefficients on $[-b, -a]$. -/
private lemma intervalBernsteinCoeff_neg_comp_neg {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n)
    (a b : ℝ) (j : Fin (n + 1)) :
    intervalBernsteinCoeff n (-p.comp (-Polynomial.X)) (-b) (-a) j =
      -intervalBernsteinCoeff n p a b j.rev := by
  have hp_rev : (-p.comp (-Polynomial.X)).natDegree ≤ n := by
    rw [Polynomial.natDegree_neg]
    have hdeg_neg : (-Polynomial.X : ℝ[X]).natDegree ≤ 1 := by
      rw [Polynomial.natDegree_neg, Polynomial.natDegree_X]
    calc (p.comp (-Polynomial.X)).natDegree
        ≤ p.natDegree * (-Polynomial.X : ℝ[X]).natDegree := Polynomial.natDegree_comp_le
      _ ≤ n * 1 := Nat.mul_le_mul hp hdeg_neg
      _ = n := Nat.mul_one n
  have heq : intervalBernsteinCoeff n (-p.comp (-Polynomial.X)) (-b) (-a) =
      fun k : Fin (n + 1) ↦ -intervalBernsteinCoeff n p a b k.rev := by
    refine bernsteinEval_injective fun s ↦ ?_
    rw [bernsteinEval_intervalBernsteinCoeff hp_rev (-b) (-a) s]
    simp only [Polynomial.eval_neg, Polynomial.eval_comp, Polynomial.eval_X]
    have hrev_sum :
        bernsteinEval n (fun k : Fin (n + 1) ↦ -intervalBernsteinCoeff n p a b k.rev) s =
          -bernsteinEval n (intervalBernsteinCoeff n p a b) (1 - s) := by
      simp only [bernsteinEval_apply, neg_mul, Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_bij (fun k _ ↦ k.rev) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.rev_injective h)
        (fun k _ ↦ ⟨k.rev, Finset.mem_univ _, Fin.rev_rev k⟩)
        (fun k _ ↦ ?_)
      have hkn : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
      have hsub : n + 1 - (k.1 + 1) = n - k.1 := by omega
      simp only [Fin.val_rev, hsub]
      rw [bernsteinPolynomial_eval_one_sub hkn s]
    rw [hrev_sum, bernsteinEval_intervalBernsteinCoeff hp a b (1 - s)]
    congr 2
    ring
  exact congrFun heq j

/-- Left-endpoint small-step tightness: if $p \in \mathbb{R}[X]$ has degree $\le n$ and is
non-decreasing on $[t_a, b]$ with $t_a < b$, there exists $\delta > 0$ such that $p$ is
tightly bounded by its degree-$n$ Bernstein coefficients on $[a, b]$ for every
$a \in [\max(t_a, b - \delta), b)$. -/
theorem exists_left_tightlyBoundedOn {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n)
    {t_a b : ℝ} (hab : t_a < b) (hmono : MonotoneOn (fun t ↦ p.eval t) (Set.Icc t_a b)) :
    ∃ δ > 0, ∀ a ∈ Set.Ico (max t_a (b - δ)) b, IsTightlyBoundedOn n p a b := by
  let p_rev : ℝ[X] := -p.comp (-Polynomial.X)
  have hp_rev : p_rev.natDegree ≤ n := by
    dsimp only [p_rev]
    rw [Polynomial.natDegree_neg]
    have hdeg_neg : (-Polynomial.X : ℝ[X]).natDegree ≤ 1 := by
      rw [Polynomial.natDegree_neg, Polynomial.natDegree_X]
    calc (p.comp (-Polynomial.X)).natDegree
        ≤ p.natDegree * (-Polynomial.X : ℝ[X]).natDegree := Polynomial.natDegree_comp_le
      _ ≤ n * 1 := Nat.mul_le_mul hp hdeg_neg
      _ = n := Nat.mul_one n
  have hmono_rev : MonotoneOn (fun t ↦ p_rev.eval t) (Set.Icc (-b) (-t_a)) := by
    intro t₁ ht₁ t₂ ht₂ ht12
    simp only [p_rev, Polynomial.eval_neg, Polynomial.eval_comp, Polynomial.eval_X, neg_le_neg_iff]
    exact hmono ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩
      ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩ (by linarith)
  obtain ⟨δ, hδ_pos, hδ_prop⟩ :=
    exists_right_tightlyBoundedOn hp_rev (neg_lt_neg hab) hmono_rev
  refine ⟨δ, hδ_pos, fun a ha ↦ ?_⟩
  have hna : -a ∈ Set.Ioc (-b) (min (-t_a) (-b + δ)) := by
    refine ⟨neg_lt_neg ha.2, le_min (neg_le_neg (le_trans (le_max_left _ _) ha.1)) ?_⟩
    have h1 := le_trans (le_max_right t_a (b - δ)) ha.1
    linarith
  have htight_rev := hδ_prop (-a) hna
  intro j
  have hcoeff := intervalBernsteinCoeff_neg_comp_neg hp a b j.rev
  rw [Fin.rev_rev] at hcoeff
  have hspec := htight_rev j.rev
  dsimp only [p_rev] at hspec
  simp only [Polynomial.eval_neg, Polynomial.eval_comp, Polynomial.eval_X, neg_neg, hcoeff] at hspec
  have hmin_eq : min (-p.eval b) (-p.eval a) = -max (p.eval a) (p.eval b) := by
    rw [min_neg_neg, max_comm]
  have hmax_eq : max (-p.eval b) (-p.eval a) = -min (p.eval a) (p.eval b) := by
    rw [max_neg_neg, min_comm]
  rw [hmin_eq, hmax_eq] at hspec
  exact ⟨by linarith [hspec.2], by linarith [hspec.1]⟩

end SmallStepTightness

section FinitePartitionTheorem

/-- **Theorem 1 (Section II-C, non-decreasing case)**: let $p \in \mathbb{R}[X]$ be a
univariate polynomial of degree at most $n_p$ that is non-decreasing on a finite interval
$[t_a, t_b]$ ($t_a \le t_b$). Then there exists a finite partition of $[t_a, t_b]$ such that $p$
is tightly bounded by its degree-$n_p$ Bernstein coefficients in every sub-interval of the
partition. -/
theorem exists_finite_partition_tightlyBoundedOn_of_monotoneOn {n : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ n) {t_a t_b : ℝ} (htab : t_a ≤ t_b)
    (hmono : MonotoneOn (fun t ↦ p.eval t) (Set.Icc t_a t_b)) :
    ∃ P : IntervalPartition t_a t_b, ∀ i : Fin P.numIntervals,
      IsTightlyBoundedOn n p (P.nodes i.castSucc) (P.nodes i.succ) := by
  let S : Set ℝ := {y ∈ Set.Icc t_a t_b | ∃ P : IntervalPartition t_a y,
    ∀ i : Fin P.numIntervals, IsTightlyBoundedOn n p (P.nodes i.castSucc) (P.nodes i.succ)}
  have hta_mem : t_a ∈ S := ⟨⟨le_rfl, htab⟩, IntervalPartition.empty t_a, fun i ↦ i.elim0⟩
  have hbdd : BddAbove S := ⟨t_b, fun _ hy ↦ hy.1.2⟩
  set y_star := sSup S
  have hy_star_ge : t_a ≤ y_star := le_csSup hbdd hta_mem
  have hy_star_le : y_star ≤ t_b := csSup_le ⟨t_a, hta_mem⟩ fun _ hy ↦ hy.1.2
  have hy_star_mem : y_star ∈ S := by
    by_cases heq : y_star = t_a
    · rw [heq]; exact hta_mem
    · have hlt : t_a < y_star := lt_of_le_of_ne hy_star_ge (Ne.symm heq)
      have hmono_left : MonotoneOn (fun t ↦ p.eval t) (Set.Icc t_a y_star) :=
        hmono.mono (Set.Icc_subset_Icc_right hy_star_le)
      obtain ⟨δ_L, hδ_L_pos, hδ_L_prop⟩ := exists_left_tightlyBoundedOn hp hlt hmono_left
      have hlt_sup : max t_a (y_star - δ_L) < y_star :=
        max_lt hlt (by linarith)
      obtain ⟨y₁, hy₁_mem, hy₁_gt⟩ := exists_lt_of_lt_csSup ⟨t_a, hta_mem⟩ hlt_sup
      have hy₁_le : y₁ ≤ y_star := le_csSup hbdd hy₁_mem
      by_cases hy₁_eq : y₁ = y_star
      · rw [← hy₁_eq]; exact hy₁_mem
      · have hy₁_lt : y₁ < y_star := lt_of_le_of_ne hy₁_le hy₁_eq
        obtain ⟨_, P₁, hP₁⟩ := hy₁_mem
        refine ⟨⟨hy_star_ge, hy_star_le⟩, P₁.append (IntervalPartition.single hy₁_lt), fun i ↦ ?_⟩
        rcases P₁.append_subinterval_mem (IntervalPartition.single hy₁_lt) i with
          ⟨i₁, hleft, hright⟩ | ⟨i₂, hleft, hright⟩
        · rw [hleft, hright]; exact hP₁ i₁
        · fin_cases i₂
          rw [hleft, hright]
          exact hδ_L_prop y₁ ⟨hy₁_gt.le, hy₁_lt⟩
  by_cases hy_star_tb : y_star = t_b
  · rw [← hy_star_tb]; exact hy_star_mem.2
  · exfalso
    have hlt_tb : y_star < t_b := lt_of_le_of_ne hy_star_le hy_star_tb
    have hmono_right : MonotoneOn (fun t ↦ p.eval t) (Set.Icc y_star t_b) :=
      hmono.mono (Set.Icc_subset_Icc_left hy_star_ge)
    obtain ⟨δ_R, hδ_R_pos, hδ_R_prop⟩ := exists_right_tightlyBoundedOn hp hlt_tb hmono_right
    set y₂ : ℝ := min t_b (y_star + δ_R)
    have hy₂_gt : y_star < y₂ := lt_min hlt_tb (by linarith)
    have hy₂_le_tb : y₂ ≤ t_b := min_le_left _ _
    obtain ⟨_, P_star, hP_star⟩ := hy_star_mem
    have hy₂_mem : y₂ ∈ S := by
      refine ⟨⟨le_trans hy_star_ge hy₂_gt.le, hy₂_le_tb⟩,
        P_star.append (IntervalPartition.single hy₂_gt), fun i ↦ ?_⟩
      rcases P_star.append_subinterval_mem (IntervalPartition.single hy₂_gt) i with
        ⟨i₁, hleft, hright⟩ | ⟨i₂, hleft, hright⟩
      · rw [hleft, hright]; exact hP_star i₁
      · fin_cases i₂
        rw [hleft, hright]
        exact hδ_R_prop y₂ ⟨hy₂_gt, le_rfl⟩
    exact not_lt_of_ge (le_csSup hbdd hy₂_mem) hy₂_gt

/-- **Theorem 1 (Section II-C, non-increasing case)**: let $p \in \mathbb{R}[X]$ be a
univariate polynomial of degree at most $n_p$ that is non-increasing on $[t_a, t_b]$
($t_a \le t_b$). Then there exists a finite partition of $[t_a, t_b]$ such that $p$ is tightly
bounded by its degree-$n_p$ Bernstein coefficients in every sub-interval of the partition. -/
theorem exists_finite_partition_tightlyBoundedOn_of_antitoneOn {n : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ n) {t_a t_b : ℝ} (htab : t_a ≤ t_b)
    (hanti : AntitoneOn (fun t ↦ p.eval t) (Set.Icc t_a t_b)) :
    ∃ P : IntervalPartition t_a t_b, ∀ i : Fin P.numIntervals,
      IsTightlyBoundedOn n p (P.nodes i.castSucc) (P.nodes i.succ) := by
  have hp_neg : (-p).natDegree ≤ n := by simpa using hp
  have hmono_neg : MonotoneOn (fun t ↦ (-p).eval t) (Set.Icc t_a t_b) := by
    intro a ha b hb hab
    simp only [Polynomial.eval_neg, neg_le_neg_iff]
    exact hanti ha hb hab
  obtain ⟨P, hP⟩ := exists_finite_partition_tightlyBoundedOn_of_monotoneOn hp_neg htab hmono_neg
  refine ⟨P, fun i j ↦ ?_⟩
  have hspec := hP i j
  have hcoeff_neg : intervalBernsteinCoeff n (-p) (P.nodes i.castSucc) (P.nodes i.succ) j =
      -intervalBernsteinCoeff n p (P.nodes i.castSucc) (P.nodes i.succ) j := by
    simp only [intervalBernsteinCoeff_def, Polynomial.neg_comp, Polynomial.coeff_neg,
      Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib]
  simp only [Polynomial.eval_neg, hcoeff_neg, min_neg_neg, max_neg_neg] at hspec
  exact ⟨by linarith [hspec.2], by linarith [hspec.1]⟩

/-- **Theorem 1 (piecewise-monotonic extension)**: if $p \in \mathbb{R}[X]$ has degree at most $n$
and is monotonic (either non-decreasing or non-increasing) on every sub-interval of a finite
partition $P_0$ of $[t_a, t_b]$, then there exists a finite refinement partition $P$ of $[t_a, t_b]$
on every sub-interval of which $p$ is tightly bounded by its degree-$n$ Bernstein coefficients. -/
theorem exists_finite_partition_tightlyBoundedOn_of_piecewiseMonotone {n : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ n) {t_a t_b : ℝ} (P₀ : IntervalPartition t_a t_b)
    (hpiece : ∀ i : Fin P₀.numIntervals,
      MonotoneOn (fun t ↦ p.eval t) (Set.Icc (P₀.nodes i.castSucc) (P₀.nodes i.succ)) ∨
        AntitoneOn (fun t ↦ p.eval t) (Set.Icc (P₀.nodes i.castSucc) (P₀.nodes i.succ))) :
    ∃ P : IntervalPartition t_a t_b, ∀ i : Fin P.numIntervals,
      IsTightlyBoundedOn n p (P.nodes i.castSucc) (P.nodes i.succ) := by
  suffices hprefix : ∀ (m : ℕ) (hm : m ≤ P₀.numIntervals),
      ∃ P : IntervalPartition t_a (P₀.nodes ⟨m, Nat.lt_succ_of_le hm⟩),
        ∀ i : Fin P.numIntervals, IsTightlyBoundedOn n p (P.nodes i.castSucc) (P.nodes i.succ) by
    obtain ⟨P, hP⟩ := hprefix P₀.numIntervals le_rfl
    have hlast : P₀.nodes ⟨P₀.numIntervals, Nat.lt_succ_self _⟩ = t_b := P₀.right_eq
    refine ⟨⟨P.numIntervals, P.nodes, P.strictMono, P.left_eq, P.right_eq.trans hlast⟩, hP⟩
  intro m
  induction m with
  | zero =>
    intro _
    have h0 : P₀.nodes ⟨0, Nat.succ_pos _⟩ = t_a := P₀.left_eq
    refine ⟨⟨0, fun _ ↦ t_a, (IntervalPartition.empty t_a).strictMono, rfl, h0.symm⟩, ?_⟩
    exact fun i ↦ i.elim0
  | succ m ih =>
    intro hm
    obtain ⟨P_prev, hP_prev⟩ := ih (Nat.le_of_succ_le hm)
    let idx : Fin P₀.numIntervals := ⟨m, hm⟩
    have hle : P₀.nodes idx.castSucc ≤ P₀.nodes idx.succ :=
      P₀.strictMono.monotone (Fin.castSucc_le_succ idx)
    have hseg : ∃ P_seg : IntervalPartition (P₀.nodes idx.castSucc) (P₀.nodes idx.succ),
        ∀ i : Fin P_seg.numIntervals,
          IsTightlyBoundedOn n p (P_seg.nodes i.castSucc) (P_seg.nodes i.succ) := by
      rcases hpiece idx with hmono | hanti
      · exact exists_finite_partition_tightlyBoundedOn_of_monotoneOn hp hle hmono
      · exact exists_finite_partition_tightlyBoundedOn_of_antitoneOn hp hle hanti
    obtain ⟨P_seg, hP_seg⟩ := hseg
    refine ⟨P_prev.append P_seg, fun i ↦ ?_⟩
    rcases P_prev.append_subinterval_mem P_seg i with
      ⟨i₁, hleft, hright⟩ | ⟨i₂, hleft, hright⟩
    · rw [hleft, hright]; exact hP_prev i₁
    · rw [hleft, hright]; exact hP_seg i₂

/-- Non-degenerate ($N = 2$) unconditional witness for
`exists_finite_partition_tightlyBoundedOn_of_piecewiseMonotone` using $p(t) = t^2$ on $[-1, 1]$
split at $t = 0$. -/
theorem piecewiseMonotone_partition_witness :
    ∃ (P₀ : IntervalPartition (-1) 1),
      P₀.numIntervals = 2 ∧
      (∀ i : Fin P₀.numIntervals,
        MonotoneOn (fun t ↦ (X ^ 2 : ℝ[X]).eval t)
          (Set.Icc (P₀.nodes i.castSucc) (P₀.nodes i.succ)) ∨
        AntitoneOn (fun t ↦ (X ^ 2 : ℝ[X]).eval t)
          (Set.Icc (P₀.nodes i.castSucc) (P₀.nodes i.succ))) ∧
      ∃ P : IntervalPartition (-1) 1, ∀ i : Fin P.numIntervals,
        IsTightlyBoundedOn 2 (X ^ 2 : ℝ[X]) (P.nodes i.castSucc) (P.nodes i.succ) := by
  let P₀ : IntervalPartition (-1) 1 :=
    { numIntervals := 2
      nodes := ![-1, 0, 1]
      strictMono := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
      left_eq := rfl
      right_eq := rfl }
  have hp : (X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree!
  have hpiece : ∀ i : Fin P₀.numIntervals,
      MonotoneOn (fun t ↦ (X ^ 2 : ℝ[X]).eval t)
        (Set.Icc (P₀.nodes i.castSucc) (P₀.nodes i.succ)) ∨
      AntitoneOn (fun t ↦ (X ^ 2 : ℝ[X]).eval t)
        (Set.Icc (P₀.nodes i.castSucc) (P₀.nodes i.succ)) := by
    intro i
    fin_cases i
    · right
      intro a ha b hb hab
      simp only [P₀, Set.mem_Icc] at ha hb
      have ha' : a ≤ 0 := ha.2
      have hb' : b ≤ 0 := hb.2
      simp only [Polynomial.eval_pow, Polynomial.eval_X]
      nlinarith
    · left
      intro a ha b hb hab
      simp only [P₀, Set.mem_Icc] at ha hb
      have ha' : 0 ≤ a := ha.1
      have hb' : 0 ≤ b := hb.1
      simp only [Polynomial.eval_pow, Polynomial.eval_X]
      nlinarith
  exact ⟨P₀, rfl, hpiece,
    exists_finite_partition_tightlyBoundedOn_of_piecewiseMonotone hp P₀ hpiece⟩

end FinitePartitionTheorem

end Papers.arxiv_2403_07707
