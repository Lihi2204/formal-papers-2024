module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Todd, "Theorem Discovery Amongst
   Cyclic Polygons", arXiv:2401.13002, https://arxiv.org/abs/2401.13002, DOI:
   https://doi.org/10.4204/EPTCS.398.18. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2401_13002.CyclicPolygon

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Cyclic $2n$-Gon Theorem, Matrix Triangularization, Parallel Sides, and Decagon Example

This module formalizes Section 1 (`main.tex:36`), Section 2.1 (`main.tex:66-181`), Section 2.2
(Theorem 2.1, `\label{generaltheorem}` / `\label{generaltheoremeqn}`, `main.tex:182-267`), and
Section 4 (`main.tex:302-358`) of Philip Todd, *Theorem Discovery Amongst Cyclic Polygons*
(`arXiv:2401.13002`).

## Main definitions

* `Papers.arxiv_2401_13002.ConformingPairing`: $n$ ordered side pairs $(a_i, b_i)$ partitioning
  $\{1, \dots, 2n\}$ with $a_i < b_i$ and $b_i - a_i$ odd.
* `Papers.arxiv_2401_13002.triangularizeVec`, `triangularizeRows`: the Tupero row-elimination
  recurrence $T_1 = R_1$, $T_i = R_i - T_{i-1}$ (`main.tex:139-143`).
* `Papers.arxiv_2401_13002.generalMatrix`, `generalUnknowns`, `generalRHS`: the $2n \times 3n$
  linear system (`\label{eq:matrixeq2}`, `main.tex:203-227`).
* `Papers.arxiv_2401_13002.quadSystemMatrix`, `quadMatrix`, `quadTriangularMatrix`: the
  cyclic quadrilateral $7 \times 9$, reduced $4 \times 6$, and triangularized $4 \times 6$
  systems (`main.tex:80-167`).
* `Papers.arxiv_2401_13002.SidesParallel`: parallelism predicate for two sides of a cyclic
  polygon.
* `Papers.arxiv_2401_13002.decagonPairing`: the conforming decagon pairing
  $\{(1,2), (3,10), (4,7), (5,8), (6,9)\}$ (`main.tex:309`).

## Main results

* `Papers.arxiv_2401_13002.general_theorem`: Theorem 2.1,
  $\sum_{i=1}^n (-1)^{b_i} \delta_{a_i b_i} = W\pi$, proved via the matrix triangularization
  method of `main.tex:199-267`.
* `Papers.arxiv_2401_13002.general_theorem_psi`: geometric angle form of Theorem 2.1 for
  convex winding-number-1 cyclic $2n$-gons.
* `Papers.arxiv_2401_13002.quad_delta_sum_eq_pi`, `quad_psi_sum_eq_pi`: cyclic quadrilateral
  consistency and opposite-angle supplement (`main.tex:168-180`).
* `Papers.arxiv_2401_13002.parallel_opposite_sides_of_odd`,
  `hexagon_parallel_opposite_sides`, `decagon_parallel_opposite_sides`, and
  `octagon_parallel_opposite_sides_counterexample`: Section 1 parallel opposite-sides theorem for
  odd $n$ and counterexample for the cyclic octagon (`main.tex:36`).
* `Papers.arxiv_2401_13002.decagon_delta_eq`, `decagon_psi_eq_cw`, `decagon_psi_eq_ccw`,
  together with concrete geometric witnesses `decagon_cw_witness`, `decagon_ccw_witness`, and
  `star_hexagon_winding_two_witness` (`main.tex:302-358`).
-/

public section

open scoped BigOperators
open EuclideanGeometry

namespace Papers.arxiv_2401_13002

/-! ### Conforming side pairings -/

/-- A conforming set of $n$ ordered side pairs $(a_1, b_1), \dots, (a_n, b_n)$ of a $2n$-gon
(using 0-based indices `Fin (2 * n)` for 1-based sides $1, \dots, 2n$):
$\{a_i\} \cup \{b_i\} = \{1, \dots, 2n\}$, $a_i < b_i$, and $b_i - a_i$ is odd for each $i$
(`main.tex:187-191`). -/
@[ext]
structure ConformingPairing (n : ℕ) where
  /-- First (smaller) side index in each pair. -/
  a : Fin n → Fin (2 * n)
  /-- Second (larger) side index in each pair. -/
  b : Fin n → Fin (2 * n)
  /-- Strict ordering $a_i < b_i$ in each pair. -/
  lt : ∀ i : Fin n, a i < b i
  /-- Odd separation $b_i - a_i$ in each pair. -/
  odd_sub : ∀ i : Fin n, Odd ((b i : ℕ) - (a i : ℕ))
  /-- The pairs cover all $2n$ side indices. -/
  cover : Set.range a ∪ Set.range b = Set.univ

namespace ConformingPairing

variable {n : ℕ} (π : ConformingPairing n)

/-- The combined map `Fin n ⊕ Fin n → Fin (2 * n)` sending `inl i ↦ a i` and `inr i ↦ b i` is a
bijection. -/
noncomputable def equivSum : Fin n ⊕ Fin n ≃ Fin (2 * n) := by
  have hsurj : Function.Surjective (Sum.elim π.a π.b) := by
    intro j
    have hj : j ∈ Set.range π.a ∪ Set.range π.b := by
      rw [π.cover]
      trivial
    rcases hj with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr i, rfl⟩
  have hcard : Fintype.card (Fin n ⊕ Fin n) = Fintype.card (Fin (2 * n)) := by
    simp [two_mul]
  have hbij : Function.Bijective (Sum.elim π.a π.b) :=
    (Fintype.bijective_iff_surjective_and_card (Sum.elim π.a π.b)).mpr ⟨hsurj, hcard⟩
  exact Equiv.ofBijective (Sum.elim π.a π.b) hbij

theorem equivSum_inl (i : Fin n) : π.equivSum (Sum.inl i) = π.a i := by rfl

theorem equivSum_inr (i : Fin n) : π.equivSum (Sum.inr i) = π.b i := by rfl

theorem a_injective : Function.Injective π.a := by
  intro i j h
  have := π.equivSum.injective (show π.equivSum (Sum.inl i) = π.equivSum (Sum.inl j) from h)
  exact Sum.inl.inj this

theorem b_injective : Function.Injective π.b := by
  intro i j h
  have := π.equivSum.injective (show π.equivSum (Sum.inr i) = π.equivSum (Sum.inr j) from h)
  exact Sum.inr.inj this

theorem a_ne_b (i j : Fin n) : π.a i ≠ π.b j := by
  intro h
  have := π.equivSum.injective (show π.equivSum (Sum.inl i) = π.equivSum (Sum.inr j) from h)
  exact Sum.inl_ne_inr this

/-- Since `0 ≤ a i < b i`, no `b i` can equal `0` (1-based side `1`). -/
theorem b_val_pos (i : Fin n) : 0 < (π.b i : ℕ) :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (π.lt i)

/-- Because $b_i - a_i$ is odd, $(-1)^{a_i + 1} + (-1)^{b_i + 1} = 0$. -/
theorem neg_one_pow_a_add_b (i : Fin n) :
    (-1 : ℝ) ^ ((π.a i : ℕ) + 1) + (-1 : ℝ) ^ ((π.b i : ℕ) + 1) = 0 := by
  have hlt : (π.a i : ℕ) ≤ (π.b i : ℕ) := (π.lt i).le
  rcases π.odd_sub i with ⟨k, hk⟩
  have hb : (π.b i : ℕ) + 1 = ((π.a i : ℕ) + 1) + (2 * k + 1) := by omega
  rw [hb, pow_add (-1 : ℝ) ((π.a i : ℕ) + 1), pow_add (-1 : ℝ) (2 * k) 1, pow_mul]
  norm_num

/-- Because $b_i - a_i$ is odd, $(-1)^{a_i + 1} = -(-1)^{b_i + 1}$. -/
theorem neg_one_pow_a_eq_neg (i : Fin n) :
    (-1 : ℝ) ^ ((π.a i : ℕ) + 1) = -((-1 : ℝ) ^ ((π.b i : ℕ) + 1)) := by
  linarith [π.neg_one_pow_a_add_b i]

/-- Splitting a sum over all `2 * n` side indices into the `n` pairs `(a i, b i)`. -/
theorem sum_univ_eq_sum_pairs {M : Type*} [AddCommMonoid M] (f : Fin (2 * n) → M) :
    ∑ j : Fin (2 * n), f j = ∑ i : Fin n, (f (π.a i) + f (π.b i)) := by
  rw [← Equiv.sum_comp π.equivSum f, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  rfl

end ConformingPairing

/-! ### Tupero triangularization recurrence (`main.tex:139-143`) -/

/-- Recursive Tupero elimination on a vector `R : Fin m → α`:
$T_0 = R_0$ and $T_{k+1} = R_{k+1} - T_k$ (`main.tex:139-143`). -/
def triangularizeVec {α : Type*} [AddCommGroup α] : {m : ℕ} → (Fin m → α) → Fin m → α
  | 0, _, k => Fin.elim0 k
  | _ + 1, R, k =>
    Fin.cases (R 0) (fun j => R j.succ - triangularizeVec (fun i => R i.castSucc) j) k

private lemma triangularizeVec_zero {α : Type*} [AddCommGroup α] {m : ℕ} (R : Fin (m + 1) → α) :
    triangularizeVec R 0 = R 0 := rfl

private lemma triangularizeVec_succ {α : Type*} [AddCommGroup α] {m : ℕ}
    (R : Fin (m + 1) → α) (j : Fin m) :
    triangularizeVec R j.succ = R j.succ - triangularizeVec (fun i => R i.castSucc) j := rfl

private lemma triangularizeVec_castSucc {α : Type*} [AddCommGroup α] {m : ℕ}
    (R : Fin (m + 1) → α) (j : Fin m) :
    triangularizeVec R j.castSucc = triangularizeVec (fun i => R i.castSucc) j := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro i
      change R i.succ.castSucc - triangularizeVec (fun l => R l.castSucc) i.castSucc =
        R i.castSucc.succ - triangularizeVec (fun l => R l.castSucc.castSucc) i
      rw [ih (fun l => R l.castSucc) i]
      rfl

/-- Step recurrence $T_{k+1} = R_{k+1} - T_k$ (`main.tex:142`). -/
theorem triangularizeVec_succ_eq {α : Type*} [AddCommGroup α] {m : ℕ}
    (R : Fin (m + 1) → α) (j : Fin m) :
    triangularizeVec R j.succ = R j.succ - triangularizeVec R j.castSucc := by
  rw [triangularizeVec_succ, triangularizeVec_castSucc]

/-- Closed-form alternating sum for the `k`-th entry of `triangularizeVec` over `ℝ`. -/
theorem triangularizeVec_eq_alternating_sum {m : ℕ} (R : Fin m → ℝ) (k : Fin m) :
    triangularizeVec R k =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≤ k),
        (-1 : ℝ) ^ ((k : ℕ) - (j : ℕ)) * R j := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    refine Fin.cases ?_ ?_ k
    · rw [triangularizeVec_zero]
      have hfilt : Finset.univ.filter (fun j : Fin (m + 1) => j ≤ 0) = {0} := by
        ext j
        simp
      rw [hfilt, Finset.sum_singleton]
      simp
    · intro k'
      rw [triangularizeVec_succ, ih (fun i => R i.castSucc) k']
      have hfilt : Finset.univ.filter (fun j : Fin (m + 1) => j ≤ k'.succ) =
          insert k'.succ
            ((Finset.univ.filter (fun j : Fin m => j ≤ k')).map
              ⟨Fin.castSucc, Fin.castSucc_injective m⟩) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · intro hj
          rcases eq_or_lt_of_le hj with rfl | hlt
          · exact Or.inl rfl
          · right
            have hlt' : j.val < k'.val + 1 := hlt
            refine ⟨⟨j.val, by omega⟩, ?_, ?_⟩
            · exact Fin.mk_le_mk.mpr (by omega)
            · ext; rfl
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact le_rfl
          · have hi' : i.val ≤ k'.val := hi
            exact Fin.le_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
      have hnotmem : k'.succ ∉ (Finset.univ.filter (fun j : Fin m => j ≤ k')).map
          ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, not_exists, not_and]
        intro i hi heq
        have hval := congrArg Fin.val heq
        have hle := Fin.le_def.mp hi
        simp at hval
        omega
      rw [hfilt, Finset.sum_insert hnotmem, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, Fin.val_succ, Fin.val_castSucc, Nat.sub_self,
        pow_zero, one_mul]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hle : (j : ℕ) ≤ (k' : ℕ) := Fin.le_def.mp (Finset.mem_filter.mp hj).2
      have hsub : (k' : ℕ) + 1 - (j : ℕ) = ((k' : ℕ) - (j : ℕ)) + 1 := by omega
      rw [hsub, pow_succ]
      ring

/-- For even dimension `2 * n` (`n ≥ 1`), the last entry of `triangularizeVec R` is the full
alternating sum $\sum_{j=0}^{2n-1} (-1)^{j+1} R_j$ (`main.tex:250, 254`). -/
theorem triangularizeVec_last_even {n : ℕ} [NeZero n] (R : Fin (2 * n) → ℝ) :
    triangularizeVec R ⟨2 * n - 1, by have := NeZero.pos n; omega⟩ =
      ∑ j : Fin (2 * n), (-1 : ℝ) ^ ((j : ℕ) + 1) * R j := by
  rw [triangularizeVec_eq_alternating_sum]
  have hfilt : Finset.univ.filter
      (fun j : Fin (2 * n) => j ≤ ⟨2 * n - 1, by have := NeZero.pos n; omega⟩) =
      Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
    omega
  rw [hfilt]
  apply Finset.sum_congr rfl
  intro j _
  have hpar : (2 * n - 1 - (j : ℕ)) % 2 = ((j : ℕ) + 1) % 2 := by
    have hj := j.isLt
    have hn := NeZero.pos n
    omega
  have hpow : (-1 : ℝ) ^ (2 * n - 1 - (j : ℕ)) = (-1 : ℝ) ^ ((j : ℕ) + 1) := by
    rcases Nat.even_or_odd (2 * n - 1 - (j : ℕ)) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h2 : Even ((j : ℕ) + 1) := by
        rw [Nat.even_iff]
        omega
      rcases h2 with ⟨l, hl⟩
      rw [hk, hl, ← two_mul, ← two_mul, pow_mul, pow_mul]
      norm_num
    · have h2 : Odd ((j : ℕ) + 1) := by
        rw [Nat.odd_iff]
        omega
      rcases h2 with ⟨l, hl⟩
      rw [hk, hl, pow_add, pow_add, pow_mul, pow_mul]
      norm_num
  rw [hpow]

/-- Row-wise Tupero triangularization of a matrix `M : Matrix (Fin m) κ ℝ`. -/
def triangularizeRows {m : ℕ} {κ : Type*} (M : Matrix (Fin m) κ ℝ) : Matrix (Fin m) κ ℝ :=
  fun i c => triangularizeVec (fun r => M r c) i

/-- Row-wise triangularization commutes with matrix-vector multiplication (`A *ᵥ x = b` implies
`triangularizeRows A *ᵥ x = triangularizeVec b`). -/
theorem triangularizeRows_mulVec {m : ℕ} {κ : Type*} [Fintype κ]
    (M : Matrix (Fin m) κ ℝ) (x : κ → ℝ) :
    (triangularizeRows M).mulVec x = triangularizeVec (M.mulVec x) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, triangularizeRows]
  rw [triangularizeVec_eq_alternating_sum]
  calc ∑ c : κ, triangularizeVec (fun r => M r c) k * x c
      = ∑ c : κ,
          (∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≤ k),
            (-1 : ℝ) ^ ((k : ℕ) - (j : ℕ)) * M j c) * x c := by
        apply Finset.sum_congr rfl
        intro c _
        rw [triangularizeVec_eq_alternating_sum]
    _ = ∑ c : κ, ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≤ k),
          (-1 : ℝ) ^ ((k : ℕ) - (j : ℕ)) * (M j c * x c) := by
        apply Finset.sum_congr rfl
        intro c _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≤ k),
          (-1 : ℝ) ^ ((k : ℕ) - (j : ℕ)) * (∑ c : κ, M j c * x c) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.mul_sum]

/-! ### General $2n \times 3n$ matrix system and Theorem 2.1 (`main.tex:185-267`) -/

/-- Entry $P_{i, j}$ of the $\phi$-block in `\label{eq:matrixeq2}` (`main.tex:200`):
$-2$ when $j = a_i$ or $j = b_i$, and $0$ otherwise. -/
noncomputable def pairingBlock {n : ℕ} (π : ConformingPairing n)
    (j : Fin (2 * n)) (i : Fin n) : ℝ :=
  by
    classical
    exact if j = π.a i ∨ j = π.b i then -2 else 0

/-- The $2n \times (2n + n)$ coefficient matrix of equation (`\label{eq:matrixeq2}`,
`main.tex:203-209`). Columns `Sum.inl c` correspond to $\theta_1, \dots, \theta_{2n}$ and
columns `Sum.inr i` correspond to $\phi_{a_1}, \dots, \phi_{a_n}$. -/
noncomputable def generalMatrix {n : ℕ} [NeZero n] (π : ConformingPairing n) :
    Matrix (Fin (2 * n)) (Fin (2 * n) ⊕ Fin n) ℝ :=
  fun j col =>
    match col with
    | Sum.inl c =>
      by
        classical
        exact
          (if c = j then (1 : ℝ) else 0) +
          (if c = ⟨(j.val + 2 * n - 1) % (2 * n), Nat.mod_lt _ (by have := NeZero.pos n; omega)⟩
            then (1 : ℝ) else 0)
    | Sum.inr i => pairingBlock π j i

/-- The unknown vector $(\theta_1, \dots, \theta_{2n}, \phi_{a_1}, \dots, \phi_{a_n})$ in
`\label{eq:matrixeq2}` (`main.tex:210-219`). -/
noncomputable def generalUnknowns {n : ℕ} [NeZero n]
    (P : CyclicPolygon (2 * n)) (π : ConformingPairing n) :
    Fin (2 * n) ⊕ Fin n → ℝ
  | Sum.inl c => P.theta (c.val + 1)
  | Sum.inr i => P.phi (π.a i)

/-- The right-hand side vector $Q$ in `\label{eq:matrixeq2}` (`main.tex:200, 221-226`):
$Q_1 = 2\pi W$, and for $j > 1$, $Q_j = 2\delta_{a_i, b_i}$ if $j = b_i$, else $0$. -/
noncomputable def generalRHS {n : ℕ} [NeZero n]
    (P : CyclicPolygon (2 * n)) (π : ConformingPairing n) (j : Fin (2 * n)) : ℝ :=
  by
    classical
    exact
      (if j.val = 0 then 2 * Real.pi * (P.windingNumber : ℝ) else 0) +
      ∑ i : Fin n, if j = π.b i then 2 * P.delta (π.a i) (π.b i) else 0

/-- Verification of the general matrix equation `\label{eq:matrixeq2}` (`main.tex:203-227`). -/
theorem generalMatrix_mulVec {n : ℕ} [NeZero n]
    (P : CyclicPolygon (2 * n)) (π : ConformingPairing n) :
    (generalMatrix π).mulVec (generalUnknowns P π) = generalRHS P π := by
  classical
  have h2n : 0 < 2 * n := by have := NeZero.pos n; omega
  ext j
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, generalMatrix, generalUnknowns,
    generalRHS]
  set prev : Fin (2 * n) := ⟨(j.val + 2 * n - 1) % (2 * n), Nat.mod_lt _ h2n⟩
  have htheta_sum :
      ∑ c : Fin (2 * n),
        ((if c = j then (1 : ℝ) else 0) + (if c = prev then (1 : ℝ) else 0)) *
          P.theta (c.val + 1) =
      P.theta (j.val + 1) + P.theta (prev.val + 1) := by
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [htheta_sum]
  have hprev_theta :
      P.theta (prev.val + 1) =
        P.theta j.val + if j.val = 0 then 2 * Real.pi * (P.windingNumber : ℝ) else 0 := by
    by_cases hj0 : j.val = 0
    · have hprev_val : prev.val = 2 * n - 1 := by
        simp only [prev, hj0, zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      have hsucc : prev.val + 1 = 2 * n := by omega
      simp only [hsucc, hj0, ↓reduceIte, P.theta_zero, zero_add]
      exact P.theta_last_eq_two_pi_mul_windingNumber
    · have hprev_val : prev.val = j.val - 1 := by
        simp only [prev]
        have hjlt := j.isLt
        have hrew : j.val + 2 * n - 1 = (j.val - 1) + 2 * n := by omega
        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hsucc : prev.val + 1 = j.val := by omega
      simp only [hsucc, hj0, ↓reduceIte, add_zero]
  rw [hprev_theta]
  have htheta_phi : P.theta (j.val + 1) + P.theta j.val = 2 * P.phi j :=
    (P.two_mul_phi j).symm
  have hj_mem : j ∈ Set.range π.a ∪ Set.range π.b := by
    rw [π.cover]; trivial
  rcases hj_mem with ⟨i₀, hi₀⟩ | ⟨i₀, hi₀⟩
  · have hphi_sum : ∑ i : Fin n, pairingBlock π j i * P.phi (π.a i) = -2 * P.phi j := by
      have hterm : ∀ i : Fin n,
          pairingBlock π j i * P.phi (π.a i) = if i = i₀ then -2 * P.phi j else 0 := by
        intro i
        simp only [pairingBlock]
        by_cases hi : i = i₀
        · subst hi
          simp only [hi₀.symm, true_or, ↓reduceIte]
        · have h1 : j ≠ π.a i := by
            intro h
            exact hi (π.a_injective (hi₀.trans h)).symm
          have h2 : j ≠ π.b i := by
            rw [← hi₀]
            exact π.a_ne_b i₀ i
          simp only [h1, h2, or_self, ↓reduceIte, hi, zero_mul]
      simp [hterm]
    have hdelta_sum :
        ∑ i : Fin n, (if j = π.b i then 2 * P.delta (π.a i) (π.b i) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hne : j ≠ π.b i := by rw [← hi₀]; exact π.a_ne_b i₀ i
      simp only [hne, ↓reduceIte]
    rw [hphi_sum, hdelta_sum]
    linarith
  · have hphi_sum : ∑ i : Fin n, pairingBlock π j i * P.phi (π.a i) = -2 * P.phi (π.a i₀) := by
      have hterm : ∀ i : Fin n,
          pairingBlock π j i * P.phi (π.a i) = if i = i₀ then -2 * P.phi (π.a i₀) else 0 := by
        intro i
        simp only [pairingBlock]
        by_cases hi : i = i₀
        · subst hi
          simp only [hi₀.symm, or_true, ↓reduceIte]
        · have h1 : j ≠ π.a i := by
            rw [← hi₀]
            exact (π.a_ne_b i i₀).symm
          have h2 : j ≠ π.b i := by
            intro h
            exact hi (π.b_injective (hi₀.trans h)).symm
          simp only [h1, h2, or_self, ↓reduceIte, hi, zero_mul]
      simp [hterm]
    have hdelta_sum :
        ∑ i : Fin n, (if j = π.b i then 2 * P.delta (π.a i) (π.b i) else 0) =
          2 * P.delta (π.a i₀) (π.b i₀) := by
      have hterm : ∀ i : Fin n,
          (if j = π.b i then 2 * P.delta (π.a i) (π.b i) else 0) =
            if i = i₀ then 2 * P.delta (π.a i₀) (π.b i₀) else 0 := by
        intro i
        by_cases hi : i = i₀
        · subst hi; simp only [hi₀.symm, ↓reduceIte]
        · have hne : j ≠ π.b i := by
            intro h
            exact hi (π.b_injective (hi₀.trans h)).symm
          simp only [hne, hi, ↓reduceIte]
      simp [hterm]
    rw [hphi_sum, hdelta_sum, ← hi₀]
    rw [← hi₀] at htheta_phi
    rw [CyclicPolygon.delta_eq_sub_phi]
    linarith

/-- The bottom row of the triangularized general matrix vanishes identically
(`main.tex:229-265`, $R_i = 0$). -/
theorem triangularizeRows_generalMatrix_last {n : ℕ} [NeZero n]
    (π : ConformingPairing n) (col : Fin (2 * n) ⊕ Fin n) :
    triangularizeRows (generalMatrix π) ⟨2 * n - 1, by have := NeZero.pos n; omega⟩ col = 0 := by
  classical
  have h2n : 0 < 2 * n := by have := NeZero.pos n; omega
  simp only [triangularizeRows]
  rw [triangularizeVec_last_even]
  cases col with
  | inl c =>
    simp only [generalMatrix, mul_add, Finset.sum_add_distrib]
    have hfirst :
        ∑ j : Fin (2 * n), (-1 : ℝ) ^ ((j : ℕ) + 1) * (if c = j then (1 : ℝ) else 0) =
          (-1 : ℝ) ^ ((c : ℕ) + 1) := by
      have : ∀ j : Fin (2 * n),
          (-1 : ℝ) ^ ((j : ℕ) + 1) * (if c = j then (1 : ℝ) else 0) =
            if j = c then (-1 : ℝ) ^ ((c : ℕ) + 1) else 0 := by
        intro j
        by_cases h : j = c
        · subst h; simp
        · simp [h, Ne.symm h]
      simp [this]
    set nextc : Fin (2 * n) := ⟨(c.val + 1) % (2 * n), Nat.mod_lt _ h2n⟩
    have hsecond :
        ∑ j : Fin (2 * n), (-1 : ℝ) ^ ((j : ℕ) + 1) *
          (if c = ⟨(j.val + 2 * n - 1) % (2 * n), Nat.mod_lt _ h2n⟩ then (1 : ℝ) else 0) =
          (-1 : ℝ) ^ ((nextc : ℕ) + 1) := by
      have hiff : ∀ j : Fin (2 * n),
          (c = ⟨(j.val + 2 * n - 1) % (2 * n), Nat.mod_lt _ h2n⟩) ↔ j = nextc := by
        intro j
        constructor
        · intro h
          have hv := congrArg Fin.val h
          simp only at hv
          ext
          simp only [nextc]
          by_cases hj0 : j.val = 0
          · have hcv : c.val = 2 * n - 1 := by
              rw [hv, hj0, zero_add, Nat.mod_eq_of_lt (by omega)]
            rw [hj0, hcv, show 2 * n - 1 + 1 = 2 * n by omega, Nat.mod_self]
          · have hcv : c.val = j.val - 1 := by
              rw [hv, show j.val + 2 * n - 1 = (j.val - 1) + 2 * n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hcv, show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]
        · intro h
          subst h
          ext
          simp only [nextc]
          by_cases hc : c.val + 1 < 2 * n
          · rw [Nat.mod_eq_of_lt hc, show c.val + 1 + 2 * n - 1 = c.val + 2 * n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt c.isLt]
          · have hce : c.val = 2 * n - 1 := by omega
            rw [hce, show 2 * n - 1 + 1 = 2 * n by omega, Nat.mod_self, zero_add,
              Nat.mod_eq_of_lt (by omega)]
      have hterm : ∀ j : Fin (2 * n),
          (-1 : ℝ) ^ ((j : ℕ) + 1) *
            (if c = ⟨(j.val + 2 * n - 1) % (2 * n), Nat.mod_lt _ h2n⟩ then (1 : ℝ) else 0) =
          if j = nextc then (-1 : ℝ) ^ ((nextc : ℕ) + 1) else 0 := by
        intro j
        simp only [hiff j]
        by_cases h : j = nextc
        · subst h; simp
        · simp [h]
      simp [hterm]
    rw [hfirst, hsecond]
    by_cases hc : c.val + 1 < 2 * n
    · have hnv : (nextc : ℕ) = c.val + 1 := Nat.mod_eq_of_lt hc
      rw [hnv, pow_succ]
      ring
    · have hce : c.val = 2 * n - 1 := by omega
      have hnv : (nextc : ℕ) = 0 := by
        simp only [nextc, hce, show 2 * n - 1 + 1 = 2 * n by omega, Nat.mod_self]
      rw [hnv, hce, show 2 * n - 1 + 1 = 2 * n by omega, pow_mul]
      norm_num
  | inr i =>
    simp only [generalMatrix, pairingBlock]
    have hsplit :
        ∑ j : Fin (2 * n),
          (-1 : ℝ) ^ ((j : ℕ) + 1) * (if j = π.a i ∨ j = π.b i then (-2 : ℝ) else 0) =
        -2 * ((-1 : ℝ) ^ ((π.a i : ℕ) + 1) + (-1 : ℝ) ^ ((π.b i : ℕ) + 1)) := by
      have hterm : ∀ j : Fin (2 * n),
          (-1 : ℝ) ^ ((j : ℕ) + 1) * (if j = π.a i ∨ j = π.b i then (-2 : ℝ) else 0) =
            (if j = π.a i then -2 * (-1 : ℝ) ^ ((π.a i : ℕ) + 1) else 0) +
            (if j = π.b i then -2 * (-1 : ℝ) ^ ((π.b i : ℕ) + 1) else 0) := by
        intro j
        by_cases ha : j = π.a i
        · subst ha
          simp only [true_or, ↓reduceIte, π.a_ne_b i i, add_zero]
          ring
        · by_cases hb : j = π.b i
          · subst hb
            simp only [or_true, ↓reduceIte, ha, zero_add]
            ring
          · simp only [ha, hb, or_self, ↓reduceIte, mul_zero, add_zero]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [hsplit, π.neg_one_pow_a_add_b i, mul_zero]

/-- The bottom entry $S$ of the triangularized right-hand side (`main.tex:254, 262`):
$$S = \sum_{i=1}^n (-1)^{b_i} 2\delta_{a_i b_i} - 2 W \pi.$$ -/
theorem triangularizeVec_generalRHS_last {n : ℕ} [NeZero n]
    (P : CyclicPolygon (2 * n)) (π : ConformingPairing n) :
    triangularizeVec (generalRHS P π) ⟨2 * n - 1, by have := NeZero.pos n; omega⟩ =
      (∑ i : Fin n, (-1 : ℝ) ^ ((π.b i : ℕ) + 1) * (2 * P.delta (π.a i) (π.b i))) -
        2 * (P.windingNumber : ℝ) * Real.pi := by
  classical
  have h2n : 0 < 2 * n := by have := NeZero.pos n; omega
  rw [triangularizeVec_last_even]
  simp only [generalRHS, mul_add, Finset.sum_add_distrib]
  have hfirst :
      ∑ j : Fin (2 * n), (-1 : ℝ) ^ ((j : ℕ) + 1) *
        (if j.val = 0 then 2 * Real.pi * (P.windingNumber : ℝ) else 0) =
      -(2 * (P.windingNumber : ℝ) * Real.pi) := by
    have hterm : ∀ j : Fin (2 * n),
        (-1 : ℝ) ^ ((j : ℕ) + 1) *
          (if j.val = 0 then 2 * Real.pi * (P.windingNumber : ℝ) else 0) =
        if j = ⟨0, h2n⟩ then -(2 * (P.windingNumber : ℝ) * Real.pi) else 0 := by
      intro j
      by_cases hj : j = ⟨0, h2n⟩
      · subst hj; simp; ring
      · have hv : j.val ≠ 0 := fun h => hj (Fin.ext h)
        simp only [hj, hv, ↓reduceIte, mul_zero]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsecond :
      ∑ j : Fin (2 * n), (-1 : ℝ) ^ ((j : ℕ) + 1) *
        (∑ i : Fin n, if j = π.b i then 2 * P.delta (π.a i) (π.b i) else 0) =
      ∑ i : Fin n, (-1 : ℝ) ^ ((π.b i : ℕ) + 1) * (2 * P.delta (π.a i) (π.b i)) := by
    calc ∑ j : Fin (2 * n), (-1 : ℝ) ^ ((j : ℕ) + 1) *
          (∑ i : Fin n, if j = π.b i then 2 * P.delta (π.a i) (π.b i) else 0)
        = ∑ j : Fin (2 * n), ∑ i : Fin n,
            (-1 : ℝ) ^ ((j : ℕ) + 1) * (if j = π.b i then 2 * P.delta (π.a i) (π.b i) else 0) := by
          apply Finset.sum_congr rfl; intro j _; rw [Finset.mul_sum]
      _ = ∑ i : Fin n, ∑ j : Fin (2 * n),
            (-1 : ℝ) ^ ((j : ℕ) + 1) * (if j = π.b i then 2 * P.delta (π.a i) (π.b i) else 0) := by
          rw [Finset.sum_comm]
      _ = ∑ i : Fin n, (-1 : ℝ) ^ ((π.b i : ℕ) + 1) * (2 * P.delta (π.a i) (π.b i)) := by
          apply Finset.sum_congr rfl
          intro i _
          have hterm : ∀ j : Fin (2 * n),
              (-1 : ℝ) ^ ((j : ℕ) + 1) * (if j = π.b i then 2 * P.delta (π.a i) (π.b i) else 0) =
                if j = π.b i then
                  (-1 : ℝ) ^ ((π.b i : ℕ) + 1) * (2 * P.delta (π.a i) (π.b i))
                else 0 := by
            intro j
            by_cases h : j = π.b i
            · subst h; simp
            · simp [h]
          simp [hterm]
  rw [hfirst, hsecond]
  ring

/-- **Theorem 2.1** (`\label{generaltheorem}`, `main.tex:185-197`):
Given a cyclic $2n$-gon `P` with winding number `W` about the circumcircle's center and a
conforming pairing `π` of its $2n$ sides,
$$\sum_{i=1}^n (-1)^{b_i} \delta_{a_i b_i} = W\pi.$$ -/
theorem general_theorem {n : ℕ} [NeZero n]
    (P : CyclicPolygon (2 * n)) (π : ConformingPairing n) :
    ∑ i : Fin n, (-1 : ℝ) ^ ((π.b i : ℕ) + 1) * P.delta (π.a i) (π.b i) =
      (P.windingNumber : ℝ) * Real.pi := by
  have hrow := congrFun (triangularizeRows_mulVec (generalMatrix π) (generalUnknowns P π))
    ⟨2 * n - 1, by have := NeZero.pos n; omega⟩
  rw [generalMatrix_mulVec P π, triangularizeVec_generalRHS_last P π] at hrow
  have hlhs :
      (triangularizeRows (generalMatrix π)).mulVec (generalUnknowns P π)
        ⟨2 * n - 1, by have := NeZero.pos n; omega⟩ = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro col _
    rw [triangularizeRows_generalMatrix_last π col, zero_mul]
  rw [hlhs] at hrow
  have hsum2 :
      ∑ i : Fin n, (-1 : ℝ) ^ ((π.b i : ℕ) + 1) * (2 * P.delta (π.a i) (π.b i)) =
      2 * ∑ i : Fin n, (-1 : ℝ) ^ ((π.b i : ℕ) + 1) * P.delta (π.a i) (π.b i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum2] at hrow
  linarith

/-- Geometric angle form of Theorem 2.1 for convex winding-number-1 cyclic $2n$-gons
combining `general_theorem` with Section 3.3 (`delta_eq_pi_sub_sign_mul_psi`). -/
theorem general_theorem_psi {n : ℕ} [NeZero n]
    (P : CyclicPolygon (2 * n)) (hP : P.IsConvexWindingOne) (π : ConformingPairing n)
    (hnotwrap : ∀ i : Fin n, ¬((π.a i : ℕ) = 0 ∧ (π.b i : ℕ) + 1 = 2 * n))
    (hcross : ∀ i : Fin n, planarCross (P.sideVec (π.a i)) (P.sideVec (π.b i)) ≠ 0) :
    ∑ i : Fin n, (-1 : ℝ) ^ ((π.b i : ℕ) + 1) *
      (Real.pi -
        Real.sign (planarCross (P.sideVec (π.a i)) (P.sideVec (π.b i))) *
          P.psi (π.a i) (π.b i)) =
      Real.pi := by
  have hgen := general_theorem P π
  rw [hP.windingNumber_eq_one, Int.cast_one, one_mul] at hgen
  conv_rhs => rw [← hgen]
  apply Finset.sum_congr rfl
  intro i _
  rw [hP.delta_eq_pi_sub_sign_mul_psi (π.lt i) (hnotwrap i) (hcross i)]

/-! ### Section 2.1: Cyclic Quadrilateral (`main.tex:66-181`) -/

/-- The pairing $\{(1, 2), (3, 4)\}$ (0-based `{(0, 1), (2, 3)}`) for the cyclic quadrilateral
of Section 2.1. -/
def quadPairing : ConformingPairing 2 where
  a := ![0, 2]
  b := ![1, 3]
  lt := by intro i; fin_cases i <;> decide
  odd_sub := by intro i; fin_cases i <;> exact ⟨0, by decide⟩
  cover := by
    ext j
    simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    fin_cases j
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inr ⟨1, rfl⟩

/-- The $7 \times 9$ coefficient matrix of equation (1) (`main.tex:80-111`). -/
def quadSystemMatrix : Matrix (Fin 7) (Fin 9) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 5 => -2
    | 1, 1 => 1 | 1, 2 => 1 | 1, 6 => -2
    | 2, 2 => 1 | 2, 3 => 1 | 2, 7 => -2
    | 3, 3 => 1 | 3, 4 => 1 | 3, 8 => -2
    | 4, 0 => -1 | 4, 4 => 1
    | 5, 5 => -1 | 5, 6 => 1
    | 6, 7 => -1 | 6, 8 => 1
    | _, _ => 0

/-- The unknown vector $(\theta_0, \theta_1, \theta_2, \theta_3, \theta_4, \phi_1, \phi_2,
\phi_3, \phi_4)$ of equation (1) (`main.tex:90-100`). -/
noncomputable def quadSystemUnknowns (P : CyclicPolygon 4) : Fin 9 → ℝ :=
  ![P.theta 0, P.theta 1, P.theta 2, P.theta 3, P.theta 4,
    P.phi 0, P.phi 1, P.phi 2, P.phi 3]

/-- The right-hand side vector $(0, 0, 0, 0, 2\pi, \delta_{12}, \delta_{34})$ of equation (1)
(`main.tex:102-110`). -/
noncomputable def quadSystemRHS (P : CyclicPolygon 4) : Fin 7 → ℝ :=
  ![0, 0, 0, 0, 2 * Real.pi, P.delta 0 1, P.delta 2 3]

/-- Verification of the $7 \times 9$ cyclic quadrilateral linear system (`main.tex:80-111`). -/
theorem quadSystemMatrix_mulVec (P : CyclicPolygon 4) (hW : P.windingNumber = 1) :
    quadSystemMatrix.mulVec (quadSystemUnknowns P) = quadSystemRHS P := by
  have h4 : P.theta 4 = 2 * Real.pi := by
    rw [P.theta_last_eq_two_pi_mul_windingNumber, hW]; simp
  have hp : ∀ k : Fin 4, P.phi k = (P.theta (k.val + 1) + P.theta k.val) / 2 := fun k => by
    linarith [P.two_mul_phi k]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, quadSystemMatrix, quadSystemUnknowns,
      quadSystemRHS, CyclicPolygon.delta_eq_half_theta, hp, CyclicPolygon.theta_zero, h4] <;>
    ring

/-- The reduced $4 \times 6$ matrix of equation (`\label{eq:matrixeq}`, `main.tex:116-138`). -/
def quadMatrix : Matrix (Fin 4) (Fin 6) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1 | 0, 3 => 1 | 0, 4 => -2
    | 1, 0 => 1 | 1, 1 => 1 | 1, 4 => -2
    | 2, 1 => 1 | 2, 2 => 1 | 2, 5 => -2
    | 3, 2 => 1 | 3, 3 => 1 | 3, 5 => -2
    | _, _ => 0

/-- The triangularized $4 \times 6$ matrix of equation (`\label{eq:triangularmatrix}`,
`main.tex:145-167`). -/
def quadTriangularMatrix : Matrix (Fin 4) (Fin 6) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1 | 0, 3 => 1 | 0, 4 => -2
    | 1, 1 => 1 | 1, 3 => -1
    | 2, 2 => 1 | 2, 3 => 1 | 2, 5 => -2
    | _, _ => 0

/-- Tupero row triangularization transforms `quadMatrix` into `quadTriangularMatrix`
(`main.tex:139-151`). -/
theorem triangularizeRows_quadMatrix :
    triangularizeRows quadMatrix = quadTriangularMatrix := by
  ext i j
  rw [triangularizeRows, triangularizeVec_eq_alternating_sum]
  fin_cases i <;> fin_cases j <;>
    simp [Finset.sum_filter, Fin.sum_univ_four, quadMatrix, quadTriangularMatrix] <;>
    norm_num

/-- Equation (6) (`main.tex:174`): for any cyclic quadrilateral with winding number $1$,
$\delta_{12} + \delta_{34} = \pi$. -/
theorem quad_delta_sum_eq_pi (P : CyclicPolygon 4) (hW : P.windingNumber = 1) :
    P.delta 0 1 + P.delta 2 3 = Real.pi := by
  have h := general_theorem P quadPairing
  rw [hW, Int.cast_one, one_mul, Fin.sum_univ_two] at h
  simp [quadPairing] at h
  linarith

/-- Equation (7) (`main.tex:176-180`): opposite interior angles $\psi_{12}$ and $\psi_{34}$ of a
convex cyclic quadrilateral with winding number $1$ are supplementary ($\psi_{12} + \psi_{34} =
\pi$). -/
theorem quad_psi_sum_eq_pi (P : CyclicPolygon 4) (hP : P.IsConvexWindingOne) :
    P.psi 0 1 + P.psi 2 3 = Real.pi := by
  have hd01_pos : 0 < P.delta 0 1 := hP.delta_pos (by decide)
  have hd01_lt : P.delta 0 1 < Real.pi := by
    rw [CyclicPolygon.delta_eq_half_theta]
    have h1 := hP.step_lt_pi (k := 0) (by decide)
    have h2 := hP.step_lt_pi (k := 1) (by decide)
    dsimp only [Fin.val_zero, Fin.val_one]
    linarith
  have hd23_pos : 0 < P.delta 2 3 := hP.delta_pos (by decide)
  have hd23_lt : P.delta 2 3 < Real.pi := by
    rw [CyclicPolygon.delta_eq_half_theta]
    have h1 := hP.step_lt_pi (k := 2) (by decide)
    have h2 := hP.step_lt_pi (k := 3) (by decide)
    have hv2 : ((2 : Fin 4) : ℕ) = 2 := rfl
    have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    rw [hv2, hv3]
    linarith
  have hc01 : 0 < planarCross (P.sideVec 0) (P.sideVec 1) := by
    rw [P.planarCross_sideVec 0 1]
    have hs1 := hP.sin_half_step_pos 0
    have hs2 := hP.sin_half_step_pos 1
    have hs3 := Real.sin_pos_of_pos_of_lt_pi hd01_pos hd01_lt
    positivity
  have hc23 : 0 < planarCross (P.sideVec 2) (P.sideVec 3) := by
    rw [P.planarCross_sideVec 2 3]
    have hs1 := hP.sin_half_step_pos 2
    have hs2 := hP.sin_half_step_pos 3
    have hs3 := Real.sin_pos_of_pos_of_lt_pi hd23_pos hd23_lt
    positivity
  have h1 := hP.delta_eq_pi_sub_sign_mul_psi (i := 0) (j := 1) (by decide) (by decide) hc01.ne'
  have h2 := hP.delta_eq_pi_sub_sign_mul_psi (i := 2) (j := 3) (by decide) (by decide) hc23.ne'
  rw [Real.sign_of_pos hc01, one_mul] at h1
  rw [Real.sign_of_pos hc23, one_mul] at h2
  have hsum := quad_delta_sum_eq_pi P hP.windingNumber_eq_one
  linarith

/-! ### Section 1: Parallel opposite sides in cyclic $2n$-gons (`main.tex:36`) -/

/-- Two sides `i` and `j` of a cyclic polygon are parallel when their direction vectors have
vanishing planar cross product. -/
def SidesParallel {m : ℕ} [NeZero m] (P : CyclicPolygon m) (i j : Fin m) : Prop :=
  planarCross (P.sideVec i) (P.sideVec j) = 0

/-- For non-degenerate sides (`sideVec ≠ 0`), sides `i` and `j` are parallel if and only if
$\delta_{ij} \in \pi \mathbb{Z}$. -/
theorem sidesParallel_iff_exists_int_mul_pi {m : ℕ} [NeZero m]
    (P : CyclicPolygon m) {i j : Fin m}
    (hi : P.sideVec i ≠ 0) (hj : P.sideVec j ≠ 0) :
    SidesParallel P i j ↔ ∃ k : ℤ, P.delta i j = k * Real.pi := by
  have hsi : Real.sin ((P.theta (i.val + 1) - P.theta i.val) / 2) ≠ 0 := by
    intro h0
    apply hi
    rw [← norm_eq_zero, P.norm_sideVec i, h0]
    simp
  have hsj : Real.sin ((P.theta (j.val + 1) - P.theta j.val) / 2) ≠ 0 := by
    intro h0
    apply hj
    rw [← norm_eq_zero, P.norm_sideVec j, h0]
    simp
  rw [SidesParallel, P.planarCross_sideVec i j]
  have hmul : 4 * Real.sin ((P.theta (i.val + 1) - P.theta i.val) / 2) *
      Real.sin ((P.theta (j.val + 1) - P.theta j.val) / 2) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) hsi) hsj
  rw [mul_eq_zero, or_iff_right hmul, Real.sin_eq_zero_iff]
  exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩

/-- Opposite-sides pairing $(i, i + n)$ for a $2n$-gon with odd `n`. -/
def oppositePairing {n : ℕ} (hn : Odd n) : ConformingPairing n where
  a i := ⟨i.val, by omega⟩
  b i := ⟨i.val + n, by omega⟩
  lt i := by
    rcases hn with ⟨k, rfl⟩
    exact Fin.mk_lt_mk.mpr (by omega)
  odd_sub i := by
    simpa [Nat.add_sub_cancel_left] using hn
  cover := by
    ext j
    simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    by_cases hj : j.val < n
    · exact Or.inl ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨j.val - n, by omega⟩, Fin.ext (by simp; omega)⟩

/-- Section 1 (`main.tex:36`): In a cyclic $2n$-gon with odd $n$ and non-degenerate sides, if
$n - 1$ pairs of opposite sides are parallel, then the remaining pair of opposite sides is also
parallel. -/
theorem parallel_opposite_sides_of_odd {n : ℕ} [NeZero n] (hn : Odd n)
    (P : CyclicPolygon (2 * n)) (hne : ∀ k : Fin (2 * n), P.sideVec k ≠ 0)
    (i₀ : Fin n)
    (hpar : ∀ i : Fin n, i ≠ i₀ →
      SidesParallel P ⟨i.val, by omega⟩ ⟨i.val + n, by omega⟩) :
    SidesParallel P ⟨i₀.val, by omega⟩ ⟨i₀.val + n, by omega⟩ := by
  let π := oppositePairing hn
  have hgen := general_theorem P π
  have hchoose : ∀ i : Fin n, i ≠ i₀ → ∃ k : ℤ, P.delta (π.a i) (π.b i) = k * Real.pi := by
    intro i hi
    exact (sidesParallel_iff_exists_int_mul_pi P (hne _) (hne _)).mp (hpar i hi)
  classical
  choose K hK using hchoose
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun i : Fin n => (-1 : ℝ) ^ ((π.b i : ℕ) + 1) * P.delta (π.a i) (π.b i))
    (Finset.mem_univ i₀)
  rw [← hsplit] at hgen
  let S_int : ℤ :=
    ∑ i ∈ Finset.univ.erase i₀, (-1 : ℤ) ^ ((π.b i : ℕ) + 1) * (if h : i ≠ i₀ then K i h else 0)
  have hsum_int :
      ∑ i ∈ Finset.univ.erase i₀, (-1 : ℝ) ^ ((π.b i : ℕ) + 1) * P.delta (π.a i) (π.b i) =
      (S_int : ℝ) * Real.pi := by
    simp only [S_int, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hne_i : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    split_ifs
    rw [hK i hne_i]; ring
  rw [hsum_int] at hgen
  have hsign : (-1 : ℝ) ^ ((π.b i₀ : ℕ) + 1) * (-1 : ℝ) ^ ((π.b i₀ : ℕ) + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hdelta_i₀ :
      P.delta (π.a i₀) (π.b i₀) =
        (((-1 : ℤ) ^ ((π.b i₀ : ℕ) + 1) * (P.windingNumber - S_int) : ℤ) : ℝ) * Real.pi := by
    have hmul : (-1 : ℝ) ^ ((π.b i₀ : ℕ) + 1) * P.delta (π.a i₀) (π.b i₀) =
        ((P.windingNumber - S_int : ℤ) : ℝ) * Real.pi := by
      push_cast
      linarith
    calc P.delta (π.a i₀) (π.b i₀)
        = ((-1 : ℝ) ^ ((π.b i₀ : ℕ) + 1) * (-1 : ℝ) ^ ((π.b i₀ : ℕ) + 1)) *
            P.delta (π.a i₀) (π.b i₀) := by rw [hsign, one_mul]
      _ = (-1 : ℝ) ^ ((π.b i₀ : ℕ) + 1) *
            ((-1 : ℝ) ^ ((π.b i₀ : ℕ) + 1) * P.delta (π.a i₀) (π.b i₀)) := by ring
      _ = (-1 : ℝ) ^ ((π.b i₀ : ℕ) + 1) * (((P.windingNumber - S_int : ℤ) : ℝ) * Real.pi) := by
            rw [hmul]
      _ = (((-1 : ℤ) ^ ((π.b i₀ : ℕ) + 1) * (P.windingNumber - S_int) : ℤ) : ℝ) * Real.pi := by
            push_cast; ring
  exact (sidesParallel_iff_exists_int_mul_pi P (hne _) (hne _)).mpr ⟨_, hdelta_i₀⟩

/-- Section 1 (`main.tex:36`): In a cyclic hexagon with two pairs of opposite sides parallel, the
third pair of opposite sides is also parallel. -/
theorem hexagon_parallel_opposite_sides
    (P : CyclicPolygon 6) (hne : ∀ k : Fin 6, P.sideVec k ≠ 0)
    (h03 : SidesParallel P 0 3) (h14 : SidesParallel P 1 4) :
    SidesParallel P 2 5 := by
  have h := parallel_opposite_sides_of_odd (n := 3) ⟨1, rfl⟩ P hne 2
  apply h
  intro i hi
  fin_cases i
  · exact h03
  · exact h14
  · exact absurd rfl hi

/-- Section 1 (`main.tex:36`): In a cyclic decagon with four pairs of opposite sides parallel, the
fifth pair of opposite sides is also parallel. -/
theorem decagon_parallel_opposite_sides
    (P : CyclicPolygon 10) (hne : ∀ k : Fin 10, P.sideVec k ≠ 0)
    (h05 : SidesParallel P 0 5) (h16 : SidesParallel P 1 6)
    (h27 : SidesParallel P 2 7) (h38 : SidesParallel P 3 8) :
    SidesParallel P 4 9 := by
  have h := parallel_opposite_sides_of_odd (n := 5) ⟨2, rfl⟩ P hne 4
  apply h
  intro i hi
  fin_cases i
  · exact h05
  · exact h16
  · exact h27
  · exact h38
  · exact absurd rfl hi

/-- Section 1 (`main.tex:36`): The parallel opposite-sides theorem fails for a cyclic octagon:
there exists a convex cyclic octagon with winding number `1` about the origin whose first three
pairs of opposite sides are parallel while the fourth pair is not parallel. -/
theorem octagon_parallel_opposite_sides_counterexample :
    ∃ P : CyclicPolygon 8,
      P.IsConvexWindingOne ∧
      SidesParallel P 0 4 ∧ SidesParallel P 1 5 ∧ SidesParallel P 2 6 ∧
      ¬SidesParallel P 3 7 := by
  let α : Fin 8 → ℝ :=
    ![0, Real.pi / 6, Real.pi / 2, 3 * Real.pi / 4, 11 * Real.pi / 12,
      5 * Real.pi / 4, 17 * Real.pi / 12, 11 * Real.pi / 6]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h0 : α 0 = 0 := rfl
  have hmono : ∀ i : Fin 8, (hi : i.val + 1 < 8) →
      0 < α ⟨i.val + 1, hi⟩ - α i ∧ α ⟨i.val + 1, hi⟩ - α i < Real.pi := by
    rintro ⟨v, hv⟩ hi
    match v, hv, hi with
    | 0, _, _ => simp [α]; constructor <;> linarith
    | 1, _, _ => simp [α]; constructor <;> linarith
    | 2, _, _ => simp [α]; constructor <;> linarith
    | 3, _, _ => simp [α]; constructor <;> linarith
    | 4, _, _ => simp [α]; constructor <;> linarith
    | 5, _, _ => simp [α]; constructor <;> linarith
    | 6, _, _ => simp [α]; constructor <;> linarith
    | 7, _, hi => simp at hi
  have hlast : 0 < 2 * Real.pi - α 7 ∧ 2 * Real.pi - α 7 < Real.pi := by
    simp [α]; constructor <;> linarith
  let P := CyclicPolygon.ofAngles α
  have hconv : P.IsConvexWindingOne := CyclicPolygon.isConvexWindingOne_ofAngles h0 hmono hlast
  have hth : ∀ k : Fin 8, P.theta k.val = α k := CyclicPolygon.theta_ofAngles_eq h0 hmono
  have hth8 : P.theta 8 = 2 * Real.pi := hconv.theta_last
  have ht0 : P.theta 0 = 0 := P.theta_zero
  have ht1 : P.theta 1 = Real.pi / 6 := by simpa [α] using hth 1
  have ht2 : P.theta 2 = Real.pi / 2 := by simpa [α] using hth 2
  have ht3 : P.theta 3 = 3 * Real.pi / 4 := by simpa [α] using hth 3
  have ht4 : P.theta 4 = 11 * Real.pi / 12 := by simpa [α] using hth 4
  have ht5 : P.theta 5 = 5 * Real.pi / 4 := by simpa [α] using hth 5
  have ht6 : P.theta 6 = 17 * Real.pi / 12 := by simpa [α] using hth 6
  have ht7 : P.theta 7 = 11 * Real.pi / 6 := by simpa [α] using hth 7
  refine ⟨P, hconv, ?_, ?_, ?_, ?_⟩
  · rw [SidesParallel, P.planarCross_sideVec 0 4]
    have hd : P.delta 0 4 = Real.pi := by
      rw [CyclicPolygon.delta_eq_half_theta]
      change (P.theta 5 + P.theta 4 - (P.theta 1 + P.theta 0)) / 2 = Real.pi
      linarith
    rw [hd, Real.sin_pi, mul_zero]
  · rw [SidesParallel, P.planarCross_sideVec 1 5]
    have hd : P.delta 1 5 = Real.pi := by
      rw [CyclicPolygon.delta_eq_half_theta]
      change (P.theta 6 + P.theta 5 - (P.theta 2 + P.theta 1)) / 2 = Real.pi
      linarith
    rw [hd, Real.sin_pi, mul_zero]
  · rw [SidesParallel, P.planarCross_sideVec 2 6]
    have hd : P.delta 2 6 = Real.pi := by
      rw [CyclicPolygon.delta_eq_half_theta]
      change (P.theta 7 + P.theta 6 - (P.theta 3 + P.theta 2)) / 2 = Real.pi
      linarith
    rw [hd, Real.sin_pi, mul_zero]
  · rw [SidesParallel, P.planarCross_sideVec 3 7]
    have hd : P.delta 3 7 = 13 * Real.pi / 12 := by
      rw [CyclicPolygon.delta_eq_half_theta]
      change (P.theta 8 + P.theta 7 - (P.theta 4 + P.theta 3)) / 2 = 13 * Real.pi / 12
      linarith
    rw [hd]
    have hs1 := hconv.sin_half_step_pos 3
    have hs2 := hconv.sin_half_step_pos 7
    have hs3 : Real.sin (13 * Real.pi / 12) < 0 := by
      have h := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / 12) (by linarith) (by linarith)
      have heq : 13 * Real.pi / 12 = Real.pi / 12 + Real.pi := by ring
      rw [heq, Real.sin_add_pi]
      linarith
    intro h0'
    have h4 : 0 < 4 * Real.sin ((P.theta ((3 : Fin 8).val + 1) - P.theta (3 : Fin 8).val) / 2) *
        Real.sin ((P.theta ((7 : Fin 8).val + 1) - P.theta (7 : Fin 8).val) / 2) := by positivity
    nlinarith

/-! ### Section 4: Cyclic Decagon Example (`main.tex:302-358`) -/

/-- The decagon side pairing $\{(1,2), (3,10), (4,7), (5,8), (6,9)\}$ (0-based
$\{(0,1), (2,9), (3,6), (4,7), (5,8)\}$) of Section 4 (`main.tex:309`). -/
def decagonPairing : ConformingPairing 5 where
  a := ![0, 2, 3, 4, 5]
  b := ![1, 9, 6, 7, 8]
  lt := by intro i; fin_cases i <;> decide
  odd_sub := by
    intro i
    fin_cases i
    · exact ⟨0, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
  cover := by
    ext j
    simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    fin_cases j
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inl ⟨2, rfl⟩
    · exact Or.inl ⟨3, rfl⟩
    · exact Or.inl ⟨4, rfl⟩
    · exact Or.inr ⟨2, rfl⟩
    · exact Or.inr ⟨3, rfl⟩
    · exact Or.inr ⟨4, rfl⟩
    · exact Or.inr ⟨1, rfl⟩

/-- Equation (11) (`\label{decagoneqn}`, `main.tex:314`):
$$\delta_{1,2} + \delta_{3,10} - \delta_{4,7} + \delta_{5,8} - \delta_{6,9} = \pi.$$ -/
theorem decagon_delta_eq (P : CyclicPolygon 10) (hW : P.windingNumber = 1) :
    P.delta 0 1 + P.delta 2 9 - P.delta 3 6 + P.delta 4 7 - P.delta 5 8 = Real.pi := by
  have h := general_theorem P decagonPairing
  rw [hW, Int.cast_one, one_mul, Fin.sum_univ_five] at h
  simp only [decagonPairing, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  norm_num at h
  linarith

/-- Equation (15) (`\label{decagonconclusion}`, `main.tex:346`):
when pairs `(1,2)`, `(4,7)`, `(5,8)`, `(6,9)` turn counter-clockwise and `(3,10)` turns clockwise,
$$\psi_{3,10} + \psi_{4,7} + \psi_{6,9} = \psi_{1,2} + \psi_{5,8}.$$ -/
theorem decagon_psi_eq_cw (P : CyclicPolygon 10) (hP : P.IsConvexWindingOne)
    (h01 : 0 < planarCross (P.sideVec 0) (P.sideVec 1))
    (h29 : planarCross (P.sideVec 2) (P.sideVec 9) < 0)
    (h36 : 0 < planarCross (P.sideVec 3) (P.sideVec 6))
    (h47 : 0 < planarCross (P.sideVec 4) (P.sideVec 7))
    (h58 : 0 < planarCross (P.sideVec 5) (P.sideVec 8)) :
    P.psi 2 9 + P.psi 3 6 + P.psi 5 8 = P.psi 0 1 + P.psi 4 7 := by
  have e01 := hP.delta_eq_pi_sub_sign_mul_psi (i := 0) (j := 1) (by decide) (by decide) h01.ne'
  have e29 := hP.delta_eq_pi_sub_sign_mul_psi (i := 2) (j := 9) (by decide) (by decide) h29.ne
  have e36 := hP.delta_eq_pi_sub_sign_mul_psi (i := 3) (j := 6) (by decide) (by decide) h36.ne'
  have e47 := hP.delta_eq_pi_sub_sign_mul_psi (i := 4) (j := 7) (by decide) (by decide) h47.ne'
  have e58 := hP.delta_eq_pi_sub_sign_mul_psi (i := 5) (j := 8) (by decide) (by decide) h58.ne'
  rw [Real.sign_of_pos h01, one_mul] at e01
  rw [Real.sign_of_neg h29] at e29
  rw [Real.sign_of_pos h36, one_mul] at e36
  rw [Real.sign_of_pos h47, one_mul] at e47
  rw [Real.sign_of_pos h58, one_mul] at e58
  have hdelta := decagon_delta_eq P hP.windingNumber_eq_one
  linarith

/-- Equation (17) (`\label{decagonconclusion2}`, `main.tex:356`):
when all five pairs `(1,2)`, `(3,10)`, `(4,7)`, `(5,8)`, `(6,9)` turn counter-clockwise,
$$\psi_{4,7} + \psi_{6,9} = \psi_{1,2} + \psi_{5,8} + \psi_{3,10}.$$ -/
theorem decagon_psi_eq_ccw (P : CyclicPolygon 10) (hP : P.IsConvexWindingOne)
    (h01 : 0 < planarCross (P.sideVec 0) (P.sideVec 1))
    (h29 : 0 < planarCross (P.sideVec 2) (P.sideVec 9))
    (h36 : 0 < planarCross (P.sideVec 3) (P.sideVec 6))
    (h47 : 0 < planarCross (P.sideVec 4) (P.sideVec 7))
    (h58 : 0 < planarCross (P.sideVec 5) (P.sideVec 8)) :
    P.psi 3 6 + P.psi 5 8 = P.psi 0 1 + P.psi 4 7 + P.psi 2 9 := by
  have e01 := hP.delta_eq_pi_sub_sign_mul_psi (i := 0) (j := 1) (by decide) (by decide) h01.ne'
  have e29 := hP.delta_eq_pi_sub_sign_mul_psi (i := 2) (j := 9) (by decide) (by decide) h29.ne'
  have e36 := hP.delta_eq_pi_sub_sign_mul_psi (i := 3) (j := 6) (by decide) (by decide) h36.ne'
  have e47 := hP.delta_eq_pi_sub_sign_mul_psi (i := 4) (j := 7) (by decide) (by decide) h47.ne'
  have e58 := hP.delta_eq_pi_sub_sign_mul_psi (i := 5) (j := 8) (by decide) (by decide) h58.ne'
  rw [Real.sign_of_pos h01, one_mul] at e01
  rw [Real.sign_of_pos h29, one_mul] at e29
  rw [Real.sign_of_pos h36, one_mul] at e36
  rw [Real.sign_of_pos h47, one_mul] at e47
  rw [Real.sign_of_pos h58, one_mul] at e58
  have hdelta := decagon_delta_eq P hP.windingNumber_eq_one
  linarith

/-! ### Non-degenerate joint-hypothesis witnesses -/

private lemma planarCross_pos_of_delta_mem {m : ℕ} [NeZero m]
    {P : CyclicPolygon m} (hP : P.IsConvexWindingOne) {i j : Fin m}
    (hlo : 0 < P.delta i j) (hhi : P.delta i j < Real.pi) :
    0 < planarCross (P.sideVec i) (P.sideVec j) := by
  rw [P.planarCross_sideVec i j]
  have hs1 := hP.sin_half_step_pos i
  have hs2 := hP.sin_half_step_pos j
  have hs3 := Real.sin_pos_of_pos_of_lt_pi hlo hhi
  positivity

private lemma planarCross_neg_of_delta_mem {m : ℕ} [NeZero m]
    {P : CyclicPolygon m} (hP : P.IsConvexWindingOne) {i j : Fin m}
    (hlo : Real.pi < P.delta i j) (hhi : P.delta i j < 2 * Real.pi) :
    planarCross (P.sideVec i) (P.sideVec j) < 0 := by
  rw [P.planarCross_sideVec i j]
  have hs1 := hP.sin_half_step_pos i
  have hs2 := hP.sin_half_step_pos j
  have hs3 : Real.sin (P.delta i j) < 0 := by
    have h := Real.sin_pos_of_pos_of_lt_pi (x := P.delta i j - Real.pi)
      (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at h
    linarith
  have h4 : 0 < 4 * Real.sin ((P.theta (i.val + 1) - P.theta i.val) / 2) *
      Real.sin ((P.theta (j.val + 1) - P.theta j.val) / 2) := by positivity
  nlinarith

/-- Joint non-vacuity witness for `decagon_psi_eq_cw` (a regular cyclic decagon). -/
theorem decagon_cw_witness :
    ∃ P : CyclicPolygon 10,
      P.IsConvexWindingOne ∧
      0 < planarCross (P.sideVec 0) (P.sideVec 1) ∧
      planarCross (P.sideVec 2) (P.sideVec 9) < 0 ∧
      0 < planarCross (P.sideVec 3) (P.sideVec 6) ∧
      0 < planarCross (P.sideVec 4) (P.sideVec 7) ∧
      0 < planarCross (P.sideVec 5) (P.sideVec 8) := by
  let α : Fin 10 → ℝ := fun k => (k.val : ℝ) * (Real.pi / 5)
  have hpi : 0 < Real.pi := Real.pi_pos
  have h0 : α 0 = 0 := by simp [α]
  have hmono : ∀ i : Fin 10, (hi : i.val + 1 < 10) →
      0 < α ⟨i.val + 1, hi⟩ - α i ∧ α ⟨i.val + 1, hi⟩ - α i < Real.pi := by
    intro i hi
    have hdiff : α ⟨i.val + 1, hi⟩ - α i = Real.pi / 5 := by
      simp only [α, Nat.cast_add, Nat.cast_one]; ring
    rw [hdiff]
    exact ⟨by linarith, by linarith⟩
  have hlast : 0 < 2 * Real.pi - α 9 ∧ 2 * Real.pi - α 9 < Real.pi := by
    have h9 : α 9 = 9 * (Real.pi / 5) := by
      change ((9 : Fin 10).val : ℝ) * (Real.pi / 5) = 9 * (Real.pi / 5)
      norm_num
    rw [h9]
    exact ⟨by linarith, by linarith⟩
  let P := CyclicPolygon.ofAngles α
  have hconv := CyclicPolygon.isConvexWindingOne_ofAngles h0 hmono hlast
  have hth := CyclicPolygon.theta_ofAngles_eq h0 hmono
  have hth10 : P.theta 10 = 2 * Real.pi := hconv.theta_last
  have hth_le : ∀ k : ℕ, k ≤ 10 → P.theta k = (k : ℝ) * (Real.pi / 5) := by
    intro k hk
    by_cases hlt : k < 10
    · exact hth ⟨k, hlt⟩
    · have hk10 : k = 10 := by omega
      subst hk10
      rw [hth10]
      norm_num; ring
  have hdelta_reg : ∀ i j : Fin 10,
      P.delta i j = ((j.val : ℝ) - (i.val : ℝ)) * (Real.pi / 5) := by
    intro i j
    rw [CyclicPolygon.delta_eq_half_theta, hth_le (j.val + 1) (by omega),
      hth_le j.val (by omega), hth_le (i.val + 1) (by omega), hth_le i.val (by omega)]
    push_cast; ring
  refine ⟨P, hconv, ?_, ?_, ?_, ?_, ?_⟩
  · apply planarCross_pos_of_delta_mem hconv <;> (rw [hdelta_reg]; norm_num; linarith)
  · apply planarCross_neg_of_delta_mem hconv <;> (rw [hdelta_reg]; norm_num; linarith)
  · apply planarCross_pos_of_delta_mem hconv <;> (rw [hdelta_reg]; norm_num; linarith)
  · apply planarCross_pos_of_delta_mem hconv <;> (rw [hdelta_reg]; norm_num; linarith)
  · apply planarCross_pos_of_delta_mem hconv <;> (rw [hdelta_reg]; norm_num; linarith)

/-- Joint non-vacuity witness for `decagon_psi_eq_ccw` (an asymmetric convex cyclic decagon where
side pair `(3, 10)` also turns counter-clockwise). -/
theorem decagon_ccw_witness :
    ∃ P : CyclicPolygon 10,
      P.IsConvexWindingOne ∧
      0 < planarCross (P.sideVec 0) (P.sideVec 1) ∧
      0 < planarCross (P.sideVec 2) (P.sideVec 9) ∧
      0 < planarCross (P.sideVec 3) (P.sideVec 6) ∧
      0 < planarCross (P.sideVec 4) (P.sideVec 7) ∧
      0 < planarCross (P.sideVec 5) (P.sideVec 8) := by
  let α : Fin 10 → ℝ :=
    ![0, 18 * Real.pi / 20, 20 * Real.pi / 20, 21 * Real.pi / 20, 23 * Real.pi / 20,
      25 * Real.pi / 20, 27 * Real.pi / 20, 29 * Real.pi / 20, 31 * Real.pi / 20,
      35 * Real.pi / 20]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h0 : α 0 = 0 := rfl
  have hmono : ∀ i : Fin 10, (hi : i.val + 1 < 10) →
      0 < α ⟨i.val + 1, hi⟩ - α i ∧ α ⟨i.val + 1, hi⟩ - α i < Real.pi := by
    rintro ⟨v, hv⟩ hi
    match v, hv, hi with
    | 0, _, _ => simp [α]; constructor <;> linarith
    | 1, _, _ => simp [α]; constructor <;> linarith
    | 2, _, _ => simp [α]; constructor <;> linarith
    | 3, _, _ => simp [α]; constructor <;> linarith
    | 4, _, _ => simp [α]; constructor <;> linarith
    | 5, _, _ => simp [α]; constructor <;> linarith
    | 6, _, _ => simp [α]; constructor <;> linarith
    | 7, _, _ => simp [α]; constructor <;> linarith
    | 8, _, _ => simp [α]; constructor <;> linarith
    | 9, _, hi => simp at hi
  have hlast : 0 < 2 * Real.pi - α 9 ∧ 2 * Real.pi - α 9 < Real.pi := by
    simp [α]; constructor <;> linarith
  let P := CyclicPolygon.ofAngles α
  have hconv := CyclicPolygon.isConvexWindingOne_ofAngles h0 hmono hlast
  have hth := CyclicPolygon.theta_ofAngles_eq h0 hmono
  have ht0 : P.theta 0 = 0 := P.theta_zero
  have ht1 : P.theta 1 = 18 * Real.pi / 20 := (hth 1).trans (by simp [α])
  have ht2 : P.theta 2 = 20 * Real.pi / 20 := (hth 2).trans (by simp [α])
  have ht3 : P.theta 3 = 21 * Real.pi / 20 := (hth 3).trans (by simp [α])
  have ht4 : P.theta 4 = 23 * Real.pi / 20 := (hth 4).trans (by simp [α])
  have ht5 : P.theta 5 = 25 * Real.pi / 20 := (hth 5).trans (by simp [α])
  have ht6 : P.theta 6 = 27 * Real.pi / 20 := (hth 6).trans (by simp [α])
  have ht7 : P.theta 7 = 29 * Real.pi / 20 := (hth 7).trans (by simp [α])
  have ht8 : P.theta 8 = 31 * Real.pi / 20 := (hth 8).trans (by simp [α])
  have ht9 : P.theta 9 = 35 * Real.pi / 20 := (hth 9).trans (by simp [α])
  have ht10 : P.theta 10 = 2 * Real.pi := hconv.theta_last
  have hd01 : P.delta 0 1 = 10 * Real.pi / 20 := by
    rw [CyclicPolygon.delta_eq_half_theta]
    change (P.theta 2 + P.theta 1 - (P.theta 1 + P.theta 0)) / 2 = _
    linarith
  have hd29 : P.delta 2 9 = 17 * Real.pi / 20 := by
    rw [CyclicPolygon.delta_eq_half_theta]
    change (P.theta 10 + P.theta 9 - (P.theta 3 + P.theta 2)) / 2 = _
    linarith
  have hd36 : P.delta 3 6 = 6 * Real.pi / 20 := by
    rw [CyclicPolygon.delta_eq_half_theta]
    change (P.theta 7 + P.theta 6 - (P.theta 4 + P.theta 3)) / 2 = _
    linarith
  have hd47 : P.delta 4 7 = 6 * Real.pi / 20 := by
    rw [CyclicPolygon.delta_eq_half_theta]
    change (P.theta 8 + P.theta 7 - (P.theta 5 + P.theta 4)) / 2 = _
    linarith
  have hd58 : P.delta 5 8 = 7 * Real.pi / 20 := by
    rw [CyclicPolygon.delta_eq_half_theta]
    change (P.theta 9 + P.theta 8 - (P.theta 6 + P.theta 5)) / 2 = _
    linarith
  refine ⟨P, hconv, ?_, ?_, ?_, ?_, ?_⟩
  · exact planarCross_pos_of_delta_mem hconv (by linarith) (by linarith)
  · exact planarCross_pos_of_delta_mem hconv (by linarith) (by linarith)
  · exact planarCross_pos_of_delta_mem hconv (by linarith) (by linarith)
  · exact planarCross_pos_of_delta_mem hconv (by linarith) (by linarith)
  · exact planarCross_pos_of_delta_mem hconv (by linarith) (by linarith)

/-- Higher winding-number witness for Theorem 2.1: a cyclic 6-gon winding twice around the
origin (`W = 2`). -/
theorem star_hexagon_winding_two_witness :
    ∃ P : CyclicPolygon 6, P.windingNumber = 2 := by
  let α : Fin 6 → ℝ := fun k => (k.val : ℝ) * (2 * Real.pi / 3)
  let P := CyclicPolygon.ofAngles α
  refine ⟨P, P.windingNumber_eq_of_theta (W := 2) ?_⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hstep : ∀ k : ℕ, k < 6 →
      directedAngle (P.vert k) (P.vert (k + 1)) = 2 * Real.pi / 3 := by
    intro k hk
    have hv1 : P.vert k = unitVec ((k : ℝ) * (2 * Real.pi / 3)) := by
      rw [P.vert_of_lt hk, CyclicPolygon.ofAngles_vertex]
    have hv2 : P.vert (k + 1) = unitVec (((k + 1 : ℕ) : ℝ) * (2 * Real.pi / 3)) := by
      by_cases hk1 : k + 1 < 6
      · rw [P.vert_of_lt hk1, CyclicPolygon.ofAngles_vertex]
      · have hk5 : k = 5 := by omega
        subst hk5
        rw [P.vert_self, P.vert_zero, CyclicPolygon.ofAngles_vertex]
        have h0 : α ⟨0, by decide⟩ = 0 := by simp [α]
        rw [h0]
        have h4pi : ((5 + 1 : ℕ) : ℝ) * (2 * Real.pi / 3) = 2 * Real.pi + 2 * Real.pi := by
          push_cast; ring
        rw [h4pi]
        ext c
        fin_cases c
        · simp [unitVec_apply_zero, Real.cos_add_two_pi, Real.cos_two_pi]
        · simp [unitVec_apply_one, Real.sin_add_two_pi, Real.sin_two_pi]
    rw [hv1, hv2]
    have hdiff : ((k + 1 : ℕ) : ℝ) * (2 * Real.pi / 3) - (k : ℝ) * (2 * Real.pi / 3) =
        2 * Real.pi / 3 := by push_cast; ring
    rw [directedAngle_unitVec (by rw [hdiff]; exact ⟨by linarith, by linarith⟩), hdiff]
  have hth : ∀ k : ℕ, k ≤ 6 → P.theta k = (k : ℝ) * (2 * Real.pi / 3) := by
    intro k
    induction k with
    | zero => intro _; simp [CyclicPolygon.theta_zero]
    | succ k ih =>
      intro hk
      rw [CyclicPolygon.theta_succ, ih (by omega), hstep k (by omega)]
      push_cast; ring
  rw [hth 6 le_rfl]
  norm_num; ring

end Papers.arxiv_2401_13002
