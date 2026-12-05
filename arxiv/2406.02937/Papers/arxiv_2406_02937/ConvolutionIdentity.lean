module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kruchinin, Maria Y. Perminova,
   "Identities and Generating Functions of Products of Generalized Fibonacci numbers, Catalan
   and Harmonic Numbers", arXiv:2406.02937, https://arxiv.org/abs/2406.02937. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.Excedance
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Sum
public import Papers.arxiv_2406_02937.Defs

/-!
# Convolution Identity for Generalized Fibonacci and Lucas Numbers

This module formalizes Section 2 (lines 266–395) of Vladimir V. Kruchinin and Maria Y. Perminova,
*"Identities and Generating Functions of Products of Generalized Fibonacci numbers, Catalan and
Harmonic Numbers"* (`arXiv:2406.02937v1`):

* The self-convolution $p(n) = \sum_{i=0}^n r(i) r(n - i)$ of a sequence $r : \mathbb{N} \to R$
  (`seqConv`, `main.tex:270`).
* **Theorem 5** (Equation (8), `main.tex:275-325`):
  $$p(n) F_{a,b}(k n + 2 m) = \sum_{i=0}^n r(i) L_{a,b}(k i + m) r(n - i) F_{a,b}(k(n - i) + m),$$
  proved over an arbitrary commutative ring $R$ by pairing terms $i$ and $n - i$ via
  Proposition 1 and handling the middle term $n = 2 j$ via $F(2 N) = F(N) L(N)$.
* Constant-sequence specialization $r(n) = 1$ (`main.tex:327-334`), including the substitution
  $m = n$ giving $(n + 1) F((k + 2) n) = \sum_{i=0}^n L(k i + n) F(k(n - i) + n)$ (and a
  counterexample to the typographically misprinted $(k + 1) n$ in `main.tex:333`).
* Generalized Fibonacci self-convolution formula (Equation (9), `main.tex:341-362`):
  $$(a^2 + 4 b) \sum_{i=0}^n F_{a,b}(i) F_{a,b}(n - i) =
    (n - 1) F_{a,b}(n + 1) + b (n + 1) F_{a,b}(n - 1),$$
  its division form over fields with $a^2 + 4 b \ne 0$, Hoggatt's Fibonacci specialization
  (`main.tex:345`), and the resulting weighted sum formulas for standard Fibonacci
  (`main.tex:353`), Pell (`main.tex:357`), and Jacobsthal (`main.tex:361`, restoring the missing
  factor $b = 2$ in the numerator) sequences.
* Symmetric triangle generalizations $T(n, i) = T(n, n - i)$ (`main.tex:363-379`), specialized to
  Pascal's triangle $\binom{n}{i}$, squared binomial coefficients $\binom{n}{i}^2$, and Eulerian
  numbers of the first kind $E_1(n, i)$.
* Formal power series factorization $A(X) = B(X) C(X)$ (`main.tex:380-394`).
-/

public section

namespace Papers.arxiv_2406_02937

open Finset PowerSeries

section CommRing

variable {R : Type*} [CommRing R]

/-! ### Self-convolution of a sequence (`main.tex:268-272`) -/

/-- Self-convolution $p(n) = \sum_{i=0}^n r(i) r(n - i)$ of a sequence $r : \mathbb{N} \to R$
(`main.tex:270`). -/
def seqConv (r : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ range (n + 1), r i * r (n - i)

/-- Unapplied definitional unfolding for `seqConv`. -/
theorem seqConv_def (r : ℕ → R) (n : ℕ) :
    seqConv r n = ∑ i ∈ range (n + 1), r i * r (n - i) := by rfl

/-- Value of `seqConv` at $n = 0$: $p(0) = r(0)^2$. -/
@[simp]
theorem seqConv_zero (r : ℕ → R) : seqConv r 0 = r 0 * r 0 := by
  simp [seqConv_def]

/-- Value of `seqConv` at $n = 1$: $p(1) = 2 r(0) r(1)$. -/
theorem seqConv_one (r : ℕ → R) : seqConv r 1 = 2 * (r 0 * r 1) := by
  simp [seqConv_def, Finset.sum_range_succ]
  ring

/-- When $r(n) = 1$ for all $n$, $p(n) = n + 1$ (`main.tex:327-329`). -/
@[simp]
theorem seqConv_const_one (n : ℕ) : seqConv (fun _ ↦ (1 : R)) n = (n + 1 : R) := by
  simp [seqConv_def]

/-! ### Symmetric triangle and Theorem 5 (`main.tex:275-325, 363-366`) -/

/-- **Symmetric triangle convolution identity** (`main.tex:363-366`), proved over any commutative
ring $R$ by the paper's pairing and middle-term method (`main.tex:288-324`):
if $T : \mathbb{N} \to \mathbb{N} \to R$ satisfies $T(n, n - i) = T(n, i)$ for all $i \le n$, then
$$F_{a,b}(k n + 2 m) \sum_{i=0}^n T(n, i) =
  \sum_{i=0}^n T(n, i) L_{a,b}(k i + m) F_{a,b}(k (n - i) + m).$$ -/
theorem genFib_mul_sum_of_symm (a b : R) (T : ℕ → ℕ → R) (k m n : ℕ)
    (hT : ∀ i ≤ n, T n (n - i) = T n i) :
    (∑ i ∈ range (n + 1), T n i) * genFib a b (k * n + 2 * m) =
      ∑ i ∈ range (n + 1),
        T n i * genLucas a b (k * i + m) * genFib a b (k * (n - i) + m) := by
  let term : ℕ → R := fun i ↦
    T n i * genLucas a b (k * i + m) * genFib a b (k * (n - i) + m)
  let lhsTerm : ℕ → R := fun i ↦ T n i * genFib a b (k * n + 2 * m)
  have hpair : ∀ i ≤ n,
      term i + term (n - i) = lhsTerm i + lhsTerm (n - i) := by
    intro i hi
    have hsub : n - (n - i) = i := Nat.sub_sub_self hi
    have hTi : T n (n - i) = T n i := hT i hi
    have hk : k * (n - i) + k * i = k * n := by
      rw [← mul_add, Nat.sub_add_cancel hi]
    have hidx : (k * (n - i) + m) + (k * i + m) = k * n + 2 * m := by
      calc (k * (n - i) + m) + (k * i + m)
        _ = (k * (n - i) + k * i) + 2 * m := by ring
        _ = k * n + 2 * m := by rw [hk]
    have hprop1 := two_mul_genFib_add a b (k * (n - i) + m) (k * i + m)
    rw [hidx] at hprop1
    dsimp [term, lhsTerm]
    rw [hsub, hTi]
    linear_combination -T n i * hprop1
  have hmid : ∀ i ≤ n, i = n - i → term i = lhsTerm i := by
    intro i hi hmid_eq
    have hn2 : n = 2 * i := by omega
    have hidx : k * n + 2 * m = 2 * (k * i + m) := by
      rw [hn2]
      ring
    have hdup := genFib_two_mul a b (k * i + m)
    dsimp [term, lhsTerm]
    rw [← hmid_eq, hidx, hdup]
    ring
  have hsplit : ∀ f : ℕ → R,
      ∑ i ∈ range (n + 1), f i =
        (∑ i ∈ (range (n + 1)).filter (fun i ↦ i < n - i), (f i + f (n - i))) +
          ∑ i ∈ (range (n + 1)).filter (fun i ↦ i = n - i), f i := by
    intro f
    have hdisj1 : Disjoint
        ((range (n + 1)).filter (fun i ↦ i < n - i))
        ((range (n + 1)).filter (fun i ↦ n - i < i)) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      omega
    have hdisj2 : Disjoint
        ((range (n + 1)).filter (fun i ↦ i < n - i) ∪
          (range (n + 1)).filter (fun i ↦ n - i < i))
        ((range (n + 1)).filter (fun i ↦ i = n - i)) := by
      rw [Finset.disjoint_iff_ne]
      intro i hi j hj
      simp only [Finset.mem_union, Finset.mem_filter] at hi hj
      omega
    have hunion :
        range (n + 1) =
          ((range (n + 1)).filter (fun i ↦ i < n - i) ∪
            (range (n + 1)).filter (fun i ↦ n - i < i)) ∪
            (range (n + 1)).filter (fun i ↦ i = n - i) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      omega
    have hbij :
        ∑ i ∈ (range (n + 1)).filter (fun i ↦ n - i < i), f i =
          ∑ i ∈ (range (n + 1)).filter (fun i ↦ i < n - i), f (n - i) := by
      refine Finset.sum_bij (fun i _ ↦ n - i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        omega
      · intro i₁ hi₁ i₂ hi₂ h
        simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
        omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        refine ⟨n - j, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        rw [Nat.sub_sub_self (by omega)]
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, hbij, ← Finset.sum_add_distrib]
  rw [Finset.sum_mul]
  change ∑ i ∈ range (n + 1), lhsTerm i = ∑ i ∈ range (n + 1), term i
  rw [hsplit lhsTerm, hsplit term]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    exact (hpair i (by omega)).symm
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    exact (hmid i (by omega) hi.2).symm

/-- Swapped-factor form of the symmetric triangle convolution identity (`main.tex:365`):
$$F_{a,b}(k n + 2 m) \sum_{i=0}^n T(n, i) =
  \sum_{i=0}^n T(n, i) F_{a,b}(k i + m) L_{a,b}(k (n - i) + m).$$ -/
theorem genFib_mul_sum_of_symm' (a b : R) (T : ℕ → ℕ → R) (k m n : ℕ)
    (hT : ∀ i ≤ n, T n (n - i) = T n i) :
    genFib a b (k * n + 2 * m) * (∑ i ∈ range (n + 1), T n i) =
      ∑ i ∈ range (n + 1),
        T n i * genFib a b (k * i + m) * genLucas a b (k * (n - i) + m) := by
  rw [mul_comm, genFib_mul_sum_of_symm a b T k m n hT, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hin, hT i hin]
  ring

/-- **Theorem 5** (Equation (8), `main.tex:275-325`):
For any sequence $r : \mathbb{N} \to R$ with self-convolution
$p(n) = \sum_{i=0}^n r(i) r(n - i)$ and any $k, m, n \in \mathbb{N}$,
$$p(n) F_{a,b}(k n + 2 m) =
  \sum_{i=0}^n r(i) L_{a,b}(k i + m) r(n - i) F_{a,b}(k (n - i) + m).$$ -/
theorem seqConv_mul_genFib (a b : R) (r : ℕ → R) (k m n : ℕ) :
    seqConv r n * genFib a b (k * n + 2 * m) =
      ∑ i ∈ range (n + 1),
        r i * genLucas a b (k * i + m) * r (n - i) * genFib a b (k * (n - i) + m) := by
  have h := genFib_mul_sum_of_symm a b (fun n i ↦ r i * r (n - i)) k m n (by
    intro i hi
    rw [Nat.sub_sub_self hi, mul_comm])
  rw [seqConv_def, h]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-! ### Constant-sequence specialization $r(n) = 1$ (`main.tex:327-334`) -/

/-- Specialization of Theorem 5 to $r(n) = 1$ (`main.tex:329`):
$$(n + 1) F_{a,b}(k n + 2 m) = \sum_{i=0}^n L_{a,b}(k i + m) F_{a,b}(k (n - i) + m).$$ -/
theorem natCast_succ_mul_genFib (a b : R) (k m n : ℕ) :
    ((n : R) + 1) * genFib a b (k * n + 2 * m) =
      ∑ i ∈ range (n + 1), genLucas a b (k * i + m) * genFib a b (k * (n - i) + m) := by
  have h := seqConv_mul_genFib a b (fun _ ↦ (1 : R)) k m n
  simpa using h

/-- Setting $m = n$ in the $r(n) = 1$ specialization (`main.tex:331-334`, corrected from the
typographical $(k + 1) n$ in `main.tex:333` to $(k + 2) n = k n + 2 n$):
$$(n + 1) F_{a,b}((k + 2) n) = \sum_{i=0}^n L_{a,b}(k i + n) F_{a,b}(k (n - i) + n).$$ -/
theorem natCast_succ_mul_genFib_add_two_mul (a b : R) (k n : ℕ) :
    ((n : R) + 1) * genFib a b ((k + 2) * n) =
      ∑ i ∈ range (n + 1), genLucas a b (k * i + n) * genFib a b (k * (n - i) + n) := by
  have h := natCast_succ_mul_genFib a b k n n
  rwa [show k * n + 2 * n = (k + 2) * n by ring] at h

/-- Disproof of the literal typographical exponent $(k + 1) n$ in the unnumbered example at
`main.tex:333`: at $a = 1, b = 1, k = 1, n = 1$,
$(n + 1) F_{1,1}((k + 1) n) = 2 \ne 4 = \sum_{i=0}^1 L_{1,1}(i + 1) F_{1,1}(1 - i + 1)$. -/
theorem not_natCast_succ_mul_genFib_add_one_mul :
    ¬ (∀ (a b : ℤ) (k n : ℕ),
        ((n : ℤ) + 1) * genFib a b ((k + 1) * n) =
          ∑ i ∈ range (n + 1), genLucas a b (k * i + n) * genFib a b (k * (n - i) + n)) := by
  intro h
  have h1 := h 1 1 1 1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, mul_one,
    mul_zero, Nat.sub_self, genFib_one, genLucas_one] at h1
  rw [genFib_two, genLucas_two] at h1
  norm_num at h1

/-! ### Self-convolution of generalized Fibonacci numbers (Equation (9), `main.tex:335-362`) -/

/-- Self-convolution $p(n) = \sum_{i=0}^n F_{a,b}(i) F_{a,b}(n - i)$ of generalized Fibonacci
numbers (`main.tex:341, 349`). -/
def genFibConv (a b : R) (n : ℕ) : R :=
  seqConv (genFib a b) n

/-- Unapplied definitional unfolding for `genFibConv`. -/
theorem genFibConv_def (a b : R) (n : ℕ) :
    genFibConv a b n = ∑ i ∈ range (n + 1), genFib a b i * genFib a b (n - i) := by rfl

/-- Initial value $\sum_{i=0}^0 F(i) F(0 - i) = 0$. -/
@[simp]
theorem genFibConv_zero (a b : R) : genFibConv a b 0 = 0 := by
  simp [genFibConv_def]

/-- Initial value $\sum_{i=0}^1 F(i) F(1 - i) = 0$. -/
@[simp]
theorem genFibConv_one (a b : R) : genFibConv a b 1 = 0 := by
  simp [genFibConv_def, Finset.sum_range_succ]

/-- Value at $n = 2$: $\sum_{i=0}^2 F(i) F(2 - i) = 1$. -/
@[simp]
theorem genFibConv_two (a b : R) : genFibConv a b 2 = 1 := by
  simp [genFibConv_def, Finset.sum_range_succ]

/-- Inhomogeneous two-step recurrence for `genFibConv`:
$$p(n + 2) = a p(n + 1) + b p(n) + F_{a,b}(n + 1).$$ -/
theorem genFibConv_add_two (a b : R) (n : ℕ) :
    genFibConv a b (n + 2) =
      a * genFibConv a b (n + 1) + b * genFibConv a b n + genFib a b (n + 1) := by
  rw [genFibConv_def, Finset.sum_range_succ', genFib_zero, zero_mul, add_zero,
    Finset.sum_range_succ', zero_add, show n + 2 - 1 = n + 1 by omega, genFib_one, one_mul]
  have hsum :
      ∑ i ∈ range (n + 1), genFib a b (i + 1 + 1) * genFib a b (n + 2 - (i + 1 + 1)) =
        a * (∑ i ∈ range (n + 1), genFib a b (i + 1) * genFib a b (n - i)) +
          b * genFibConv a b n := by
    rw [genFibConv_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.add_sub_add_right, genFib_add_two]
    ring
  have hshift :
      genFibConv a b (n + 1) =
        ∑ i ∈ range (n + 1), genFib a b (i + 1) * genFib a b (n - i) := by
    rw [genFibConv_def, Finset.sum_range_succ', genFib_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [Nat.succ_sub_succ]
  rw [hsum, ← hshift]

/-- Shifted-index form of Equation (9) (`main.tex:349`) for all
$n \in \mathbb{N}$:
$$(a^2 + 4 b) \sum_{i=0}^{n+1} F_{a,b}(i) F_{a,b}(n + 1 - i) =
  n F_{a,b}(n + 2) + b (n + 2) F_{a,b}(n).$$ -/
theorem disc_mul_genFibConv_succ (a b : R) (n : ℕ) :
    (a ^ 2 + 4 * b) * genFibConv a b (n + 1) =
      (n : R) * genFib a b (n + 2) + b * ((n : R) + 2) * genFib a b n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [genFibConv_two, genFib_three, genFib_one]
    push_cast
    ring
  | more k ih0 ih1 =>
    have hconv := genFibConv_add_two a b (k + 1)
    have hF1 := genFib_add_two a b k
    have hF2 := genFib_add_two a b (k + 1)
    have hF3 := genFib_add_two a b (k + 2)
    rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega] at hconv hF2 ih1
    rw [show k + 2 + 1 = k + 3 by omega, show k + 2 + 2 = k + 4 by omega] at hF3 ⊢
    push_cast at ih0 ih1 ⊢
    linear_combination (a ^ 2 + 4 * b) * hconv + a * ih1 + b * ih0 -
      ((k : R) + 2) * hF3 - a * hF2 - b * ((k : R) + 2) * hF1

/-- Polynomial-ring form of the generalized Fibonacci self-convolution formula
(Equation (9), `main.tex:348-350`) for all $n \ge 1$:
$$(a^2 + 4 b) \sum_{i=0}^n F_{a,b}(i) F_{a,b}(n - i) =
  (n - 1) F_{a,b}(n + 1) + b (n + 1) F_{a,b}(n - 1).$$ -/
theorem disc_mul_genFibConv_of_pos (a b : R) {n : ℕ} (hn : 1 ≤ n) :
    (a ^ 2 + 4 * b) * genFibConv a b n =
      ((n : R) - 1) * genFib a b (n + 1) + b * ((n : R) + 1) * genFib a b (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := disc_mul_genFibConv_succ a b m
  push_cast
  linear_combination h

/-- Theorem 5 specialized to $r(n) = F_{a,b}(n)$ and $k = 1$ (`main.tex:337`):
$$\left(\sum_{i=0}^n F_{a,b}(i) F_{a,b}(n - i)\right) F_{a,b}(n + 2 m) =
  \sum_{i=0}^n F_{a,b}(i) L_{a,b}(i + m) F_{a,b}(n - i) F_{a,b}(n - i + m).$$ -/
theorem genFibConv_mul_genFib_add_two_mul (a b : R) (m n : ℕ) :
    genFibConv a b n * genFib a b (n + 2 * m) =
      ∑ i ∈ range (n + 1),
        genFib a b i * genLucas a b (i + m) * genFib a b (n - i) * genFib a b (n - i + m) := by
  simpa [genFibConv] using seqConv_mul_genFib a b (genFib a b) 1 m n

/-- Reflected $m = 0, k = 1$ convolution identity (`main.tex:353-362`):
$$\sum_{i=0}^n F_{a,b}(i)^2 L_{a,b}(n - i) F_{a,b}(n - i) =
  F_{a,b}(n) \sum_{i=0}^n F_{a,b}(i) F_{a,b}(n - i).$$ -/
theorem sum_genFib_sq_mul_genLucas_mul_genFib (a b : R) (n : ℕ) :
    (∑ i ∈ range (n + 1), genFib a b i ^ 2 * genLucas a b (n - i) * genFib a b (n - i)) =
      genFib a b n * genFibConv a b n := by
  have h := genFibConv_mul_genFib_add_two_mul a b 0 n
  rw [mul_zero, add_zero, mul_comm] at h
  rw [h, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hin, add_zero, add_zero]
  ring

/-- Polynomial-ring form of the weighted sum identity for general $(a, b)$ at $m = 0, k = 1$
(`main.tex:351-362`) for $n \ge 1$:
$$(a^2 + 4 b) \sum_{i=0}^n F_{a,b}(i)^2 L_{a,b}(n - i) F_{a,b}(n - i) =
  F_{a,b}(n) \left((n - 1) F_{a,b}(n + 1) + b (n + 1) F_{a,b}(n - 1)\right).$$ -/
theorem disc_mul_sum_genFib_sq_mul_genLucas_mul_genFib (a b : R) {n : ℕ} (hn : 1 ≤ n) :
    (a ^ 2 + 4 * b) *
        (∑ i ∈ range (n + 1), genFib a b i ^ 2 * genLucas a b (n - i) * genFib a b (n - i)) =
      genFib a b n *
        (((n : R) - 1) * genFib a b (n + 1) + b * ((n : R) + 1) * genFib a b (n - 1)) := by
  rw [sum_genFib_sq_mul_genLucas_mul_genFib, ← mul_left_comm, disc_mul_genFibConv_of_pos a b hn]

/-- Hoggatt's Fibonacci self-convolution identity at $a = 1, b = 1$ (`main.tex:345, 349`, clearing
the denominator $5$) for $n \ge 1$:
$$5 \sum_{i=0}^n F_i F_{n - i} = (n - 1) F_{n + 1} + (n + 1) F_{n - 1}.$$ -/
theorem five_mul_sum_fib_mul_fib {n : ℕ} (hn : 1 ≤ n) :
    5 * (∑ i ∈ range (n + 1), (Nat.fib i : R) * (Nat.fib (n - i) : R)) =
      ((n : R) - 1) * (Nat.fib (n + 1) : R) + ((n : R) + 1) * (Nat.fib (n - 1) : R) := by
  have h := disc_mul_genFibConv_of_pos (1 : R) 1 hn
  rw [show (1 : R) ^ 2 + 4 * 1 = 5 by ring, genFibConv_def] at h
  simpa using h

/-- Disproof of the literal typographical index $F_{1,1}(n)$ (in place of $F_{1,1}(n + 1)$) in the
unnumbered background display `main.tex:345`: at $n = 2$,
$5 \sum_{i=0}^2 F_i F_{2 - i} = 5 \ne 4 = (2 - 1) F_2 + (2 + 1) F_1$. -/
theorem not_five_mul_sum_fib_mul_fib_typo :
    ¬ (∀ n : ℕ, 1 ≤ n →
        5 * (∑ i ∈ range (n + 1), (Nat.fib i : ℤ) * (Nat.fib (n - i) : ℤ)) =
          ((n : ℤ) - 1) * (Nat.fib n : ℤ) + ((n : ℤ) + 1) * (Nat.fib (n - 1) : ℤ)) := by
  intro h
  have h2 := h 2 (by omega)
  revert h2
  decide

/-- Standard Fibonacci weighted sum identity at $a = 1, b = 1, m = 0, k = 1$ (`main.tex:353`,
clearing the denominator $5$) for $n \ge 1$:
$$5 \sum_{i=0}^n F_i^2 L_{n - i} F_{n - i} =
  F_n \left((n - 1) F_{n + 1} + (n + 1) F_{n - 1}\right).$$ -/
theorem five_mul_sum_fib_sq_mul_lucas_mul_fib {n : ℕ} (hn : 1 ≤ n) :
    5 * (∑ i ∈ range (n + 1),
        (Nat.fib i : R) ^ 2 * (Nat.lucas (n - i) : R) * (Nat.fib (n - i) : R)) =
      (Nat.fib n : R) *
        (((n : R) - 1) * (Nat.fib (n + 1) : R) + ((n : R) + 1) * (Nat.fib (n - 1) : R)) := by
  have h := disc_mul_sum_genFib_sq_mul_genLucas_mul_genFib (1 : R) 1 hn
  rw [show (1 : R) ^ 2 + 4 * 1 = 5 by ring] at h
  simpa using h

/-- Pell weighted sum identity at $a = 2, b = 1, m = 0, k = 1$ (`main.tex:357`, clearing the
denominator $8$) for $n \ge 1$:
$$8 \sum_{i=0}^n P_i^2 Q_{n - i} P_{n - i} =
  P_n \left((n - 1) P_{n + 1} + (n + 1) P_{n - 1}\right).$$ -/
theorem eight_mul_sum_pell_sq_mul_pellLucas_mul_pell {n : ℕ} (hn : 1 ≤ n) :
    8 * (∑ i ∈ range (n + 1),
        (Nat.pell i : R) ^ 2 * (Nat.pellLucas (n - i) : R) * (Nat.pell (n - i) : R)) =
      (Nat.pell n : R) *
        (((n : R) - 1) * (Nat.pell (n + 1) : R) + ((n : R) + 1) * (Nat.pell (n - 1) : R)) := by
  have h := disc_mul_sum_genFib_sq_mul_genLucas_mul_genFib (2 : R) 1 hn
  rw [show (2 : R) ^ 2 + 4 * 1 = 8 by ring] at h
  simpa using h

/-- Jacobsthal weighted sum identity at $a = 1, b = 2, m = 0, k = 1$ (`main.tex:361`, clearing the
denominator $9$) for $n \ge 1$:
$$9 \sum_{i=0}^n J_i^2 j_{n - i} J_{n - i} =
  J_n \left((n - 1) J_{n + 1} + 2 (n + 1) J_{n - 1}\right).$$
Note that `main.tex:361` omits the factor $b = 2$ in the numerator
($(n - 1) F_{1,2}(n + 1) + (n + 1) F_{1,2}(n - 1)$, which fails at $n = 2$ giving
$2 / 3 \ne 1$); this theorem proves the corrected identity with $2 (n + 1) J_{n - 1}$. -/
theorem nine_mul_sum_jacobsthal_sq_mul_jacobsthalLucas_mul_jacobsthal {n : ℕ} (hn : 1 ≤ n) :
    9 * (∑ i ∈ range (n + 1),
        (Nat.jacobsthal i : R) ^ 2 * (Nat.jacobsthalLucas (n - i) : R) *
          (Nat.jacobsthal (n - i) : R)) =
      (Nat.jacobsthal n : R) *
        (((n : R) - 1) * (Nat.jacobsthal (n + 1) : R) +
          2 * ((n : R) + 1) * (Nat.jacobsthal (n - 1) : R)) := by
  have h := disc_mul_sum_genFib_sq_mul_genLucas_mul_genFib (1 : R) 2 hn
  rw [show (1 : R) ^ 2 + 4 * 2 = 9 by ring] at h
  simpa using h

/-! ### Pascal, squared binomial, and Eulerian triangle identities (`main.tex:367-379`) -/

/-- Pascal's triangle identity (`main.tex:369`):
$$2^n F_{a,b}(k n + 2 m) =
  \sum_{i=0}^n \binom{n}{i} F_{a,b}(k i + m) L_{a,b}(k (n - i) + m).$$ -/
theorem two_pow_mul_genFib_eq_sum_choose (a b : R) (k m n : ℕ) :
    (2 : R) ^ n * genFib a b (k * n + 2 * m) =
      ∑ i ∈ range (n + 1),
        (n.choose i : R) * genFib a b (k * i + m) * genLucas a b (k * (n - i) + m) := by
  have h := genFib_mul_sum_of_symm' a b (fun n i ↦ (n.choose i : R)) k m n (by
    intro i hi
    rw [Nat.choose_symm hi])
  have hsum : (∑ i ∈ range (n + 1), (n.choose i : R)) = (2 : R) ^ n := by
    rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  rw [hsum, mul_comm] at h
  exact h

/-- Squared binomial triangle identity (`main.tex:373`):
$$\binom{2 n}{n} F_{a,b}(k n + 2 m) =
  \sum_{i=0}^n \binom{n}{i}^2 F_{a,b}(k i + m) L_{a,b}(k (n - i) + m).$$ -/
theorem centralBinom_mul_genFib_eq_sum_choose_sq (a b : R) (k m n : ℕ) :
    ((2 * n).choose n : R) * genFib a b (k * n + 2 * m) =
      ∑ i ∈ range (n + 1),
        (n.choose i : R) ^ 2 * genFib a b (k * i + m) * genLucas a b (k * (n - i) + m) := by
  have h := genFib_mul_sum_of_symm' a b (fun n i ↦ (n.choose i : R) ^ 2) k m n (by
    intro i hi
    rw [Nat.choose_symm hi])
  have hsum : (∑ i ∈ range (n + 1), (n.choose i : R) ^ 2) = ((2 * n).choose n : R) := by
    norm_cast
    rw [← Nat.sum_range_choose_sq]
  rw [hsum, mul_comm] at h
  exact h

/-- Eulerian numbers of the first kind triangle identity (`main.tex:377`), where
$E_1(n, i) = \left\langle \begin{matrix} n + 1 \\ i \end{matrix} \right\rangle$ is
`Nat.eulerianNumber (n + 1) i`:
$$(n + 1)! F_{a,b}(k n + 2 m) =
  \sum_{i=0}^n E_1(n, i) F_{a,b}(k i + m) L_{a,b}(k (n - i) + m).$$ -/
theorem factorial_succ_mul_genFib_eq_sum_eulerianNumber (a b : R) (k m n : ℕ) :
    ((n + 1).factorial : R) * genFib a b (k * n + 2 * m) =
      ∑ i ∈ range (n + 1),
        ((n + 1).eulerianNumber i : R) * genFib a b (k * i + m) *
          genLucas a b (k * (n - i) + m) := by
  have h := genFib_mul_sum_of_symm' a b (fun n i ↦ ((n + 1).eulerianNumber i : R)) k m n (by
    intro i hi
    have hsym := Nat.eulerianNumber_sub (n := n + 1) (k := i) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hsym
    exact congrArg Nat.cast hsym)
  have hsum : (∑ i ∈ range (n + 1), ((n + 1).eulerianNumber i : R)) = ((n + 1).factorial : R) := by
    have hpoly := Equiv.Perm.eulerianPoly_eq_sum_eulerianNumber (1 : R) 1 (n := n + 1) (by omega)
    rw [Equiv.Perm.eulerianPoly_one_one] at hpoly
    simpa using hpoly.symm
  rw [hsum, mul_comm] at h
  exact h

/-! ### Formal power series factorization $A(X) = B(X) C(X)$ (`main.tex:380-394`) -/

/-- Formal power series $A(X) = \sum_{n=0}^\infty p(n) F_{a,b}(k n + 2 m) X^n$ where
$p(n) = \sum_{i=0}^n r(i) r(n - i)$ (`main.tex:386`). -/
def convGenFibSeries (a b : R) (r : ℕ → R) (k m : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ seqConv r n * genFib a b (k * n + 2 * m)

/-- Unapplied definitional unfolding for `convGenFibSeries`. -/
theorem convGenFibSeries_def (a b : R) (r : ℕ → R) (k m : ℕ) :
    convGenFibSeries a b r k m =
      PowerSeries.mk fun n ↦ seqConv r n * genFib a b (k * n + 2 * m) := by rfl

/-- Coefficient extraction for `convGenFibSeries`. -/
@[simp]
theorem coeff_convGenFibSeries (a b : R) (r : ℕ → R) (k m n : ℕ) :
    PowerSeries.coeff n (convGenFibSeries a b r k m) =
      seqConv r n * genFib a b (k * n + 2 * m) :=
  PowerSeries.coeff_mk n _

/-- Formal power series $B(X) = \sum_{n=0}^\infty r(n) F_{a,b}(k n + m) X^n$ (`main.tex:389`). -/
def weightedGenFibSeries (a b : R) (r : ℕ → R) (k m : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ r n * genFib a b (k * n + m)

/-- Unapplied definitional unfolding for `weightedGenFibSeries`. -/
theorem weightedGenFibSeries_def (a b : R) (r : ℕ → R) (k m : ℕ) :
    weightedGenFibSeries a b r k m =
      PowerSeries.mk fun n ↦ r n * genFib a b (k * n + m) := by rfl

/-- Coefficient extraction for `weightedGenFibSeries`. -/
@[simp]
theorem coeff_weightedGenFibSeries (a b : R) (r : ℕ → R) (k m n : ℕ) :
    PowerSeries.coeff n (weightedGenFibSeries a b r k m) =
      r n * genFib a b (k * n + m) :=
  PowerSeries.coeff_mk n _

/-- Formal power series $C(X) = \sum_{n=0}^\infty r(n) L_{a,b}(k n + m) X^n$ (`main.tex:392`). -/
def weightedGenLucasSeries (a b : R) (r : ℕ → R) (k m : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ r n * genLucas a b (k * n + m)

/-- Unapplied definitional unfolding for `weightedGenLucasSeries`. -/
theorem weightedGenLucasSeries_def (a b : R) (r : ℕ → R) (k m : ℕ) :
    weightedGenLucasSeries a b r k m =
      PowerSeries.mk fun n ↦ r n * genLucas a b (k * n + m) := by rfl

/-- Coefficient extraction for `weightedGenLucasSeries`. -/
@[simp]
theorem coeff_weightedGenLucasSeries (a b : R) (r : ℕ → R) (k m n : ℕ) :
    PowerSeries.coeff n (weightedGenLucasSeries a b r k m) =
      r n * genLucas a b (k * n + m) :=
  PowerSeries.coeff_mk n _

/-- Formal power series functional equation $A(X) = B(X) C(X)$ (`main.tex:382`):
$$\sum_{n=0}^\infty p(n) F_{a,b}(k n + 2 m) X^n =
  \left(\sum_{n=0}^\infty r(n) F_{a,b}(k n + m) X^n\right)
  \left(\sum_{n=0}^\infty r(n) L_{a,b}(k n + m) X^n\right).$$ -/
theorem convGenFibSeries_eq_mul (a b : R) (r : ℕ → R) (k m : ℕ) :
    convGenFibSeries a b r k m =
      weightedGenFibSeries a b r k m * weightedGenLucasSeries a b r k m := by
  ext n
  rw [coeff_convGenFibSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    seqConv_mul_genFib, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_weightedGenFibSeries, coeff_weightedGenLucasSeries, Nat.add_sub_cancel,
    Nat.sub_sub_self hin]
  ring

end CommRing

/-! ### Division forms of the convolution identity over fields (`main.tex:345-362`) -/

section Field

variable {K : Type*} [Field K]

/-- Division form of Equation (9) (`main.tex:349`) over a field $K$ with
$a^2 + 4 b \ne 0$, for $n \ge 1$:
$$\sum_{i=0}^n F_{a,b}(i) F_{a,b}(n - i) =
  \frac{(n - 1) F_{a,b}(n + 1) + b (n + 1) F_{a,b}(n - 1)}{a^2 + 4 b}.$$ -/
theorem genFibConv_eq_div (a b : K) (hdisc : a ^ 2 + 4 * b ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    genFibConv a b n =
      (((n : K) - 1) * genFib a b (n + 1) + b * ((n : K) + 1) * genFib a b (n - 1)) /
        (a ^ 2 + 4 * b) := by
  rw [eq_div_iff hdisc, mul_comm]
  exact disc_mul_genFibConv_of_pos a b hn

/-- Division form of Equation (9) (`main.tex:349`) valid for all
$n \in \mathbb{N}$ (including $n = 0$) using two-sided integer-indexed generalized Fibonacci
numbers `genFibZ` when $b \ne 0$ and $a^2 + 4 b \ne 0$:
$$\sum_{i=0}^n F_{a,b}(i) F_{a,b}(n - i) =
  \frac{(n - 1) F_{a,b}(n + 1) + b (n + 1) F_{a,b}(n - 1)}{a^2 + 4 b}.$$ -/
theorem genFibConv_eq_div_genFibZ (a b : K) (hb : b ≠ 0) (hdisc : a ^ 2 + 4 * b ≠ 0) (n : ℕ) :
    genFibConv a b n =
      (((n : K) - 1) * genFibZ a b ((n : ℤ) + 1) +
        b * ((n : K) + 1) * genFibZ a b ((n : ℤ) - 1)) / (a ^ 2 + 4 * b) := by
  rcases n with _ | m
  · have hrec := genFibZ_add_two a hb (-1)
    rw [show (-1 : ℤ) + 2 = 1 by ring, show (-1 : ℤ) + 1 = 0 by ring,
      genFibZ_one, genFibZ_zero, mul_zero, zero_add] at hrec
    simp only [genFibConv_zero, CharP.cast_eq_zero, zero_sub, zero_add, genFibZ_one]
    rw [eq_div_iff hdisc]
    linear_combination hrec
  · have h1 : ((m + 1 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
    have h2 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
    rw [h1, h2, genFibZ_natCast, genFibZ_natCast]
    exact genFibConv_eq_div a b hdisc (n := m + 1) (by omega)

/-- Division form of the weighted sum identity (`main.tex:353-362`) over a field $K$ with
$a^2 + 4 b \ne 0$, for $n \ge 1$:
$$\sum_{i=0}^n F_{a,b}(i)^2 L_{a,b}(n - i) F_{a,b}(n - i) =
  F_{a,b}(n) \frac{(n - 1) F_{a,b}(n + 1) + b (n + 1) F_{a,b}(n - 1)}{a^2 + 4 b}.$$ -/
theorem sum_genFib_sq_mul_genLucas_mul_genFib_eq_div (a b : K) (hdisc : a ^ 2 + 4 * b ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ range (n + 1), genFib a b i ^ 2 * genLucas a b (n - i) * genFib a b (n - i)) =
      genFib a b n *
        ((((n : K) - 1) * genFib a b (n + 1) + b * ((n : K) + 1) * genFib a b (n - 1)) /
          (a ^ 2 + 4 * b)) := by
  rw [sum_genFib_sq_mul_genLucas_mul_genFib, genFibConv_eq_div a b hdisc hn]

section CharZeroField

variable [CharZero K]

/-- Division form of Hoggatt's Fibonacci self-convolution identity (`main.tex:345, 349`, corrected
index $F_{1,1}(n + 1)$) over a characteristic-zero field $K$ for $n \ge 1$:
$$\sum_{i=0}^n F_{1,1}(i) F_{1,1}(n - i) =
  \frac{1}{5} \left((n - 1) F_{1,1}(n + 1) + (n + 1) F_{1,1}(n - 1)\right).$$ -/
theorem sum_fib_mul_fib_eq_div {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ range (n + 1), (Nat.fib i : K) * (Nat.fib (n - i) : K)) =
      (((n : K) - 1) * (Nat.fib (n + 1) : K) + ((n : K) + 1) * (Nat.fib (n - 1) : K)) / 5 := by
  rw [eq_div_iff (by norm_num), mul_comm]
  exact five_mul_sum_fib_mul_fib hn

/-- Division form of the Fibonacci weighted sum identity (`main.tex:353`) for $n \ge 1$:
$$\sum_{i=0}^n F_{1,1}(i)^2 L_{1,1}(n - i) F_{1,1}(n - i) =
  F_{1,1}(n) \frac{(n - 1) F_{1,1}(n + 1) + (n + 1) F_{1,1}(n - 1)}{5}.$$ -/
theorem sum_fib_sq_mul_lucas_mul_fib_eq_div {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ range (n + 1),
        (Nat.fib i : K) ^ 2 * (Nat.lucas (n - i) : K) * (Nat.fib (n - i) : K)) =
      (Nat.fib n : K) *
        ((((n : K) - 1) * (Nat.fib (n + 1) : K) + ((n : K) + 1) * (Nat.fib (n - 1) : K)) / 5) := by
  have h := sum_genFib_sq_mul_genLucas_mul_genFib_eq_div (1 : K) 1 (by norm_num) hn
  rw [show (1 : K) ^ 2 + 4 * 1 = 5 by ring] at h
  simpa using h

/-- Division form of the Pell weighted sum identity (`main.tex:357`) for $n \ge 1$:
$$\sum_{i=0}^n F_{2,1}(i)^2 L_{2,1}(n - i) F_{2,1}(n - i) =
  F_{2,1}(n) \frac{(n - 1) F_{2,1}(n + 1) + (n + 1) F_{2,1}(n - 1)}{8}.$$ -/
theorem sum_pell_sq_mul_pellLucas_mul_pell_eq_div {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ range (n + 1),
        (Nat.pell i : K) ^ 2 * (Nat.pellLucas (n - i) : K) * (Nat.pell (n - i) : K)) =
      (Nat.pell n : K) *
        ((((n : K) - 1) * (Nat.pell (n + 1) : K) + ((n : K) + 1) * (Nat.pell (n - 1) : K)) /
          8) := by
  have h := sum_genFib_sq_mul_genLucas_mul_genFib_eq_div (2 : K) 1 (by norm_num) hn
  rw [show (2 : K) ^ 2 + 4 * 1 = 8 by ring] at h
  simpa using h

/-- Division form of the Jacobsthal weighted sum identity (`main.tex:361`) for $n \ge 1$:
$$\sum_{i=0}^n F_{1,2}(i)^2 L_{1,2}(n - i) F_{1,2}(n - i) =
  F_{1,2}(n) \frac{(n - 1) F_{1,2}(n + 1) + 2 (n + 1) F_{1,2}(n - 1)}{9}.$$
Note that `main.tex:361` omits the factor $b = 2$ in the numerator
($(n - 1) F_{1,2}(n + 1) + (n + 1) F_{1,2}(n - 1)$, which fails at $n = 2$ giving
$2 / 3 \ne 1$); this theorem proves the corrected identity with $2 (n + 1) F_{1,2}(n - 1)$. -/
theorem sum_jacobsthal_sq_mul_jacobsthalLucas_mul_jacobsthal_eq_div {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ range (n + 1),
        (Nat.jacobsthal i : K) ^ 2 * (Nat.jacobsthalLucas (n - i) : K) *
          (Nat.jacobsthal (n - i) : K)) =
      (Nat.jacobsthal n : K) *
        ((((n : K) - 1) * (Nat.jacobsthal (n + 1) : K) +
          2 * ((n : K) + 1) * (Nat.jacobsthal (n - 1) : K)) / 9) := by
  have h := sum_genFib_sq_mul_genLucas_mul_genFib_eq_div (1 : K) 2 (by norm_num) hn
  rw [show (1 : K) ^ 2 + 4 * 2 = 9 by ring] at h
  simpa using h

end CharZeroField

end Field

end Papers.arxiv_2406_02937
