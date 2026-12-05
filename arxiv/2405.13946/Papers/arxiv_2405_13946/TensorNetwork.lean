module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jin Lee, Sofía González-García,
Zheng Zhang, Haewon Jeong, "Coded Computing Meets Quantum Circuit Simulation:
Coded Parallel Tensor Network Contraction Algorithm", arXiv:2405.13946 (v1),
https://arxiv.org/abs/2405.13946v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2405_13946/README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring

/-!
# Tensor Networks, Index Slicing, and Factored Parallel Contraction

This module formalizes the hypergraph tensor network contraction model, multi-edge index
slicing space, radix prefix products, factored non-adjacent sliced networks, encoded worker
networks, and per-worker computational complexity invariance from Sections II and III of
Jin Lee, Sofía González-García, Zheng Zhang, and Haewon Jeong (`arXiv:2405.13946v1`).

## Main declarations

* `Papers.arxiv_2405_13946.SliceIndex` and `Papers.arxiv_2405_13946.numSlices`: the Cartesian
  product space $\prod_{i=1}^n \{0, \dots, L_i - 1\}$ of multi-edge slice tuples
  $s = (s_1, \dots, s_n)$ and its cardinality $N = \prod_{i=1}^n L_i$.
* `Papers.arxiv_2405_13946.prefixProd`: the prefix product $\prod_{k < i} L_k$ used in
  mixed-radix exponent indexing for the 2-node code, with mixed-radix injectivity
  (`prefixProd_radix_inj`).
* `Papers.arxiv_2405_13946.TensorNetworkTopology`: general hypergraph representation $G(V, E)$
  of a tensor network with open edges, closed edges, index dimensions, node incidence sets,
  edge multiplicities ($m$-node indices, 2-node edges, and hyperedges), edge adjacency,
  topology slicing (`sliceTopology`), contraction cost (`contractionCost`), and full
  contraction (`TensorNetworkTopology.contract`).
* `Papers.arxiv_2405_13946.FactoredSlicedNetwork`: general tensor network factored along $n$
  pairwise non-adjacent sliced edges, with individual slice contractions (`sliceContraction`),
  total contraction (`finalContraction`), and equivalence with unsliced contraction
  (`finalContraction_eq_unsliced`).
* `Papers.arxiv_2405_13946.EncodedWorkerNetwork`: worker-level encoded tensor network with
  local contraction (`workerContraction`) and uncoded slice specialization
  (`toWorkerNetwork_workerContraction`).

## Source correspondence

* Section II-A (`new_background.tex` lines 7–11): `TensorNetworkTopology`,
  `TensorNetworkTopology.incidentNodes`, `TensorNetworkTopology.edgeMultiplicity`,
  `TensorNetworkTopology.IsTwoNodeEdge`, `TensorNetworkTopology.IsHyperedge`,
  `TensorNetworkTopology.contract`.
* Section II-B (`new_background.tex` lines 43–63): `TensorNetworkTopology.AreAdjacent`,
  `TensorNetworkTopology.AreNonAdjacent`, `TensorNetworkTopology.sliceTopology`.
* Section III (`new_system_problem.tex` lines 11–29):
  `SliceIndex`, `numSlices`, `TensorNetworkTopology.contractionCost`,
  `FactoredSlicedNetwork`, `EncodedWorkerNetwork`.
* Appendix A (`appendix.tex` lines 4–72): `prefixProd`, `sum_pred_mul_prefixProd`,
  `prefixProd_radix_inj`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_13946

public section

/-! ### Multi-edge slice index space and mixed-radix prefix products -/

/-- A multi-edge slice tuple $s = (s_1, \dots, s_n)$ assigning a slice coordinate
$s_i \in \{0, \dots, L_i - 1\}$ to each of $n$ sliced edges with dimensions $L_i$. -/
abbrev SliceIndex {n : ℕ} (L : Fin n → ℕ) : Type :=
  ∀ i : Fin n, Fin (L i)

/-- The total number of sliced tensor networks $N = \prod_{i=1}^n L_i$ produced by slicing
$n$ edges with index dimensions $L_1, \dots, L_n$. -/
def numSlices {n : ℕ} (L : Fin n → ℕ) : ℕ :=
  ∏ i : Fin n, L i

/-- Definitional expansion of `numSlices`. -/
theorem numSlices_def {n : ℕ} (L : Fin n → ℕ) :
    numSlices L = ∏ i : Fin n, L i := by
  rw [numSlices]

/-- The cardinality of the multi-edge slice index space `SliceIndex L` equals
`numSlices L` ($N = \prod_{i=1}^n L_i$). -/
theorem card_sliceIndex {n : ℕ} (L : Fin n → ℕ) :
    Fintype.card (SliceIndex L) = numSlices L := by
  simp [SliceIndex, numSlices]

/-- When all $n$ sliced edges have uniform dimension $l$, the total number of slices is $l^n$. -/
@[simp]
theorem numSlices_const (n l : ℕ) :
    numSlices (fun _ : Fin n ↦ l) = l ^ n := by
  simp [numSlices]

/-- Prefix product $\prod_{k < i} L_k$ of the dimensions of sliced edges strictly before index
`i : Fin n` (with empty product `1` at `i = 0`). -/
def prefixProd {n : ℕ} (L : Fin n → ℕ) (i : Fin n) : ℕ :=
  ∏ k : Fin i.1, L ⟨k.1, Nat.lt_trans k.2 i.2⟩

/-- Definitional expansion of `prefixProd`. -/
theorem prefixProd_def {n : ℕ} (L : Fin n → ℕ) (i : Fin n) :
    prefixProd L i = ∏ k : Fin i.1, L ⟨k.1, Nat.lt_trans k.2 i.2⟩ := by
  rw [prefixProd]

/-- At `i = 0`, the prefix product equals `1`. -/
@[simp]
theorem prefixProd_zero {n : ℕ} [NeZero n] (L : Fin n → ℕ) :
    prefixProd L 0 = 1 := by
  simp [prefixProd]

private theorem prefixProd_cast {n : ℕ} (L : Fin n → ℕ) {a b : ℕ} (ha : a < n) (hb : b < n)
    (hab : a = b) : prefixProd L ⟨a, ha⟩ = prefixProd L ⟨b, hb⟩ := by
  subst hab
  rfl

private theorem prefixProd_eq_prod_prefix {n : ℕ} (L : Fin n → ℕ) (m : ℕ) (hm : m < n)
    (hmle : m ≤ n) :
    prefixProd L ⟨m, hm⟩ = ∏ k : Fin m, L ⟨k.1, lt_of_lt_of_le k.2 hmle⟩ := by
  rw [prefixProd_def]

/-- Step relation for `prefixProd` from index `⟨j, hj⟩` to `⟨j + 1, hjp1⟩`. -/
theorem prefixProd_succ {n : ℕ} (L : Fin n → ℕ) (j : ℕ) (hj : j < n) (hjp1 : j + 1 < n) :
    prefixProd L ⟨j + 1, hjp1⟩ = L ⟨j, hj⟩ * prefixProd L ⟨j, hj⟩ := by
  rw [prefixProd, prefixProd, Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc]
  rw [mul_comm]
  rfl

/-- Product of `L i` and `prefixProd L i` at the last coordinate `i = ⟨n - 1, _⟩` equals
`numSlices L` whenever `0 < n`. -/
theorem mul_prefixProd_last {n : ℕ} (hn : 0 < n) (L : Fin n → ℕ) :
    L ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ * prefixProd L ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ =
      numSlices L := by
  have h1 : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  rw [prefixProd_def, numSlices_def]
  have heq : ∏ i : Fin n, L i = ∏ i : Fin ((n - 1) + 1), L (Fin.cast h1.symm i) :=
    Fintype.prod_equiv (Fin.castOrderIso h1).toEquiv _ _ fun _ ↦ rfl
  rw [heq, Fin.prod_univ_castSucc, mul_comm]
  rfl

/-- If every dimension `L i` is positive, then every `prefixProd L i` is positive. -/
theorem prefixProd_pos {n : ℕ} {L : Fin n → ℕ} (hL : ∀ i, 0 < L i) (i : Fin n) :
    0 < prefixProd L i := by
  rw [prefixProd_def]
  exact Finset.prod_pos fun k _ ↦ hL _

/-- Telescoping identity for mixed-radix digits $(L_i - 1) \cdot \prod_{k < i} L_k$:
summing over all $i \in \mathrm{Fin}(n)$ yields $\left(\prod_{i=1}^n L_i\right) - 1$ whenever all
$L_i \ge 1$. -/
theorem sum_pred_mul_prefixProd {n : ℕ} {L : Fin n → ℕ} (hL : ∀ i, 0 < L i) :
    (∑ i : Fin n, (L i - 1) * prefixProd L i) = numSlices L - 1 := by
  have haux : ∀ m : ℕ, (hm : m ≤ n) →
      (∑ k : Fin m, (L ⟨k.1, lt_of_lt_of_le k.2 hm⟩ - 1) *
        prefixProd L ⟨k.1, lt_of_lt_of_le k.2 hm⟩) + 1 =
      ∏ k : Fin m, L ⟨k.1, lt_of_lt_of_le k.2 hm⟩ := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
      have hmle : m ≤ n := Nat.le_of_succ_le hm
      have ih' := ih hmle
      have hmlt : m < n := hm
      have hpos : 0 < L ⟨m, hmlt⟩ := hL ⟨m, hmlt⟩
      have hpp : prefixProd L ⟨m, hmlt⟩ =
          ∏ k : Fin m, L ⟨k.1, lt_of_lt_of_le k.2 hmle⟩ :=
        prefixProd_eq_prod_prefix L m hmlt hmle
      have hsum :
          (∑ k : Fin m,
              (L ⟨(Fin.castSucc k).1, lt_of_lt_of_le (Fin.castSucc k).2 hm⟩ - 1) *
                prefixProd L ⟨(Fin.castSucc k).1, lt_of_lt_of_le (Fin.castSucc k).2 hm⟩) =
          ∑ k : Fin m, (L ⟨k.1, lt_of_lt_of_le k.2 hmle⟩ - 1) *
            prefixProd L ⟨k.1, lt_of_lt_of_le k.2 hmle⟩ := rfl
      have hlast : (Fin.last m).1 = m := rfl
      have hterm : (L ⟨m, hmlt⟩ - 1) * prefixProd L ⟨m, hmlt⟩ +
          (∏ k : Fin m, L ⟨k.1, lt_of_lt_of_le k.2 hmle⟩) =
          (∏ k : Fin m, L ⟨k.1, lt_of_lt_of_le k.2 hmle⟩) * L ⟨m, hmlt⟩ := by
        rw [← hpp, Nat.sub_mul, one_mul, Nat.sub_add_cancel
          (Nat.le_mul_of_pos_left _ hpos), mul_comm]
      calc
        ((∑ k : Fin m,
              (L ⟨(Fin.castSucc k).1, lt_of_lt_of_le (Fin.castSucc k).2 hm⟩ - 1) *
                prefixProd L ⟨(Fin.castSucc k).1, lt_of_lt_of_le (Fin.castSucc k).2 hm⟩) +
          (L ⟨(Fin.last m).1, lt_of_lt_of_le (Fin.last m).2 hm⟩ - 1) *
            prefixProd L ⟨(Fin.last m).1, lt_of_lt_of_le (Fin.last m).2 hm⟩) + 1
          = (L ⟨m, hmlt⟩ - 1) * prefixProd L ⟨m, hmlt⟩ +
              ((∑ k : Fin m, (L ⟨k.1, lt_of_lt_of_le k.2 hmle⟩ - 1) *
                prefixProd L ⟨k.1, lt_of_lt_of_le k.2 hmle⟩) + 1) := by
            rw [hsum]; simp only [hlast]; omega
        _ = (L ⟨m, hmlt⟩ - 1) * prefixProd L ⟨m, hmlt⟩ +
              (∏ k : Fin m, L ⟨k.1, lt_of_lt_of_le k.2 hmle⟩) := by rw [ih']
        _ = (∏ k : Fin m, L ⟨k.1, lt_of_lt_of_le k.2 hmle⟩) * L ⟨m, hmlt⟩ := hterm
        _ = (∏ i : Fin m, L ⟨(Fin.castSucc i).1, lt_of_lt_of_le (Fin.castSucc i).2 hm⟩) *
              L ⟨(Fin.last m).1, lt_of_lt_of_le (Fin.last m).2 hm⟩ := rfl
  have h0 := haux n (le_refl n)
  rw [numSlices_def]
  have h0' : (∑ i : Fin n, (L i - 1) * prefixProd L i) + 1 = ∏ i : Fin n, L i := by
    simpa using h0
  exact Nat.eq_sub_of_add_eq h0'

/-- Mixed-radix representation upper bound: any tuple $s \in \mathrm{SliceIndex}(L)$ satisfies
$\sum_{i=1}^n s_i \prod_{k < i} L_k < \prod_{i=1}^n L_i$ whenever all $L_i > 0$. -/
theorem sum_radix_lt_numSlices {n : ℕ} {L : Fin n → ℕ} (hL : ∀ i, 0 < L i)
    (s : SliceIndex L) :
    (∑ i : Fin n, (s i).1 * prefixProd L i) < numSlices L := by
  have hle : ∑ i : Fin n, (s i).1 * prefixProd L i ≤ ∑ i : Fin n, (L i - 1) * prefixProd L i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (s i).2)
  rw [sum_pred_mul_prefixProd hL] at hle
  have hpos : 0 < numSlices L := Finset.prod_pos fun i _ ↦ hL i
  exact Nat.lt_of_le_of_lt hle (Nat.pred_lt (Nat.ne_of_gt hpos))

private theorem partial_radix_lt {n : ℕ} (L : Fin n → ℕ) (s : SliceIndex L)
    (r : ℕ) (hr : r ≤ n) :
    (∑ k : Fin r, (s ⟨k.1, lt_of_lt_of_le k.2 hr⟩).1 *
      prefixProd L ⟨k.1, lt_of_lt_of_le k.2 hr⟩) <
    ∏ k : Fin r, L ⟨k.1, lt_of_lt_of_le k.2 hr⟩ := by
  have hstep :
      (∑ k : Fin r, (s ⟨k.1, lt_of_lt_of_le k.2 hr⟩).1 *
        prefixProd L ⟨k.1, lt_of_lt_of_le k.2 hr⟩) + 1 ≤
      ∏ k : Fin r, L ⟨k.1, lt_of_lt_of_le k.2 hr⟩ := by
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
      have hrle : r ≤ n := Nat.le_of_succ_le hr
      have ihr' := ihr hrle
      have hrlt : r < n := hr
      have hpp : prefixProd L ⟨r, hrlt⟩ = ∏ k : Fin r, L ⟨k.1, lt_of_lt_of_le k.2 hrle⟩ :=
        prefixProd_eq_prod_prefix L r hrlt hrle
      have hsum :
          (∑ k : Fin r,
              (s ⟨(Fin.castSucc k).1, lt_of_lt_of_le (Fin.castSucc k).2 hr⟩).1 *
                prefixProd L ⟨(Fin.castSucc k).1, lt_of_lt_of_le (Fin.castSucc k).2 hr⟩) =
          ∑ k : Fin r, (s ⟨k.1, lt_of_lt_of_le k.2 hrle⟩).1 *
            prefixProd L ⟨k.1, lt_of_lt_of_le k.2 hrle⟩ := rfl
      have hterm_eq :
          (s ⟨(Fin.last r).1, lt_of_lt_of_le (Fin.last r).2 hr⟩).1 *
            prefixProd L ⟨(Fin.last r).1, lt_of_lt_of_le (Fin.last r).2 hr⟩ =
          (s ⟨r, hrlt⟩).1 * prefixProd L ⟨r, hrlt⟩ := by
        simp
      have hsle : (s ⟨r, hrlt⟩).1 + 1 ≤ L ⟨r, hrlt⟩ := (s ⟨r, hrlt⟩).2
      calc
        ((∑ k : Fin r,
              (s ⟨(Fin.castSucc k).1, lt_of_lt_of_le (Fin.castSucc k).2 hr⟩).1 *
                prefixProd L ⟨(Fin.castSucc k).1, lt_of_lt_of_le (Fin.castSucc k).2 hr⟩) +
            (s ⟨(Fin.last r).1, lt_of_lt_of_le (Fin.last r).2 hr⟩).1 *
              prefixProd L ⟨(Fin.last r).1, lt_of_lt_of_le (Fin.last r).2 hr⟩) + 1
          = ((∑ k : Fin r, (s ⟨k.1, lt_of_lt_of_le k.2 hrle⟩).1 *
                prefixProd L ⟨k.1, lt_of_lt_of_le k.2 hrle⟩) + 1) +
              (s ⟨r, hrlt⟩).1 * prefixProd L ⟨r, hrlt⟩ := by
            rw [hsum, hterm_eq]; omega
        _ ≤ prefixProd L ⟨r, hrlt⟩ + (s ⟨r, hrlt⟩).1 * prefixProd L ⟨r, hrlt⟩ := by
            rw [hpp]; exact Nat.add_le_add_right ihr' _
        _ = ((s ⟨r, hrlt⟩).1 + 1) * prefixProd L ⟨r, hrlt⟩ := by ring
        _ ≤ L ⟨r, hrlt⟩ * prefixProd L ⟨r, hrlt⟩ := Nat.mul_le_mul_right _ hsle
        _ = (∏ i : Fin r, L ⟨(Fin.castSucc i).1, lt_of_lt_of_le (Fin.castSucc i).2 hr⟩) *
              L ⟨(Fin.last r).1, lt_of_lt_of_le (Fin.last r).2 hr⟩ := by
            rw [hpp, mul_comm]; rfl
  exact Nat.lt_of_succ_le hstep

/-- Injectivity of the mixed-radix map $s \mapsto \sum_{i=1}^n s_i \prod_{k < i} L_k$ on
`SliceIndex L`. -/
theorem prefixProd_radix_inj {n : ℕ} (L : Fin n → ℕ) :
    Function.Injective (fun s : SliceIndex L ↦ ∑ i : Fin n, (s i).1 * prefixProd L i) := by
  have haux : ∀ m : ℕ, (hm : m ≤ n) →
      ∀ s₁ s₂ : SliceIndex L,
        (∑ k : Fin m, (s₁ ⟨k.1, lt_of_lt_of_le k.2 hm⟩).1 *
          prefixProd L ⟨k.1, lt_of_lt_of_le k.2 hm⟩) =
        (∑ k : Fin m, (s₂ ⟨k.1, lt_of_lt_of_le k.2 hm⟩).1 *
          prefixProd L ⟨k.1, lt_of_lt_of_le k.2 hm⟩) →
        ∀ k : Fin m, s₁ ⟨k.1, lt_of_lt_of_le k.2 hm⟩ = s₂ ⟨k.1, lt_of_lt_of_le k.2 hm⟩ := by
    intro m hm s₁ s₂ heq
    induction m with
    | zero => intro k; exact Fin.elim0 k
    | succ m ih =>
      have hmle : m ≤ n := Nat.le_of_succ_le hm
      have hmlt : m < n := hm
      have hLsub : ∀ k : Fin m, 0 < L ⟨k.1, lt_of_lt_of_le k.2 hmle⟩ := fun k ↦
        (s₁ ⟨k.1, lt_of_lt_of_le k.2 hmle⟩).pos
      let P : ℕ := ∏ k : Fin m, L ⟨k.1, lt_of_lt_of_le k.2 hmle⟩
      have hPpos : 0 < P := Finset.prod_pos fun k _ ↦ hLsub k
      have hpp : prefixProd L ⟨m, hmlt⟩ = P := prefixProd_eq_prod_prefix L m hmlt hmle
      have hsub1 : (∑ k : Fin m, (s₁ ⟨k.1, lt_of_lt_of_le k.2 hmle⟩).1 *
          prefixProd L ⟨k.1, lt_of_lt_of_le k.2 hmle⟩) < P :=
        partial_radix_lt L s₁ m hmle
      have hsub2 : (∑ k : Fin m, (s₂ ⟨k.1, lt_of_lt_of_le k.2 hmle⟩).1 *
          prefixProd L ⟨k.1, lt_of_lt_of_le k.2 hmle⟩) < P :=
        partial_radix_lt L s₂ m hmle
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at heq
      have heq' :
          (∑ k : Fin m, (s₁ ⟨k.1, lt_of_lt_of_le k.2 hmle⟩).1 *
              prefixProd L ⟨k.1, lt_of_lt_of_le k.2 hmle⟩) +
            (s₁ ⟨m, hmlt⟩).1 * P =
          (∑ k : Fin m, (s₂ ⟨k.1, lt_of_lt_of_le k.2 hmle⟩).1 *
              prefixProd L ⟨k.1, lt_of_lt_of_le k.2 hmle⟩) +
            (s₂ ⟨m, hmlt⟩).1 * P := by
        simpa [hpp] using heq
      have hlast : (s₁ ⟨m, hmlt⟩).1 = (s₂ ⟨m, hmlt⟩).1 := by
        have hdiv := congrArg (· / P) heq'
        rwa [Nat.add_mul_div_right _ _ hPpos, Nat.add_mul_div_right _ _ hPpos,
          Nat.div_eq_of_lt hsub1, Nat.div_eq_of_lt hsub2, zero_add, zero_add] at hdiv
      have hprefix :
          (∑ k : Fin m, (s₁ ⟨k.1, lt_of_lt_of_le k.2 hmle⟩).1 *
            prefixProd L ⟨k.1, lt_of_lt_of_le k.2 hmle⟩) =
          (∑ k : Fin m, (s₂ ⟨k.1, lt_of_lt_of_le k.2 hmle⟩).1 *
            prefixProd L ⟨k.1, lt_of_lt_of_le k.2 hmle⟩) := by
        rw [hlast] at heq'
        exact Nat.add_right_cancel heq'
      intro k
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ k.2) with hklt | hk_eq
      · exact ih hmle hprefix ⟨k.1, hklt⟩
      · have hfin : (⟨k.1, lt_of_lt_of_le k.2 hm⟩ : Fin n) = ⟨m, hmlt⟩ := Fin.ext hk_eq
        rw [hfin]
        exact Fin.ext hlast
  intro s₁ s₂ heq
  have heq' :
      (∑ k : Fin n, (s₁ ⟨k.1, lt_of_lt_of_le k.2 (le_refl n)⟩).1 *
        prefixProd L ⟨k.1, lt_of_lt_of_le k.2 (le_refl n)⟩) =
      (∑ k : Fin n, (s₂ ⟨k.1, lt_of_lt_of_le k.2 (le_refl n)⟩).1 *
        prefixProd L ⟨k.1, lt_of_lt_of_le k.2 (le_refl n)⟩) := by
    simpa using heq
  ext i
  exact congrArg Fin.val (haux n (le_refl n) s₁ s₂ heq' i)

/-! ### General tensor network hypergraph topology and contraction -/

/-- Hypergraph topology $G(V, E)$ of a tensor network with node set `V`, open edges `EOpen`,
and closed (contracted) edges `EClosed`. Each edge has an index dimension and each node is
incident to a finite set of open and closed edges. -/
@[ext]
structure TensorNetworkTopology (V EOpen EClosed : Type*) where
  /-- Index dimension of each open edge. -/
  openDim : EOpen → ℕ
  /-- Index dimension of each closed edge. -/
  closedDim : EClosed → ℕ
  /-- Finite set of open edges incident to a node. -/
  incOpen : V → Finset EOpen
  /-- Finite set of closed edges incident to a node. -/
  incClosed : V → Finset EClosed

namespace TensorNetworkTopology

variable {V EOpen EClosed : Type*}

section Incidence

variable [Fintype V] [DecidableEq EClosed]

/-- The finite set of tensor nodes incident to a closed edge `e`. -/
def incidentNodes (G : TensorNetworkTopology V EOpen EClosed) (e : EClosed) : Finset V :=
  Finset.univ.filter (fun v ↦ e ∈ G.incClosed v)

/-- Definitional expansion of `incidentNodes`. -/
theorem incidentNodes_def (G : TensorNetworkTopology V EOpen EClosed) (e : EClosed) :
    G.incidentNodes e = Finset.univ.filter (fun v ↦ e ∈ G.incClosed v) := by
  rw [incidentNodes]

@[simp, grind =]
theorem mem_incidentNodes (G : TensorNetworkTopology V EOpen EClosed) (e : EClosed) (v : V) :
    v ∈ G.incidentNodes e ↔ e ∈ G.incClosed v := by
  simp [incidentNodes]

/-- The number of nodes sharing a closed edge `e` (called an $m$-node index when equal to $m$). -/
def edgeMultiplicity (G : TensorNetworkTopology V EOpen EClosed) (e : EClosed) : ℕ :=
  (G.incidentNodes e).card

/-- Definitional expansion of `edgeMultiplicity`. -/
theorem edgeMultiplicity_def (G : TensorNetworkTopology V EOpen EClosed) (e : EClosed) :
    G.edgeMultiplicity e = (G.incidentNodes e).card := by
  rw [edgeMultiplicity]

/-- A closed edge `e` is a conventional 2-node edge if it is shared by exactly 2 nodes. -/
def IsTwoNodeEdge (G : TensorNetworkTopology V EOpen EClosed) (e : EClosed) : Prop :=
  G.edgeMultiplicity e = 2

/-- Definitional expansion of `IsTwoNodeEdge`. -/
theorem isTwoNodeEdge_def (G : TensorNetworkTopology V EOpen EClosed) (e : EClosed) :
    G.IsTwoNodeEdge e = (G.edgeMultiplicity e = 2) := by
  rw [IsTwoNodeEdge]

@[simp, grind =]
theorem isTwoNodeEdge_iff (G : TensorNetworkTopology V EOpen EClosed) (e : EClosed) :
    G.IsTwoNodeEdge e ↔ G.edgeMultiplicity e = 2 := by
  rw [IsTwoNodeEdge]

/-- A closed edge `e` is a hyperedge if it connects strictly more than 2 nodes. -/
def IsHyperedge (G : TensorNetworkTopology V EOpen EClosed) (e : EClosed) : Prop :=
  2 < G.edgeMultiplicity e

/-- Definitional expansion of `IsHyperedge`. -/
theorem isHyperedge_def (G : TensorNetworkTopology V EOpen EClosed) (e : EClosed) :
    G.IsHyperedge e = (2 < G.edgeMultiplicity e) := by
  rw [IsHyperedge]

@[simp, grind =]
theorem isHyperedge_iff (G : TensorNetworkTopology V EOpen EClosed) (e : EClosed) :
    G.IsHyperedge e ↔ 2 < G.edgeMultiplicity e := by
  rw [IsHyperedge]

end Incidence

section Adjacency

/-- Two closed edges `e₁` and `e₂` are adjacent if they are incident to a common tensor node. -/
def AreAdjacent (G : TensorNetworkTopology V EOpen EClosed) (e₁ e₂ : EClosed) : Prop :=
  ∃ v : V, e₁ ∈ G.incClosed v ∧ e₂ ∈ G.incClosed v

/-- Definitional expansion of `AreAdjacent`. -/
theorem areAdjacent_def (G : TensorNetworkTopology V EOpen EClosed) (e₁ e₂ : EClosed) :
    G.AreAdjacent e₁ e₂ = (∃ v : V, e₁ ∈ G.incClosed v ∧ e₂ ∈ G.incClosed v) := by
  rw [AreAdjacent]

/-- Two closed edges `e₁` and `e₂` are non-adjacent if no tensor node is incident to both. -/
def AreNonAdjacent (G : TensorNetworkTopology V EOpen EClosed) (e₁ e₂ : EClosed) : Prop :=
  ∀ v : V, ¬(e₁ ∈ G.incClosed v ∧ e₂ ∈ G.incClosed v)

/-- Definitional expansion of `AreNonAdjacent`. -/
theorem areNonAdjacent_def (G : TensorNetworkTopology V EOpen EClosed) (e₁ e₂ : EClosed) :
    G.AreNonAdjacent e₁ e₂ = (∀ v : V, ¬(e₁ ∈ G.incClosed v ∧ e₂ ∈ G.incClosed v)) := by
  rw [AreNonAdjacent]

/-- Non-adjacency of closed edges is the logical negation of adjacency. -/
@[simp, grind =]
theorem areNonAdjacent_iff_not_areAdjacent
    (G : TensorNetworkTopology V EOpen EClosed) (e₁ e₂ : EClosed) :
    G.AreNonAdjacent e₁ e₂ ↔ ¬G.AreAdjacent e₁ e₂ := by
  simp [AreNonAdjacent, AreAdjacent]

/-- Edge adjacency is symmetric. -/
theorem AreAdjacent.symm {G : TensorNetworkTopology V EOpen EClosed} {e₁ e₂ : EClosed}
    (h : G.AreAdjacent e₁ e₂) : G.AreAdjacent e₂ e₁ := by
  rw [areAdjacent_def] at h ⊢
  rcases h with ⟨v, h₁, h₂⟩
  exact ⟨v, h₂, h₁⟩

/-- Edge adjacency is commutative. -/
theorem areAdjacent_comm (G : TensorNetworkTopology V EOpen EClosed) (e₁ e₂ : EClosed) :
    G.AreAdjacent e₁ e₂ ↔ G.AreAdjacent e₂ e₁ :=
  ⟨AreAdjacent.symm, AreAdjacent.symm⟩

/-- Edge non-adjacency is symmetric. -/
theorem AreNonAdjacent.symm {G : TensorNetworkTopology V EOpen EClosed} {e₁ e₂ : EClosed}
    (h : G.AreNonAdjacent e₁ e₂) : G.AreNonAdjacent e₂ e₁ := by
  rw [areNonAdjacent_def] at h ⊢
  intro v ⟨h₂, h₁⟩
  exact h v ⟨h₁, h₂⟩

/-- Edge non-adjacency is commutative. -/
theorem areNonAdjacent_comm (G : TensorNetworkTopology V EOpen EClosed) (e₁ e₂ : EClosed) :
    G.AreNonAdjacent e₁ e₂ ↔ G.AreNonAdjacent e₂ e₁ :=
  ⟨AreNonAdjacent.symm, AreNonAdjacent.symm⟩

end Adjacency

section Contraction

/-- Global index assignment to all open edges of a tensor network. -/
abbrev OpenAssignment (G : TensorNetworkTopology V EOpen EClosed) : Type _ :=
  ∀ e : EOpen, Fin (G.openDim e)

/-- Global index assignment to all closed edges of a tensor network. -/
abbrev ClosedAssignment (G : TensorNetworkTopology V EOpen EClosed) : Type _ :=
  ∀ e : EClosed, Fin (G.closedDim e)

/-- Local open-edge index assignment for the open edges incident to node `v`. -/
abbrev LocalOpenIdx (G : TensorNetworkTopology V EOpen EClosed) (v : V) : Type _ :=
  ∀ e : G.incOpen v, Fin (G.openDim e.1)

/-- Local closed-edge index assignment for the closed edges incident to node `v`. -/
abbrev LocalClosedIdx (G : TensorNetworkTopology V EOpen EClosed) (v : V) : Type _ :=
  ∀ e : G.incClosed v, Fin (G.closedDim e.1)

/-- Restriction of a global open-edge assignment `ω` to the open edges incident to node `v`. -/
@[expose] def restrictOpen (G : TensorNetworkTopology V EOpen EClosed) (v : V)
    (ω : G.OpenAssignment) : G.LocalOpenIdx v :=
  fun e ↦ ω e.1

/-- Definitional expansion of `restrictOpen`. -/
theorem restrictOpen_def (G : TensorNetworkTopology V EOpen EClosed) (v : V)
    (ω : G.OpenAssignment) :
    G.restrictOpen v ω = fun e : G.incOpen v ↦ ω e.1 :=
  rfl

@[simp, grind =]
theorem restrictOpen_apply (G : TensorNetworkTopology V EOpen EClosed) (v : V)
    (ω : G.OpenAssignment) (e : G.incOpen v) :
    G.restrictOpen v ω e = ω e.1 :=
  rfl

/-- Restriction of a global closed-edge assignment `γ` to the closed edges incident to node `v`. -/
@[expose] def restrictClosed (G : TensorNetworkTopology V EOpen EClosed) (v : V)
    (γ : G.ClosedAssignment) : G.LocalClosedIdx v :=
  fun e ↦ γ e.1

/-- Definitional expansion of `restrictClosed`. -/
theorem restrictClosed_def (G : TensorNetworkTopology V EOpen EClosed) (v : V)
    (γ : G.ClosedAssignment) :
    G.restrictClosed v γ = fun e : G.incClosed v ↦ γ e.1 :=
  rfl

@[simp, grind =]
theorem restrictClosed_apply (G : TensorNetworkTopology V EOpen EClosed) (v : V)
    (γ : G.ClosedAssignment) (e : G.incClosed v) :
    G.restrictClosed v γ e = γ e.1 :=
  rfl

/-- Family of node tensors assigning a scalar in `R` to each node's local open and closed
index assignments. -/
abbrev NodeTensors (G : TensorNetworkTopology V EOpen EClosed) (R : Type*) : Type _ :=
  ∀ v : V, G.LocalOpenIdx v → G.LocalClosedIdx v → R

/-- Contraction of a tensor network `G` with node tensors `A` at open-edge assignment `ω`,
computed by summing the product of all node tensor entries over all global closed-edge
assignments. -/
def contract [Fintype V] [Fintype EClosed] [DecidableEq EClosed] {R : Type*} [CommSemiring R]
    (G : TensorNetworkTopology V EOpen EClosed) (A : G.NodeTensors R)
    (ω : G.OpenAssignment) : R :=
  ∑ γ : G.ClosedAssignment, ∏ v : V, A v (G.restrictOpen v ω) (G.restrictClosed v γ)

/-- Definitional expansion of `contract`. -/
theorem contract_def [Fintype V] [Fintype EClosed] [DecidableEq EClosed]
    {R : Type*} [CommSemiring R]
    (G : TensorNetworkTopology V EOpen EClosed) (A : G.NodeTensors R)
    (ω : G.OpenAssignment) :
    G.contract A ω =
      ∑ γ : G.ClosedAssignment, ∏ v : V, A v (G.restrictOpen v ω) (G.restrictClosed v γ) := by
  rw [contract]

/-- Arithmetic contraction cost $\lvert \mathrm{ClosedAssignment}(G) \rvert \cdot \lvert V \rvert$
of contracting the full tensor network `G`. -/
def contractionCost [Fintype V] [Fintype EClosed] [DecidableEq EClosed]
    (G : TensorNetworkTopology V EOpen EClosed) : ℕ :=
  Fintype.card G.ClosedAssignment * Fintype.card V

/-- Definitional expansion of `contractionCost`. -/
theorem contractionCost_def [Fintype V] [Fintype EClosed] [DecidableEq EClosed]
    (G : TensorNetworkTopology V EOpen EClosed) :
    G.contractionCost = Fintype.card G.ClosedAssignment * Fintype.card V := by
  rw [contractionCost]

/-- Hypergraph topology obtained from `G` by slicing (erasing) the closed edges in
`sliced : Finset EClosed`, preserving `openDim` and `incOpen`, restricting `closedDim` to the
remaining closed edges `{e : EClosed // e ∉ sliced}`, and filtering `incClosed v` via
`Finset.subtype (· ∉ sliced)`. -/
@[expose] def sliceTopology [DecidableEq EClosed]
    (G : TensorNetworkTopology V EOpen EClosed) (sliced : Finset EClosed) :
    TensorNetworkTopology V EOpen {e : EClosed // e ∉ sliced} where
  openDim := G.openDim
  closedDim e := G.closedDim e.1
  incOpen := G.incOpen
  incClosed v := (G.incClosed v).subtype (· ∉ sliced)

@[simp, grind =]
theorem sliceTopology_openDim [DecidableEq EClosed]
    (G : TensorNetworkTopology V EOpen EClosed) (sliced : Finset EClosed) :
    (G.sliceTopology sliced).openDim = G.openDim := by
  rw [sliceTopology]

@[simp, grind =]
theorem sliceTopology_closedDim [DecidableEq EClosed]
    (G : TensorNetworkTopology V EOpen EClosed) (sliced : Finset EClosed)
    (e : {e : EClosed // e ∉ sliced}) :
    (G.sliceTopology sliced).closedDim e = G.closedDim e.1 := by
  rw [sliceTopology]

@[simp, grind =]
theorem sliceTopology_incOpen [DecidableEq EClosed]
    (G : TensorNetworkTopology V EOpen EClosed) (sliced : Finset EClosed) :
    (G.sliceTopology sliced).incOpen = G.incOpen := by
  rw [sliceTopology]

@[simp, grind =]
theorem sliceTopology_incClosed [DecidableEq EClosed]
    (G : TensorNetworkTopology V EOpen EClosed) (sliced : Finset EClosed) (v : V) :
    (G.sliceTopology sliced).incClosed v = (G.incClosed v).subtype (· ∉ sliced) := by
  rw [sliceTopology]

/-- Subtype of closed edges remaining after slicing the edges `sliceEdge : Fin n → EClosed`. -/
abbrev UnSlicedClosedEdge {EClosed : Type*} [DecidableEq EClosed]
    {n : ℕ} (sliceEdge : Fin n → EClosed) : Type _ :=
  {e : EClosed // e ∉ Finset.univ.image sliceEdge}

/-- Global index assignment to all non-sliced closed edges `UnSlicedClosedEdge sliceEdge`. -/
abbrev RemClosedAssignment (G : TensorNetworkTopology V EOpen EClosed) [DecidableEq EClosed]
    {n : ℕ} (sliceEdge : Fin n → EClosed) : Type _ :=
  ∀ e : UnSlicedClosedEdge sliceEdge, Fin (G.closedDim e.1)

end Contraction

end TensorNetworkTopology

/-! ### Factored multi-edge slicing along $n$ non-adjacent edges and worker complexity -/

/-- A tensor network sliced along $n$ pairwise non-adjacent edges, where sliced edge $i$ has
multiplicity $m_i$ (incident to $m_i$ distinct tensors) and dimension $L_i$, and `IdxRem`
parametrizes the remaining non-sliced closed indices (`-`). Because the $n$ sliced edges are
non-adjacent, no tensor node is incident to more than one sliced edge, so the network factors into
the incident sliced tensors $\boldsymbol{B}^{(i,u)}_{s_i,-}$ and the remainder tensor
$\boldsymbol{T}_-$. -/
@[ext]
structure FactoredSlicedNetwork (n : ℕ) (m L : Fin n → ℕ) (IdxRem : Type*) (R : Type*) where
  /-- The $u$-th tensor $\boldsymbol{B}^{(i,u)}_{s_i,-}$ incident to the $i$-th sliced edge,
  evaluated at slice index $s_i \in \mathrm{Fin}(L_i)$ and residual index
  $\gamma \in \mathrm{IdxRem}$. -/
  slicedTensor : ∀ (i : Fin n), Fin (m i) → Fin (L i) → IdxRem → R
  /-- The remainder tensor $\boldsymbol{T}_-$ abstracting all tensors not incident to any of the
  $n$ sliced edges. -/
  remainderTensor : IdxRem → R

/-- An encoded worker tensor network assigned to a single worker node after replacing each sliced
tensor family $\boldsymbol{B}^{(i,u)}_{s_i,-}$ along edge $i$ by a single encoded tensor
$\tilde{\boldsymbol{B}}^{(i,u)}_-(x_w)$ of the same residual shape `IdxRem → R`. -/
@[ext]
structure EncodedWorkerNetwork (n : ℕ) (m : Fin n → ℕ) (IdxRem : Type*) (R : Type*) where
  /-- The encoded tensor $\tilde{\boldsymbol{B}}^{(i,u)}_-$ at edge $i$ and incident node $u$. -/
  encodedTensor : ∀ (i : Fin n), Fin (m i) → IdxRem → R
  /-- The remainder tensor $\boldsymbol{T}_-$ of non-sliced tensors. -/
  remainderTensor : IdxRem → R

namespace FactoredSlicedNetwork

variable {n : ℕ} {m L : Fin n → ℕ} {IdxRem R : Type*}

/-- Contraction $\boldsymbol{\sigma}_{s_1 \dots s_n} = \sum_- \left(\prod_{i=1}^n \prod_{u=1}^{m_i}
\boldsymbol{B}^{(i,u)}_{s_i,-}\right) \boldsymbol{T}_-$ of the sliced tensor network corresponding
to slice tuple $s = (s_1, \dots, s_n)$. -/
def sliceContraction [Fintype IdxRem] [CommSemiring R]
    (N : FactoredSlicedNetwork n m L IdxRem R) (s : SliceIndex L) : R :=
  ∑ γ : IdxRem,
    (∏ i : Fin n, ∏ u : Fin (m i), N.slicedTensor i u (s i) γ) * N.remainderTensor γ

/-- Definitional expansion of `sliceContraction`. -/
theorem sliceContraction_def [Fintype IdxRem] [CommSemiring R]
    (N : FactoredSlicedNetwork n m L IdxRem R) (s : SliceIndex L) :
    N.sliceContraction s =
      ∑ γ : IdxRem,
        (∏ i : Fin n, ∏ u : Fin (m i), N.slicedTensor i u (s i) γ) * N.remainderTensor γ := by
  rw [sliceContraction]

/-- The aggregated final contraction outcome $\boldsymbol{\sigma}_{\mathrm{final}} =
\sum_{s \in \mathrm{SliceIndex}(L)} \boldsymbol{\sigma}_s$ obtained by summing all
$N = \prod_{i=1}^n L_i$ sliced tensor network contractions. -/
def finalContraction [Fintype IdxRem] [CommSemiring R]
    (N : FactoredSlicedNetwork n m L IdxRem R) : R :=
  ∑ s : SliceIndex L, N.sliceContraction s

/-- Definitional expansion of `finalContraction`. -/
theorem finalContraction_def [Fintype IdxRem] [CommSemiring R]
    (N : FactoredSlicedNetwork n m L IdxRem R) :
    N.finalContraction = ∑ s : SliceIndex L, N.sliceContraction s := by
  rw [finalContraction]

/-- The aggregated final contraction $\boldsymbol{\sigma}_{\mathrm{final}}$ equals the joint
sum over all slice tuples and residual indices `(s, γ) : SliceIndex L × IdxRem`. -/
theorem finalContraction_eq_full_sum [Fintype IdxRem] [CommSemiring R]
    (N : FactoredSlicedNetwork n m L IdxRem R) :
    N.finalContraction =
      ∑ p : SliceIndex L × IdxRem,
        (∏ i : Fin n, ∏ u : Fin (m i), N.slicedTensor i u (p.1 i) p.2) *
          N.remainderTensor p.2 := by
  simp [finalContraction, sliceContraction, Fintype.sum_prod_type]

/-- Fundamental correctness of multi-edge index slicing: summing the parallel slice contractions
over all $N = \prod_{i=1}^n L_i$ slice tuples `s : SliceIndex L` recovers the unsliced tensor
network contraction where each sliced edge $i$ is contracted over $s_i \in \mathrm{Fin}(L_i)$. -/
theorem finalContraction_eq_unsliced [Fintype IdxRem] [CommSemiring R]
    (N : FactoredSlicedNetwork n m L IdxRem R) :
    N.finalContraction =
      ∑ γ : IdxRem,
        (∏ i : Fin n, ∑ s_i : Fin (L i), ∏ u : Fin (m i), N.slicedTensor i u s_i γ) *
          N.remainderTensor γ := by
  simp only [finalContraction, sliceContraction]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [← Finset.sum_mul]
  congr 1
  exact (Fintype.prod_sum (fun i s_i ↦ ∏ u : Fin (m i), N.slicedTensor i u s_i γ)).symm

/-- The uncoded worker network associated to a fixed slice tuple `s : SliceIndex L`. -/
def toWorkerNetwork (N : FactoredSlicedNetwork n m L IdxRem R) (s : SliceIndex L) :
    EncodedWorkerNetwork n m IdxRem R where
  encodedTensor i u γ := N.slicedTensor i u (s i) γ
  remainderTensor := N.remainderTensor

@[simp, grind =]
theorem toWorkerNetwork_encodedTensor
    (N : FactoredSlicedNetwork n m L IdxRem R) (s : SliceIndex L)
    (i : Fin n) (u : Fin (m i)) (γ : IdxRem) :
    (N.toWorkerNetwork s).encodedTensor i u γ = N.slicedTensor i u (s i) γ := by
  rw [toWorkerNetwork]

@[simp, grind =]
theorem toWorkerNetwork_remainderTensor
    (N : FactoredSlicedNetwork n m L IdxRem R) (s : SliceIndex L) :
    (N.toWorkerNetwork s).remainderTensor = N.remainderTensor := by
  rw [toWorkerNetwork]

end FactoredSlicedNetwork

namespace EncodedWorkerNetwork

variable {n : ℕ} {m L : Fin n → ℕ} {IdxRem R : Type*}

/-- Contraction $\tilde{\boldsymbol{\sigma}}_w = \sum_- \left(\prod_{i=1}^n \prod_{u=1}^{m_i}
\tilde{\boldsymbol{B}}^{(i,u)}_-\right) \boldsymbol{T}_-$ performed locally by a worker node on an
encoded worker tensor network. -/
def workerContraction [Fintype IdxRem] [CommSemiring R]
    (E : EncodedWorkerNetwork n m IdxRem R) : R :=
  ∑ γ : IdxRem,
    (∏ i : Fin n, ∏ u : Fin (m i), E.encodedTensor i u γ) * E.remainderTensor γ

/-- Definitional expansion of `workerContraction`. -/
theorem workerContraction_def [Fintype IdxRem] [CommSemiring R]
    (E : EncodedWorkerNetwork n m IdxRem R) :
    E.workerContraction =
      ∑ γ : IdxRem,
        (∏ i : Fin n, ∏ u : Fin (m i), E.encodedTensor i u γ) * E.remainderTensor γ := by
  rw [workerContraction]

/-- Evaluating `workerContraction` on the uncoded worker network `N.toWorkerNetwork s` for slice
`s` yields `N.sliceContraction s`. -/
@[simp]
theorem toWorkerNetwork_workerContraction [Fintype IdxRem] [CommSemiring R]
    (N : FactoredSlicedNetwork n m L IdxRem R) (s : SliceIndex L) :
    (N.toWorkerNetwork s).workerContraction = N.sliceContraction s := by
  rw [workerContraction_def, FactoredSlicedNetwork.sliceContraction_def]
  simp

end EncodedWorkerNetwork

end

end Papers.arxiv_2405_13946
