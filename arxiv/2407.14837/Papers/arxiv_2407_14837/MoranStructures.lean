module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanzhe Li, Jun Li, Shuang Liang, Manli Lou,
   "Assouad type dimensions of homogeneous Moran sets and Cantor-like sets", arXiv:2407.14837 (v2),
   https://arxiv.org/abs/2407.14837v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Homogeneous Moran Sets and Cantor-Like Sets

This module formalizes Section 2 of *Assouad type dimensions of homogeneous Moran sets and
Cantor-like sets* (`arXiv:2407.14837v2`). It defines the finite word spaces $\Omega_k$, prefix
concatenation, the cumulative branching and contraction sequences $N_k = \prod_{i=1}^k n_i$ and
$\delta_k = \prod_{i=1}^k c_i$, homogeneous Moran structures and sets
$\mathcal{M}(I, \{n_k\}, \{c_k\})$, affine normalization to $[0, 1]$, geometric similarity in
$\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), Cantor-like structures and sets
$\mathcal{C}(J, \{c_k\}, \{n_k\}, \{a_k\})$, the inclusion of homogeneous Moran sets with
$\inf_k c_k > 0$ into Cantor-like sets (with $a_k = 0$), structural compactness and positive
diameter results, and concrete witnesses in $\mathbb{R}$ and $\mathbb{R}^2$.

## Main declarations

- `Papers.arxiv_2407_14837.Word`, `Papers.arxiv_2407_14837.Word.snoc`,
  `Papers.arxiv_2407_14837.Word.take`, `Papers.arxiv_2407_14837.wordCount`,
  `Papers.arxiv_2407_14837.scaleProd`: finite words $\Omega_k$, word extension, prefix
  truncation, $N_k = \prod_{i=1}^k n_i$, and $\delta_k = \prod_{i=1}^k c_i$.
- `Papers.arxiv_2407_14837.HomogeneousMoranStructure`,
  `Papers.arxiv_2407_14837.HomogeneousMoranStructure.limitSet`,
  `Papers.arxiv_2407_14837.IsHomogeneousMoranSet`: homogeneous Moran structures, basic closed
  intervals, and the class $\mathcal{M}(I, \{n_k\}, \{c_k\})$.
- `Papers.arxiv_2407_14837.HomogeneousMoranStructure.rescaleToUnit`,
  `Papers.arxiv_2407_14837.HomogeneousMoranStructure.isCompact_limitSet`,
  `Papers.arxiv_2407_14837.HomogeneousMoranStructure.limitSet_nonempty`,
  `Papers.arxiv_2407_14837.HomogeneousMoranStructure.diam_limitSet_pos`: affine rescaling to
  $[0, 1]$, compactness, nonemptiness, and strictly positive diameter.
- `Papers.arxiv_2407_14837.IsGeometricallySimilar`,
  `Papers.arxiv_2407_14837.CantorLikeStructure`,
  `Papers.arxiv_2407_14837.CantorLikeStructure.limitSet`,
  `Papers.arxiv_2407_14837.IsCantorLikeSet`: geometric similarity in $\mathbb{R}^d$, Cantor-like
  structures, and the class $\mathcal{C}(J, \{c_k\}, \{n_k\}, \{a_k\})$.
- `Papers.arxiv_2407_14837.HomogeneousMoranStructure.toCantorLikeStructure`,
  `Papers.arxiv_2407_14837.isCantorLikeSet_of_isHomogeneousMoranSet`: every homogeneous Moran set
  with $c_* = \inf_k c_k > 0$ belongs to $\mathcal{C}(I, \{c_k\}, \{n_k\}, \{0\})$.
- `Papers.arxiv_2407_14837.middleThirdMoranStructure`,
  `Papers.arxiv_2407_14837.planarFourCornerCantorLikeStructure`: concrete intended-domain
  witnesses in $\mathbb{R}$ and $\mathbb{R}^2$.

## Source correspondence

- `main.tex` (Section 2, `arXiv:2407.14837v2`):
  Definition `\label{hps}` (`main.tex:233-255`), Remarks 1–2 (`main.tex:256-271`),
  Definition `\label{CL}` (`main.tex:283-299`), Remark 3 (`main.tex:308-310`),
  Remark 4 (`main.tex:328-331`), Remark 5 (`main.tex:362-364`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section 4.
-/

public section

open Filter Set Topology
open scoped BigOperators Pointwise

namespace Papers.arxiv_2407_14837

/-! ### Finite Words, Branching Products, and Contraction Products -/

section Words

/-- The finite word space $\Omega_k = \prod_{j=1}^k \{0, \dots, n_j - 1\}$ for a sequence
$n : \mathbb{N} \to \mathbb{N}$ indexed by $1$-based level $k \in \mathbb{N}$ (so $\Omega_0$ is
a singleton representing the empty word $\emptyset$, and coordinate $j : \mathrm{Fin}\;k$ indexes
letter $\sigma_{j+1}$ at level $j + 1$). -/
abbrev Word (n : ℕ → ℕ) (k : ℕ) : Type := ∀ j : Fin k, Fin (n (j.1 + 1))

/-- The empty word $\emptyset \in \Omega_0$. -/
def Word.nil (n : ℕ → ℕ) : Word n 0 := fun j ↦ Fin.elim0 j

/-- Append a letter $i \in \{0, \dots, n_{k+1} - 1\}$ to a word $\sigma \in \Omega_k$, producing
$\sigma * i \in \Omega_{k+1}$. -/
def Word.snoc {n : ℕ → ℕ} {k : ℕ} (σ : Word n k) (i : Fin (n (k + 1))) : Word n (k + 1) :=
  Fin.snoc σ i

/-- Take the prefix $\sigma|_m \in \Omega_m$ of a word $\sigma \in \Omega_k$ for $m \le k$. -/
def Word.take {n : ℕ → ℕ} {k m : ℕ} (h : m ≤ k) (σ : Word n k) : Word n m :=
  fun j ↦ σ ⟨j.1, lt_of_lt_of_le j.2 h⟩

/-- Take the length-$k$ prefix of an infinite word
$\omega \in \prod_{m \ge 1} \mathrm{Fin}(n_m)$. -/
def prefixOf {n : ℕ → ℕ} (ω : ∀ m : ℕ, Fin (n (m + 1))) (k : ℕ) : Word n k :=
  fun j ↦ ω j.1

/-- Concatenate a finite word $\sigma \in \Omega_k$ with a suffix
$\tau \in \prod_{j=1}^m \mathrm{Fin}(n_{k+j})$ to form $\sigma * \tau \in \Omega_{k+m}$. -/
def Word.append {n : ℕ → ℕ} {k m : ℕ} (σ : Word n k)
    (τ : ∀ j : Fin m, Fin (n (k + j.1 + 1))) : Word n (k + m) :=
  fun j ↦
    if h : j.1 < k then σ ⟨j.1, h⟩
    else
      have hsub : j.1 - k < m := by omega
      have heq : n (k + (j.1 - k) + 1) = n (j.1 + 1) := congrArg n (by omega)
      Fin.cast heq (τ ⟨j.1 - k, hsub⟩)

/-- Every word of length $0$ equals `Word.nil`. -/
theorem Word.eq_nil {n : ℕ → ℕ} (σ : Word n 0) : σ = Word.nil n :=
  funext fun j ↦ Fin.elim0 j

@[simp]
theorem Word.snoc_castSucc {n : ℕ → ℕ} {k : ℕ} (σ : Word n k) (i : Fin (n (k + 1))) (j : Fin k) :
    σ.snoc i j.castSucc = σ j :=
  Fin.snoc_castSucc (α := fun m : Fin (k + 1) ↦ Fin (n (m.1 + 1))) i σ j

@[simp]
theorem Word.snoc_last {n : ℕ → ℕ} {k : ℕ} (σ : Word n k) (i : Fin (n (k + 1))) :
    σ.snoc i (Fin.last k) = i :=
  Fin.snoc_last (α := fun m : Fin (k + 1) ↦ Fin (n (m.1 + 1))) i σ

@[simp]
theorem Word.take_self {n : ℕ → ℕ} {k : ℕ} (σ : Word n k) : σ.take le_rfl = σ := by
  funext j; rfl

@[simp]
theorem Word.take_snoc_self {n : ℕ → ℕ} {k : ℕ} (σ : Word n k) (i : Fin (n (k + 1))) :
    (σ.snoc i).take (Nat.le_succ k) = σ := by
  funext j
  exact Word.snoc_castSucc σ i j

@[simp]
theorem Word.snoc_take_last {n : ℕ → ℕ} {k : ℕ} (σ : Word n (k + 1)) :
    (σ.take (Nat.le_succ k)).snoc (σ (Fin.last k)) = σ := by
  funext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · exact Word.snoc_last (σ.take (Nat.le_succ k)) (σ (Fin.last k))
  · exact Word.snoc_castSucc (σ.take (Nat.le_succ k)) (σ (Fin.last k)) i

/-- Appending a final letter `Word.snoc` is injective in the pair $(\sigma, i)$. -/
theorem Word.snoc_injective {n : ℕ → ℕ} {k : ℕ} :
    Function.Injective (fun p : Word n k × Fin (n (k + 1)) ↦ p.1.snoc p.2) := by
  rintro ⟨σ₁, i₁⟩ ⟨σ₂, i₂⟩ h
  have h1 : σ₁ = σ₂ := by
    have := congrArg (fun τ ↦ τ.take (Nat.le_succ k)) h
    simpa using this
  have h2 : i₁ = i₂ := by
    have := congrFun h (Fin.last k)
    simpa using this
  exact Prod.ext h1 h2

@[simp]
theorem prefixOf_apply {n : ℕ → ℕ} (ω : ∀ m : ℕ, Fin (n (m + 1))) (k : ℕ) (j : Fin k) :
    prefixOf ω k j = ω j.1 := by rfl

@[simp]
theorem prefixOf_succ {n : ℕ → ℕ} (ω : ∀ m : ℕ, Fin (n (m + 1))) (k : ℕ) :
    prefixOf ω (k + 1) = (prefixOf ω k).snoc (ω k) := by
  funext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · rw [Word.snoc_last, prefixOf_apply]; rfl
  · rw [Word.snoc_castSucc, prefixOf_apply, prefixOf_apply]; rfl

/-- Iterated prefix truncation agrees with direct prefix truncation. -/
theorem Word.take_trans {n : ℕ → ℕ} {k m p : ℕ} (hpm : p ≤ m) (hmk : m ≤ k) (σ : Word n k) :
    (σ.take hmk).take hpm = σ.take (hpm.trans hmk) := by
  funext j; rfl

/-- Truncating the length-$k$ prefix of $\omega$ to length $m \le k$ gives `prefixOf ω m`. -/
theorem Word.take_prefixOf {n : ℕ → ℕ} (ω : ∀ m : ℕ, Fin (n (m + 1))) {k m : ℕ} (h : m ≤ k) :
    (prefixOf ω k).take h = prefixOf ω m := by
  funext j; rfl

/-- Total number of $k$-level basic sets: $N_k = \prod_{i=1}^k n_i$ (with $N_0 = 1$). -/
def wordCount (n : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∏ i ∈ Finset.Icc 1 k, n i

/-- Cumulative contraction ratio $\delta_k = \prod_{i=1}^k c_i$ (with $\delta_0 = 1$). -/
def scaleProd (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 k, c i

/-- Definitional unfolding of `wordCount`. -/
theorem wordCount_def (n : ℕ → ℕ) (k : ℕ) : wordCount n k = ∏ i ∈ Finset.Icc 1 k, n i := by
  rfl

/-- Definitional unfolding of `scaleProd`. -/
theorem scaleProd_def (c : ℕ → ℝ) (k : ℕ) : scaleProd c k = ∏ i ∈ Finset.Icc 1 k, c i := by
  rfl

@[simp]
theorem wordCount_zero (n : ℕ → ℕ) : wordCount n 0 = 1 := by
  simp [wordCount]

@[simp]
theorem wordCount_succ (n : ℕ → ℕ) (k : ℕ) :
    wordCount n (k + 1) = wordCount n k * n (k + 1) := by
  simp only [wordCount]
  rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.prod_insert (by simp), mul_comm]

@[simp]
theorem scaleProd_zero (c : ℕ → ℝ) : scaleProd c 0 = 1 := by
  simp [scaleProd]

@[simp]
theorem scaleProd_succ (c : ℕ → ℝ) (k : ℕ) :
    scaleProd c (k + 1) = scaleProd c k * c (k + 1) := by
  simp only [scaleProd]
  rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.prod_insert (by simp), mul_comm]

/-- Cardinality of the word space $\Omega_k$ equals $N_k = \prod_{i=1}^k n_i$. -/
theorem card_word (n : ℕ → ℕ) (k : ℕ) : Fintype.card (Word n k) = wordCount n k := by
  induction k with
  | zero => simp [Word]
  | succ k ih =>
    have e : Word n (k + 1) ≃ Word n k × Fin (n (k + 1)) :=
      { toFun := fun σ ↦ (σ.take (Nat.le_succ k), σ (Fin.last k))
        invFun := fun p ↦ p.1.snoc p.2
        left_inv := fun σ ↦ Word.snoc_take_last σ
        right_inv := fun ⟨σ, i⟩ ↦ Prod.ext (Word.take_snoc_self σ i) (Word.snoc_last σ i) }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, ih, wordCount_succ]

/-- Multiplicative block decomposition $N_{k+l} = N_k \prod_{i=k+1}^{k+l} n_i$. -/
theorem wordCount_add (n : ℕ → ℕ) (k l : ℕ) :
    wordCount n (k + l) = wordCount n k * ∏ i ∈ Finset.Ioc k (k + l), n i := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc, wordCount_succ, ih, mul_assoc]
    congr 1
    rw [show Finset.Ioc k (k + l + 1) = insert (k + l + 1) (Finset.Ioc k (k + l)) by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
      Finset.prod_insert (by simp), mul_comm]

/-- Multiplicative block decomposition $\delta_{k+l} = \delta_k \prod_{i=k+1}^{k+l} c_i$. -/
theorem scaleProd_add (c : ℕ → ℝ) (k l : ℕ) :
    scaleProd c (k + l) = scaleProd c k * ∏ i ∈ Finset.Ioc k (k + l), c i := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc, scaleProd_succ, ih, mul_assoc]
    congr 1
    rw [show Finset.Ioc k (k + l + 1) = insert (k + l + 1) (Finset.Ioc k (k + l)) by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
      Finset.prod_insert (by simp), mul_comm]

/-- Positivity $N_k > 0$ when $n_m \ge 2$ for all $m \ge 1$. -/
theorem wordCount_pos {n : ℕ → ℕ} (hn : ∀ k ≥ 1, 2 ≤ n k) (k : ℕ) : 0 < wordCount n k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [wordCount_succ]
    exact Nat.mul_pos ih (lt_of_lt_of_le (by norm_num) (hn (k + 1) (Nat.succ_pos k)))

/-- Positivity $\delta_k > 0$ when $c_m > 0$ for all $m \ge 1$. -/
theorem scaleProd_pos {c : ℕ → ℝ} (hc : ∀ k ≥ 1, 0 < c k) (k : ℕ) : 0 < scaleProd c k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [scaleProd_succ]
    exact mul_pos ih (hc (k + 1) (Nat.succ_pos k))

/-- Upper bound $\delta_k \le 1$ when $0 < c_m \le 1$ for all $m \ge 1$. -/
theorem scaleProd_le_one {c : ℕ → ℝ} (hc0 : ∀ k ≥ 1, 0 < c k) (hc1 : ∀ k ≥ 1, c k ≤ 1) (k : ℕ) :
    scaleProd c k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [scaleProd_succ]
    calc scaleProd c k * c (k + 1)
      _ ≤ 1 * 1 := mul_le_mul ih (hc1 (k + 1) (Nat.succ_pos k))
          (hc0 (k + 1) (Nat.succ_pos k)).le zero_le_one
      _ = 1 := one_mul 1

/-- Antitonicity of $k \mapsto \delta_k$ when $0 < c_m \le 1$ for all $m \ge 1$. -/
theorem scaleProd_antitone {c : ℕ → ℝ} (hc0 : ∀ k ≥ 1, 0 < c k) (hc1 : ∀ k ≥ 1, c k ≤ 1) :
    Antitone (scaleProd c) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [scaleProd_succ]
    exact mul_le_of_le_one_right (scaleProd_pos hc0 k).le (hc1 (k + 1) (Nat.succ_pos k))

/-- Strict antitonicity of $k \mapsto \delta_k$ when $0 < c_m < 1$ for all $m \ge 1$. -/
theorem scaleProd_strictAnti {c : ℕ → ℝ} (hc0 : ∀ k ≥ 1, 0 < c k) (hc1 : ∀ k ≥ 1, c k < 1) :
    StrictAnti (scaleProd c) :=
  strictAnti_nat_of_succ_lt fun k ↦ by
    rw [scaleProd_succ]
    exact mul_lt_of_lt_one_right (scaleProd_pos hc0 k) (hc1 (k + 1) (Nat.succ_pos k))

/-- Geometric upper bound $\delta_k \le q^k$ when $0 < c_m \le q$ for all $m \ge 1$. -/
theorem scaleProd_le_pow {c : ℕ → ℝ} {q : ℝ} (hc0 : ∀ k ≥ 1, 0 < c k)
    (hcq : ∀ k ≥ 1, c k ≤ q) (k : ℕ) : scaleProd c k ≤ q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [scaleProd_succ, pow_succ]
    exact mul_le_mul ih (hcq (k + 1) (Nat.succ_pos k))
      (hc0 (k + 1) (Nat.succ_pos k)).le (pow_nonneg ((hc0 1 le_rfl).le.trans (hcq 1 le_rfl)) k)

/-- Geometric lower bound $q^k \le \delta_k$ when $0 \le q \le c_m$ for all $m \ge 1$. -/
theorem pow_le_scaleProd {c : ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hqc : ∀ k ≥ 1, q ≤ c k) (k : ℕ) : q ^ k ≤ scaleProd c k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [scaleProd_succ, pow_succ]
    exact mul_le_mul ih (hqc (k + 1) (Nat.succ_pos k)) hq
      ((pow_nonneg hq k).trans ih)

/-- Convergence $\delta_k \to 0$ as $k \to \infty$ when $0 < c_m \le q < 1$. -/
theorem tendsto_scaleProd_zero_of_le {c : ℕ → ℝ} {q : ℝ} (hc0 : ∀ k ≥ 1, 0 < c k)
    (hcq : ∀ k ≥ 1, c k ≤ q) (hq1 : q < 1) : Tendsto (scaleProd c) atTop (𝓝 0) :=
  squeeze_zero (fun k ↦ (scaleProd_pos hc0 k).le) (scaleProd_le_pow hc0 hcq)
    (tendsto_pow_atTop_nhds_zero_of_lt_one ((hc0 1 le_rfl).le.trans (hcq 1 le_rfl)) hq1)

/-- Number of words of length $k + l$ extending a given word $\sigma \in \Omega_k$. -/
theorem card_word_with_prefix (n : ℕ → ℕ) (k l : ℕ) (σ : Word n k) :
    (Finset.univ.filter fun τ : Word n (k + l) ↦ τ.take (Nat.le_add_right k l) = σ).card =
      ∏ i ∈ Finset.Ioc k (k + l), n i := by
  classical
  let e : { τ : Word n (k + l) // τ.take (Nat.le_add_right k l) = σ } ≃
      (∀ j : Fin l, Fin (n (k + j.1 + 1))) :=
    { toFun := fun ⟨τ, _⟩ j ↦ τ ⟨k + j.1, by omega⟩
      invFun := fun η ↦ ⟨σ.append η, by
        funext j
        simp only [Word.take, Word.append]
        split_ifs with h
        · rfl
        · exact absurd j.2 h⟩
      left_inv := fun ⟨τ, hτ⟩ ↦ by
        apply Subtype.ext
        funext j
        simp only [Word.append]
        split_ifs with hj
        · exact (congrFun hτ ⟨j.1, hj⟩).symm
        · apply Fin.ext
          simp only [Fin.val_cast]
          have hidx : (⟨k + (j.1 - k), by omega⟩ : Fin (k + l)) = j := Fin.ext (by dsimp; omega)
          exact congrArg (fun a : Fin (k + l) ↦ (τ a).1) hidx
      right_inv := fun η ↦ by
        funext j
        simp only [Word.append]
        split_ifs with hnk
        · omega
        · apply Fin.ext
          simp only [Fin.val_cast]
          have hfin : (⟨k + j.1 - k, by omega⟩ : Fin l) = j := Fin.ext (by dsimp; omega)
          exact congrArg (fun a : Fin l ↦ (η a).1) hfin }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
  simp only [Fintype.card_fin]
  refine Finset.prod_bij (fun j _ ↦ k + j.1 + 1) ?_ ?_ ?_ ?_
  · intro j _; simp only [Finset.mem_Ioc]; omega
  · intro j₁ _ j₂ _ h; ext; omega
  · intro m hm
    simp only [Finset.mem_Ioc] at hm
    refine ⟨⟨m - k - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp; omega
  · intro j _; rfl

end Words

/-! ### Homogeneous Moran Structures and Sets -/

section HomogeneousMoran

/-- A *homogeneous Moran structure* on a closed bounded interval $[a, b] \subset \mathbb{R}$
($a < b$) with branching sequence $\{n_k\}_{k \ge 1}$ and contraction ratios $\{c_k\}_{k \ge 1}$
satisfying $n_k \ge 2$, $c_k > 0$, and $n_k c_k < 1$ for every $k \ge 1$. Each basic interval
$I_\sigma = [\mathrm{left}\;\sigma, \mathrm{right}\;\sigma]$ ($\sigma \in \Omega_k$) has exact
length $|I_\sigma| = \delta_k (b - a)$, children lie inside parents, and sibling interiors are
pairwise disjoint. -/
structure HomogeneousMoranStructure (n : ℕ → ℕ) (c : ℕ → ℝ) where
  /-- Left endpoint of the initial closed interval $I = [a, b]$. -/
  left0 : ℝ
  /-- Right endpoint of the initial closed interval $I = [a, b]$. -/
  right0 : ℝ
  /-- The initial interval is non-degenerate ($a < b$). -/
  left0_lt_right0 : left0 < right0
  /-- Branching numbers satisfy $n_k \ge 2$ for all $k \ge 1$. -/
  two_le_n : ∀ k ≥ 1, 2 ≤ n k
  /-- Contraction ratios satisfy $c_k > 0$ for all $k \ge 1$. -/
  c_pos : ∀ k ≥ 1, 0 < c k
  /-- Contraction ratios satisfy $n_k c_k < 1$ for all $k \ge 1$. -/
  n_mul_c_lt_one : ∀ k ≥ 1, (n k : ℝ) * c k < 1
  /-- Left endpoint $a_\sigma$ of the basic closed interval $I_\sigma = [a_\sigma, b_\sigma]$. -/
  left : ∀ {k : ℕ}, Word n k → ℝ
  /-- Right endpoint $b_\sigma$ of the basic closed interval $I_\sigma = [a_\sigma, b_\sigma]$. -/
  right : ∀ {k : ℕ}, Word n k → ℝ
  /-- Base condition (i): $I_\emptyset = [a, b]$. -/
  left_nil : left (Word.nil n) = left0
  /-- Base condition (i): $I_\emptyset = [a, b]$. -/
  right_nil : right (Word.nil n) = right0
  /-- Child left endpoint is at least parent left endpoint
  ($I_{\sigma * i} \subseteq I_\sigma$). -/
  child_left_ge : ∀ {k : ℕ} (σ : Word n k) (i : Fin (n (k + 1))), left σ ≤ left (σ.snoc i)
  /-- Child right endpoint is at most parent right endpoint
  ($I_{\sigma * i} \subseteq I_\sigma$). -/
  child_right_le : ∀ {k : ℕ} (σ : Word n k) (i : Fin (n (k + 1))), right (σ.snoc i) ≤ right σ
  /-- Condition (ii): sibling basic intervals have pairwise disjoint open interiors. -/
  sibling_disjoint_interior : ∀ {k : ℕ} (σ : Word n k) (i j : Fin (n (k + 1))), i ≠ j →
    Disjoint (Ioo (left (σ.snoc i)) (right (σ.snoc i)))
      (Ioo (left (σ.snoc j)) (right (σ.snoc j)))
  /-- Condition (iii): length scaling $|I_{\sigma * i}| = c_{k+1} |I_\sigma|$. -/
  length_child : ∀ {k : ℕ} (σ : Word n k) (i : Fin (n (k + 1))),
    right (σ.snoc i) - left (σ.snoc i) = c (k + 1) * (right σ - left σ)

namespace HomogeneousMoranStructure

variable {n : ℕ → ℕ} {c : ℕ → ℝ} (F : HomogeneousMoranStructure n c)

/-- The initial closed interval $I = I_\emptyset = [a, b]$. -/
def baseInterval : Set ℝ := Icc F.left0 F.right0

/-- The $k$-level basic closed interval $I_\sigma = [a_\sigma, b_\sigma]$ for
$\sigma \in \Omega_k$. -/
def interval {k : ℕ} (σ : Word n k) : Set ℝ := Icc (F.left σ) (F.right σ)

/-- The $k$-th approximating union $\bigcup_{\sigma \in \Omega_k} I_\sigma$. -/
def levelSet (k : ℕ) : Set ℝ := ⋃ σ : Word n k, F.interval σ

/-- The homogeneous Moran set $E(\mathcal{F}) = \bigcap_{k \ge 1} \bigcup_{\sigma \in \Omega_k}
I_\sigma$. -/
def limitSet : Set ℝ := ⋂ k : ℕ, F.levelSet (k + 1)

/-- Definitional unfolding of `baseInterval`. -/
theorem baseInterval_def : F.baseInterval = Icc F.left0 F.right0 := by rfl

/-- Definitional unfolding of `interval`. -/
theorem interval_def {k : ℕ} (σ : Word n k) : F.interval σ = Icc (F.left σ) (F.right σ) := by rfl

/-- Definitional unfolding of `levelSet`. -/
theorem levelSet_def (k : ℕ) : F.levelSet k = ⋃ σ : Word n k, F.interval σ := by rfl

/-- Definitional unfolding of `limitSet`. -/
theorem limitSet_def : F.limitSet = ⋂ k : ℕ, F.levelSet (k + 1) := by rfl

/-- Since $n_k \ge 2$ and $n_k c_k < 1$, every contraction ratio satisfies $c_k < 1/2$. -/
theorem c_lt_half (F : HomogeneousMoranStructure n c) {k : ℕ} (hk : 1 ≤ k) : c k < 1 / 2 := by
  have hn : (2 : ℝ) ≤ n k := by exact_mod_cast F.two_le_n k hk
  have hc := F.c_pos k hk
  have hnc := F.n_mul_c_lt_one k hk
  nlinarith

/-- Every contraction ratio satisfies $c_k < 1$. -/
theorem c_lt_one (F : HomogeneousMoranStructure n c) {k : ℕ} (hk : 1 ≤ k) : c k < 1 :=
  (F.c_lt_half hk).trans (by norm_num)

/-- Positivity $b - a > 0$ of the base interval length. -/
theorem baseLength_pos : 0 < F.right0 - F.left0 :=
  sub_pos.mpr F.left0_lt_right0

/-- At level $0$, $I_\emptyset = [a, b]$. -/
theorem interval_nil : F.interval (Word.nil n) = F.baseInterval := by
  simp [interval, baseInterval, F.left_nil, F.right_nil]

/-- Length of a $k$-level basic interval: $b_\sigma - a_\sigma = \delta_k (b - a)$. -/
theorem length_interval {k : ℕ} (σ : Word n k) :
    F.right σ - F.left σ = scaleProd c k * (F.right0 - F.left0) := by
  induction k with
  | zero =>
    rw [Word.eq_nil σ, F.left_nil, F.right_nil, scaleProd_zero, one_mul]
  | succ k ih =>
    rw [← Word.snoc_take_last σ, F.length_child, ih (σ.take (Nat.le_succ k)), scaleProd_succ]
    ring

/-- Every basic interval is non-degenerate ($a_\sigma < b_\sigma$). -/
theorem left_lt_right {k : ℕ} (σ : Word n k) : F.left σ < F.right σ := by
  have h := F.length_interval σ
  have hpos : 0 < scaleProd c k * (F.right0 - F.left0) :=
    mul_pos (scaleProd_pos F.c_pos k) F.baseLength_pos
  linarith

/-- Diameter of a $k$-level basic interval: $\mathrm{diam}(I_\sigma) = \delta_k (b - a)$. -/
theorem diam_interval {k : ℕ} (σ : Word n k) :
    Metric.diam (F.interval σ) = scaleProd c k * (F.right0 - F.left0) := by
  rw [interval, Real.diam_Icc (F.left_lt_right σ).le, F.length_interval]

/-- Diameter of the initial interval $[a, b]$ equals $b - a$. -/
theorem diam_baseInterval : Metric.diam F.baseInterval = F.right0 - F.left0 := by
  rw [baseInterval, Real.diam_Icc F.left0_lt_right0.le]

/-- Ratio $\mathrm{diam}(I_{\sigma * i}) / \mathrm{diam}(I_\sigma) = c_{k+1}$. -/
theorem diam_child_ratio {k : ℕ} (σ : Word n k) (i : Fin (n (k + 1))) :
    Metric.diam (F.interval (σ.snoc i)) / Metric.diam (F.interval σ) = c (k + 1) := by
  rw [F.diam_interval, F.diam_interval, scaleProd_succ]
  have h1 : scaleProd c k ≠ 0 := (scaleProd_pos F.c_pos k).ne'
  have h2 : F.right0 - F.left0 ≠ 0 := F.baseLength_pos.ne'
  field_simp [h1, h2]

/-- Every child basic interval $I_{\sigma * i}$ is contained in its parent $I_\sigma$. -/
theorem child_subset {k : ℕ} (σ : Word n k) (i : Fin (n (k + 1))) :
    F.interval (σ.snoc i) ⊆ F.interval σ :=
  Icc_subset_Icc (F.child_left_ge σ i) (F.child_right_le σ i)

/-- Monotonicity $I_\sigma \subseteq I_{\sigma|_m}$ under prefix truncation $m \le k$. -/
theorem interval_subset_take {k m : ℕ} (h : m ≤ k) (σ : Word n k) :
    F.interval σ ⊆ F.interval (σ.take h) := by
  induction k with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    subst hm
    rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · rfl
    · have hle : m ≤ k := Nat.lt_succ_iff.mp hlt
      calc F.interval σ
        _ = F.interval ((σ.take (Nat.le_succ k)).snoc (σ (Fin.last k))) := by
            rw [Word.snoc_take_last]
        _ ⊆ F.interval (σ.take (Nat.le_succ k)) := F.child_subset _ _
        _ ⊆ F.interval ((σ.take (Nat.le_succ k)).take hle) := ih hle _
        _ = F.interval (σ.take h) := rfl

/-- Every basic interval $I_\sigma$ is contained in the base interval $[a, b]$. -/
theorem interval_subset_base {k : ℕ} (σ : Word n k) : F.interval σ ⊆ F.baseInterval := by
  simpa [Word.eq_nil, F.interval_nil] using F.interval_subset_take (Nat.zero_le k) σ

/-- Antitonicity of the level unions $k \mapsto \bigcup_{\sigma \in \Omega_k} I_\sigma$. -/
theorem levelSet_antitone : Antitone F.levelSet :=
  antitone_nat_of_succ_le fun k ↦ iUnion_subset fun σ ↦
    (F.interval_subset_take (Nat.le_succ k) σ).trans (subset_iUnion _ (σ.take (Nat.le_succ k)))

/-- Characterization of membership in $E(\mathcal{F})$ across all levels $k \ge 0$. -/
theorem mem_limitSet_iff {x : ℝ} :
    x ∈ F.limitSet ↔ ∀ k : ℕ, ∃ σ : Word n k, x ∈ F.interval σ := by
  simp only [limitSet, levelSet, mem_iInter, mem_iUnion]
  constructor
  · intro h k
    rcases k with _ | k
    · obtain ⟨σ, hσ⟩ := h 0
      exact ⟨Word.nil n, F.interval_nil.symm ▸ F.interval_subset_base σ hσ⟩
    · exact h k
  · intro h k
    exact h (k + 1)

/-- The limit set $E(\mathcal{F})$ is contained in every level union `F.levelSet k`. -/
theorem limitSet_subset_levelSet (k : ℕ) : F.limitSet ⊆ F.levelSet k := fun x hx ↦ by
  obtain ⟨σ, hσ⟩ := F.mem_limitSet_iff.mp hx k
  exact mem_iUnion.mpr ⟨σ, hσ⟩

/-- The limit set $E(\mathcal{F})$ is contained in $[a, b]$. -/
theorem limitSet_subset_base : F.limitSet ⊆ F.baseInterval := by
  intro x hx
  obtain ⟨σ, hσ⟩ := F.mem_limitSet_iff.mp hx 0
  exact F.interval_subset_base σ hσ

/-- Interior of the basic closed interval $I_\sigma$ is $(a_\sigma, b_\sigma)$. -/
theorem interior_interval {k : ℕ} (σ : Word n k) :
    interior (F.interval σ) = Ioo (F.left σ) (F.right σ) :=
  interior_Icc

/-- Any two distinct basic intervals at the same level $k$ have disjoint open interiors. -/
theorem pairwise_disjoint_interior (k : ℕ) :
    Pairwise fun σ τ : Word n k ↦ Disjoint (interior (F.interval σ)) (interior (F.interval τ)) := by
  induction k with
  | zero =>
    intro σ τ hne
    exact (hne (by rw [Word.eq_nil σ, Word.eq_nil τ])).elim
  | succ k ih =>
    intro σ τ hne
    by_cases hp : σ.take (Nat.le_succ k) = τ.take (Nat.le_succ k)
    · have hlast : σ (Fin.last k) ≠ τ (Fin.last k) := fun heq ↦ hne <| by
        rw [← Word.snoc_take_last σ, ← Word.snoc_take_last τ, hp, heq]
      rw [← Word.snoc_take_last σ, ← Word.snoc_take_last τ, F.interior_interval,
        F.interior_interval, hp]
      exact F.sibling_disjoint_interior (τ.take (Nat.le_succ k)) (σ (Fin.last k)) (τ (Fin.last k))
        hlast
    · exact (ih hp).mono (interior_mono (F.interval_subset_take (Nat.le_succ k) σ))
        (interior_mono (F.interval_subset_take (Nat.le_succ k) τ))

/-- Disjoint open interiors of two closed intervals means one lies completely to the left of the
other: either $b_\sigma \le a_\tau$ or $b_\tau \le a_\sigma$. -/
theorem right_le_left_or_of_ne {k : ℕ} {σ τ : Word n k} (hne : σ ≠ τ) :
    F.right σ ≤ F.left τ ∨ F.right τ ≤ F.left σ := by
  by_contra h
  push Not at h
  have hdisj : Disjoint (interior (F.interval σ)) (interior (F.interval τ)) :=
    F.pairwise_disjoint_interior k hne
  rw [F.interior_interval, F.interior_interval, Set.disjoint_iff] at hdisj
  let m : ℝ := (max (F.left σ) (F.left τ) + min (F.right σ) (F.right τ)) / 2
  have hlt : max (F.left σ) (F.left τ) < min (F.right σ) (F.right τ) :=
    max_lt (lt_min (F.left_lt_right σ) h.2) (lt_min h.1 (F.left_lt_right τ))
  have hm1 : m ∈ Ioo (F.left σ) (F.right σ) :=
    ⟨by dsimp [m]; linarith [le_max_left (F.left σ) (F.left τ)],
      by dsimp [m]; linarith [min_le_left (F.right σ) (F.right τ)]⟩
  have hm2 : m ∈ Ioo (F.left τ) (F.right τ) :=
    ⟨by dsimp [m]; linarith [le_max_right (F.left σ) (F.left τ)],
      by dsimp [m]; linarith [min_le_right (F.right σ) (F.right τ)]⟩
  exact hdisj ⟨hm1, hm2⟩

/-- Compactness of each level-$k$ union $\bigcup_{\sigma \in \Omega_k} I_\sigma$. -/
theorem isCompact_levelSet (k : ℕ) : IsCompact (F.levelSet k) :=
  isCompact_iUnion fun _ ↦ isCompact_Icc

/-- Compactness of the homogeneous Moran set $E(\mathcal{F})$. -/
theorem isCompact_limitSet : IsCompact F.limitSet :=
  IsCompact.of_isClosed_subset (F.isCompact_levelSet 1)
    (isClosed_iInter fun k ↦ (F.isCompact_levelSet (k + 1)).isClosed)
    (iInter_subset _ 0)

/-- Closedness of the homogeneous Moran set $E(\mathcal{F})$. -/
theorem isClosed_limitSet : IsClosed F.limitSet :=
  F.isCompact_limitSet.isClosed

/-- Cumulative contraction ratios satisfy $\delta_k \to 0$ as $k \to \infty$. -/
theorem tendsto_scaleProd_zero (F : HomogeneousMoranStructure n c) :
    Tendsto (scaleProd c) atTop (𝓝 0) :=
  tendsto_scaleProd_zero_of_le F.c_pos (fun k hk ↦ (F.c_lt_half hk).le) (by norm_num)

/-- Every basic interval $I_\sigma$ intersects the limit set $E(\mathcal{F})$. -/
theorem interval_inter_limitSet_nonempty {k : ℕ} (σ : Word n k) :
    (F.interval σ ∩ F.limitSet).Nonempty := by
  let chooseChild : ∀ m : ℕ, Word n m → Word n (m + 1) := fun m τ ↦
    τ.snoc ⟨0, lt_of_lt_of_le (by norm_num) (F.two_le_n (m + 1) (Nat.succ_pos m))⟩
  let seq : ℕ → Σ m : ℕ, Word n m := Nat.rec ⟨k, σ⟩ (fun _ p ↦ ⟨p.1 + 1, chooseChild p.1 p.2⟩)
  have hlen : ∀ j : ℕ, (seq j).1 = k + j := fun j ↦ by
    induction j with
    | zero => rfl
    | succ j ih => simp [seq, ih, Nat.add_assoc]
  let S : ℕ → Set ℝ := fun j ↦ F.interval (seq j).2
  have hcomp : ∀ j : ℕ, IsCompact (S j) := fun _ ↦ isCompact_Icc
  have hne : ∀ j : ℕ, (S j).Nonempty := fun j ↦ ⟨F.left _, left_mem_Icc.mpr (F.left_lt_right _).le⟩
  have hanti : ∀ j : ℕ, S (j + 1) ⊆ S j := fun j ↦ F.child_subset (seq j).2 _
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hanti hne (hcomp 0) (fun j ↦ (hcomp j).isClosed)
  refine ⟨x, by simpa [S, seq] using mem_iInter.mp hx 0, F.mem_limitSet_iff.mpr fun m ↦ ?_⟩
  have hm : x ∈ F.interval (seq m).2 := mem_iInter.mp hx m
  have hle : m ≤ (seq m).1 := by rw [hlen m]; omega
  exact ⟨(seq m).2.take hle, F.interval_subset_take hle (seq m).2 hm⟩

/-- Nonemptiness of the homogeneous Moran set $E(\mathcal{F})$. -/
theorem limitSet_nonempty : F.limitSet.Nonempty :=
  let ⟨x, hx⟩ := F.interval_inter_limitSet_nonempty (Word.nil n)
  ⟨x, hx.2⟩

/-- The limit set $E(\mathcal{F})$ has strictly positive diameter: in fact
$\mathrm{diam}(E(\mathcal{F})) \ge c_1 c_2 (b - a) > 0$. -/
theorem diam_limitSet_pos : 0 < Metric.diam F.limitSet := by
  have h1 : 0 < n 1 := by linarith [F.two_le_n 1 le_rfl]
  have h1' : 1 < n 1 := by linarith [F.two_le_n 1 le_rfl]
  have h2 : 0 < n 2 := by linarith [F.two_le_n 2 (by norm_num)]
  have h2' : 1 < n 2 := by linarith [F.two_le_n 2 (by norm_num)]
  let σ₁ : Word n 1 := (Word.nil n).snoc ⟨0, h1⟩
  let σ₂ : Word n 1 := (Word.nil n).snoc ⟨1, h1'⟩
  have hne1 : σ₁ ≠ σ₂ := fun h ↦ by
    have hval := congrArg (fun τ : Word n 1 ↦ (τ (Fin.last 0)).1) h
    change ((Word.nil n).snoc ⟨0, h1⟩ (Fin.last 0)).1 =
      ((Word.nil n).snoc ⟨1, h1'⟩ (Fin.last 0)).1 at hval
    rw [Word.snoc_last, Word.snoc_last] at hval
    simp only at hval
    omega
  suffices hpair : ∃ x ∈ F.limitSet, ∃ y ∈ F.limitSet, x ≠ y by
    obtain ⟨x, hx, y, hy, hxy⟩ := hpair
    exact lt_of_lt_of_le (dist_pos.mpr hxy)
      (Metric.dist_le_diam_of_mem F.isCompact_limitSet.isBounded hx hy)
  have hsep : ∀ {σL σR : Word n 1}, F.right σL ≤ F.left σR →
      ∃ x ∈ F.limitSet, ∃ y ∈ F.limitSet, x ≠ y := fun {σL σR} hord ↦ by
    let τ₁ : Word n 2 := σL.snoc ⟨0, h2⟩
    let τ₂ : Word n 2 := σL.snoc ⟨1, h2'⟩
    have hne2 : τ₁ ≠ τ₂ := fun h ↦ by
      have hval := congrArg (fun τ : Word n 2 ↦ (τ (Fin.last 1)).1) h
      change (σL.snoc ⟨0, h2⟩ (Fin.last 1)).1 = (σL.snoc ⟨1, h2'⟩ (Fin.last 1)).1 at hval
      rw [Word.snoc_last, Word.snoc_last] at hval
      simp only at hval
      omega
    obtain ⟨y, hyI, hyE⟩ := F.interval_inter_limitSet_nonempty σR
    rcases F.right_le_left_or_of_ne hne2 with h2ord | h2ord
    · obtain ⟨x, hxI, hxE⟩ := F.interval_inter_limitSet_nonempty τ₁
      refine ⟨x, hxE, y, hyE, ne_of_lt ?_⟩
      linarith [hxI.2, F.left_lt_right τ₂, F.child_right_le σL ⟨1, h2'⟩, hyI.1]
    · obtain ⟨x, hxI, hxE⟩ := F.interval_inter_limitSet_nonempty τ₂
      refine ⟨x, hxE, y, hyE, ne_of_lt ?_⟩
      linarith [hxI.2, F.left_lt_right τ₁, F.child_right_le σL ⟨0, h2⟩, hyI.1]
  rcases F.right_le_left_or_of_ne hne1 with hord | hord
  · exact hsep hord
  · exact hsep hord

/-- Affine rescaling map $\psi(x) = (x - a) / (b - a)$ normalizing $[a, b]$ to $[0, 1]$. -/
noncomputable def toUnitMap (x : ℝ) : ℝ := (x - F.left0) / (F.right0 - F.left0)

/-- Rescaled homogeneous Moran structure on $[0, 1]$ with the same parameters $\{n_k\}, \{c_k\}$. -/
noncomputable def rescaleToUnit : HomogeneousMoranStructure n c where
  left0 := 0
  right0 := 1
  left0_lt_right0 := zero_lt_one
  two_le_n := F.two_le_n
  c_pos := F.c_pos
  n_mul_c_lt_one := F.n_mul_c_lt_one
  left σ := F.toUnitMap (F.left σ)
  right σ := F.toUnitMap (F.right σ)
  left_nil := by simp [toUnitMap, F.left_nil]
  right_nil := by simp [toUnitMap, F.right_nil, div_self F.baseLength_pos.ne']
  child_left_ge σ i := div_le_div_of_nonneg_right (sub_le_sub_right (F.child_left_ge σ i) _)
    F.baseLength_pos.le
  child_right_le σ i := div_le_div_of_nonneg_right (sub_le_sub_right (F.child_right_le σ i) _)
    F.baseLength_pos.le
  sibling_disjoint_interior σ i j hij := by
    rw [Set.disjoint_iff]
    rintro y ⟨hy1, hy2⟩
    let x : ℝ := F.left0 + y * (F.right0 - F.left0)
    have hL := F.baseLength_pos
    have hx1 : x ∈ Ioo (F.left (σ.snoc i)) (F.right (σ.snoc i)) := by
      simp only [toUnitMap, mem_Ioo, div_lt_iff₀ hL, lt_div_iff₀ hL] at hy1
      exact ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
    have hx2 : x ∈ Ioo (F.left (σ.snoc j)) (F.right (σ.snoc j)) := by
      simp only [toUnitMap, mem_Ioo, div_lt_iff₀ hL, lt_div_iff₀ hL] at hy2
      exact ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
    have hdisj : Ioo (F.left (σ.snoc i)) (F.right (σ.snoc i)) ∩
        Ioo (F.left (σ.snoc j)) (F.right (σ.snoc j)) ⊆ ∅ :=
      Set.disjoint_iff.mp (F.sibling_disjoint_interior σ i j hij)
    exact False.elim (hdisj ⟨hx1, hx2⟩)
  length_child σ i := by
    simp only [toUnitMap]
    rw [← sub_div, sub_sub_sub_cancel_right, ← sub_div, sub_sub_sub_cancel_right, F.length_child,
      mul_div_assoc]

/-- The limit set of `F.rescaleToUnit` equals the affine image `F.toUnitMap '' F.limitSet`. -/
theorem limitSet_rescaleToUnit : F.rescaleToUnit.limitSet = F.toUnitMap '' F.limitSet := by
  have hL := F.baseLength_pos
  ext y
  constructor
  · intro hy
    let x : ℝ := F.left0 + y * (F.right0 - F.left0)
    refine ⟨x, F.mem_limitSet_iff.mpr fun k ↦ ?_, by simp [x, toUnitMap, hL.ne']⟩
    obtain ⟨σ, hσ⟩ := F.rescaleToUnit.mem_limitSet_iff.mp hy k
    refine ⟨σ, ?_⟩
    simp only [rescaleToUnit, interval, toUnitMap, mem_Icc, div_le_iff₀ hL, le_div_iff₀ hL] at hσ
    exact ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  · rintro ⟨x, hx, rfl⟩
    refine F.rescaleToUnit.mem_limitSet_iff.mpr fun k ↦ ?_
    obtain ⟨σ, hσ⟩ := F.mem_limitSet_iff.mp hx k
    exact ⟨σ, div_le_div_of_nonneg_right (sub_le_sub_right hσ.1 _) hL.le,
      div_le_div_of_nonneg_right (sub_le_sub_right hσ.2 _) hL.le⟩

end HomogeneousMoranStructure

/-- Membership in the class $\mathcal{M}(I, \{n_k\}, \{c_k\})$ of homogeneous Moran sets on a
non-degenerate closed interval $I \subset \mathbb{R}$. -/
def IsHomogeneousMoranSet (I : Set ℝ) (n : ℕ → ℕ) (c : ℕ → ℝ) (E : Set ℝ) : Prop :=
  ∃ F : HomogeneousMoranStructure n c, F.baseInterval = I ∧ F.limitSet = E

/-- Logical characterization of `IsHomogeneousMoranSet`. -/
theorem isHomogeneousMoranSet_iff (I : Set ℝ) (n : ℕ → ℕ) (c : ℕ → ℝ) (E : Set ℝ) :
    IsHomogeneousMoranSet I n c E ↔
      ∃ F : HomogeneousMoranStructure n c, F.baseInterval = I ∧ F.limitSet = E := Iff.rfl

/-- If $c_* = \inf_{k \ge 1} c_k > 0$ for a homogeneous Moran structure, then the branching
sequence $\{n_k\}$ is bounded above ($\sup_{k \ge 1} n_k < \infty$). -/
theorem HomogeneousMoranStructure.bddAbove_n_of_inf_c_pos {n : ℕ → ℕ} {c : ℕ → ℝ}
    (F : HomogeneousMoranStructure n c) {cStar : ℝ} (hcStar : 0 < cStar)
    (hc : ∀ k ≥ 1, cStar ≤ c k) : ∃ M : ℕ, ∀ k ≥ 1, n k ≤ M := by
  obtain ⟨M, hM⟩ := exists_nat_gt cStar⁻¹
  refine ⟨M, fun k hk ↦ ?_⟩
  have h1 : (n k : ℝ) * cStar < 1 :=
    (mul_le_mul_of_nonneg_left (hc k hk) (Nat.cast_nonneg _)).trans_lt (F.n_mul_c_lt_one k hk)
  have h2 : (n k : ℝ) < cStar⁻¹ := by
    rw [← one_div, lt_div_iff₀ hcStar]
    exact h1
  exact Nat.le_of_lt (by exact_mod_cast h2.trans hM)

end HomogeneousMoran

/-! ### Geometric Similarity and Cantor-Like Sets in Euclidean Space -/

section CantorLike

/-- A subset $B \subseteq \mathbb{R}^d$ is *geometrically similar* to $A \subseteq \mathbb{R}^d$
with positive similarity ratio $r > 0$ if $B = (\lambda x.\, r \cdot \Phi(x)) '' A$ for an
isometry equivalence $\Phi : \mathbb{R}^d \simeqᵢ \mathbb{R}^d$. -/
def IsGeometricallySimilar {d : ℕ} (r : ℝ) (A B : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  0 < r ∧ ∃ Φ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d),
    B = (fun x ↦ r • Φ x) '' A

/-- Logical characterization of `IsGeometricallySimilar`. -/
theorem isGeometricallySimilar_iff {d : ℕ} (r : ℝ) (A B : Set (EuclideanSpace ℝ (Fin d))) :
    IsGeometricallySimilar r A B ↔
      0 < r ∧ ∃ Φ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d),
        B = (fun x ↦ r • Φ x) '' A := Iff.rfl

/-- Geometric similarity is reflexive with ratio $r = 1$. -/
theorem IsGeometricallySimilar.refl {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) :
    IsGeometricallySimilar 1 A A := by
  refine ⟨zero_lt_one, IsometryEquiv.refl _, ?_⟩
  ext x
  exact ⟨fun hx ↦ ⟨x, hx, one_smul ℝ x⟩,
    by rintro ⟨y, hy, rfl⟩; dsimp only; rw [one_smul]; exact hy⟩

/-- Composition of geometric similarities multiplies similarity ratios (by Mazur–Ulam). -/
theorem IsGeometricallySimilar.trans {d : ℕ} {r₁ r₂ : ℝ} {A B C : Set (EuclideanSpace ℝ (Fin d))}
    (h1 : IsGeometricallySimilar r₁ A B) (h2 : IsGeometricallySimilar r₂ B C) :
    IsGeometricallySimilar (r₂ * r₁) A C := by
  obtain ⟨hr₁, Φ₁, rfl⟩ := h1
  obtain ⟨hr₂, Φ₂, rfl⟩ := h2
  let e₂ : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d) :=
    Φ₂.toRealAffineIsometryEquiv
  let L₂ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := e₂.linearIsometryEquiv
  let Ψ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d) :=
    (Φ₁.trans L₂.toIsometryEquiv).trans (IsometryEquiv.vaddConst (r₁⁻¹ • e₂ 0))
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      r₂ • Φ₂ (r₁ • Φ₁ x) = (r₂ * r₁) • Ψ x := fun x ↦ by
    have hmap : Φ₂ (r₁ • Φ₁ x) = L₂ (r₁ • Φ₁ x) + e₂ 0 := by
      have h := e₂.map_vadd (0 : EuclideanSpace ℝ (Fin d)) (r₁ • Φ₁ x)
      simpa [e₂, L₂, vadd_eq_add, add_comm] using h
    have hΨ : Ψ x = L₂ (Φ₁ x) + r₁⁻¹ • e₂ 0 := by
      simp [Ψ, vadd_eq_add]
    rw [hmap, map_smul, smul_add, hΨ, smul_add, smul_smul, smul_smul,
      mul_inv_cancel_right₀ hr₁.ne']
  refine ⟨mul_pos hr₂ hr₁, Ψ, ?_⟩
  ext y
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (hpt x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨r₁ • Φ₁ x, ⟨x, hx, rfl⟩, hpt x⟩

/-- Geometric similarity preserves compactness. -/
theorem IsGeometricallySimilar.isCompact {d : ℕ} {r : ℝ} {A B : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsGeometricallySimilar r A B) (hA : IsCompact A) : IsCompact B := by
  obtain ⟨_, Φ, rfl⟩ := h
  exact hA.image (continuous_const_smul r |>.comp Φ.continuous)

/-- Geometric similarity preserves nonemptiness of the interior. -/
theorem IsGeometricallySimilar.interior_nonempty {d : ℕ} {r : ℝ}
    {A B : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsGeometricallySimilar r A B) (hA : (interior A).Nonempty) : (interior B).Nonempty := by
  obtain ⟨hr, Φ, rfl⟩ := h
  let f : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    Φ.toHomeomorph.trans (Homeomorph.smulOfNeZero r hr.ne')
  have hB : (fun x ↦ r • Φ x) '' A = f '' A := rfl
  rw [hB, ← f.image_interior]
  exact hA.image f

/-- Geometric similarity scales Euclidean diameter by $r$:
$\mathrm{diam}(B) = r\,\mathrm{diam}(A)$. -/
theorem IsGeometricallySimilar.diam_eq {d : ℕ} {r : ℝ} {A B : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsGeometricallySimilar r A B) : Metric.diam B = r * Metric.diam A := by
  obtain ⟨hr, Φ, rfl⟩ := h
  have h1 : (fun x ↦ r • Φ x) '' A = r • (Φ '' A) := by
    ext y; simp [Set.mem_smul_set]
  rw [h1, diam_smul₀, Real.norm_of_nonneg hr.le, Φ.isometry.diam_image]

/-- A *Cantor-like structure* in $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`, $d \ge 1$) associated
with a compact base set $J$ with nonempty interior, contraction ratios $\{c_k\}_{k \ge 1}$ with
$0 < c_* \le c_k < 1$, branching sequence $\{n_k\}_{k \ge 1}$ with $n_k \ge 2$, and summable
nonnegative perturbations $\{a_k\}_{k \ge 1}$ (`0 ≤ a k` includes $a_k = 0$ as a special case). -/
structure CantorLikeStructure (d : ℕ) (c : ℕ → ℝ) (n : ℕ → ℕ) (a : ℕ → ℝ) where
  /-- Positive ambient dimension $d \ge 1$. -/
  d_pos : 0 < d
  /-- Nonnegative perturbations $a_k \ge 0$ (including $a_k = 0$ for homogeneous Moran sets). -/
  a_nonneg : ∀ k ≥ 1, 0 ≤ a k
  /-- Summability $\sum_{k=1}^\infty a_k < \infty$. -/
  summable_a : Summable (fun k : ℕ ↦ a (k + 1))
  /-- Branching numbers satisfy $n_k \ge 2$ for all $k \ge 1$. -/
  two_le_n : ∀ k ≥ 1, 2 ≤ n k
  /-- Contraction ratios satisfy $c_k < 1$ for all $k \ge 1$. -/
  c_lt_one : ∀ k ≥ 1, c k < 1
  /-- Positive lower bound $c_* > 0$ for the contraction ratios. -/
  cStar : ℝ
  /-- Positivity of $c_*$. -/
  cStar_pos : 0 < cStar
  /-- Uniform lower bound $c_* \le c_k$ for all $k \ge 1$. -/
  cStar_le_c : ∀ k ≥ 1, cStar ≤ c k
  /-- Family of basic sets $J_\sigma \subseteq \mathbb{R}^d$ indexed by $\sigma \in \Omega_k$. -/
  cell : ∀ {k : ℕ}, Word n k → Set (EuclideanSpace ℝ (Fin d))
  /-- The base set $J = J_\emptyset$ is compact (closed and bounded). -/
  isCompact_base : IsCompact (cell (Word.nil n))
  /-- The base set $J = J_\emptyset$ has nonempty interior. -/
  interior_base_nonempty : (interior (cell (Word.nil n))).Nonempty
  /-- Child containment $J_{\sigma * j} \subseteq J_\sigma$. -/
  child_subset : ∀ {k : ℕ} (σ : Word n k) (j : Fin (n (k + 1))),
    cell (σ.snoc j) ⊆ cell σ
  /-- Similarity ratio $r_{\sigma * j} > 0$ of $J_{\sigma * j}$ relative to $J_\sigma$. -/
  childRatio : ∀ {k : ℕ}, Word n k → Fin (n (k + 1)) → ℝ
  /-- Geometric similarity of $J_{\sigma * j}$ to $J_\sigma$ with ratio `childRatio σ j`. -/
  child_similar : ∀ {k : ℕ} (σ : Word n k) (j : Fin (n (k + 1))),
    IsGeometricallySimilar (childRatio σ j) (cell σ) (cell (σ.snoc j))
  /-- Lower diameter-ratio bound $c_{k+1} (1 - a_{k+1}) \le r_{\sigma * j}$. -/
  childRatio_ge : ∀ {k : ℕ} (σ : Word n k) (j : Fin (n (k + 1))),
    c (k + 1) * (1 - a (k + 1)) ≤ childRatio σ j
  /-- Upper diameter-ratio bound $r_{\sigma * j} \le c_{k+1} (1 + a_{k+1})$. -/
  childRatio_le : ∀ {k : ℕ} (σ : Word n k) (j : Fin (n (k + 1))),
    childRatio σ j ≤ c (k + 1) * (1 + a (k + 1))
  /-- Sibling interiors are pairwise disjoint. -/
  sibling_disjoint_interior : ∀ {k : ℕ} (σ : Word n k) (i j : Fin (n (k + 1))), i ≠ j →
    Disjoint (interior (cell (σ.snoc i))) (interior (cell (σ.snoc j)))

namespace CantorLikeStructure

variable {d : ℕ} {c : ℕ → ℝ} {n : ℕ → ℕ} {a : ℕ → ℝ} (G : CantorLikeStructure d c n a)

/-- The initial compact base set $J = J_\emptyset$. -/
def baseSet : Set (EuclideanSpace ℝ (Fin d)) := G.cell (Word.nil n)

/-- The $k$-th approximating union $\bigcup_{\sigma \in \Omega_k} J_\sigma$. -/
def levelSet (k : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := ⋃ σ : Word n k, G.cell σ

/-- The Cantor-like set $E = \bigcap_{k \ge 1} \bigcup_{\sigma \in \Omega_k} J_\sigma$. -/
def limitSet : Set (EuclideanSpace ℝ (Fin d)) := ⋂ k : ℕ, G.levelSet (k + 1)

/-- Definitional unfolding of `baseSet`. -/
theorem baseSet_def : G.baseSet = G.cell (Word.nil n) := by rfl

/-- Definitional unfolding of `levelSet`. -/
theorem levelSet_def (k : ℕ) : G.levelSet k = ⋃ σ : Word n k, G.cell σ := by rfl

/-- Definitional unfolding of `limitSet`. -/
theorem limitSet_def : G.limitSet = ⋂ k : ℕ, G.levelSet (k + 1) := by rfl

/-- Positivity $c_k > 0$ for all $k \ge 1$. -/
theorem c_pos (G : CantorLikeStructure d c n a) {k : ℕ} (hk : 1 ≤ k) : 0 < c k :=
  lt_of_lt_of_le G.cStar_pos (G.cStar_le_c k hk)

/-- Every child similarity ratio $r_{\sigma * j}$ is strictly positive. -/
theorem childRatio_pos {k : ℕ} (σ : Word n k) (j : Fin (n (k + 1))) :
    0 < G.childRatio σ j :=
  (G.child_similar σ j).1

/-- Cumulative similarity ratio $\rho_\sigma = \prod_{m=0}^{k-1} r_{\sigma|_m, \sigma_{m+1}}$ of
$J_\sigma$ relative to $J_\emptyset$. -/
def totalRatio (G : CantorLikeStructure d c n a) : ∀ {k : ℕ}, Word n k → ℝ
  | 0, _ => 1
  | _ + 1, σ => G.totalRatio (σ.take (Nat.le_succ _)) *
      G.childRatio (σ.take (Nat.le_succ _)) (σ (Fin.last _))

@[simp]
theorem totalRatio_nil : G.totalRatio (Word.nil n) = 1 := by rfl

@[simp]
theorem totalRatio_snoc {k : ℕ} (σ : Word n k) (j : Fin (n (k + 1))) :
    G.totalRatio (σ.snoc j) = G.totalRatio σ * G.childRatio σ j := by
  change G.totalRatio ((σ.snoc j).take (Nat.le_succ k)) *
      G.childRatio ((σ.snoc j).take (Nat.le_succ k)) ((σ.snoc j) (Fin.last k)) = _
  rw [Word.take_snoc_self, Word.snoc_last]

/-- Every cumulative similarity ratio $\rho_\sigma$ is strictly positive. -/
theorem totalRatio_pos {k : ℕ} (σ : Word n k) : 0 < G.totalRatio σ := by
  induction k with
  | zero => rw [Word.eq_nil σ, totalRatio_nil]; exact zero_lt_one
  | succ k ih =>
    rw [← Word.snoc_take_last σ, totalRatio_snoc]
    exact mul_pos (ih _) (G.childRatio_pos _ _)

/-- Every $k$-level cell $J_\sigma$ is geometrically similar to $J$ with ratio $\rho_\sigma$. -/
theorem cell_similar_base {k : ℕ} (σ : Word n k) :
    IsGeometricallySimilar (G.totalRatio σ) G.baseSet (G.cell σ) := by
  induction k with
  | zero =>
    rw [Word.eq_nil σ, totalRatio_nil]
    exact IsGeometricallySimilar.refl _
  | succ k ih =>
    rw [← Word.snoc_take_last σ, totalRatio_snoc, mul_comm]
    exact (ih _).trans (G.child_similar _ _)

/-- Every cell $J_\sigma$ is compact. -/
theorem isCompact_cell {k : ℕ} (σ : Word n k) : IsCompact (G.cell σ) :=
  (G.cell_similar_base σ).isCompact G.isCompact_base

/-- Every cell $J_\sigma$ has nonempty interior. -/
theorem interior_cell_nonempty {k : ℕ} (σ : Word n k) : (interior (G.cell σ)).Nonempty :=
  (G.cell_similar_base σ).interior_nonempty G.interior_base_nonempty

/-- The compact base set $J$ with nonempty interior in $\mathbb{R}^d$ ($d \ge 1$) has strictly
positive diameter $\mathrm{diam}(J) > 0$. -/
theorem diam_baseSet_pos : 0 < Metric.diam G.baseSet := by
  obtain ⟨x, hx⟩ := G.interior_base_nonempty
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hsub : Metric.ball x r ⊆ G.baseSet := hball.trans interior_subset
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, G.d_pos⟩ 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  let y : EuclideanSpace ℝ (Fin d) := x + (r / 2) • e0
  have hy : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
      (half_pos hr).le, he0_norm, mul_one]
    exact half_lt_self hr
  have hdist : dist y x = r / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (half_pos hr).le,
      he0_norm, mul_one]
  exact (half_pos hr).trans_le (hdist ▸ Metric.dist_le_diam_of_mem G.isCompact_base.isBounded
    (hsub hy) (hsub (Metric.mem_ball_self hr)))

/-- Diameter scaling $\mathrm{diam}(J_\sigma) = \rho_\sigma\,\mathrm{diam}(J)$. -/
theorem diam_cell {k : ℕ} (σ : Word n k) :
    Metric.diam (G.cell σ) = G.totalRatio σ * Metric.diam G.baseSet :=
  (G.cell_similar_base σ).diam_eq

/-- Child-to-parent diameter ratio $\mathrm{diam}(J_{\sigma * j}) / \mathrm{diam}(J_\sigma) =
r_{\sigma * j}$. -/
theorem diam_child_ratio {k : ℕ} (σ : Word n k) (j : Fin (n (k + 1))) :
    Metric.diam (G.cell (σ.snoc j)) / Metric.diam (G.cell σ) = G.childRatio σ j := by
  rw [G.diam_cell, G.diam_cell, totalRatio_snoc]
  have h1 : G.totalRatio σ ≠ 0 := (G.totalRatio_pos σ).ne'
  have h2 : Metric.diam G.baseSet ≠ 0 := G.diam_baseSet_pos.ne'
  field_simp [h1, h2]

/-- Monotonicity $J_\sigma \subseteq J_{\sigma|_m}$ under prefix truncation $m \le k$. -/
theorem cell_subset_take {k m : ℕ} (h : m ≤ k) (σ : Word n k) :
    G.cell σ ⊆ G.cell (σ.take h) := by
  induction k with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    subst hm; rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · rfl
    · have hle : m ≤ k := Nat.lt_succ_iff.mp hlt
      calc G.cell σ
        _ = G.cell ((σ.take (Nat.le_succ k)).snoc (σ (Fin.last k))) := by rw [Word.snoc_take_last]
        _ ⊆ G.cell (σ.take (Nat.le_succ k)) := G.child_subset _ _
        _ ⊆ G.cell ((σ.take (Nat.le_succ k)).take hle) := ih hle _
        _ = G.cell (σ.take h) := rfl

/-- Every cell $J_\sigma$ is contained in the base set $J$. -/
theorem cell_subset_base {k : ℕ} (σ : Word n k) : G.cell σ ⊆ G.baseSet := by
  simpa [Word.eq_nil, baseSet] using G.cell_subset_take (Nat.zero_le k) σ

/-- Distinct level-$k$ cells have pairwise disjoint interiors. -/
theorem pairwise_disjoint_interior (k : ℕ) :
    Pairwise fun σ τ : Word n k ↦ Disjoint (interior (G.cell σ)) (interior (G.cell τ)) := by
  induction k with
  | zero =>
    intro σ τ hne
    exact (hne (by rw [Word.eq_nil σ, Word.eq_nil τ])).elim
  | succ k ih =>
    intro σ τ hne
    by_cases hp : σ.take (Nat.le_succ k) = τ.take (Nat.le_succ k)
    · have hlast : σ (Fin.last k) ≠ τ (Fin.last k) := fun heq ↦ hne <| by
        rw [← Word.snoc_take_last σ, ← Word.snoc_take_last τ, hp, heq]
      rw [← Word.snoc_take_last σ, ← Word.snoc_take_last τ, hp]
      exact G.sibling_disjoint_interior (τ.take (Nat.le_succ k)) (σ (Fin.last k)) (τ (Fin.last k))
        hlast
    · exact (ih hp).mono (interior_mono (G.cell_subset_take (Nat.le_succ k) σ))
        (interior_mono (G.cell_subset_take (Nat.le_succ k) τ))

/-- Compactness of the level-$k$ union $\bigcup_{\sigma \in \Omega_k} J_\sigma$. -/
theorem isCompact_levelSet (k : ℕ) : IsCompact (G.levelSet k) :=
  isCompact_iUnion fun σ ↦ G.isCompact_cell σ

/-- Compactness of the Cantor-like limit set $E$. -/
theorem isCompact_limitSet : IsCompact G.limitSet :=
  IsCompact.of_isClosed_subset (G.isCompact_levelSet 1)
    (isClosed_iInter fun k ↦ (G.isCompact_levelSet (k + 1)).isClosed)
    (iInter_subset _ 0)

/-- Closedness of the Cantor-like limit set $E$. -/
theorem isClosed_limitSet : IsClosed G.limitSet :=
  G.isCompact_limitSet.isClosed

/-- Characterization of membership in $E$ across all levels $k \ge 0$. -/
theorem mem_limitSet_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ G.limitSet ↔ ∀ k : ℕ, ∃ σ : Word n k, x ∈ G.cell σ := by
  simp only [limitSet, levelSet, mem_iInter, mem_iUnion]
  constructor
  · intro h k
    rcases k with _ | k
    · obtain ⟨σ, hσ⟩ := h 0
      exact ⟨Word.nil n, G.cell_subset_base σ hσ⟩
    · exact h k
  · intro h k
    exact h (k + 1)

/-- Every basic cell $J_\sigma$ intersects the Cantor-like limit set $E$. -/
theorem cell_inter_limitSet_nonempty {k : ℕ} (σ : Word n k) :
    (G.cell σ ∩ G.limitSet).Nonempty := by
  let chooseChild : ∀ m : ℕ, Word n m → Word n (m + 1) := fun m τ ↦
    τ.snoc ⟨0, lt_of_lt_of_le (by norm_num) (G.two_le_n (m + 1) (Nat.succ_pos m))⟩
  let seq : ℕ → Σ m : ℕ, Word n m := Nat.rec ⟨k, σ⟩ (fun _ p ↦ ⟨p.1 + 1, chooseChild p.1 p.2⟩)
  have hlen : ∀ j : ℕ, (seq j).1 = k + j := fun j ↦ by
    induction j with
    | zero => rfl
    | succ j ih => simp [seq, ih, Nat.add_assoc]
  let S : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun j ↦ G.cell (seq j).2
  have hcomp : ∀ j : ℕ, IsCompact (S j) := fun j ↦ G.isCompact_cell (seq j).2
  have hne : ∀ j : ℕ, (S j).Nonempty := fun j ↦
    (G.interior_cell_nonempty (seq j).2).mono interior_subset
  have hanti : ∀ j : ℕ, S (j + 1) ⊆ S j := fun j ↦ G.child_subset (seq j).2 _
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hanti hne (hcomp 0) (fun j ↦ (hcomp j).isClosed)
  refine ⟨x, by simpa [S, seq] using mem_iInter.mp hx 0, G.mem_limitSet_iff.mpr fun m ↦ ?_⟩
  have hm : x ∈ G.cell (seq m).2 := mem_iInter.mp hx m
  have hle : m ≤ (seq m).1 := by rw [hlen m]; omega
  exact ⟨(seq m).2.take hle, G.cell_subset_take hle (seq m).2 hm⟩

/-- Nonemptiness of the Cantor-like limit set $E$. -/
theorem limitSet_nonempty : G.limitSet.Nonempty :=
  let ⟨x, hx⟩ := G.cell_inter_limitSet_nonempty (Word.nil n)
  ⟨x, hx.2⟩

end CantorLikeStructure

/-- Membership in the class $\mathcal{C}(J, \{c_k\}, \{n_k\}, \{a_k\})$ of Cantor-like sets in
$\mathbb{R}^d$. -/
def IsCantorLikeSet {d : ℕ} (J : Set (EuclideanSpace ℝ (Fin d)))
    (c : ℕ → ℝ) (n : ℕ → ℕ) (a : ℕ → ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ G : CantorLikeStructure d c n a, G.baseSet = J ∧ G.limitSet = E

/-- Logical characterization of `IsCantorLikeSet`. -/
theorem isCantorLikeSet_iff {d : ℕ} (J : Set (EuclideanSpace ℝ (Fin d)))
    (c : ℕ → ℝ) (n : ℕ → ℕ) (a : ℕ → ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) :
    IsCantorLikeSet J c n a E ↔
      ∃ G : CantorLikeStructure d c n a, G.baseSet = J ∧ G.limitSet = E := Iff.rfl

/-- Canonical isometry equivalence between $\mathbb{R}$ and `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def realToEuclid1 : ℝ ≃ᵢ EuclideanSpace ℝ (Fin 1) where
  toFun x := EuclideanSpace.single (0 : Fin 1) x
  invFun v := v 0
  left_inv x := by simp
  right_inv v := by
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : EuclideanSpace.single (0 : Fin 1) x - EuclideanSpace.single (0 : Fin 1) y =
        EuclideanSpace.single (0 : Fin 1) (x - y) := by
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp
    rw [hsub, PiLp.norm_single]

@[simp]
theorem realToEuclid1_apply (x : ℝ) (i : Fin 1) : realToEuclid1 x i = x := by
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp [realToEuclid1]

/-- Every homogeneous Moran structure with $c_* = \inf_{k \ge 1} c_k > 0$ induces a Cantor-like
structure in `EuclideanSpace ℝ (Fin 1)` with perturbation sequence $a_k = 0$ for all $k \ge 1$. -/
noncomputable def HomogeneousMoranStructure.toCantorLikeStructure {n : ℕ → ℕ} {c : ℕ → ℝ}
    (F : HomogeneousMoranStructure n c) {cStar : ℝ} (hcStar : 0 < cStar)
    (hc : ∀ k ≥ 1, cStar ≤ c k) : CantorLikeStructure 1 c n (fun _ ↦ 0) where
  d_pos := Nat.zero_lt_one
  a_nonneg := fun _ _ ↦ le_rfl
  summable_a := summable_zero
  two_le_n := F.two_le_n
  c_lt_one := fun k hk ↦ F.c_lt_one hk
  cStar := cStar
  cStar_pos := hcStar
  cStar_le_c := hc
  cell σ := realToEuclid1 '' F.interval σ
  isCompact_base := isCompact_Icc.image realToEuclid1.continuous
  interior_base_nonempty := by
    have himg : realToEuclid1 '' F.interval (Word.nil n) =
        realToEuclid1.toHomeomorph '' F.interval (Word.nil n) := rfl
    rw [himg, ← realToEuclid1.toHomeomorph.image_interior, F.interior_interval]
    exact ⟨realToEuclid1 ((F.left (Word.nil n) + F.right (Word.nil n)) / 2),
      (F.left (Word.nil n) + F.right (Word.nil n)) / 2,
      ⟨by linarith [F.left_lt_right (Word.nil n)], by linarith [F.left_lt_right (Word.nil n)]⟩,
      rfl⟩
  child_subset σ j := image_mono (F.child_subset σ j)
  childRatio {k} _ _ := c (k + 1)
  child_similar {k} σ j := by
    have hck : 0 < c (k + 1) := F.c_pos (k + 1) (Nat.succ_pos k)
    let shift : ℝ := (c (k + 1))⁻¹ * (F.left (σ.snoc j) - c (k + 1) * F.left σ)
    refine ⟨hck, IsometryEquiv.vaddConst (realToEuclid1 shift), ?_⟩
    ext y
    simp only [mem_image, IsometryEquiv.vaddConst_apply, vadd_eq_add]
    constructor
    · rintro ⟨x, hx, rfl⟩
      let u : ℝ := F.left σ + (c (k + 1))⁻¹ * (x - F.left (σ.snoc j))
      have hlen := F.length_child σ j
      have hu : u ∈ F.interval σ := by
        refine ⟨?_, ?_⟩
        · have : 0 ≤ (c (k + 1))⁻¹ * (x - F.left (σ.snoc j)) :=
            mul_nonneg (inv_nonneg.mpr hck.le) (sub_nonneg.mpr hx.1)
          dsimp [u]; linarith
        · have hsub : x - F.left (σ.snoc j) ≤ c (k + 1) * (F.right σ - F.left σ) :=
            (sub_le_sub_right hx.2 _).trans_eq hlen
          have hmul := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hck.le)
          rw [inv_mul_cancel_left₀ hck.ne'] at hmul
          dsimp [u]; linarith
      refine ⟨realToEuclid1 u, ⟨u, hu, rfl⟩, ?_⟩
      ext i
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, realToEuclid1_apply, u, shift]
      field_simp [hck.ne']
      ring
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      let x : ℝ := F.left (σ.snoc j) + c (k + 1) * (u - F.left σ)
      have hlen := F.length_child σ j
      have hx : x ∈ F.interval (σ.snoc j) :=
        ⟨by dsimp [x]; nlinarith [hu.1], by dsimp [x]; nlinarith [hu.2, hlen]⟩
      refine ⟨x, hx, ?_⟩
      ext i
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, realToEuclid1_apply, x, shift]
      field_simp [hck.ne']
      ring
  childRatio_ge {k} _ _ := by simp
  childRatio_le {k} _ _ := by simp
  sibling_disjoint_interior σ i j hij := by
    have h1 : realToEuclid1 '' F.interval (σ.snoc i) =
        realToEuclid1.toHomeomorph '' F.interval (σ.snoc i) := rfl
    have h2 : realToEuclid1 '' F.interval (σ.snoc j) =
        realToEuclid1.toHomeomorph '' F.interval (σ.snoc j) := rfl
    rw [h1, h2, ← realToEuclid1.toHomeomorph.image_interior,
      ← realToEuclid1.toHomeomorph.image_interior, F.interior_interval, F.interior_interval]
    exact Set.disjoint_image_of_injective realToEuclid1.toHomeomorph.injective
      (F.sibling_disjoint_interior σ i j hij)

/-- The limit set of `F.toCantorLikeStructure` equals the isometric image
`realToEuclid1 '' F.limitSet`. -/
theorem HomogeneousMoranStructure.limitSet_toCantorLikeStructure {n : ℕ → ℕ} {c : ℕ → ℝ}
    (F : HomogeneousMoranStructure n c) {cStar : ℝ} (hcStar : 0 < cStar)
    (hc : ∀ k ≥ 1, cStar ≤ c k) :
    (F.toCantorLikeStructure hcStar hc).limitSet = realToEuclid1 '' F.limitSet := by
  ext y
  obtain ⟨x, rfl⟩ := realToEuclid1.surjective y
  rw [CantorLikeStructure.mem_limitSet_iff, realToEuclid1.injective.mem_set_image,
    F.mem_limitSet_iff]
  simp only [toCantorLikeStructure, realToEuclid1.injective.mem_set_image]

/-- Any homogeneous Moran set $E \in \mathcal{M}(I, \{n_k\}, \{c_k\})$ with
$c_* = \inf_{k \ge 1} c_k > 0$ embeds isometrically into $\mathbb{R}^1$ as a Cantor-like set in
$\mathcal{C}(I, \{c_k\}, \{n_k\}, \{0\})$. -/
theorem isCantorLikeSet_of_isHomogeneousMoranSet {I E : Set ℝ} {n : ℕ → ℕ} {c : ℕ → ℝ}
    (hE : IsHomogeneousMoranSet I n c E) {cStar : ℝ} (hcStar : 0 < cStar)
    (hc : ∀ k ≥ 1, cStar ≤ c k) :
    IsCantorLikeSet (realToEuclid1 '' I) c n (fun _ ↦ 0) (realToEuclid1 '' E) := by
  obtain ⟨F, rfl, rfl⟩ := hE
  refine ⟨F.toCantorLikeStructure hcStar hc, ?_, F.limitSet_toCantorLikeStructure hcStar hc⟩
  simp [CantorLikeStructure.baseSet, HomogeneousMoranStructure.toCantorLikeStructure,
    F.interval_nil]

end CantorLike

/-! ### Concrete Intended-Domain Witnesses in $\mathbb{R}$ and $\mathbb{R}^2$ -/

section Witnesses

/-- Left endpoint of the $k$-level middle-third Cantor interval indexed by
$\sigma \in \{0, 1\}^k$. -/
noncomputable def middleThirdLeft : ∀ {k : ℕ}, Word (fun _ ↦ 2) k → ℝ
  | 0, _ => 0
  | k + 1, σ => middleThirdLeft (σ.take (Nat.le_succ k)) +
      (2 * ((σ (Fin.last k)).1 : ℝ)) / (3 : ℝ) ^ (k + 1)

/-- Concrete intended-domain witness in $\mathbb{R}$: the classical middle-third Cantor set as a
homogeneous Moran structure on $[0, 1]$ with $n_k = 2$ and $c_k = 1/3$. -/
noncomputable def middleThirdMoranStructure :
    HomogeneousMoranStructure (fun _ ↦ 2) (fun _ ↦ 1 / 3) where
  left0 := 0
  right0 := 1
  left0_lt_right0 := zero_lt_one
  two_le_n := fun _ _ ↦ le_rfl
  c_pos := fun _ _ ↦ by norm_num
  n_mul_c_lt_one := fun _ _ ↦ by norm_num
  left σ := middleThirdLeft σ
  right {k} σ := middleThirdLeft σ + (1 / 3 : ℝ) ^ k
  left_nil := rfl
  right_nil := by simp [middleThirdLeft]
  child_left_ge {k} σ i := by
    simp only [middleThirdLeft, Word.take_snoc_self, Word.snoc_last]
    have hi : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    have hpow : (0 : ℝ) < (3 : ℝ) ^ (k + 1) := by positivity
    linarith [div_nonneg (mul_nonneg zero_le_two hi) hpow.le]
  child_right_le {k} σ i := by
    simp only [middleThirdLeft, Word.take_snoc_self, Word.snoc_last]
    have hi : (i.1 : ℝ) ≤ 1 := by
      have : i.1 ≤ 1 := Nat.lt_succ_iff.mp i.2
      exact_mod_cast this
    have hpow : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    have h3 : (1 / 3 : ℝ) ^ (k + 1) = (1 / 3 : ℝ) ^ k / 3 := by rw [pow_succ]; ring
    have hinv : (1 : ℝ) / (3 : ℝ) ^ (k + 1) = (1 / 3 : ℝ) ^ k / 3 := by
      rw [one_div_pow, pow_succ]; ring
    rw [h3]
    have hdiv : 2 * (i.1 : ℝ) / (3 : ℝ) ^ (k + 1) ≤ 2 * (1 / 3 : ℝ) ^ k / 3 := by
      calc 2 * (i.1 : ℝ) / (3 : ℝ) ^ (k + 1)
        _ = (2 * (i.1 : ℝ)) * (1 / (3 : ℝ) ^ (k + 1)) := by ring
        _ = (2 * (i.1 : ℝ)) * ((1 / 3 : ℝ) ^ k / 3) := by rw [hinv]
        _ ≤ (2 * 1) * ((1 / 3 : ℝ) ^ k / 3) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 2 * (1 / 3 : ℝ) ^ k / 3 := by ring
    linarith
  sibling_disjoint_interior {k} σ i j hij := by
    simp only [middleThirdLeft, Word.take_snoc_self, Word.snoc_last, Set.disjoint_iff]
    rintro x ⟨hx1, hx2⟩
    have hpow : (0 : ℝ) < (3 : ℝ) ^ (k + 1) := by positivity
    have h13 : (1 / 3 : ℝ) ^ (k + 1) = 1 / (3 : ℝ) ^ (k + 1) := one_div_pow 3 (k + 1)
    rw [h13] at hx1 hx2
    have h12 : (1 : ℝ) / (3 : ℝ) ^ (k + 1) < 2 / (3 : ℝ) ^ (k + 1) :=
      div_lt_div_of_pos_right one_lt_two hpow
    have hcases : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) := by omega
    rcases hcases with ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
    · simp only [hi0, hj1, Nat.cast_zero, Nat.cast_one, mul_zero, zero_div, add_zero,
        mul_one] at hx1 hx2
      linarith [hx1.2, hx2.1]
    · simp only [hi1, hj0, Nat.cast_zero, Nat.cast_one, mul_zero, zero_div, add_zero,
        mul_one] at hx1 hx2
      linarith [hx2.2, hx1.1]
  length_child {k} σ i := by
    simp only [add_sub_cancel_left, pow_succ]
    ring

/-- The middle-third Cantor set is a homogeneous Moran set in
$\mathcal{M}([0,1], \{2\}, \{1/3\})$. -/
theorem isHomogeneousMoranSet_middleThird :
    IsHomogeneousMoranSet (Icc (0 : ℝ) 1) (fun _ ↦ 2) (fun _ ↦ 1 / 3)
      middleThirdMoranStructure.limitSet :=
  ⟨middleThirdMoranStructure, rfl, rfl⟩

/-- Corner offset vector in $\mathbb{R}^2$ for the four-corner Cantor set
($n_k = 4$, $c_k = 1/3$). -/
noncomputable def fourCornerOffset (j : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![if j.1 % 2 = 0 then (0 : ℝ) else 2 / 3, if j.1 / 2 = 0 then (0 : ℝ) else 2 / 3]

/-- Bottom-left corner of the $k$-level four-corner square in $\mathbb{R}^2$. -/
noncomputable def fourCornerOrigin : ∀ {k : ℕ}, Word (fun _ ↦ 4) k → EuclideanSpace ℝ (Fin 2)
  | 0, _ => 0
  | k + 1, σ => fourCornerOrigin (σ.take (Nat.le_succ k)) +
      ((1 / 3 : ℝ) ^ k) • fourCornerOffset (σ (Fin.last k))

/-- The axis-aligned closed square in $\mathbb{R}^2$ with bottom-left corner $p$ and side $s$. -/
def planarSquare (p : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, x i ∈ Icc (p i) (p i + s)}

private lemma planarSquare_isCompact (p : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    IsCompact (planarSquare p s) := by
  have h : planarSquare p s =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ''
        Set.pi Set.univ (fun i : Fin 2 ↦ Icc (p i) (p i + s)) := by
    ext x
    simp only [planarSquare, mem_ofPred_eq, mem_image, mem_univ_pi]
    constructor
    · intro hx
      exact ⟨EuclideanSpace.equiv (Fin 2) ℝ x, hx, by simp⟩
    · rintro ⟨v, hv, rfl⟩ i
      exact hv i
  rw [h]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous

private lemma planarSquare_interior_nonempty (p : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s) :
    (interior (planarSquare p s)).Nonempty := by
  let c : EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p 0 + s / 2, p 1 + s / 2]
  have hc0 : c 0 = p 0 + s / 2 := rfl
  have hc1 : c 1 = p 1 + s / 2 := rfl
  refine ⟨c, mem_interior.mpr ⟨Metric.ball c (s / 2), fun x hx i ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (half_pos hs)⟩⟩
  have hcoord : |x i - c i| < s / 2 :=
    (PiLp.norm_apply_le (x - c) i).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
  fin_cases i
  · change x 0 ∈ Icc (p 0) (p 0 + s)
    change |x 0 - c 0| < s / 2 at hcoord
    rw [hc0] at hcoord
    exact ⟨by linarith [(abs_lt.mp hcoord).1], by linarith [(abs_lt.mp hcoord).2]⟩
  · change x 1 ∈ Icc (p 1) (p 1 + s)
    change |x 1 - c 1| < s / 2 at hcoord
    rw [hc1] at hcoord
    exact ⟨by linarith [(abs_lt.mp hcoord).1], by linarith [(abs_lt.mp hcoord).2]⟩

private lemma fourCornerOffset_apply_zero (j : Fin 4) :
    fourCornerOffset j 0 = if j.1 % 2 = 0 then (0 : ℝ) else 2 / 3 := rfl

private lemma fourCornerOffset_apply_one (j : Fin 4) :
    fourCornerOffset j 1 = if j.1 / 2 = 0 then (0 : ℝ) else 2 / 3 := rfl

/-- Concrete intended-domain witness in $\mathbb{R}^2$: the four-corner Cantor-like set in
`EuclideanSpace ℝ (Fin 2)` with $n_k = 4$, $c_k = 1/3$, and $a_k = 0$. -/
noncomputable def planarFourCornerCantorLikeStructure :
    CantorLikeStructure 2 (fun _ ↦ 1 / 3) (fun _ ↦ 4) (fun _ ↦ 0) where
  d_pos := by norm_num
  a_nonneg := fun _ _ ↦ le_rfl
  summable_a := summable_zero
  two_le_n := fun _ _ ↦ by norm_num
  c_lt_one := fun _ _ ↦ by norm_num
  cStar := 1 / 3
  cStar_pos := by norm_num
  cStar_le_c := fun _ _ ↦ le_rfl
  cell {k} σ := planarSquare (fourCornerOrigin σ) ((1 / 3 : ℝ) ^ k)
  isCompact_base := planarSquare_isCompact 0 1
  interior_base_nonempty := planarSquare_interior_nonempty 0 zero_lt_one
  child_subset {k} σ j x hx i := by
    have hpow : (0 : ℝ) < (1 / 3 : ℝ) ^ k := by positivity
    simp only [planarSquare, mem_ofPred_eq, fourCornerOrigin, Word.take_snoc_self, Word.snoc_last,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Icc] at hx ⊢
    have hxi := hx i
    have hoff : 0 ≤ fourCornerOffset j i ∧ fourCornerOffset j i ≤ 2 / 3 := by
      fin_cases i
      · change 0 ≤ fourCornerOffset j 0 ∧ fourCornerOffset j 0 ≤ 2 / 3
        rw [fourCornerOffset_apply_zero]; split_ifs <;> constructor <;> norm_num
      · change 0 ≤ fourCornerOffset j 1 ∧ fourCornerOffset j 1 ≤ 2 / 3
        rw [fourCornerOffset_apply_one]; split_ifs <;> constructor <;> norm_num
    rw [pow_succ] at hxi
    exact ⟨by nlinarith [hxi.1, hoff.1], by nlinarith [hxi.2, hoff.2]⟩
  childRatio _ _ := 1 / 3
  child_similar {k} σ j := by
    let p := fourCornerOrigin σ
    let off := fourCornerOffset j
    let shift : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • p + (3 * (1 / 3 : ℝ) ^ k) • off
    refine ⟨by norm_num, IsometryEquiv.vaddConst shift, ?_⟩
    ext y
    simp only [mem_image, IsometryEquiv.vaddConst_apply, vadd_eq_add, planarSquare, mem_ofPred_eq,
      fourCornerOrigin, Word.take_snoc_self, Word.snoc_last]
    constructor
    · intro hy
      let x : EuclideanSpace ℝ (Fin 2) := (3 : ℝ) • y - shift
      refine ⟨x, fun i ↦ ?_, ?_⟩
      · have hyi := hy i
        simp only [x, shift, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          mem_Icc, pow_succ] at hyi ⊢
        exact ⟨by linarith [hyi.1], by linarith [hyi.2]⟩
      · ext i
        simp only [x, shift, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
    · rintro ⟨x, hx, rfl⟩ i
      have hxi := hx i
      simp only [shift, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Icc, pow_succ] at hxi ⊢
      exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  childRatio_ge _ _ := by norm_num
  childRatio_le _ _ := by norm_num
  sibling_disjoint_interior {k} σ j₁ j₂ hne := by
    rw [Set.disjoint_iff]
    rintro x ⟨hx1, hx2⟩
    have h1 : x ∈ planarSquare (fourCornerOrigin (σ.snoc j₁)) ((1 / 3 : ℝ) ^ (k + 1)) :=
      interior_subset hx1
    have h2 : x ∈ planarSquare (fourCornerOrigin (σ.snoc j₂)) ((1 / 3 : ℝ) ^ (k + 1)) :=
      interior_subset hx2
    have hpow : (0 : ℝ) < (1 / 3 : ℝ) ^ k := by positivity
    have hdiff : ∃ i : Fin 2,
        (fourCornerOffset j₁ i = 0 ∧ fourCornerOffset j₂ i = 2 / 3) ∨
        (fourCornerOffset j₁ i = 2 / 3 ∧ fourCornerOffset j₂ i = 0) := by
      by_cases hm : j₁.1 % 2 = j₂.1 % 2
      · refine ⟨1, ?_⟩
        rw [fourCornerOffset_apply_one, fourCornerOffset_apply_one]
        have hd : j₁.1 / 2 ≠ j₂.1 / 2 := fun h ↦ hne (Fin.ext (by omega))
        have h01 : (j₁.1 / 2 = 0 ∧ j₂.1 / 2 = 1) ∨ (j₁.1 / 2 = 1 ∧ j₂.1 / 2 = 0) := by omega
        rcases h01 with ⟨h0, h1⟩ | ⟨h1, h0⟩
        · exact Or.inl ⟨by simp [h0], by simp [h1]⟩
        · exact Or.inr ⟨by simp [h1], by simp [h0]⟩
      · refine ⟨0, ?_⟩
        rw [fourCornerOffset_apply_zero, fourCornerOffset_apply_zero]
        have h01 : (j₁.1 % 2 = 0 ∧ j₂.1 % 2 = 1) ∨ (j₁.1 % 2 = 1 ∧ j₂.1 % 2 = 0) := by omega
        rcases h01 with ⟨h0, h1⟩ | ⟨h1, h0⟩
        · exact Or.inl ⟨by simp [h0], by simp [h1]⟩
        · exact Or.inr ⟨by simp [h1], by simp [h0]⟩
    obtain ⟨i, h01⟩ := hdiff
    have h1i := h1 i
    have h2i := h2 i
    simp only [fourCornerOrigin, Word.take_snoc_self, Word.snoc_last, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, mem_Icc, pow_succ] at h1i h2i
    rcases h01 with ⟨h0, h23⟩ | ⟨h23, h0⟩
    · rw [h0] at h1i; rw [h23] at h2i; nlinarith [h1i.2, h2i.1]
    · rw [h23] at h1i; rw [h0] at h2i; nlinarith [h2i.2, h1i.1]

/-- The planar four-corner Cantor set is a Cantor-like set in $\mathbb{R}^2$. -/
theorem isCantorLikeSet_planarFourCorner :
    IsCantorLikeSet (planarSquare 0 1) (fun _ ↦ 1 / 3) (fun _ ↦ 4) (fun _ ↦ 0)
      planarFourCornerCantorLikeStructure.limitSet :=
  ⟨planarFourCornerCantorLikeStructure, rfl, rfl⟩

end Witnesses

end Papers.arxiv_2407_14837

end
