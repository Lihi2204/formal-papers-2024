module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoshana Abramovich, "More on Jensen
   functional and convexity", arXiv:2405.15680, https://arxiv.org/abs/2405.15680. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15680.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-Dimension Iterative Refinements of the Normalized Jensen Functional

This module formalizes under standard Lean axioms the fixed-dimension multi-step lower and upper
refinements of Dragomir's inequality for the normalized Jensen functional from Sections 1 and 2 of
Shoshana Abramovich, *"More on Jensen functional and convexity"* (`arXiv:2405.15680v1`):

* the minimum-ratio attaining index set `minAttainingSet`, its cardinality `minAttainingCount`,
  and the fixed-dimension recursive iterates `minIterWeights`, `minIterPoints`, and `minIterRatio`,
  together with simplex, convex-closure, barycenter, and telescoping invariants;
* the $N$-step variable-weight lower refinement for convex functions on arbitrary convex sets in a
  real vector space and on real intervals $[a, b)$ and $[a, \infty)$, together with constant-weight
  and uniform-weight specializations;
* the repaired fixed-dimension maximum-ratio recursive iterates `maxIterWeights`, `maxIterPoints`,
  and `maxIterRatio`, establishing unique persistence of the initial maximizer $j_1$ across all
  subsequent steps, the closed-form ratio product formula
  $M_k = p_{j_1, 1} / \prod_{m=1}^k q_{j_1, m}$, and the $N$-step upper bound via reverse-Jensen
  convexity;
* a concrete counterexample showing that the literal index $q_{i, k}$ in the first branch of the
  printed maximum-ratio recursion violates both weight normalization and the closed-form ratio
  product formula, alongside a joint multi-step non-vacuity benchmark on $[0, 4]$.

## Main declarations

* `Papers.«arxiv-2405.15680».minAttainingSet`, `Papers.«arxiv-2405.15680».minAttainingCount`:
  attaining index set $\{i : p_i / q_i = \min_j (p_j / q_j)\}$ and its cardinality $s$.
* `Papers.«arxiv-2405.15680».minIterWeights`, `Papers.«arxiv-2405.15680».minIterPoints`,
  `Papers.«arxiv-2405.15680».minIterRatio`: fixed-dimension minimum-ratio recursive iterates.
* `Papers.«arxiv-2405.15680».sub_sum_minIterRatio_mul_jensenFunctional_nonneg`: variable-weight
  $N$-step lower refinement of the normalized Jensen functional, with interval specializations
  `sub_sum_minIterRatio_mul_jensenFunctional_nonneg_Ico`,
  `sub_sum_minIterRatio_mul_jensenFunctional_nonneg_of_mem_Ico`,
  `sub_sum_minIterRatio_mul_jensenFunctional_nonneg_Ici`, and
  `sub_sum_minIterRatio_mul_jensenFunctional_nonneg_of_mem_Ici`.
* `Papers.«arxiv-2405.15680».sub_sum_const_minIterRatio_mul_jensenFunctional_nonneg`:
  constant-weight $N$-step lower refinement, with interval specializations and Sababheh's
  uniform-weight corollary
  `sub_sum_uniform_minIterRatio_mul_jensenFunctional_nonneg`.
* `Papers.«arxiv-2405.15680».maxIterWeights`, `Papers.«arxiv-2405.15680».maxIterPoints`,
  `Papers.«arxiv-2405.15680».maxIterRatio`: repaired fixed-dimension maximum-ratio recursive
  iterates.
* `Papers.«arxiv-2405.15680».maxIterWeights_unique_maximizer`,
  `Papers.«arxiv-2405.15680».maxIterRatio_eq_div_prod`: persistence of the unique maximizer $j_1$
  for $k \ge 1$ and the product formula $M_k = p_{j_1, 1} / \prod_{m=1}^k q_{j_1, m}$.
* `Papers.«arxiv-2405.15680».sub_sum_maxIterRatio_mul_jensenFunctional_nonpos_and_eq`,
  `Papers.«arxiv-2405.15680».sub_sum_maxIterRatio_mul_jensenFunctional_nonpos_and_eq_Icc`:
  variable-weight $N$-step upper bound and closed-form ratio identity.
* `Papers.«arxiv-2405.15680».sub_sum_const_maxIterRatio_mul_jensenFunctional_nonpos_and_eq`,
  `Papers.«arxiv-2405.15680».sub_sum_const_maxIterRatio_mul_jensenFunctional_nonpos_and_eq_Ico`,
  `Papers.«arxiv-2405.15680».sub_sum_const_maxIterRatio_mul_jensenFunctional_nonpos_and_eq_Ici`:
  constant-weight $N$-step upper bound and geometric ratio identity $M_k = p_{j_1, 1} / q_{j_1}^k$.
* `Papers.«arxiv-2405.15680».literalEq25Weights`,
  `Papers.«arxiv-2405.15680».counterexample_theorem7_literal_eq25`: counterexample to the literal
  printed index $q_{i, k}$ in the first branch of equation (2.5).
* `Papers.«arxiv-2405.15680».nonvacuity_benchmark_fixedDim_two_step`: concrete $N = 2$, $n = 3$
  quadratic benchmark on $[0, 4]$ witnessing strict positivity of all multi-step refinement terms.

## Source correspondence

* Minimum-ratio recursion (`\label{2.1}`, `\label{2.2}`, `main.tex` lines 113–145 and 285–318) ↔
  `minAttainingSet`, `minAttainingCount`, `minIterWeights`, `minIterPoints`, `minIterRatio`.
* Theorem 6 (`\label{Th6}`, `\label{2.3}`, `main.tex` lines 324–343) ↔
  `sub_sum_minIterRatio_mul_jensenFunctional_nonneg_Ico`,
  `sub_sum_minIterRatio_mul_jensenFunctional_nonneg_Ici` (and general convex-set version
  `sub_sum_minIterRatio_mul_jensenFunctional_nonneg`).
* Theorem 2 (`\label{Th2}`, `\label{1.1}`, `main.tex` lines 147–166 and 345–348) ↔
  `sub_sum_const_minIterRatio_mul_jensenFunctional_nonneg_Ico`,
  `sub_sum_const_minIterRatio_mul_jensenFunctional_nonneg_Ici`,
  `sub_sum_const_minIterRatio_mul_jensenFunctional_nonneg`, and Sababheh's specialization
  `sub_sum_uniform_minIterRatio_mul_jensenFunctional_nonneg`.
* Maximum-ratio recursion (`\label{2.4}`, `\label{2.5}`, `main.tex` lines 171–195 and 356–383) ↔
  `maxIterWeights`, `maxIterPoints`, `maxIterRatio`.
* Theorem 7 (`\label{Th7}`, `\label{2.6}`, `\label{2.7}`, `main.tex` lines 386–407) ↔
  `sub_sum_maxIterRatio_mul_jensenFunctional_nonpos_and_eq_Icc` (and general convex-set version
  `sub_sum_maxIterRatio_mul_jensenFunctional_nonpos_and_eq`).
* Theorem 3 (`\label{Th3}`, `main.tex` lines 198–217) ↔
  `sub_sum_const_maxIterRatio_mul_jensenFunctional_nonpos_and_eq_Ico`,
  `sub_sum_const_maxIterRatio_mul_jensenFunctional_nonpos_and_eq_Ici`, and
  `sub_sum_const_maxIterRatio_mul_jensenFunctional_nonpos_and_eq`.
-/

public section

namespace Papers.arxiv_2405_15680

/-! ### Minimum-Ratio Attaining Set and Fixed-Dimension Minimum-Ratio Iterates -/

/-- Set of coordinates $i \in \mathrm{Fin}\,n$ at which the coordinatewise ratio $p_i / q_i$
attains its minimum `minRatio p q`. -/
noncomputable def minAttainingSet {n : ℕ} (p q : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ p i / q i = minRatio p q)

/-- Number $s = |\text{`minAttainingSet p q`}|$ of coordinates attaining `minRatio p q`. -/
noncomputable def minAttainingCount {n : ℕ} (p q : Fin n → ℝ) : ℕ :=
  (minAttainingSet p q).card

/-- Fixed-dimension recursive weight sequence for the minimum-ratio refinement, starting at $p_1$
for step $0$ and splitting $m_k = \min_i (p_{i,k} / q_{i,k})$ equally across all
`minAttainingCount` attaining coordinates while subtracting $m_k q_{i,k}$ elsewhere. -/
noncomputable def minIterWeights {n : ℕ} (p₁ : Fin n → ℝ) (q : ℕ → Fin n → ℝ) :
    ℕ → Fin n → ℝ
  | 0 => p₁
  | k + 1 =>
    let pk := minIterWeights p₁ q k
    let qk := q k
    let mk := minRatio pk qk
    let sk := minAttainingCount pk qk
    fun i ↦ if pk i / qk i = mk then mk / (sk : ℝ) else pk i - mk * qk i

/-- Fixed-dimension recursive point sequence for the minimum-ratio refinement, starting at $x_1$
for step $0$ and replacing every coordinate attaining $m_k = \min_i (p_{i,k} / q_{i,k})$ by the
$q_k$-barycenter $\sum_j q_{j,k} x_{j,k}$. -/
noncomputable def minIterPoints {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (p₁ : Fin n → ℝ) (x₁ : Fin n → E) (q : ℕ → Fin n → ℝ) : ℕ → Fin n → E
  | 0 => x₁
  | k + 1 =>
    let pk := minIterWeights p₁ q k
    let xk := minIterPoints p₁ x₁ q k
    let qk := q k
    let mk := minRatio pk qk
    fun i ↦ if pk i / qk i = mk then ∑ j : Fin n, qk j • xk j else xk i

/-- Minimum coordinatewise ratio $m_k = \min_i (p_{i,k} / q_{i,k})$ at 0-based step $k$ of the
fixed-dimension minimum-ratio recursion. -/
noncomputable def minIterRatio {n : ℕ} (p₁ : Fin n → ℝ) (q : ℕ → Fin n → ℝ)
    (k : ℕ) : ℝ :=
  minRatio (minIterWeights p₁ q k) (q k)

section MinIterAPI

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

lemma minAttainingSet_def {n : ℕ} (p q : Fin n → ℝ) :
    minAttainingSet p q = Finset.univ.filter (fun i ↦ p i / q i = minRatio p q) := by rfl

lemma minAttainingCount_def {n : ℕ} (p q : Fin n → ℝ) :
    minAttainingCount p q = (minAttainingSet p q).card := by rfl

@[simp]
lemma mem_minAttainingSet {n : ℕ} {p q : Fin n → ℝ} {i : Fin n} :
    i ∈ minAttainingSet p q ↔ p i / q i = minRatio p q := by simp [minAttainingSet]

lemma minAttainingSet_nonempty {n : ℕ} (p q : Fin n → ℝ)
    (h : (Finset.univ : Finset (Fin n)).Nonempty) :
    (minAttainingSet p q).Nonempty :=
  let ⟨i, hi⟩ := exists_eq_minRatio_of_nonempty p q h
  ⟨i, mem_minAttainingSet.mpr hi⟩

lemma minAttainingCount_pos {n : ℕ} (p q : Fin n → ℝ) (hn : 0 < n) :
    0 < minAttainingCount p q :=
  Finset.card_pos.mpr (minAttainingSet_nonempty p q ⟨⟨0, hn⟩, Finset.mem_univ _⟩)

lemma minAttainingCount_pos_of_sum_eq_one {n : ℕ} {w : Fin n → ℝ} (p q : Fin n → ℝ)
    (hw : ∑ i : Fin n, w i = 1) :
    0 < minAttainingCount p q :=
  minAttainingCount_pos p q (pos_of_sum_eq_one hw)

@[simp]
lemma minIterWeights_zero {n : ℕ} (p₁ : Fin n → ℝ) (q : ℕ → Fin n → ℝ) :
    minIterWeights p₁ q 0 = p₁ := by rfl

@[simp]
lemma minIterWeights_succ {n : ℕ} (p₁ : Fin n → ℝ) (q : ℕ → Fin n → ℝ) (k : ℕ) (i : Fin n) :
    minIterWeights p₁ q (k + 1) i =
      if minIterWeights p₁ q k i / q k i = minRatio (minIterWeights p₁ q k) (q k) then
        minRatio (minIterWeights p₁ q k) (q k) /
          (minAttainingCount (minIterWeights p₁ q k) (q k) : ℝ)
      else
        minIterWeights p₁ q k i - minRatio (minIterWeights p₁ q k) (q k) * q k i := by rfl

lemma minIterWeights_succ_def {n : ℕ} (p₁ : Fin n → ℝ) (q : ℕ → Fin n → ℝ) (k : ℕ) :
    minIterWeights p₁ q (k + 1) = fun i ↦
      if minIterWeights p₁ q k i / q k i = minRatio (minIterWeights p₁ q k) (q k) then
        minRatio (minIterWeights p₁ q k) (q k) /
          (minAttainingCount (minIterWeights p₁ q k) (q k) : ℝ)
      else
        minIterWeights p₁ q k i - minRatio (minIterWeights p₁ q k) (q k) * q k i := by rfl

@[simp]
lemma minIterPoints_zero {n : ℕ} (p₁ : Fin n → ℝ) (x₁ : Fin n → E) (q : ℕ → Fin n → ℝ) :
    minIterPoints p₁ x₁ q 0 = x₁ := by rfl

@[simp]
lemma minIterPoints_succ {n : ℕ} (p₁ : Fin n → ℝ) (x₁ : Fin n → E) (q : ℕ → Fin n → ℝ)
    (k : ℕ) (i : Fin n) :
    minIterPoints p₁ x₁ q (k + 1) i =
      if minIterWeights p₁ q k i / q k i = minRatio (minIterWeights p₁ q k) (q k) then
        ∑ j : Fin n, q k j • minIterPoints p₁ x₁ q k j
      else minIterPoints p₁ x₁ q k i := by rfl

lemma minIterPoints_succ_def {n : ℕ} (p₁ : Fin n → ℝ) (x₁ : Fin n → E) (q : ℕ → Fin n → ℝ)
    (k : ℕ) :
    minIterPoints p₁ x₁ q (k + 1) = fun i ↦
      if minIterWeights p₁ q k i / q k i = minRatio (minIterWeights p₁ q k) (q k) then
        ∑ j : Fin n, q k j • minIterPoints p₁ x₁ q k j
      else minIterPoints p₁ x₁ q k i := by rfl

@[simp]
lemma minIterRatio_def {n : ℕ} (p₁ : Fin n → ℝ) (q : ℕ → Fin n → ℝ) (k : ℕ) :
    minIterRatio p₁ q k = minRatio (minIterWeights p₁ q k) (q k) := by rfl

/-! #### Single-Step and Multi-Step Invariants for the Minimum-Ratio Update -/

private lemma sum_compl_minAttainingSet_sub_smul {M : Type*} [AddCommMonoid M] [Module ℝ M]
    {n : ℕ} {p q : Fin n → ℝ} (g : Fin n → M) (hq : ∀ i, 0 < q i) :
    ∑ i ∈ (minAttainingSet p q)ᶜ, (p i - minRatio p q * q i) • g i =
      ∑ i : Fin n, (p i - minRatio p q * q i) • g i := by
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [Finset.mem_compl, not_not, mem_minAttainingSet] at hi
  rw [(sub_minRatio_mul_eq_zero_iff (hq i)).mpr hi, zero_smul]

/-- Single-step nonnegativity preservation for `minIterWeights`. -/
lemma minIterWeights_succ_nonneg {n : ℕ} {p₁ : Fin n → ℝ} {q : ℕ → Fin n → ℝ} {k : ℕ}
    (hpk : ∀ i, 0 ≤ minIterWeights p₁ q k i) (hqk : ∀ i, 0 < q k i) (i : Fin n) :
    0 ≤ minIterWeights p₁ q (k + 1) i := by
  rw [minIterWeights_succ]
  split_ifs
  · exact div_nonneg (minRatio_nonneg hpk hqk) (Nat.cast_nonneg _)
  · exact sub_minRatio_mul_nonneg (hqk i)

private lemma minIter_succ_weighted_smul_eq {M : Type*} [AddCommGroup M] [Module ℝ M]
    {n : ℕ} {p₁ : Fin n → ℝ} {q : ℕ → Fin n → ℝ} {k : ℕ}
    (g : Fin n → M) (b : M)
    (hpk_sum : ∑ i : Fin n, minIterWeights p₁ q k i = 1) (hqk : ∀ i, 0 < q k i) :
    (∑ i : Fin n, minIterWeights p₁ q (k + 1) i •
        (if minIterWeights p₁ q k i / q k i = minRatio (minIterWeights p₁ q k) (q k) then b
         else g i)) =
      minRatio (minIterWeights p₁ q k) (q k) • b +
        ∑ i : Fin n, (minIterWeights p₁ q k i - minRatio (minIterWeights p₁ q k) (q k) * q k i) •
          g i := by
  let pk := minIterWeights p₁ q k
  let qk := q k
  let mk := minRatio pk qk
  let S := minAttainingSet pk qk
  have hs_pos : (0 : ℝ) < (minAttainingCount pk qk : ℝ) :=
    Nat.cast_pos.mpr (minAttainingCount_pos_of_sum_eq_one pk qk hpk_sum)
  rw [← Finset.sum_add_sum_compl S]
  have hS : ∑ i ∈ S, minIterWeights p₁ q (k + 1) i • (if pk i / qk i = mk then b else g i) =
      mk • b := by
    have hcongr : ∑ i ∈ S, minIterWeights p₁ q (k + 1) i • (if pk i / qk i = mk then b else g i) =
        ∑ _i ∈ S, (mk / (minAttainingCount pk qk : ℝ)) • b := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : pk i / qk i = mk := mem_minAttainingSet.mp hi
      simp only [minIterWeights_succ, pk, qk, mk, hi', ↓reduceIte]
    rw [hcongr, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← minAttainingCount_def,
      mul_div_cancel₀ _ hs_pos.ne']
  have hSc : ∑ i ∈ Sᶜ, minIterWeights p₁ q (k + 1) i • (if pk i / qk i = mk then b else g i) =
      ∑ i : Fin n, (pk i - mk * qk i) • g i := by
    have hcongr : ∑ i ∈ Sᶜ, minIterWeights p₁ q (k + 1) i • (if pk i / qk i = mk then b else g i) =
        ∑ i ∈ Sᶜ, (pk i - mk * qk i) • g i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : pk i / qk i ≠ mk := by simpa [S, mem_minAttainingSet] using hi
      simp only [minIterWeights_succ, pk, qk, mk, hi', ↓reduceIte]
    rw [hcongr, sum_compl_minAttainingSet_sub_smul g hqk]
  exact congrArg₂ (· + ·) hS hSc

/-- Single-step sum-to-one preservation for `minIterWeights`. -/
lemma minIterWeights_succ_sum_eq_one {n : ℕ} {p₁ : Fin n → ℝ} {q : ℕ → Fin n → ℝ} {k : ℕ}
    (hpk_sum : ∑ i : Fin n, minIterWeights p₁ q k i = 1)
    (hqk : ∀ i, 0 < q k i) (hqk_sum : ∑ i : Fin n, q k i = 1) :
    ∑ i : Fin n, minIterWeights p₁ q (k + 1) i = 1 := by
  have h := minIter_succ_weighted_smul_eq (fun _ : Fin n ↦ (1 : ℝ)) (1 : ℝ) hpk_sum hqk
  simp only [ite_self, smul_eq_mul, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hpk_sum, hqk_sum] at h
  linarith

/-- Single-step barycenter preservation for `minIterWeights` and `minIterPoints`. -/
lemma minIter_succ_barycenter_eq {n : ℕ} {p₁ : Fin n → ℝ} {x₁ : Fin n → E}
    {q : ℕ → Fin n → ℝ} {k : ℕ}
    (hpk_sum : ∑ i : Fin n, minIterWeights p₁ q k i = 1) (hqk : ∀ i, 0 < q k i) :
    ∑ i : Fin n, minIterWeights p₁ q (k + 1) i • minIterPoints p₁ x₁ q (k + 1) i =
      ∑ i : Fin n, minIterWeights p₁ q k i • minIterPoints p₁ x₁ q k i := by
  have h := minIter_succ_weighted_smul_eq (minIterPoints p₁ x₁ q k)
    (∑ j : Fin n, q k j • minIterPoints p₁ x₁ q k j) hpk_sum hqk
  simp only [← minIterPoints_succ] at h
  rw [h]
  simp only [Finset.smul_sum, sub_smul, Finset.sum_sub_distrib, mul_smul]
  abel

/-- Single-step Jensen telescoping identity for the minimum-ratio recursion. -/
lemma jensenFunctional_minIter_succ {n : ℕ} (f : E → ℝ) {p₁ : Fin n → ℝ} {x₁ : Fin n → E}
    {q : ℕ → Fin n → ℝ} {k : ℕ}
    (hpk_sum : ∑ i : Fin n, minIterWeights p₁ q k i = 1) (hqk : ∀ i, 0 < q k i) :
    jensenFunctional f (minIterPoints p₁ x₁ q (k + 1)) (minIterWeights p₁ q (k + 1)) =
      jensenFunctional f (minIterPoints p₁ x₁ q k) (minIterWeights p₁ q k) -
        minIterRatio p₁ q k * jensenFunctional f (minIterPoints p₁ x₁ q k) (q k) := by
  have hbary := minIter_succ_barycenter_eq (x₁ := x₁) hpk_sum hqk
  have hval : (∑ i : Fin n, minIterWeights p₁ q (k + 1) i *
        f (minIterPoints p₁ x₁ q (k + 1) i)) =
      (∑ i : Fin n, (minIterWeights p₁ q k i -
          minRatio (minIterWeights p₁ q k) (q k) * q k i) * f (minIterPoints p₁ x₁ q k i)) +
        minRatio (minIterWeights p₁ q k) (q k) *
          f (∑ j : Fin n, q k j • minIterPoints p₁ x₁ q k j) := by
    have h := minIter_succ_weighted_smul_eq (fun i ↦ f (minIterPoints p₁ x₁ q k i))
      (f (∑ j : Fin n, q k j • minIterPoints p₁ x₁ q k j)) hpk_sum hqk
    have hlhs : (∑ i : Fin n, minIterWeights p₁ q (k + 1) i *
          f (minIterPoints p₁ x₁ q (k + 1) i)) =
        ∑ i : Fin n, minIterWeights p₁ q (k + 1) i •
          (if minIterWeights p₁ q k i / q k i = minRatio (minIterWeights p₁ q k) (q k) then
            f (∑ j : Fin n, q k j • minIterPoints p₁ x₁ q k j)
           else f (minIterPoints p₁ x₁ q k i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [minIterPoints_succ, apply_ite f, smul_eq_mul]
    rw [hlhs, h, add_comm]
    simp only [smul_eq_mul]
  rw [minIterRatio_def]
  exact (jensenFunctional_sub_mul_eq f (minIterPoints p₁ x₁ q k) (minIterWeights p₁ q k) (q k)
    (minIterPoints p₁ x₁ q (k + 1)) (minIterWeights p₁ q (k + 1))
    (minRatio (minIterWeights p₁ q k) (q k)) hbary hval).symm

/-- For all $k \le N$, the recursively constructed weights `minIterWeights p₁ q k` remain
nonnegative and sum to $1$. -/
lemma minIterWeights_nonneg_and_sum_eq_one {n : ℕ} {p₁ : Fin n → ℝ} {q : ℕ → Fin n → ℝ}
    {N : ℕ} (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i : Fin n, p₁ i = 1)
    (hq_pos : ∀ k < N, ∀ i, 0 < q k i) (hq_sum : ∀ k < N, ∑ i : Fin n, q k i = 1) :
    ∀ k ≤ N, (∀ i, 0 ≤ minIterWeights p₁ q k i) ∧ ∑ i : Fin n, minIterWeights p₁ q k i = 1 := by
  intro k hk
  induction k with
  | zero => exact ⟨hp₁, hp₁_sum⟩
  | succ m ih =>
    have hm_lt : m < N := Nat.lt_of_succ_le hk
    obtain ⟨hpm, hpm_sum⟩ := ih hm_lt.le
    exact ⟨minIterWeights_succ_nonneg hpm (hq_pos m hm_lt),
      minIterWeights_succ_sum_eq_one hpm_sum (hq_pos m hm_lt) (hq_sum m hm_lt)⟩

lemma minIterWeights_nonneg {n : ℕ} {p₁ : Fin n → ℝ} {q : ℕ → Fin n → ℝ} {N : ℕ}
    (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i : Fin n, p₁ i = 1)
    (hq_pos : ∀ k < N, ∀ i, 0 < q k i) (hq_sum : ∀ k < N, ∑ i : Fin n, q k i = 1)
    {k : ℕ} (hk : k ≤ N) (i : Fin n) :
    0 ≤ minIterWeights p₁ q k i :=
  (minIterWeights_nonneg_and_sum_eq_one hp₁ hp₁_sum hq_pos hq_sum k hk).1 i

lemma minIterWeights_sum_eq_one {n : ℕ} {p₁ : Fin n → ℝ} {q : ℕ → Fin n → ℝ} {N : ℕ}
    (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i : Fin n, p₁ i = 1)
    (hq_pos : ∀ k < N, ∀ i, 0 < q k i) (hq_sum : ∀ k < N, ∑ i : Fin n, q k i = 1)
    {k : ℕ} (hk : k ≤ N) :
    ∑ i : Fin n, minIterWeights p₁ q k i = 1 :=
  (minIterWeights_nonneg_and_sum_eq_one hp₁ hp₁_sum hq_pos hq_sum k hk).2

/-- Convex-set closure of `minIterPoints p₁ x₁ q k` for all $k \le N$. -/
lemma minIterPoints_mem {C : Set E} {n : ℕ} {p₁ : Fin n → ℝ} {x₁ : Fin n → E}
    {q : ℕ → Fin n → ℝ} {N : ℕ} (hC : Convex ℝ C) (hx₁ : ∀ i, x₁ i ∈ C)
    (hq_pos : ∀ k < N, ∀ i, 0 < q k i) (hq_sum : ∀ k < N, ∑ i : Fin n, q k i = 1) :
    ∀ k ≤ N, ∀ i, minIterPoints p₁ x₁ q k i ∈ C := by
  intro k hk
  induction k with
  | zero => exact hx₁
  | succ m ih =>
    have hm_lt : m < N := Nat.lt_of_succ_le hk
    intro i; rw [minIterPoints_succ]; split_ifs
    · exact barycenter_mem hC (fun j ↦ (hq_pos m hm_lt j).le) (hq_sum m hm_lt) (ih hm_lt.le)
    · exact ih hm_lt.le i

/-- Barycenter invariance across all steps $k \le N$ of the minimum-ratio recursion. -/
lemma minIter_barycenter_eq {n : ℕ} {p₁ : Fin n → ℝ} {x₁ : Fin n → E}
    {q : ℕ → Fin n → ℝ} {N : ℕ} (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i : Fin n, p₁ i = 1)
    (hq_pos : ∀ k < N, ∀ i, 0 < q k i) (hq_sum : ∀ k < N, ∑ i : Fin n, q k i = 1) :
    ∀ k ≤ N,
      ∑ i : Fin n, minIterWeights p₁ q k i • minIterPoints p₁ x₁ q k i =
        ∑ i : Fin n, p₁ i • x₁ i := by
  intro k hk
  induction k with
  | zero => rfl
  | succ m ih =>
    have hm_lt : m < N := Nat.lt_of_succ_le hk
    rw [minIter_succ_barycenter_eq (minIterWeights_sum_eq_one hp₁ hp₁_sum hq_pos hq_sum hm_lt.le)
      (hq_pos m hm_lt), ih hm_lt.le]

/-- Exact $N$-step telescoping identity expressing
$J_n(f, \mathbf{x}_1, \mathbf{p}_1) - \sum_{k=0}^{N-1} m_k J_n(f, \mathbf{x}_k, \mathbf{q}_k)$
as the residual normalized Jensen functional $J_n(f, \mathbf{x}_N, \mathbf{p}_N)$. -/
lemma jensenFunctional_sub_sum_minIterRatio_eq {n : ℕ} (f : E → ℝ) {p₁ : Fin n → ℝ}
    {x₁ : Fin n → E} {q : ℕ → Fin n → ℝ} (N : ℕ)
    (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i : Fin n, p₁ i = 1)
    (hq_pos : ∀ k < N, ∀ i, 0 < q k i) (hq_sum : ∀ k < N, ∑ i : Fin n, q k i = 1) :
    jensenFunctional f x₁ p₁ -
        ∑ k ∈ Finset.range N,
          minIterRatio p₁ q k * jensenFunctional f (minIterPoints p₁ x₁ q k) (q k) =
      jensenFunctional f (minIterPoints p₁ x₁ q N) (minIterWeights p₁ q N) := by
  have hstep : ∀ k ≤ N,
      jensenFunctional f x₁ p₁ -
          ∑ m ∈ Finset.range k,
            minIterRatio p₁ q m * jensenFunctional f (minIterPoints p₁ x₁ q m) (q m) =
        jensenFunctional f (minIterPoints p₁ x₁ q k) (minIterWeights p₁ q k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < N := Nat.lt_of_succ_le hk
      rw [Finset.sum_range_succ, ← sub_sub, ih hm_lt.le,
        jensenFunctional_minIter_succ f
          (minIterWeights_sum_eq_one hp₁ hp₁_sum hq_pos hq_sum hm_lt.le) (hq_pos m hm_lt)]
  exact hstep N le_rfl

/-! ### Variable-Weight and Constant-Weight Multi-Step Lower Refinements -/

/-- Variable-weight $N$-step lower refinement of the normalized Jensen functional on a general
convex subset $C$ of a real vector space: for a convex function $f$ on $C$, initial points
$x_{i,1} \in C$, nonnegative normalized weights $p_1$, and strictly positive normalized weight
tuples $q_0, \dots, q_{N-1}$,
$$J_n(f, \mathbf{x}_1, \mathbf{p}_1) -
  \sum_{k=0}^{N-1} m_k J_n(f, \mathbf{x}_k, \mathbf{q}_k) \ge 0.$$ -/
theorem sub_sum_minIterRatio_mul_jensenFunctional_nonneg {C : Set E} {f : E → ℝ} {n : ℕ}
    {x₁ : Fin n → E} {p₁ : Fin n → ℝ} (hf : ConvexOn ℝ C f) (hx₁ : ∀ i, x₁ i ∈ C)
    (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i : Fin n, p₁ i = 1)
    (N : ℕ) {q : ℕ → Fin n → ℝ}
    (hq_pos : ∀ k < N, ∀ i, 0 < q k i) (hq_sum : ∀ k < N, ∑ i : Fin n, q k i = 1) :
    0 ≤ jensenFunctional f x₁ p₁ -
      ∑ k ∈ Finset.range N,
        minIterRatio p₁ q k * jensenFunctional f (minIterPoints p₁ x₁ q k) (q k) := by
  rw [jensenFunctional_sub_sum_minIterRatio_eq f N hp₁ hp₁_sum hq_pos hq_sum]
  exact jensenFunctional_nonneg hf
    (minIterWeights_nonneg hp₁ hp₁_sum hq_pos hq_sum le_rfl)
    (minIterWeights_sum_eq_one hp₁ hp₁_sum hq_pos hq_sum le_rfl)
    (minIterPoints_mem hf.1 hx₁ hq_pos hq_sum N le_rfl)

/-- Variable-weight $N$-step lower refinement on a half-open interval $[a, b)$ with initial
points $x_{i, 1} \in [a, b)$. -/
theorem sub_sum_minIterRatio_mul_jensenFunctional_nonneg_of_mem_Ico {a b : ℝ} {f : ℝ → ℝ}
    {n : ℕ} {x₁ p₁ : Fin n → ℝ} (hf : ConvexOn ℝ (Set.Ico a b) f)
    (hx₁ : ∀ i, x₁ i ∈ Set.Ico a b) (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i : Fin n, p₁ i = 1)
    (N : ℕ) {q : ℕ → Fin n → ℝ}
    (hq_pos : ∀ k < N, ∀ i, 0 < q k i) (hq_sum : ∀ k < N, ∑ i : Fin n, q k i = 1) :
    0 ≤ jensenFunctional f x₁ p₁ -
      ∑ k ∈ Finset.range N,
        minIterRatio p₁ q k * jensenFunctional f (minIterPoints p₁ x₁ q k) (q k) :=
  sub_sum_minIterRatio_mul_jensenFunctional_nonneg hf hx₁ hp₁ hp₁_sum N hq_pos hq_sum

/-- Variable-weight $N$-step lower refinement on a half-open interval $[a, b)$ with interior
initial points $x_{i, 1} \in (a, b)$. -/
theorem sub_sum_minIterRatio_mul_jensenFunctional_nonneg_Ico {a b : ℝ} {f : ℝ → ℝ}
    {n : ℕ} {x₁ p₁ : Fin n → ℝ} (hf : ConvexOn ℝ (Set.Ico a b) f)
    (hx₁ : ∀ i, x₁ i ∈ Set.Ioo a b) (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i : Fin n, p₁ i = 1)
    (N : ℕ) {q : ℕ → Fin n → ℝ}
    (hq_pos : ∀ k < N, ∀ i, 0 < q k i) (hq_sum : ∀ k < N, ∑ i : Fin n, q k i = 1) :
    0 ≤ jensenFunctional f x₁ p₁ -
      ∑ k ∈ Finset.range N,
        minIterRatio p₁ q k * jensenFunctional f (minIterPoints p₁ x₁ q k) (q k) :=
  sub_sum_minIterRatio_mul_jensenFunctional_nonneg_of_mem_Ico hf
    (fun i ↦ Set.Ioo_subset_Ico_self (hx₁ i)) hp₁ hp₁_sum N hq_pos hq_sum

/-- Variable-weight $N$-step lower refinement on an unbounded ray $[a, \infty)$ with initial
points $x_{i, 1} \in [a, \infty)$. -/
theorem sub_sum_minIterRatio_mul_jensenFunctional_nonneg_of_mem_Ici {a : ℝ} {f : ℝ → ℝ}
    {n : ℕ} {x₁ p₁ : Fin n → ℝ} (hf : ConvexOn ℝ (Set.Ici a) f)
    (hx₁ : ∀ i, x₁ i ∈ Set.Ici a) (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i : Fin n, p₁ i = 1)
    (N : ℕ) {q : ℕ → Fin n → ℝ}
    (hq_pos : ∀ k < N, ∀ i, 0 < q k i) (hq_sum : ∀ k < N, ∑ i : Fin n, q k i = 1) :
    0 ≤ jensenFunctional f x₁ p₁ -
      ∑ k ∈ Finset.range N,
        minIterRatio p₁ q k * jensenFunctional f (minIterPoints p₁ x₁ q k) (q k) :=
  sub_sum_minIterRatio_mul_jensenFunctional_nonneg hf hx₁ hp₁ hp₁_sum N hq_pos hq_sum

/-- Variable-weight $N$-step lower refinement on an unbounded ray $[a, \infty)$ with interior
initial points $x_{i, 1} \in (a, \infty)$. -/
theorem sub_sum_minIterRatio_mul_jensenFunctional_nonneg_Ici {a : ℝ} {f : ℝ → ℝ}
    {n : ℕ} {x₁ p₁ : Fin n → ℝ} (hf : ConvexOn ℝ (Set.Ici a) f)
    (hx₁ : ∀ i, x₁ i ∈ Set.Ioi a) (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i : Fin n, p₁ i = 1)
    (N : ℕ) {q : ℕ → Fin n → ℝ}
    (hq_pos : ∀ k < N, ∀ i, 0 < q k i) (hq_sum : ∀ k < N, ∑ i : Fin n, q k i = 1) :
    0 ≤ jensenFunctional f x₁ p₁ -
      ∑ k ∈ Finset.range N,
        minIterRatio p₁ q k * jensenFunctional f (minIterPoints p₁ x₁ q k) (q k) :=
  sub_sum_minIterRatio_mul_jensenFunctional_nonneg_of_mem_Ici hf
    (fun i ↦ Set.Ioi_subset_Ici_self (hx₁ i)) hp₁ hp₁_sum N hq_pos hq_sum

/-- Constant-weight $N$-step lower refinement of the normalized Jensen functional on a general
convex subset $C$ of a real vector space, using a fixed strictly positive normalized weight tuple
$q$ across all $N$ steps. -/
theorem sub_sum_const_minIterRatio_mul_jensenFunctional_nonneg {C : Set E} {f : E → ℝ} {n : ℕ}
    {x₁ : Fin n → E} {p₁ q : Fin n → ℝ} (hf : ConvexOn ℝ C f) (hx₁ : ∀ i, x₁ i ∈ C)
    (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i : Fin n, p₁ i = 1)
    (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin n, q i = 1) (N : ℕ) :
    0 ≤ jensenFunctional f x₁ p₁ -
      ∑ k ∈ Finset.range N,
        minIterRatio p₁ (fun _ ↦ q) k *
          jensenFunctional f (minIterPoints p₁ x₁ (fun _ ↦ q) k) q :=
  sub_sum_minIterRatio_mul_jensenFunctional_nonneg hf hx₁ hp₁ hp₁_sum N
    (fun _ _ ↦ hq_pos) (fun _ _ ↦ hq_sum)

/-- Constant-weight $N$-step lower refinement on $[a, b)$ with $x_{i, 1} \in [a, b)$. -/
theorem sub_sum_const_minIterRatio_mul_jensenFunctional_nonneg_of_mem_Ico {a b : ℝ} {f : ℝ → ℝ}
    {n : ℕ} {x₁ p₁ q : Fin n → ℝ} (hf : ConvexOn ℝ (Set.Ico a b) f)
    (hx₁ : ∀ i, x₁ i ∈ Set.Ico a b) (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i : Fin n, p₁ i = 1)
    (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin n, q i = 1) (N : ℕ) :
    0 ≤ jensenFunctional f x₁ p₁ -
      ∑ k ∈ Finset.range N,
        minIterRatio p₁ (fun _ ↦ q) k *
          jensenFunctional f (minIterPoints p₁ x₁ (fun _ ↦ q) k) q :=
  sub_sum_const_minIterRatio_mul_jensenFunctional_nonneg hf hx₁ hp₁ hp₁_sum hq_pos hq_sum N

/-- Constant-weight $N$-step lower refinement on $[a, b)$ with interior initial points
$x_{i, 1} \in (a, b)$. -/
theorem sub_sum_const_minIterRatio_mul_jensenFunctional_nonneg_Ico {a b : ℝ} {f : ℝ → ℝ}
    {n : ℕ} {x₁ p₁ q : Fin n → ℝ} (hf : ConvexOn ℝ (Set.Ico a b) f)
    (hx₁ : ∀ i, x₁ i ∈ Set.Ioo a b) (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i : Fin n, p₁ i = 1)
    (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin n, q i = 1) (N : ℕ) :
    0 ≤ jensenFunctional f x₁ p₁ -
      ∑ k ∈ Finset.range N,
        minIterRatio p₁ (fun _ ↦ q) k *
          jensenFunctional f (minIterPoints p₁ x₁ (fun _ ↦ q) k) q :=
  sub_sum_const_minIterRatio_mul_jensenFunctional_nonneg_of_mem_Ico hf
    (fun i ↦ Set.Ioo_subset_Ico_self (hx₁ i)) hp₁ hp₁_sum hq_pos hq_sum N

/-- Constant-weight $N$-step lower refinement on $[a, \infty)$ with $x_{i, 1} \in [a, \infty)$. -/
theorem sub_sum_const_minIterRatio_mul_jensenFunctional_nonneg_of_mem_Ici {a : ℝ} {f : ℝ → ℝ}
    {n : ℕ} {x₁ p₁ q : Fin n → ℝ} (hf : ConvexOn ℝ (Set.Ici a) f)
    (hx₁ : ∀ i, x₁ i ∈ Set.Ici a) (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i : Fin n, p₁ i = 1)
    (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin n, q i = 1) (N : ℕ) :
    0 ≤ jensenFunctional f x₁ p₁ -
      ∑ k ∈ Finset.range N,
        minIterRatio p₁ (fun _ ↦ q) k *
          jensenFunctional f (minIterPoints p₁ x₁ (fun _ ↦ q) k) q :=
  sub_sum_const_minIterRatio_mul_jensenFunctional_nonneg hf hx₁ hp₁ hp₁_sum hq_pos hq_sum N

/-- Constant-weight $N$-step lower refinement on $[a, \infty)$ with interior initial points
$x_{i, 1} \in (a, \infty)$. -/
theorem sub_sum_const_minIterRatio_mul_jensenFunctional_nonneg_Ici {a : ℝ} {f : ℝ → ℝ}
    {n : ℕ} {x₁ p₁ q : Fin n → ℝ} (hf : ConvexOn ℝ (Set.Ici a) f)
    (hx₁ : ∀ i, x₁ i ∈ Set.Ioi a) (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i : Fin n, p₁ i = 1)
    (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin n, q i = 1) (N : ℕ) :
    0 ≤ jensenFunctional f x₁ p₁ -
      ∑ k ∈ Finset.range N,
        minIterRatio p₁ (fun _ ↦ q) k *
          jensenFunctional f (minIterPoints p₁ x₁ (fun _ ↦ q) k) q :=
  sub_sum_const_minIterRatio_mul_jensenFunctional_nonneg_of_mem_Ici hf
    (fun i ↦ Set.Ioi_subset_Ici_self (hx₁ i)) hp₁ hp₁_sum hq_pos hq_sum N

/-- Sababheh's uniform-weight $N$-step lower refinement ($q_i = 1 / n$ for all
$i \in \mathrm{Fin}\,n$) of the normalized Jensen functional on any convex subset $C$ of a real
vector space. -/
theorem sub_sum_uniform_minIterRatio_mul_jensenFunctional_nonneg {C : Set E} {f : E → ℝ} {n : ℕ}
    {x₁ : Fin n → E} {p₁ : Fin n → ℝ} (hf : ConvexOn ℝ C f) (hx₁ : ∀ i, x₁ i ∈ C)
    (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i : Fin n, p₁ i = 1) (N : ℕ) :
    0 ≤ jensenFunctional f x₁ p₁ -
      ∑ k ∈ Finset.range N,
        minIterRatio p₁ (fun _ _ ↦ 1 / (n : ℝ)) k *
          jensenFunctional f (minIterPoints p₁ x₁ (fun _ _ ↦ 1 / (n : ℝ)) k)
            (fun _ ↦ 1 / (n : ℝ)) := by
  have hn : 0 < n := pos_of_sum_eq_one hp₁_sum
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hunif_pos : ∀ i : Fin n, 0 < (1 / (n : ℝ)) := fun _ ↦ one_div_pos.mpr hn_real
  have hunif_sum : ∑ _i : Fin n, (1 / (n : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hn_real.ne']
  exact sub_sum_const_minIterRatio_mul_jensenFunctional_nonneg hf hx₁ hp₁ hp₁_sum
    hunif_pos hunif_sum N

end MinIterAPI

/-! ### Fixed-Dimension Maximum-Ratio Iterates and Upper Refinements -/

/-- Repaired fixed-dimension recursive weight sequence for the maximum-ratio refinement anchored at
an initial maximizer $j_1$: at step $k + 1$, coordinate $j_1$ receives
$M_k = \max_i (p_{i,k}/q_{i,k})$ while every coordinate $i \neq j_1$ is updated by
$p_{i,k} - M_k q_{i,k}$. -/
noncomputable def maxIterWeights {n : ℕ} (p₁ : Fin n → ℝ) (q : ℕ → Fin n → ℝ)
    (j₁ : Fin n) : ℕ → Fin n → ℝ
  | 0 => p₁
  | k + 1 =>
    let pk := maxIterWeights p₁ q j₁ k
    let qk := q k
    let Mk := maxRatio pk qk
    fun i ↦ if i = j₁ then Mk else pk i - Mk * qk i

/-- Fixed-dimension recursive point sequence for the maximum-ratio refinement anchored at $j_1$:
at step $k + 1$, coordinate $j_1$ is replaced by the $q_k$-barycenter $\sum_r q_{r,k} x_{r,k}$
while all other coordinates remain unchanged. -/
noncomputable def maxIterPoints {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (p₁ : Fin n → ℝ) (x₁ : Fin n → E) (q : ℕ → Fin n → ℝ) (j₁ : Fin n) :
    ℕ → Fin n → E
  | 0 => x₁
  | k + 1 =>
    let xk := maxIterPoints p₁ x₁ q j₁ k
    let qk := q k
    fun i ↦ if i = j₁ then ∑ r : Fin n, qk r • xk r else xk i

/-- Maximum coordinatewise ratio $M_k = \max_i (p_{i,k} / q_{i,k})$ at 0-based step $k$ of the
fixed-dimension maximum-ratio recursion. -/
noncomputable def maxIterRatio {n : ℕ} (p₁ : Fin n → ℝ) (q : ℕ → Fin n → ℝ)
    (j₁ : Fin n) (k : ℕ) : ℝ :=
  maxRatio (maxIterWeights p₁ q j₁ k) (q k)

section MaxIterAPI

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

@[simp]
lemma maxIterWeights_zero {n : ℕ} (p₁ : Fin n → ℝ) (q : ℕ → Fin n → ℝ) (j₁ : Fin n) :
    maxIterWeights p₁ q j₁ 0 = p₁ := by rfl

@[simp]
lemma maxIterWeights_succ {n : ℕ} (p₁ : Fin n → ℝ) (q : ℕ → Fin n → ℝ) (j₁ : Fin n)
    (k : ℕ) (i : Fin n) :
    maxIterWeights p₁ q j₁ (k + 1) i =
      if i = j₁ then maxRatio (maxIterWeights p₁ q j₁ k) (q k)
      else maxIterWeights p₁ q j₁ k i - maxRatio (maxIterWeights p₁ q j₁ k) (q k) * q k i := by rfl

lemma maxIterWeights_succ_def {n : ℕ} (p₁ : Fin n → ℝ) (q : ℕ → Fin n → ℝ) (j₁ : Fin n)
    (k : ℕ) :
    maxIterWeights p₁ q j₁ (k + 1) = fun i ↦
      if i = j₁ then maxRatio (maxIterWeights p₁ q j₁ k) (q k)
      else maxIterWeights p₁ q j₁ k i - maxRatio (maxIterWeights p₁ q j₁ k) (q k) * q k i := by rfl

@[simp]
lemma maxIterPoints_zero {n : ℕ} (p₁ : Fin n → ℝ) (x₁ : Fin n → E) (q : ℕ → Fin n → ℝ)
    (j₁ : Fin n) :
    maxIterPoints p₁ x₁ q j₁ 0 = x₁ := by rfl

@[simp]
lemma maxIterPoints_succ {n : ℕ} (p₁ : Fin n → ℝ) (x₁ : Fin n → E) (q : ℕ → Fin n → ℝ)
    (j₁ : Fin n) (k : ℕ) (i : Fin n) :
    maxIterPoints p₁ x₁ q j₁ (k + 1) i =
      if i = j₁ then ∑ r : Fin n, q k r • maxIterPoints p₁ x₁ q j₁ k r
      else maxIterPoints p₁ x₁ q j₁ k i := by rfl

lemma maxIterPoints_succ_def {n : ℕ} (p₁ : Fin n → ℝ) (x₁ : Fin n → E) (q : ℕ → Fin n → ℝ)
    (j₁ : Fin n) (k : ℕ) :
    maxIterPoints p₁ x₁ q j₁ (k + 1) = fun i ↦
      if i = j₁ then ∑ r : Fin n, q k r • maxIterPoints p₁ x₁ q j₁ k r
      else maxIterPoints p₁ x₁ q j₁ k i := by rfl

@[simp]
lemma maxIterRatio_def {n : ℕ} (p₁ : Fin n → ℝ) (q : ℕ → Fin n → ℝ) (j₁ : Fin n) (k : ℕ) :
    maxIterRatio p₁ q j₁ k = maxRatio (maxIterWeights p₁ q j₁ k) (q k) := by rfl

/-! #### Single-Step Identities at Any Maximizing Coordinate -/

private lemma maxIter_succ_weighted_smul_of_maximizer {M : Type*} [AddCommGroup M] [Module ℝ M]
    {n : ℕ} {p₁ : Fin n → ℝ} {q : ℕ → Fin n → ℝ} {j₁ : Fin n} {k : ℕ}
    (g : Fin n → M) (b : M)
    (hjk : maxIterWeights p₁ q j₁ k j₁ / q k j₁ = maxRatio (maxIterWeights p₁ q j₁ k) (q k))
    (hqk_pos : 0 < q k j₁) :
    (∑ i : Fin n, maxIterWeights p₁ q j₁ (k + 1) i • (if i = j₁ then b else g i)) =
      maxRatio (maxIterWeights p₁ q j₁ k) (q k) • b +
        ∑ i : Fin n,
          (maxIterWeights p₁ q j₁ k i - maxRatio (maxIterWeights p₁ q j₁ k) (q k) * q k i) •
            g i := by
  let pk := maxIterWeights p₁ q j₁ k
  let qk := q k
  let Mk := maxRatio pk qk
  have hzero : pk j₁ - Mk * qk j₁ = 0 := (sub_maxRatio_mul_eq_zero_iff hqk_pos).mpr hjk
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
  simp only [maxIterWeights_succ, ↓reduceIte]
  have herase : ∑ i ∈ Finset.univ.erase j₁,
        (if i = j₁ then Mk else pk i - Mk * qk i) • (if i = j₁ then b else g i) =
      ∑ i ∈ Finset.univ.erase j₁, (pk i - Mk * qk i) • g i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne := Finset.ne_of_mem_erase hi
    rw [ite_eq_right hne, ite_eq_right hne]
  have hfull : (pk j₁ - Mk * qk j₁) • g j₁ +
        ∑ i ∈ Finset.univ.erase j₁, (pk i - Mk * qk i) • g i =
      ∑ i : Fin n, (pk i - Mk * qk i) • g i :=
    Finset.add_sum_erase Finset.univ (fun i ↦ (pk i - Mk * qk i) • g i) (Finset.mem_univ j₁)
  rw [hzero, zero_smul, zero_add] at hfull
  exact (congrArg (Mk • b + ·) (herase.trans hfull))

private lemma maxIterWeights_succ_sum_of_maximizer {n : ℕ} {p₁ : Fin n → ℝ} {q : ℕ → Fin n → ℝ}
    {j₁ : Fin n} {k : ℕ}
    (hjk : maxIterWeights p₁ q j₁ k j₁ / q k j₁ = maxRatio (maxIterWeights p₁ q j₁ k) (q k))
    (hqk_pos : 0 < q k j₁) (hpk_sum : ∑ i : Fin n, maxIterWeights p₁ q j₁ k i = 1)
    (hqk_sum : ∑ i : Fin n, q k i = 1) :
    ∑ i : Fin n, maxIterWeights p₁ q j₁ (k + 1) i = 1 := by
  have h := maxIter_succ_weighted_smul_of_maximizer (fun _ : Fin n ↦ (1 : ℝ)) (1 : ℝ) hjk hqk_pos
  simp only [ite_self, smul_eq_mul, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hpk_sum, hqk_sum] at h
  linarith

private lemma maxIter_succ_barycenter_of_maximizer {n : ℕ} {p₁ : Fin n → ℝ} {x₁ : Fin n → E}
    {q : ℕ → Fin n → ℝ} {j₁ : Fin n} {k : ℕ}
    (hjk : maxIterWeights p₁ q j₁ k j₁ / q k j₁ = maxRatio (maxIterWeights p₁ q j₁ k) (q k))
    (hqk_pos : 0 < q k j₁) :
    ∑ i : Fin n, maxIterWeights p₁ q j₁ (k + 1) i • maxIterPoints p₁ x₁ q j₁ (k + 1) i =
      ∑ i : Fin n, maxIterWeights p₁ q j₁ k i • maxIterPoints p₁ x₁ q j₁ k i := by
  have h := maxIter_succ_weighted_smul_of_maximizer (maxIterPoints p₁ x₁ q j₁ k)
    (∑ r : Fin n, q k r • maxIterPoints p₁ x₁ q j₁ k r) hjk hqk_pos
  simp only [← maxIterPoints_succ] at h
  rw [h]
  simp only [Finset.smul_sum, sub_smul, Finset.sum_sub_distrib, mul_smul]
  abel

private lemma maxIter_succ_weighted_sum_of_maximizer {n : ℕ} (f : E → ℝ) {p₁ : Fin n → ℝ}
    {x₁ : Fin n → E} {q : ℕ → Fin n → ℝ} {j₁ : Fin n} {k : ℕ}
    (hjk : maxIterWeights p₁ q j₁ k j₁ / q k j₁ = maxRatio (maxIterWeights p₁ q j₁ k) (q k))
    (hqk_pos : 0 < q k j₁) :
    ∑ i : Fin n, maxIterWeights p₁ q j₁ (k + 1) i * f (maxIterPoints p₁ x₁ q j₁ (k + 1) i) =
      (∑ i : Fin n, maxIterWeights p₁ q j₁ k i * f (maxIterPoints p₁ x₁ q j₁ k i)) -
        maxIterRatio p₁ q j₁ k * jensenFunctional f (maxIterPoints p₁ x₁ q j₁ k) (q k) := by
  have h := maxIter_succ_weighted_smul_of_maximizer (fun i ↦ f (maxIterPoints p₁ x₁ q j₁ k i))
    (f (∑ r : Fin n, q k r • maxIterPoints p₁ x₁ q j₁ k r)) hjk hqk_pos
  have hlhs : (∑ i : Fin n, maxIterWeights p₁ q j₁ (k + 1) i *
        f (maxIterPoints p₁ x₁ q j₁ (k + 1) i)) =
      ∑ i : Fin n, maxIterWeights p₁ q j₁ (k + 1) i •
        (if i = j₁ then f (∑ r : Fin n, q k r • maxIterPoints p₁ x₁ q j₁ k r)
         else f (maxIterPoints p₁ x₁ q j₁ k i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [maxIterPoints_succ, apply_ite f, smul_eq_mul]
  rw [hlhs, h, maxIterRatio_def, jensenFunctional_def]
  simp only [smul_eq_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  ring

/-! #### Multi-Step Sign Structure, Unique Maximizer Persistence, and Product Formula -/

/-- Joint inductive invariants of the repaired maximum-ratio recursion: at every step $k \le N$,
the weights sum to $1$, and for $k \ge 1$ the weight at $j_1$ equals
$p_1(j_1) / \prod_{m=0}^{k-1} q_m(j_1) > 0$ while all weights at $i \neq j_1$ are nonpositive. -/
private lemma maxIterWeights_core_invariants {n : ℕ} {p₁ : Fin n → ℝ} {q : ℕ → Fin n → ℝ}
    {j₁ : Fin n} {N : ℕ} (hp₁_sum : ∑ i : Fin n, p₁ i = 1)
    (hj₁ : p₁ j₁ / q 0 j₁ = maxRatio p₁ (q 0))
    (hq_pos : ∀ k < N, ∀ i, 0 < q k i) (hq_sum : ∀ k < N, ∑ i : Fin n, q k i = 1) :
    ∀ k ≤ N,
      (∑ i : Fin n, maxIterWeights p₁ q j₁ k i = 1) ∧
      (1 ≤ k → 0 < maxIterWeights p₁ q j₁ k j₁ ∧
        maxIterWeights p₁ q j₁ k j₁ = p₁ j₁ / ∏ m ∈ Finset.range k, q m j₁ ∧
        ∀ i, i ≠ j₁ → maxIterWeights p₁ q j₁ k i ≤ 0) := by
  intro k hk
  induction k with
  | zero => exact ⟨hp₁_sum, fun h ↦ absurd h (by omega)⟩
  | succ m ih =>
    have hm_lt : m < N := Nat.lt_of_succ_le hk
    obtain ⟨hpm_sum, hm_ge⟩ := ih hm_lt.le
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · refine ⟨maxIterWeights_succ_sum_of_maximizer hj₁ (hq_pos 0 hm_lt j₁) hp₁_sum
          (hq_sum 0 hm_lt), fun _ ↦ ⟨?_, ?_, ?_⟩⟩
      · simpa [maxIterWeights_succ] using maxRatio_pos (hq_pos 0 hm_lt) hp₁_sum (hq_sum 0 hm_lt)
      · simp only [maxIterWeights_succ, maxIterWeights_zero, ↓reduceIte]
        rw [Finset.prod_range_one]; exact hj₁.symm
      · intro i hi
        rw [maxIterWeights_succ, maxIterWeights_zero, ite_eq_right hi]
        linarith [maxRatio_mul_sub_nonneg (p := p₁) (hq_pos 0 hm_lt i)]
    · obtain ⟨hpj_pos, hpj_eq, hple⟩ := hm_ge hm_pos
      have hmax_m : maxRatio (maxIterWeights p₁ q j₁ m) (q m) =
          maxIterWeights p₁ q j₁ m j₁ / q m j₁ :=
        le_antisymm ((maxRatio_le_iff ⟨j₁, Finset.mem_univ j₁⟩).mpr fun i ↦ by
          by_cases hij : i = j₁
          · subst hij; exact le_rfl
          · exact (div_nonpos_of_nonpos_of_nonneg (hple i hij) (hq_pos m hm_lt i).le).trans
              (div_pos hpj_pos (hq_pos m hm_lt j₁)).le) (div_le_maxRatio _ _ j₁)
      refine ⟨maxIterWeights_succ_sum_of_maximizer hmax_m.symm (hq_pos m hm_lt j₁)
          hpm_sum (hq_sum m hm_lt), fun _ ↦ ⟨?_, ?_, ?_⟩⟩
      · simp only [maxIterWeights_succ, ↓reduceIte, hmax_m]
        exact div_pos hpj_pos (hq_pos m hm_lt j₁)
      · simp only [maxIterWeights_succ, ↓reduceIte, hmax_m, hpj_eq, Finset.prod_range_succ,
          div_div]
      · intro i hi
        rw [maxIterWeights_succ, ite_eq_right hi]
        linarith [maxRatio_mul_sub_nonneg (p := maxIterWeights p₁ q j₁ m) (hq_pos m hm_lt i)]

/-- Sum-to-one invariant for `maxIterWeights p₁ q j₁ k` across all steps $k \le N$. -/
lemma maxIterWeights_sum_eq_one {n : ℕ} {p₁ : Fin n → ℝ} {q : ℕ → Fin n → ℝ}
    {j₁ : Fin n} {N : ℕ} (hp₁_sum : ∑ i : Fin n, p₁ i = 1)
    (hj₁ : p₁ j₁ / q 0 j₁ = maxRatio p₁ (q 0))
    (hq_pos : ∀ k < N, ∀ i, 0 < q k i) (hq_sum : ∀ k < N, ∑ i : Fin n, q k i = 1)
    {k : ℕ} (hk : k ≤ N) :
    ∑ i : Fin n, maxIterWeights p₁ q j₁ k i = 1 :=
  (maxIterWeights_core_invariants hp₁_sum hj₁ hq_pos hq_sum k hk).1

/-- For all $1 \le k \le N$ and $i \neq j_1$, the weight `maxIterWeights p₁ q j₁ k i` is
nonpositive. -/
lemma maxIterWeights_nonpos_of_ne {n : ℕ} {p₁ : Fin n → ℝ} {q : ℕ → Fin n → ℝ}
    {j₁ : Fin n} {N : ℕ} (hp₁_sum : ∑ i : Fin n, p₁ i = 1)
    (hj₁ : p₁ j₁ / q 0 j₁ = maxRatio p₁ (q 0))
    (hq_pos : ∀ k < N, ∀ i, 0 < q k i) (hq_sum : ∀ k < N, ∑ i : Fin n, q k i = 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) {i : Fin n} (hi : i ≠ j₁) :
    maxIterWeights p₁ q j₁ k i ≤ 0 :=
  ((maxIterWeights_core_invariants hp₁_sum hj₁ hq_pos hq_sum k hkN).2 hk1).2.2 i hi

/-- For all $1 \le k \le N$, the weight `maxIterWeights p₁ q j₁ k j₁` at the initial maximizer
$j_1$ is strictly positive. -/
lemma maxIterWeights_pos_at {n : ℕ} {p₁ : Fin n → ℝ} {q : ℕ → Fin n → ℝ}
    {j₁ : Fin n} {N : ℕ} (hp₁_sum : ∑ i : Fin n, p₁ i = 1)
    (hj₁ : p₁ j₁ / q 0 j₁ = maxRatio p₁ (q 0))
    (hq_pos : ∀ k < N, ∀ i, 0 < q k i) (hq_sum : ∀ k < N, ∑ i : Fin n, q k i = 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    0 < maxIterWeights p₁ q j₁ k j₁ :=
  ((maxIterWeights_core_invariants hp₁_sum hj₁ hq_pos hq_sum k hkN).2 hk1).1

/-- For every step $1 \le k < N$, the initial maximizer $j_1$ is the unique coordinate attaining
the maximum ratio `maxIterRatio p₁ q j₁ k`. -/
lemma maxIterWeights_unique_maximizer {n : ℕ} {p₁ : Fin n → ℝ} {q : ℕ → Fin n → ℝ}
    {j₁ : Fin n} {N : ℕ} (hp₁_sum : ∑ i : Fin n, p₁ i = 1)
    (hj₁ : p₁ j₁ / q 0 j₁ = maxRatio p₁ (q 0))
    (hq_pos : ∀ k < N, ∀ i, 0 < q k i) (hq_sum : ∀ k < N, ∑ i : Fin n, q k i = 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) (i : Fin n) :
    maxIterWeights p₁ q j₁ k i / q k i = maxIterRatio p₁ q j₁ k ↔ i = j₁ := by
  have hpj_pos := maxIterWeights_pos_at hp₁_sum hj₁ hq_pos hq_sum hk1 hkN.le
  have hM_eq : maxIterRatio p₁ q j₁ k = maxIterWeights p₁ q j₁ k j₁ / q k j₁ := by
    rw [maxIterRatio_def]
    refine le_antisymm ((maxRatio_le_iff ⟨j₁, Finset.mem_univ j₁⟩).mpr fun r ↦ ?_)
      (div_le_maxRatio _ _ j₁)
    by_cases hr : r = j₁
    · subst hr; exact le_rfl
    · exact (div_nonpos_of_nonpos_of_nonneg
          (maxIterWeights_nonpos_of_ne hp₁_sum hj₁ hq_pos hq_sum hk1 hkN.le hr)
          (hq_pos k hkN r).le).trans (div_pos hpj_pos (hq_pos k hkN j₁)).le
  refine ⟨fun hEq ↦ ?_, fun h ↦ h ▸ hM_eq.symm⟩
  by_contra hne
  have hnonpos : maxIterWeights p₁ q j₁ k i / q k i ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (maxIterWeights_nonpos_of_ne hp₁_sum hj₁ hq_pos hq_sum hk1 hkN.le hne) (hq_pos k hkN i).le
  have hpos : 0 < maxIterRatio p₁ q j₁ k := hM_eq ▸ div_pos hpj_pos (hq_pos k hkN j₁)
  linarith

/-- Closed-form product formula for the maximum coordinatewise ratio at step $k < N$:
$$M_k = \frac{p_1(j_1)}{\prod_{m=0}^k q_m(j_1)}.$$ -/
lemma maxIterRatio_eq_div_prod {n : ℕ} {p₁ : Fin n → ℝ} {q : ℕ → Fin n → ℝ}
    {j₁ : Fin n} {N : ℕ} (hp₁_sum : ∑ i : Fin n, p₁ i = 1)
    (hj₁ : p₁ j₁ / q 0 j₁ = maxRatio p₁ (q 0))
    (hq_pos : ∀ k < N, ∀ i, 0 < q k i) (hq_sum : ∀ k < N, ∑ i : Fin n, q k i = 1)
    {k : ℕ} (hk : k < N) :
    maxIterRatio p₁ q j₁ k = p₁ j₁ / ∏ m ∈ Finset.range (k + 1), q m j₁ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [maxIterRatio_def, maxIterWeights_zero]; rw [Finset.prod_range_one]; exact hj₁.symm
  · rw [← (maxIterWeights_unique_maximizer hp₁_sum hj₁ hq_pos hq_sum hk_pos hk j₁).mpr rfl,
      ((maxIterWeights_core_invariants hp₁_sum hj₁ hq_pos hq_sum k hk.le).2 hk_pos).2.1,
      Finset.prod_range_succ, div_div]

/-- Convex-set closure of `maxIterPoints p₁ x₁ q j₁ k` for all $k \le N$. -/
lemma maxIterPoints_mem {C : Set E} {n : ℕ} {p₁ : Fin n → ℝ} {x₁ : Fin n → E}
    {q : ℕ → Fin n → ℝ} {j₁ : Fin n} {N : ℕ} (hC : Convex ℝ C) (hx₁ : ∀ i, x₁ i ∈ C)
    (hq_pos : ∀ k < N, ∀ i, 0 < q k i) (hq_sum : ∀ k < N, ∑ i : Fin n, q k i = 1) :
    ∀ k ≤ N, ∀ i, maxIterPoints p₁ x₁ q j₁ k i ∈ C := by
  intro k hk
  induction k with
  | zero => exact hx₁
  | succ m ih =>
    have hm_lt : m < N := Nat.lt_of_succ_le hk
    intro i; rw [maxIterPoints_succ]; split_ifs
    · exact barycenter_mem hC (fun r ↦ (hq_pos m hm_lt r).le) (hq_sum m hm_lt) (ih hm_lt.le)
    · exact ih hm_lt.le i

private lemma maxIterWeights_attains_at_j₁ {n : ℕ} {p₁ : Fin n → ℝ} {q : ℕ → Fin n → ℝ}
    {j₁ : Fin n} {N : ℕ} (hp₁_sum : ∑ i : Fin n, p₁ i = 1)
    (hj₁ : p₁ j₁ / q 0 j₁ = maxRatio p₁ (q 0))
    (hq_pos : ∀ k < N, ∀ i, 0 < q k i) (hq_sum : ∀ k < N, ∑ i : Fin n, q k i = 1)
    {k : ℕ} (hk : k < N) :
    maxIterWeights p₁ q j₁ k j₁ / q k j₁ = maxRatio (maxIterWeights p₁ q j₁ k) (q k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact hj₁
  · rw [← maxIterRatio_def]
    exact (maxIterWeights_unique_maximizer hp₁_sum hj₁ hq_pos hq_sum hk_pos hk j₁).mpr rfl

/-- Barycenter invariance across all steps $k \le N$ of the repaired maximum-ratio recursion. -/
lemma maxIter_barycenter_eq {n : ℕ} {p₁ : Fin n → ℝ} {x₁ : Fin n → E}
    {q : ℕ → Fin n → ℝ} {j₁ : Fin n} {N : ℕ}
    (hp₁_sum : ∑ i : Fin n, p₁ i = 1) (hj₁ : p₁ j₁ / q 0 j₁ = maxRatio p₁ (q 0))
    (hq_pos : ∀ k < N, ∀ i, 0 < q k i) (hq_sum : ∀ k < N, ∑ i : Fin n, q k i = 1) :
    ∀ k ≤ N,
      ∑ i : Fin n, maxIterWeights p₁ q j₁ k i • maxIterPoints p₁ x₁ q j₁ k i =
        ∑ i : Fin n, p₁ i • x₁ i := by
  intro k hk
  induction k with
  | zero => rfl
  | succ m ih =>
    have hm_lt : m < N := Nat.lt_of_succ_le hk
    rw [maxIter_succ_barycenter_of_maximizer
      (maxIterWeights_attains_at_j₁ hp₁_sum hj₁ hq_pos hq_sum hm_lt)
      (hq_pos m hm_lt j₁), ih hm_lt.le]

/-- Exact $N$-step telescoping identity for the weighted function values along the maximum-ratio
recursion:
$$\sum_{i=1}^n p_{i,1} f(x_{i,1}) -
  \sum_{k=0}^{N-1} M_k J_n(f, \mathbf{x}_k, \mathbf{q}_k) =
  \sum_{i=1}^n p_{i,N} f(x_{i,N}).$$ -/
lemma weighted_sum_sub_sum_maxIterRatio_eq {n : ℕ} (f : E → ℝ) {p₁ : Fin n → ℝ}
    {x₁ : Fin n → E} {q : ℕ → Fin n → ℝ} {j₁ : Fin n} (N : ℕ)
    (hp₁_sum : ∑ i : Fin n, p₁ i = 1)
    (hj₁ : p₁ j₁ / q 0 j₁ = maxRatio p₁ (q 0))
    (hq_pos : ∀ k < N, ∀ i, 0 < q k i) (hq_sum : ∀ k < N, ∑ i : Fin n, q k i = 1) :
    (∑ i : Fin n, p₁ i * f (x₁ i)) -
        ∑ k ∈ Finset.range N,
          maxIterRatio p₁ q j₁ k * jensenFunctional f (maxIterPoints p₁ x₁ q j₁ k) (q k) =
      ∑ i : Fin n, maxIterWeights p₁ q j₁ N i * f (maxIterPoints p₁ x₁ q j₁ N i) := by
  have hstep : ∀ k ≤ N,
      (∑ i : Fin n, p₁ i * f (x₁ i)) -
          ∑ m ∈ Finset.range k,
            maxIterRatio p₁ q j₁ m * jensenFunctional f (maxIterPoints p₁ x₁ q j₁ m) (q m) =
        ∑ i : Fin n, maxIterWeights p₁ q j₁ k i * f (maxIterPoints p₁ x₁ q j₁ k i) := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < N := Nat.lt_of_succ_le hk
      rw [Finset.sum_range_succ, ← sub_sub, ih hm_lt.le,
        maxIter_succ_weighted_sum_of_maximizer f
          (maxIterWeights_attains_at_j₁ hp₁_sum hj₁ hq_pos hq_sum hm_lt) (hq_pos m hm_lt j₁)]
  exact hstep N le_rfl

/-- Reverse-Jensen inequality at step $N \ge 1$: because $p_N(j_1) > 0$, $p_N(i) \le 0$ for
$i \neq j_1$, $\sum_i p_N(i) = 1$, and $\sum_i p_N(i) x_N(i) = \sum_i p_1(i) x_1(i)$, convexity of
$f$ on $C$ implies $\sum_i p_N(i) f(x_N(i)) \le f(\sum_i p_1(i) x_1(i))$. -/
lemma maxIter_weighted_sum_le_map_barycenter {C : Set E} {f : E → ℝ} {n : ℕ}
    {x₁ : Fin n → E} {p₁ : Fin n → ℝ} {q : ℕ → Fin n → ℝ} {j₁ : Fin n} {N : ℕ}
    (hf : ConvexOn ℝ C f) (hx₁ : ∀ i, x₁ i ∈ C)
    (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i : Fin n, p₁ i = 1)
    (hj₁ : p₁ j₁ / q 0 j₁ = maxRatio p₁ (q 0)) (hN : 1 ≤ N)
    (hq_pos : ∀ k < N, ∀ i, 0 < q k i) (hq_sum : ∀ k < N, ∑ i : Fin n, q k i = 1) :
    ∑ i : Fin n, maxIterWeights p₁ q j₁ N i * f (maxIterPoints p₁ x₁ q j₁ N i) ≤
      f (∑ i : Fin n, p₁ i • x₁ i) := by
  let pN := maxIterWeights p₁ q j₁ N
  let xN := maxIterPoints p₁ x₁ q j₁ N
  let bar₁ := ∑ i : Fin n, p₁ i • x₁ i
  have hpj_pos : 0 < pN j₁ := maxIterWeights_pos_at hp₁_sum hj₁ hq_pos hq_sum hN le_rfl
  have hpj_ne : pN j₁ ≠ 0 := hpj_pos.ne'
  have hpN_sum : ∑ i : Fin n, pN i = 1 :=
    maxIterWeights_sum_eq_one hp₁_sum hj₁ hq_pos hq_sum le_rfl
  have hxN_mem : ∀ i, xN i ∈ C := maxIterPoints_mem hf.1 hx₁ hq_pos hq_sum N le_rfl
  have hbar₁_mem : bar₁ ∈ C := barycenter_mem hf.1 hp₁ hp₁_sum hx₁
  have hbary_N : ∑ i : Fin n, pN i • xN i = bar₁ :=
    maxIter_barycenter_eq hp₁_sum hj₁ hq_pos hq_sum N le_rfl
  have hw0_nonneg : 0 ≤ 1 / pN j₁ := one_div_nonneg.mpr hpj_pos.le
  have hw_nonneg : ∀ i ∈ Finset.univ.erase j₁, 0 ≤ -pN i / pN j₁ := fun i hi ↦
    div_nonneg (neg_nonneg.mpr (maxIterWeights_nonpos_of_ne hp₁_sum hj₁ hq_pos hq_sum hN le_rfl
      (Finset.ne_of_mem_erase hi))) hpj_pos.le
  have hw_sum : 1 / pN j₁ + ∑ i ∈ Finset.univ.erase j₁, (-pN i / pN j₁) = 1 := by
    have herase_sum : pN j₁ + ∑ i ∈ Finset.univ.erase j₁, pN i = 1 := by
      rwa [Finset.add_sum_erase Finset.univ pN (Finset.mem_univ j₁)]
    have hdiv : ∑ i ∈ Finset.univ.erase j₁, (-pN i / pN j₁) =
        (-∑ i ∈ Finset.univ.erase j₁, pN i) / pN j₁ := by
      simp_rw [div_eq_mul_inv, neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
    rw [hdiv, ← add_div, div_eq_one_iff_eq hpj_ne]; linarith
  have hxN_decomp : (1 / pN j₁) • bar₁ +
        ∑ i ∈ Finset.univ.erase j₁, (-pN i / pN j₁) • xN i = xN j₁ := by
    have herase_bary : bar₁ = pN j₁ • xN j₁ + ∑ i ∈ Finset.univ.erase j₁, pN i • xN i := by
      rw [Finset.add_sum_erase Finset.univ (fun i ↦ pN i • xN i) (Finset.mem_univ j₁), hbary_N]
    rw [herase_bary, smul_add, smul_smul, one_div_mul_cancel hpj_ne, one_smul, Finset.smul_sum]
    have hcancel : (∑ x ∈ Finset.univ.erase j₁, (1 / pN j₁) • pN x • xN x) +
        ∑ i ∈ Finset.univ.erase j₁, (-pN i / pN j₁) • xN i = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [smul_smul, ← add_smul, (by ring : 1 / pN j₁ * pN i + -pN i / pN j₁ = 0), zero_smul]
    rw [add_assoc, hcancel, add_zero]
  have hjensen := hf.map_add_sum_le hw_nonneg hw_sum (fun i _ ↦ hxN_mem i) hw0_nonneg hbar₁_mem
  rw [hxN_decomp] at hjensen; simp only [smul_eq_mul] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen hpj_pos.le
  have hrhs_simp : pN j₁ * (1 / pN j₁ * f bar₁ +
        ∑ i ∈ Finset.univ.erase j₁, (-pN i / pN j₁) * f (xN i)) =
      f bar₁ - ∑ i ∈ Finset.univ.erase j₁, pN i * f (xN i) := by
    rw [mul_add, ← mul_assoc, mul_one_div_cancel hpj_ne, one_mul, Finset.mul_sum, sub_eq_add_neg]
    congr 1; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp
  rw [hrhs_simp] at hmul
  have hsplit_f := Finset.add_sum_erase Finset.univ (fun i ↦ pN i * f (xN i)) (Finset.mem_univ j₁)
  linarith

/-! #### Variable-Weight and Constant-Weight Multi-Step Upper Refinements -/

/-- Variable-weight $N$-step upper bound and closed-form ratio identity for the normalized Jensen
functional on a general convex subset $C$ of a real vector space: for $N \ge 1$,
$$J_n(f, \mathbf{x}_1, \mathbf{p}_1) -
  \sum_{k=0}^{N-1} M_k J_n(f, \mathbf{x}_k, \mathbf{q}_k) \le 0$$
and $M_k = p_1(j_1) / \prod_{m=0}^k q_m(j_1)$ for every $0 \le k < N$. -/
theorem sub_sum_maxIterRatio_mul_jensenFunctional_nonpos_and_eq {C : Set E} {f : E → ℝ} {n : ℕ}
    {x₁ : Fin n → E} {p₁ : Fin n → ℝ} {j₁ : Fin n} (hf : ConvexOn ℝ C f) (hx₁ : ∀ i, x₁ i ∈ C)
    (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i : Fin n, p₁ i = 1)
    {N : ℕ} (hN : 1 ≤ N) {q : ℕ → Fin n → ℝ}
    (hj₁ : p₁ j₁ / q 0 j₁ = maxRatio p₁ (q 0))
    (hq_pos : ∀ k < N, ∀ i, 0 < q k i) (hq_sum : ∀ k < N, ∑ i : Fin n, q k i = 1) :
    jensenFunctional f x₁ p₁ -
        ∑ k ∈ Finset.range N,
          maxIterRatio p₁ q j₁ k * jensenFunctional f (maxIterPoints p₁ x₁ q j₁ k) (q k) ≤ 0 ∧
      ∀ k < N, maxIterRatio p₁ q j₁ k = p₁ j₁ / ∏ m ∈ Finset.range (k + 1), q m j₁ := by
  refine ⟨?_, fun k hk ↦ maxIterRatio_eq_div_prod hp₁_sum hj₁ hq_pos hq_sum hk⟩
  have htele := weighted_sum_sub_sum_maxIterRatio_eq f (x₁ := x₁) N hp₁_sum hj₁ hq_pos hq_sum
  have hrev := maxIter_weighted_sum_le_map_barycenter hf hx₁ hp₁ hp₁_sum hj₁ hN hq_pos hq_sum
  rw [jensenFunctional_def]; linarith

/-- Variable-weight $N$-step upper bound and closed-form ratio identity specialized to a convex
function $f$ on a closed interval $[a, b]$ with initial points $x_{i, 1} \in [a, b]$. -/
theorem sub_sum_maxIterRatio_mul_jensenFunctional_nonpos_and_eq_Icc {a b : ℝ} {f : ℝ → ℝ}
    {n : ℕ} {x₁ p₁ : Fin n → ℝ} {j₁ : Fin n} (hf : ConvexOn ℝ (Set.Icc a b) f)
    (hx₁ : ∀ i, x₁ i ∈ Set.Icc a b) (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i : Fin n, p₁ i = 1)
    {N : ℕ} (hN : 1 ≤ N) {q : ℕ → Fin n → ℝ}
    (hj₁ : p₁ j₁ / q 0 j₁ = maxRatio p₁ (q 0))
    (hq_pos : ∀ k < N, ∀ i, 0 < q k i) (hq_sum : ∀ k < N, ∑ i : Fin n, q k i = 1) :
    jensenFunctional f x₁ p₁ -
        ∑ k ∈ Finset.range N,
          maxIterRatio p₁ q j₁ k * jensenFunctional f (maxIterPoints p₁ x₁ q j₁ k) (q k) ≤ 0 ∧
      ∀ k < N, maxIterRatio p₁ q j₁ k = p₁ j₁ / ∏ m ∈ Finset.range (k + 1), q m j₁ :=
  sub_sum_maxIterRatio_mul_jensenFunctional_nonpos_and_eq hf hx₁ hp₁ hp₁_sum hN hj₁ hq_pos hq_sum

/-- Constant-weight $N$-step upper bound and geometric ratio identity
$M_k = p_1(j_1) / q(j_1)^{k+1}$ for the normalized Jensen functional on a general convex subset
$C$ of a real vector space, for $N \ge 1$. -/
theorem sub_sum_const_maxIterRatio_mul_jensenFunctional_nonpos_and_eq {C : Set E} {f : E → ℝ}
    {n : ℕ} {x₁ : Fin n → E} {p₁ q : Fin n → ℝ} {j₁ : Fin n}
    (hf : ConvexOn ℝ C f) (hx₁ : ∀ i, x₁ i ∈ C)
    (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i : Fin n, p₁ i = 1)
    (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin n, q i = 1)
    (hj₁ : p₁ j₁ / q j₁ = maxRatio p₁ q) {N : ℕ} (hN : 1 ≤ N) :
    jensenFunctional f x₁ p₁ -
        ∑ k ∈ Finset.range N,
          maxIterRatio p₁ (fun _ ↦ q) j₁ k *
            jensenFunctional f (maxIterPoints p₁ x₁ (fun _ ↦ q) j₁ k) q ≤ 0 ∧
      ∀ k < N, maxIterRatio p₁ (fun _ ↦ q) j₁ k = p₁ j₁ / (q j₁) ^ (k + 1) := by
  obtain ⟨hle, hprod⟩ := sub_sum_maxIterRatio_mul_jensenFunctional_nonpos_and_eq hf hx₁
    hp₁ hp₁_sum hN (q := fun _ ↦ q) hj₁ (fun _ _ ↦ hq_pos) (fun _ _ ↦ hq_sum)
  refine ⟨hle, fun k hk ↦ ?_⟩
  rw [hprod k hk, Finset.prod_const, Finset.card_range]

/-- Constant-weight $N$-step upper bound and geometric ratio identity on a half-open interval
$[a, b)$ with $x_{i, 1} \in [a, b)$. -/
theorem sub_sum_const_maxIterRatio_mul_jensenFunctional_nonpos_and_eq_Ico {a b : ℝ} {f : ℝ → ℝ}
    {n : ℕ} {x₁ p₁ q : Fin n → ℝ} {j₁ : Fin n}
    (hf : ConvexOn ℝ (Set.Ico a b) f) (hx₁ : ∀ i, x₁ i ∈ Set.Ico a b)
    (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i : Fin n, p₁ i = 1)
    (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin n, q i = 1)
    (hj₁ : p₁ j₁ / q j₁ = maxRatio p₁ q) {N : ℕ} (hN : 1 ≤ N) :
    jensenFunctional f x₁ p₁ -
        ∑ k ∈ Finset.range N,
          maxIterRatio p₁ (fun _ ↦ q) j₁ k *
            jensenFunctional f (maxIterPoints p₁ x₁ (fun _ ↦ q) j₁ k) q ≤ 0 ∧
      ∀ k < N, maxIterRatio p₁ (fun _ ↦ q) j₁ k = p₁ j₁ / (q j₁) ^ (k + 1) :=
  sub_sum_const_maxIterRatio_mul_jensenFunctional_nonpos_and_eq hf hx₁ hp₁ hp₁_sum
    hq_pos hq_sum hj₁ hN

/-- Constant-weight $N$-step upper bound and geometric ratio identity on an unbounded ray
$[a, \infty)$ with $x_{i, 1} \in [a, \infty)$. -/
theorem sub_sum_const_maxIterRatio_mul_jensenFunctional_nonpos_and_eq_Ici {a : ℝ} {f : ℝ → ℝ}
    {n : ℕ} {x₁ p₁ q : Fin n → ℝ} {j₁ : Fin n}
    (hf : ConvexOn ℝ (Set.Ici a) f) (hx₁ : ∀ i, x₁ i ∈ Set.Ici a)
    (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i : Fin n, p₁ i = 1)
    (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i : Fin n, q i = 1)
    (hj₁ : p₁ j₁ / q j₁ = maxRatio p₁ q) {N : ℕ} (hN : 1 ≤ N) :
    jensenFunctional f x₁ p₁ -
        ∑ k ∈ Finset.range N,
          maxIterRatio p₁ (fun _ ↦ q) j₁ k *
            jensenFunctional f (maxIterPoints p₁ x₁ (fun _ ↦ q) j₁ k) q ≤ 0 ∧
      ∀ k < N, maxIterRatio p₁ (fun _ ↦ q) j₁ k = p₁ j₁ / (q j₁) ^ (k + 1) :=
  sub_sum_const_maxIterRatio_mul_jensenFunctional_nonpos_and_eq hf hx₁ hp₁ hp₁_sum
    hq_pos hq_sum hj₁ hN

end MaxIterAPI

/-! ### Erratum Counterexample for Literal Step-`k` Weight in Equation (2.5) and Benchmark -/

/-- Alternate weight update that subtracts $M_{k-1} q_{i, k}$ (0-based `q (k + 1) i`) instead of
$M_{k-1} q_{i, k-1}$ whenever $i \neq j_1$ and $p_{i, k-1} / q_{i, k-1} \neq M_{k-1}$. -/
noncomputable def literalEq25Weights {n : ℕ} (p₁ : Fin n → ℝ) (q : ℕ → Fin n → ℝ)
    (j₁ : Fin n) : ℕ → Fin n → ℝ
  | 0 => p₁
  | k + 1 =>
    let pk := literalEq25Weights p₁ q j₁ k
    let qk := q k
    let Mk := maxRatio pk qk
    fun i ↦
      if i = j₁ then Mk
      else if pk i / qk i = Mk then pk i - Mk * qk i
      else pk i - Mk * q (k + 1) i

@[simp]
lemma literalEq25Weights_zero {n : ℕ} (p₁ : Fin n → ℝ) (q : ℕ → Fin n → ℝ) (j₁ : Fin n) :
    literalEq25Weights p₁ q j₁ 0 = p₁ := by rfl

@[simp]
lemma literalEq25Weights_succ {n : ℕ} (p₁ : Fin n → ℝ) (q : ℕ → Fin n → ℝ) (j₁ : Fin n)
    (k : ℕ) (i : Fin n) :
    literalEq25Weights p₁ q j₁ (k + 1) i =
      if i = j₁ then maxRatio (literalEq25Weights p₁ q j₁ k) (q k)
      else if literalEq25Weights p₁ q j₁ k i / q k i =
          maxRatio (literalEq25Weights p₁ q j₁ k) (q k) then
        literalEq25Weights p₁ q j₁ k i - maxRatio (literalEq25Weights p₁ q j₁ k) (q k) * q k i
      else
        literalEq25Weights p₁ q j₁ k i -
          maxRatio (literalEq25Weights p₁ q j₁ k) (q k) * q (k + 1) i := by rfl

private lemma strictConvexOn_sq_fixed (s : Set ℝ) (hs : Convex ℝ s) :
    StrictConvexOn ℝ s (fun t : ℝ ↦ t ^ 2) := by
  refine ⟨hs, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hpos : 0 < a * b * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  have hid : (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    ring
  rw [hab, one_mul] at hid; linarith

/-- Concrete 2-point, 2-step counterexample on $C = [0, 1]$ with $f(t) = t^2$,
$p_1 = (1/4, 3/4)$, $q_0 = (1/2, 1/2)$, $q_1 = (1/100, 99/100)$, $x_1 = (0, 1)$, and $j_1 = 1$,
satisfying every standing hypothesis while `literalEq25Weights` yields
$\sum_i p_{i,2} = 347 / 200 \neq 1$ and
$M_2 = 47 / 2 \neq 150 / 99 = p_1(j_1) / (q_0(j_1) q_1(j_1))$. -/
theorem counterexample_theorem7_literal_eq25 :
    let C : Set ℝ := Set.Icc 0 1
    let f : ℝ → ℝ := fun t ↦ t ^ 2
    let p₁ : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let q : ℕ → Fin 2 → ℝ := fun k ↦ if k = 0 then ![1 / 2, 1 / 2] else ![1 / 100, 99 / 100]
    let x₁ : Fin 2 → ℝ := ![0, 1]
    let j₁ : Fin 2 := 1
    ConvexOn ℝ C f ∧ (∀ i, x₁ i ∈ C) ∧ (∀ i, 0 < p₁ i) ∧ (∑ i : Fin 2, p₁ i = 1) ∧
      (∀ k < 2, ∀ i, 0 < q k i) ∧ (∀ k < 2, ∑ i : Fin 2, q k i = 1) ∧
      p₁ j₁ / q 0 j₁ = maxRatio p₁ (q 0) ∧
      ∑ i : Fin 2, literalEq25Weights p₁ q j₁ 1 i = 347 / 200 ∧
      ∑ i : Fin 2, literalEq25Weights p₁ q j₁ 1 i ≠ 1 ∧
      maxRatio (literalEq25Weights p₁ q j₁ 1) (q 1) = 47 / 2 ∧
      p₁ j₁ / ∏ m ∈ Finset.range 2, q m j₁ = 150 / 99 ∧
      maxRatio (literalEq25Weights p₁ q j₁ 1) (q 1) ≠
        p₁ j₁ / ∏ m ∈ Finset.range 2, q m j₁ := by
  intro C f p₁ q x₁ j₁
  have hM0 : maxRatio p₁ (q 0) = 3 / 2 := le_antisymm
    ((maxRatio_le_iff ⟨0, Finset.mem_univ 0⟩).mpr fun i ↦ by fin_cases i <;> norm_num [p₁, q])
    ((by norm_num [p₁, q, j₁] : (3 / 2 : ℝ) = p₁ j₁ / q 0 j₁).trans_le
      (div_le_maxRatio p₁ (q 0) j₁))
  have hp2_0 : literalEq25Weights p₁ q j₁ 1 0 = 47 / 200 := by
    rw [literalEq25Weights_succ, literalEq25Weights_zero, hM0]
    have h01 : (0 : Fin 2) ≠ j₁ := by decide
    have hneq : p₁ 0 / q 0 0 ≠ 3 / 2 := by norm_num [p₁, q]
    rw [ite_eq_right h01, ite_eq_right hneq]; norm_num [p₁, q]
  have hp2_1 : literalEq25Weights p₁ q j₁ 1 1 = 3 / 2 := by
    simp only [literalEq25Weights, hM0, j₁, ↓reduceIte]
  have hsum2 : ∑ i : Fin 2, literalEq25Weights p₁ q j₁ 1 i = 347 / 200 := by
    rw [Fin.sum_univ_two, hp2_0, hp2_1]; norm_num
  have hM1 : maxRatio (literalEq25Weights p₁ q j₁ 1) (q 1) = 47 / 2 := le_antisymm
    ((maxRatio_le_iff ⟨0, Finset.mem_univ 0⟩).mpr fun i ↦ by
      fin_cases i
      · simp only [Fin.zero_eta, hp2_0]; norm_num [q]
      · simp only [Fin.mk_one, hp2_1]; norm_num [q])
    ((by rw [hp2_0]; norm_num [q] :
      (47 / 2 : ℝ) = literalEq25Weights p₁ q j₁ 1 0 / q 1 0).trans_le (div_le_maxRatio _ _ 0))
  have hprod : p₁ j₁ / ∏ m ∈ Finset.range 2, q m j₁ = 150 / 99 := by
    rw [Finset.prod_range_succ, Finset.prod_range_one]; norm_num [p₁, q, j₁]
  refine ⟨(strictConvexOn_sq_fixed C (convex_Icc 0 1)).convexOn,
    fun i ↦ by fin_cases i <;> norm_num [C, x₁], fun i ↦ by fin_cases i <;> norm_num [p₁],
    by rw [Fin.sum_univ_two]; norm_num [p₁],
    fun k _ i ↦ by by_cases hk : k = 0 <;> fin_cases i <;> norm_num [q, hk],
    fun k _ ↦ by rw [Fin.sum_univ_two]; by_cases hk : k = 0 <;> norm_num [q, hk],
    by rw [hM0]; norm_num [p₁, q, j₁],
    hsum2, by rw [hsum2]; norm_num, hM1, hprod, by rw [hM1, hprod]; norm_num⟩

/-- Joint multi-step non-vacuity benchmark ($N = 2$, $n = 3$) for $f(t) = t^2$ on $[0, 4]$ with
distinct interior points $x_1 = (1/2, 2, 7/2) \in (0, 4)^3$, initial weights
$p_1 = (1/6, 1/3, 1/2)$, constant reference weights $q_{\mathrm{const}} = (1/3, 1/3, 1/3)$, and
variable reference weights $q_0 = (1/3, 1/3, 1/3)$, $q_1 = (1/2, 1/4, 1/4)$, verifying all
hypotheses simultaneously with strictly positive two-step refinement terms across both constant-
and variable-weight lower and upper iterations. -/
theorem nonvacuity_benchmark_fixedDim_two_step :
    let C : Set ℝ := Set.Icc 0 4
    let f : ℝ → ℝ := fun t ↦ t ^ 2
    let x₁ : Fin 3 → ℝ := ![1 / 2, 2, 7 / 2]
    let p₁ : Fin 3 → ℝ := ![1 / 6, 1 / 3, 1 / 2]
    let qc : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    let qv : ℕ → Fin 3 → ℝ :=
      fun k ↦ if k = 0 then ![1 / 3, 1 / 3, 1 / 3] else ![1 / 2, 1 / 4, 1 / 4]
    let j₁ : Fin 3 := 2
    ConvexOn ℝ C f ∧ ConvexOn ℝ (Set.Ico 0 4) f ∧ ConvexOn ℝ (Set.Ici 0) f ∧
      (∀ i, x₁ i ∈ Set.Ioo (0 : ℝ) 4) ∧ (∀ i, x₁ i ∈ C) ∧
      (∀ i, 0 < p₁ i) ∧ (∑ i : Fin 3, p₁ i = 1) ∧
      (∀ i, 0 < qc i) ∧ (∑ i : Fin 3, qc i = 1) ∧
      (∀ k < 2, ∀ i, 0 < qv k i) ∧ (∀ k < 2, ∑ i : Fin 3, qv k i = 1) ∧
      p₁ j₁ / qc j₁ = maxRatio p₁ qc ∧ p₁ j₁ / qv 0 j₁ = maxRatio p₁ (qv 0) ∧
      0 < minIterRatio p₁ (fun _ ↦ qc) 0 *
            jensenFunctional f (minIterPoints p₁ x₁ (fun _ ↦ qc) 0) qc ∧
      0 < minIterRatio p₁ (fun _ ↦ qc) 1 *
            jensenFunctional f (minIterPoints p₁ x₁ (fun _ ↦ qc) 1) qc ∧
      0 < minIterRatio p₁ qv 0 * jensenFunctional f (minIterPoints p₁ x₁ qv 0) (qv 0) ∧
      0 < minIterRatio p₁ qv 1 * jensenFunctional f (minIterPoints p₁ x₁ qv 1) (qv 1) ∧
      0 < maxIterRatio p₁ (fun _ ↦ qc) j₁ 0 *
            jensenFunctional f (maxIterPoints p₁ x₁ (fun _ ↦ qc) j₁ 0) qc ∧
      0 < maxIterRatio p₁ (fun _ ↦ qc) j₁ 1 *
            jensenFunctional f (maxIterPoints p₁ x₁ (fun _ ↦ qc) j₁ 1) qc ∧
      0 < maxIterRatio p₁ qv j₁ 0 * jensenFunctional f (maxIterPoints p₁ x₁ qv j₁ 0) (qv 0) ∧
      0 < maxIterRatio p₁ qv j₁ 1 * jensenFunctional f (maxIterPoints p₁ x₁ qv j₁ 1) (qv 1) := by
  intro C f x₁ p₁ qc qv j₁
  have hf_strict_C : StrictConvexOn ℝ C f := strictConvexOn_sq_fixed C (convex_Icc 0 4)
  have hp₁_pos : ∀ i : Fin 3, 0 < p₁ i := fun i ↦ by fin_cases i <;> norm_num [p₁]
  have hp₁_sum : ∑ i : Fin 3, p₁ i = 1 := by rw [Fin.sum_univ_three]; norm_num [p₁]
  have hqc_pos : ∀ i : Fin 3, 0 < qc i := fun i ↦ by fin_cases i <;> norm_num [qc]
  have hqc_sum : ∑ i : Fin 3, qc i = 1 := by rw [Fin.sum_univ_three]; norm_num [qc]
  have hqv_pos : ∀ k < 2, ∀ i : Fin 3, 0 < qv k i := fun k _ i ↦ by
    by_cases hk : k = 0 <;> fin_cases i <;> norm_num [qv, hk]
  have hqv_sum : ∀ k < 2, ∑ i : Fin 3, qv k i = 1 := fun k _ ↦ by
    rw [Fin.sum_univ_three]; by_cases hk : k = 0 <;> norm_num [qv, hk]
  have hx₁_Ioo : ∀ i : Fin 3, x₁ i ∈ Set.Ioo (0 : ℝ) 4 := fun i ↦ by fin_cases i <;> norm_num [x₁]
  have hx₁_C : ∀ i : Fin 3, x₁ i ∈ C := fun i ↦ Set.Ioo_subset_Icc_self (hx₁_Ioo i)
  have hM_qc : maxRatio p₁ qc = 3 / 2 := le_antisymm
    ((maxRatio_le_iff ⟨0, Finset.mem_univ 0⟩).mpr fun i ↦ by fin_cases i <;> norm_num [p₁, qc])
    ((by norm_num [p₁, qc, j₁] : (3 / 2 : ℝ) = p₁ j₁ / qc j₁).trans_le (div_le_maxRatio p₁ qc j₁))
  have hm0 : minRatio p₁ qc = 1 / 2 := le_antisymm
    ((minRatio_le_div p₁ qc 0).trans_eq (by norm_num [p₁, qc]))
    ((le_minRatio_iff ⟨0, Finset.mem_univ 0⟩).mpr fun i ↦ by fin_cases i <;> norm_num [p₁, qc])
  have hmin_att0 : minAttainingSet p₁ qc = {0} := by
    ext i; simp only [mem_minAttainingSet, hm0, Finset.mem_singleton]
    fin_cases i <;> norm_num [p₁, qc]
  have hmin_cnt0 : minAttainingCount p₁ qc = 1 := by rw [minAttainingCount_def, hmin_att0]; decide
  have hp_min1_pos : ∀ i : Fin 3, 0 < minIterWeights p₁ (fun _ ↦ qc) 1 i := fun i ↦ by
    rw [minIterWeights_succ, minIterWeights_zero, hm0, hmin_cnt0]
    fin_cases i <;> norm_num [p₁, qc]
  have hmin1_eq : minIterWeights p₁ qv 1 = minIterWeights p₁ (fun _ ↦ qc) 1 := by
    ext i; simp only [minIterWeights_succ, minIterWeights_zero]; rfl
  have hm1_c_pos : 0 < minIterRatio p₁ (fun _ ↦ qc) 1 :=
    minRatio_pos (by decide) hp_min1_pos hqc_pos
  have hm1_v_pos : 0 < minIterRatio p₁ qv 1 :=
    minRatio_pos (by decide) (fun i ↦ hmin1_eq ▸ hp_min1_pos i) (hqv_pos 1 (by decide))
  have hx_min1_eq : minIterPoints p₁ x₁ qv 1 = minIterPoints p₁ x₁ (fun _ ↦ qc) 1 := by
    ext i; simp only [minIterPoints_succ, minIterWeights_zero, minIterPoints_zero]; rfl
  have hx_min1_ne : ∃ i j : Fin 3,
      minIterPoints p₁ x₁ (fun _ ↦ qc) 1 i ≠ minIterPoints p₁ x₁ (fun _ ↦ qc) 1 j := ⟨1, 2, by
    rw [minIterPoints_succ, minIterPoints_succ, minIterWeights_zero, minIterPoints_zero, hm0]
    norm_num [p₁, qc, x₁]⟩
  have hx_max1_eq : maxIterPoints p₁ x₁ qv j₁ 1 = maxIterPoints p₁ x₁ (fun _ ↦ qc) j₁ 1 := by
    ext i; simp only [maxIterPoints_succ, maxIterPoints_zero]; rfl
  have hx_max1_ne : ∃ i j : Fin 3,
      maxIterPoints p₁ x₁ (fun _ ↦ qc) j₁ 1 i ≠ maxIterPoints p₁ x₁ (fun _ ↦ qc) j₁ 1 j := ⟨0, 1, by
    simp only [maxIterPoints_succ, maxIterPoints_zero, j₁]; norm_num [x₁]⟩
  have hx₁_ne : ∃ i j : Fin 3, x₁ i ≠ x₁ j := ⟨0, 1, by norm_num [x₁]⟩
  have hj₁_qc : p₁ j₁ / qc j₁ = maxRatio p₁ qc := by rw [hM_qc]; norm_num [p₁, qc, j₁]
  have hM1_c := maxIterRatio_eq_div_prod hp₁_sum
    (q := fun _ ↦ qc) hj₁_qc (N := 2) (fun _ _ ↦ hqc_pos) (fun _ _ ↦ hqc_sum) (k := 1) (by decide)
  have hM1_v := maxIterRatio_eq_div_prod hp₁_sum
    hj₁_qc (N := 2) hqv_pos hqv_sum (k := 1) (by decide)
  have hM1_c_pos : 0 < maxIterRatio p₁ (fun _ ↦ qc) j₁ 1 := by
    rw [hM1_c, Finset.prod_range_succ, Finset.prod_range_one]; norm_num [p₁, qc, j₁]
  have hM1_v_pos : 0 < maxIterRatio p₁ qv j₁ 1 := by
    rw [hM1_v, Finset.prod_range_succ, Finset.prod_range_one]; norm_num [p₁, qv, j₁]
  have hJ0_pos := jensenFunctional_pos_of_strictConvexOn hf_strict_C hqc_pos hqc_sum hx₁_C hx₁_ne
  refine ⟨hf_strict_C.convexOn, (strictConvexOn_sq_fixed _ (convex_Ico 0 4)).convexOn,
    (strictConvexOn_sq_fixed _ (convex_Ici 0)).convexOn,
    hx₁_Ioo, hx₁_C, hp₁_pos, hp₁_sum, hqc_pos, hqc_sum, hqv_pos, hqv_sum, hj₁_qc, hj₁_qc,
    mul_pos (by simp [minIterRatio_def, hm0]) hJ0_pos,
    mul_pos hm1_c_pos (jensenFunctional_pos_of_strictConvexOn hf_strict_C hqc_pos hqc_sum
      (minIterPoints_mem hf_strict_C.1 hx₁_C (N := 2)
        (fun _ _ ↦ hqc_pos) (fun _ _ ↦ hqc_sum) 1 (by decide)) hx_min1_ne),
    mul_pos (by change 0 < minRatio p₁ qc; rw [hm0]; norm_num) hJ0_pos,
    mul_pos hm1_v_pos (jensenFunctional_pos_of_strictConvexOn hf_strict_C (hqv_pos 1 (by decide))
      (hqv_sum 1 (by decide))
      (minIterPoints_mem hf_strict_C.1 hx₁_C (N := 2) hqv_pos hqv_sum 1 (by decide))
      (hx_min1_eq ▸ hx_min1_ne)),
    mul_pos (by simp [maxIterRatio_def, hM_qc]) hJ0_pos,
    mul_pos hM1_c_pos (jensenFunctional_pos_of_strictConvexOn hf_strict_C hqc_pos hqc_sum
      (maxIterPoints_mem hf_strict_C.1 hx₁_C (N := 2)
        (fun _ _ ↦ hqc_pos) (fun _ _ ↦ hqc_sum) 1 (by decide)) hx_max1_ne),
    mul_pos (by change 0 < maxRatio p₁ qc; rw [hM_qc]; norm_num) hJ0_pos,
    mul_pos hM1_v_pos (jensenFunctional_pos_of_strictConvexOn hf_strict_C (hqv_pos 1 (by decide))
      (hqv_sum 1 (by decide))
      (maxIterPoints_mem hf_strict_C.1 hx₁_C (N := 2) hqv_pos hqv_sum 1 (by decide))
      (hx_max1_eq ▸ hx_max1_ne))⟩

end Papers.arxiv_2405_15680
