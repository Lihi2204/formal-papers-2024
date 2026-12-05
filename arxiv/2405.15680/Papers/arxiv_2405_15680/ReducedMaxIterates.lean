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

public import Papers.arxiv_2405_15680.ReducedDimIterates

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dimension-Reducing Maximum-Ratio Refinements, Stabilization, and Counterexamples

This module formalizes under standard Lean axioms the dimension-reducing maximum-ratio
refinements, stabilization and product-ratio identities, strict initial maximality
specialization, literal-index counterexamples, and joint intended-domain non-vacuity benchmark from
Section 2 of Shoshana Abramovich, *"More on Jensen functional and convexity"*
(`arXiv:2405.15680v1`):

* the maximum-ratio support-pruning recursion (`maxKeepSupport`, `nextMaxIndex`, `reducedMaxState`,
  `reducedMaxDim`, `reducedMaxWeights`, `reducedMaxIndex`, `reducedMaxSlice`, `reducedMaxRatio`,
  `reducedMaxPoints`), proving dimension and index stabilization $n_1 \ge n_2 = n_k$ for $k \ge 2$,
  the sharp tracked-index product formula
  $M_k = p_{j_1, 1} / \prod_{m=1}^k q_{j_m, m}$, and the reverse inequality
  $J_{n_1}(f, \mathbf{x}_1, \mathbf{p}_1) - \sum_{k=1}^N M_k J_{n_k}(f, \mathbf{x}_k, \mathbf{q}_k)
  \le 0$ for $N \ge 1$;
* the strict initial maximality specialization showing that when $p_{i, 1} / q_{i, 1} < M_1$ for
  all $i \neq j_1$, no indices are eliminated ($n_k = n_1$), the maximizing index remains $j_1$ at
  every step, the unshifted product formula $M_k = p_{j_1, 1} / \prod_{m=1}^k q_{j_1, m}$ holds,
  and all weights and points follow the fixed-dimension update rule;
* concrete counterexamples on $[0, 1)$ demonstrating that when $M_1$ has ties below $j_1$,
  eliminating tied indices shifts the maximizing position from $j_1$ to $j_2 < j_1$, both in-bounds
  (where literal $q_{j_1, m}$ evaluates to $16/9 \neq 16/3 = M_2$) and out-of-bounds
  ($n_2 \le j_1$);
* a joint intended-domain non-vacuity benchmark on $[0, 4)$ exhibiting strict dimension drop
  $n_2 < n_1$ and strict separation across both the minimum-ratio and maximum-ratio recursions.

## Main declarations

* `Papers.«arxiv-2405.15680».maxKeepSupport`, `Papers.«arxiv-2405.15680».nextMaxIndex`,
  `Papers.«arxiv-2405.15680».reducedMaxDim`, `Papers.«arxiv-2405.15680».reducedMaxWeights`,
  `Papers.«arxiv-2405.15680».reducedMaxIndex`, `Papers.«arxiv-2405.15680».reducedMaxPoints`,
  `Papers.«arxiv-2405.15680».reducedMaxRatio`: maximum-ratio dimension-reducing iteration.
* `Papers.«arxiv-2405.15680».sub_sum_reducedMaxRatio_mul_jensenFunctional_nonpos_and_eq`,
  `Papers.«arxiv-2405.15680».sub_sum_reducedMaxRatio_mul_jensenFunctional_nonpos_and_eq_Ico`:
  multi-step upper bound, sharp product formula, and dimension stabilization on convex sets and
  $[a, b)$.
* `Papers.«arxiv-2405.15680».reducedMax_eq_fixed_of_strict_init`: strict initial maximality
  specialization preserving $n_k = n_1$ and $j_k = j_1$ with fixed-dimension updates.
* `Papers.«arxiv-2405.15680».counterexample_theorem9_literal_eq217`,
  `Papers.«arxiv-2405.15680».counterexample_theorem9_literal_eq217_out_of_bounds`:
  counterexamples for the unshifted index $j_1$ in the product denominator when $M_1$ has ties.
* `Papers.«arxiv-2405.15680».nonvacuity_benchmark_reducedDim_Ico`: concrete tied-ratio benchmark
  on $[0, 4)$ witnessing strict dimension drop $n_2 < n_1$ and strict separation across all bounds.

## Source correspondence

* Equations (`\label{2.14}`, `\label{2.15}`, `main.tex` lines 575–600) ↔ `maxKeepSupport`,
  `nextMaxIndex`, `reducedMaxState`, `reducedMaxDim`, `reducedMaxWeights`, `reducedMaxIndex`,
  `reducedMaxPoints`.
* Theorem 9 (`\label{Th9}`, `\label{2.16}`–`\label{2.19}`, `main.tex` lines 607–732) ↔
  `sub_sum_reducedMaxRatio_mul_jensenFunctional_nonpos_and_eq_Ico` (and general convex-set form
  `sub_sum_reducedMaxRatio_mul_jensenFunctional_nonpos_and_eq`).
* Remark 1 (`\label{Rem1}`, `main.tex` lines 734–739) ↔ `reducedMax_eq_fixed_of_strict_init`
  (and component lemmas `reducedMaxDim_eq_of_strict_init`, `reducedMaxIndex_val_eq_of_strict_init`,
  `reducedMaxRatio_eq_div_prod_init_of_strict`).
-/

@[expose] public section

namespace Papers.arxiv_2405_15680

/-! ### Reduced-Dimension Maximum-Ratio Recursion, Stabilization, and Product Formula -/

/-- Surviving index set $\{i \in \mathrm{Fin}\,n : p_i / q_i \neq \max_r (p_r / q_r) \lor i = j_k\}$
eliminating all ties for the maximum weight ratio except the designated index $j_k$. -/
noncomputable def maxKeepSupport {n : ℕ} (p q : Fin n → ℝ) (jk : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ p i / q i ≠ maxRatio p q ∨ i = jk)

lemma maxKeepSupport_def {n : ℕ} (p q : Fin n → ℝ) (jk : Fin n) :
    maxKeepSupport p q jk =
      Finset.univ.filter (fun i ↦ p i / q i ≠ maxRatio p q ∨ i = jk) :=
  rfl

@[simp, grind =]
lemma mem_maxKeepSupport {n : ℕ} {p q : Fin n → ℝ} {jk i : Fin n} :
    i ∈ maxKeepSupport p q jk ↔ p i / q i ≠ maxRatio p q ∨ i = jk := by
  simp [maxKeepSupport]

lemma self_mem_maxKeepSupport {n : ℕ} (p q : Fin n → ℝ) (jk : Fin n) :
    jk ∈ maxKeepSupport p q jk :=
  mem_maxKeepSupport.mpr (Or.inr rfl)

/-- Unique position $j_{k+1} \in \mathrm{Fin}\,|K_k|$ to which the designated maximizing index
$j_k$ maps under the increasing bijection `orderEmbOfFin` of `maxKeepSupport p q jk`. -/
noncomputable def nextMaxIndex {n : ℕ} (p q : Fin n → ℝ) (jk : Fin n) :
    Fin (maxKeepSupport p q jk).card :=
  ((maxKeepSupport p q jk).orderIsoOfFin rfl).symm ⟨jk, self_mem_maxKeepSupport p q jk⟩

lemma nextMaxIndex_def {n : ℕ} (p q : Fin n → ℝ) (jk : Fin n) :
    nextMaxIndex p q jk =
      ((maxKeepSupport p q jk).orderIsoOfFin rfl).symm ⟨jk, self_mem_maxKeepSupport p q jk⟩ :=
  rfl

@[simp, grind =]
lemma orderEmbOfFin_nextMaxIndex {n : ℕ} (p q : Fin n → ℝ) (jk : Fin n) :
    (maxKeepSupport p q jk).orderEmbOfFin rfl (nextMaxIndex p q jk) = jk := by
  change (((maxKeepSupport p q jk).orderIsoOfFin rfl
    (((maxKeepSupport p q jk).orderIsoOfFin rfl).symm
      ⟨jk, self_mem_maxKeepSupport p q jk⟩)) : Fin n) = jk
  simp

@[simp]
lemma orderEmbOfFin_eq_self_iff_eq_nextMaxIndex {n : ℕ} (p q : Fin n → ℝ) (jk : Fin n)
    (r : Fin (maxKeepSupport p q jk).card) :
    (maxKeepSupport p q jk).orderEmbOfFin rfl r = jk ↔ r = nextMaxIndex p q jk := by
  constructor
  · intro hr
    apply ((maxKeepSupport p q jk).orderEmbOfFin rfl).injective
    rw [hr, orderEmbOfFin_nextMaxIndex]
  · rintro rfl
    exact orderEmbOfFin_nextMaxIndex p q jk

private lemma sum_maxKeepSupport_erase_eq {n : ℕ} {M : Type*} [AddCommMonoid M]
    (p q : Fin n → ℝ) (jk : Fin n) (h : Fin n → M) :
    (∑ r ∈ Finset.univ.erase (nextMaxIndex p q jk),
      h ((maxKeepSupport p q jk).orderEmbOfFin rfl r)) =
    ∑ i ∈ (maxKeepSupport p q jk).erase jk, h i := by
  let K := maxKeepSupport p q jk
  let emb := K.orderEmbOfFin rfl
  let jNext := nextMaxIndex p q jk
  have hrew : (∑ r ∈ Finset.univ.erase jNext, h (emb r)) =
      ∑ r : Fin K.card, if emb r = jk then 0 else h (emb r) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jNext)]
    have hj0 : (if emb jNext = jk then (0 : M) else h (emb jNext)) = 0 := by
      dsimp only [emb, jNext, K]
      rw [orderEmbOfFin_nextMaxIndex]
      simp only [↓reduceIte]
    rw [hj0, zero_add]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hemb_ne : emb r ≠ jk :=
      mt (orderEmbOfFin_eq_self_iff_eq_nextMaxIndex p q jk r).mp (Finset.ne_of_mem_erase hr)
    simp only [hemb_ne, ↓reduceIte]
  rw [hrew, sum_orderEmbOfFin K (fun i ↦ if i = jk then (0 : M) else h i)]
  rw [← Finset.add_sum_erase K _ (self_mem_maxKeepSupport p q jk)]
  simp only [↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' (Finset.ne_of_mem_erase hi)]

/-- Dimension, weight tuple, and tracked maximizing index state
$\langle n_k, (\mathbf{p}_k, j_k) \rangle$ for the maximum-ratio dimension-reducing recursion. -/
noncomputable def reducedMaxState {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (j₁ : Fin n₁) (q : ℕ → ℕ → ℝ) :
    ℕ → Σ nk : ℕ, (Fin nk → ℝ) × Fin nk
  | 0 => ⟨n₁, (p₁, j₁)⟩
  | k + 1 =>
    let st := reducedMaxState p₁ j₁ q k
    let nk := st.1
    let pk := st.2.1
    let jk := st.2.2
    let qk : Fin nk → ℝ := fun i ↦ q k i.val
    let Mk := maxRatio pk qk
    let K := maxKeepSupport pk qk jk
    let emb := K.orderEmbOfFin rfl
    let jNext := nextMaxIndex pk qk jk
    ⟨K.card, (fun r ↦ if r = jNext then Mk else pk (emb r) - Mk * qk (emb r), jNext)⟩

/-- Dimension $n_k$ at step $k$ of the maximum-ratio dimension-reducing recursion. -/
noncomputable def reducedMaxDim {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (j₁ : Fin n₁) (q : ℕ → ℕ → ℝ)
    (k : ℕ) : ℕ :=
  (reducedMaxState p₁ j₁ q k).1

/-- Weight tuple $\mathbf{p}_k : \mathrm{Fin}\,n_k \to \mathbb{R}$ at step $k$ of the maximum-ratio
dimension-reducing recursion. -/
noncomputable def reducedMaxWeights {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (j₁ : Fin n₁) (q : ℕ → ℕ → ℝ)
    (k : ℕ) : Fin (reducedMaxDim p₁ j₁ q k) → ℝ :=
  (reducedMaxState p₁ j₁ q k).2.1

/-- Tracked maximizing index $j_k : \mathrm{Fin}\,n_k$ at step $k$ of the maximum-ratio
dimension-reducing recursion. -/
noncomputable def reducedMaxIndex {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (j₁ : Fin n₁) (q : ℕ → ℕ → ℝ)
    (k : ℕ) : Fin (reducedMaxDim p₁ j₁ q k) :=
  (reducedMaxState p₁ j₁ q k).2.2

/-- Step-$k$ reference weight slice $\mathbf{q}_k : \mathrm{Fin}\,n_k \to \mathbb{R}$ given by
$i \mapsto q(k, i)$ in the maximum-ratio recursion. -/
def reducedMaxSlice {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (j₁ : Fin n₁) (q : ℕ → ℕ → ℝ) (k : ℕ) :
    Fin (reducedMaxDim p₁ j₁ q k) → ℝ :=
  fun i ↦ q k i.val

/-- Maximum coordinatewise ratio $M_k = \max_i (p_{i, k} / q_{i, k})$ at step $k$ of the
maximum-ratio dimension-reducing recursion. -/
noncomputable def reducedMaxRatio {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (j₁ : Fin n₁) (q : ℕ → ℕ → ℝ)
    (k : ℕ) : ℝ :=
  maxRatio (reducedMaxWeights p₁ j₁ q k) (reducedMaxSlice p₁ j₁ q k)

/-- Point tuple $\mathbf{x}_k : \mathrm{Fin}\,n_k \to E$ at step $k$ of the maximum-ratio
dimension-reducing recursion, placing the $\mathbf{q}_k$-barycenter at $j_{k+1}$ and keeping
$x_{\mathrm{emb}(r), k}$ at all other surviving coordinates. -/
noncomputable def reducedMaxPoints {E : Type*} [AddCommGroup E] [Module ℝ E] {n₁ : ℕ}
    (p₁ : Fin n₁ → ℝ) (j₁ : Fin n₁) (x₁ : Fin n₁ → E) (q : ℕ → ℕ → ℝ) :
    (k : ℕ) → Fin (reducedMaxDim p₁ j₁ q k) → E
  | 0 => x₁
  | k + 1 =>
    let pk := reducedMaxWeights p₁ j₁ q k
    let jk := reducedMaxIndex p₁ j₁ q k
    let xk := reducedMaxPoints p₁ j₁ x₁ q k
    let qk := reducedMaxSlice p₁ j₁ q k
    let K := maxKeepSupport pk qk jk
    let emb := K.orderEmbOfFin rfl
    let jNext : Fin (reducedMaxDim p₁ j₁ q (k + 1)) := nextMaxIndex pk qk jk
    fun r ↦ if r = jNext then ∑ i, qk i • xk i else xk (emb r)

section ReducedMaxAPI

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

lemma reducedMaxDim_def {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (j₁ : Fin n₁) (q : ℕ → ℕ → ℝ) (k : ℕ) :
    reducedMaxDim p₁ j₁ q k = (reducedMaxState p₁ j₁ q k).1 :=
  rfl

@[simp, grind =]
lemma reducedMaxDim_zero {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (j₁ : Fin n₁) (q : ℕ → ℕ → ℝ) :
    reducedMaxDim p₁ j₁ q 0 = n₁ :=
  rfl

@[simp, grind =]
lemma reducedMaxDim_succ {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (j₁ : Fin n₁) (q : ℕ → ℕ → ℝ) (k : ℕ) :
    reducedMaxDim p₁ j₁ q (k + 1) =
      (maxKeepSupport (reducedMaxWeights p₁ j₁ q k) (reducedMaxSlice p₁ j₁ q k)
        (reducedMaxIndex p₁ j₁ q k)).card :=
  rfl

lemma reducedMaxWeights_def {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (j₁ : Fin n₁) (q : ℕ → ℕ → ℝ) (k : ℕ) :
    reducedMaxWeights p₁ j₁ q k = (reducedMaxState p₁ j₁ q k).2.1 :=
  rfl

@[simp, grind =]
lemma reducedMaxWeights_zero {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (j₁ : Fin n₁) (q : ℕ → ℕ → ℝ) :
    reducedMaxWeights p₁ j₁ q 0 = p₁ :=
  rfl

@[grind =]
lemma reducedMaxWeights_succ {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (j₁ : Fin n₁) (q : ℕ → ℕ → ℝ) (k : ℕ)
    (r : Fin (reducedMaxDim p₁ j₁ q (k + 1))) :
    reducedMaxWeights p₁ j₁ q (k + 1) r =
      let pk := reducedMaxWeights p₁ j₁ q k
      let jk := reducedMaxIndex p₁ j₁ q k
      let qk := reducedMaxSlice p₁ j₁ q k
      let emb := (maxKeepSupport pk qk jk).orderEmbOfFin (reducedMaxDim_succ p₁ j₁ q k).symm
      if r = reducedMaxIndex p₁ j₁ q (k + 1) then reducedMaxRatio p₁ j₁ q k
      else pk (emb r) - reducedMaxRatio p₁ j₁ q k * qk (emb r) :=
  rfl

lemma reducedMaxIndex_def {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (j₁ : Fin n₁) (q : ℕ → ℕ → ℝ) (k : ℕ) :
    reducedMaxIndex p₁ j₁ q k = (reducedMaxState p₁ j₁ q k).2.2 :=
  rfl

@[simp, grind =]
lemma reducedMaxIndex_zero {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (j₁ : Fin n₁) (q : ℕ → ℕ → ℝ) :
    reducedMaxIndex p₁ j₁ q 0 = j₁ :=
  rfl

@[simp, grind =]
lemma reducedMaxIndex_succ {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (j₁ : Fin n₁) (q : ℕ → ℕ → ℝ) (k : ℕ) :
    reducedMaxIndex p₁ j₁ q (k + 1) =
      nextMaxIndex (reducedMaxWeights p₁ j₁ q k) (reducedMaxSlice p₁ j₁ q k)
        (reducedMaxIndex p₁ j₁ q k) :=
  rfl

lemma reducedMaxSlice_def {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (j₁ : Fin n₁) (q : ℕ → ℕ → ℝ) (k : ℕ) :
    reducedMaxSlice p₁ j₁ q k = fun i ↦ q k i.val :=
  rfl

@[simp, grind =]
lemma reducedMaxSlice_apply {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (j₁ : Fin n₁) (q : ℕ → ℕ → ℝ) (k : ℕ)
    (i : Fin (reducedMaxDim p₁ j₁ q k)) :
    reducedMaxSlice p₁ j₁ q k i = q k i.val :=
  rfl

lemma reducedMaxRatio_def {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (j₁ : Fin n₁) (q : ℕ → ℕ → ℝ) (k : ℕ) :
    reducedMaxRatio p₁ j₁ q k =
      maxRatio (reducedMaxWeights p₁ j₁ q k) (reducedMaxSlice p₁ j₁ q k) :=
  rfl

@[simp, grind =]
lemma reducedMaxPoints_zero {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (j₁ : Fin n₁) (x₁ : Fin n₁ → E)
    (q : ℕ → ℕ → ℝ) :
    reducedMaxPoints p₁ j₁ x₁ q 0 = x₁ :=
  rfl

@[grind =]
lemma reducedMaxPoints_succ {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (j₁ : Fin n₁) (x₁ : Fin n₁ → E)
    (q : ℕ → ℕ → ℝ) (k : ℕ) (r : Fin (reducedMaxDim p₁ j₁ q (k + 1))) :
    reducedMaxPoints p₁ j₁ x₁ q (k + 1) r =
      let pk := reducedMaxWeights p₁ j₁ q k
      let jk := reducedMaxIndex p₁ j₁ q k
      let xk := reducedMaxPoints p₁ j₁ x₁ q k
      let qk := reducedMaxSlice p₁ j₁ q k
      let emb := (maxKeepSupport pk qk jk).orderEmbOfFin (reducedMaxDim_succ p₁ j₁ q k).symm
      if r = reducedMaxIndex p₁ j₁ q (k + 1) then ∑ i, qk i • xk i else xk (emb r) :=
  rfl

/-- Every dimension $n_k$ in the maximum-ratio recursion is strictly positive because $j_k$ always
belongs to `maxKeepSupport`. -/
lemma reducedMaxDim_pos {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (j₁ : Fin n₁) (q : ℕ → ℕ → ℝ) (k : ℕ) :
    0 < reducedMaxDim p₁ j₁ q k := by
  cases k with
  | zero => exact j₁.pos
  | succ k =>
    rw [reducedMaxDim_succ]
    exact Finset.card_pos.mpr ⟨_, self_mem_maxKeepSupport _ _ _⟩

/-- Monotone dimension step $n_{k+1} \le n_k$ in the maximum-ratio recursion. -/
lemma reducedMaxDim_succ_le {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (j₁ : Fin n₁) (q : ℕ → ℕ → ℝ) (k : ℕ) :
    reducedMaxDim p₁ j₁ q (k + 1) ≤ reducedMaxDim p₁ j₁ q k := by
  rw [reducedMaxDim_succ]
  exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)

/-- Initial dimension bound $n_2 \le n_1$ (at 0-based step $1$). -/
lemma reducedMaxDim_one_le_init {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (j₁ : Fin n₁) (q : ℕ → ℕ → ℝ) :
    reducedMaxDim p₁ j₁ q 1 ≤ n₁ :=
  reducedMaxDim_succ_le p₁ j₁ q 0

private lemma sum_maxKeepSupport_erase_sub {n : ℕ} {p q : Fin n → ℝ} {jk : Fin n}
    (hq : ∀ i, 0 < q i) (hjk : p jk / q jk = maxRatio p q) :
    ∑ i ∈ (maxKeepSupport p q jk).erase jk, (p i - maxRatio p q * q i) =
      ∑ i : Fin n, (p i - maxRatio p q * q i) := by
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [Finset.mem_erase, mem_maxKeepSupport] at hi
  push Not at hi
  by_cases h : i = jk
  · subst h
    exact (sub_maxRatio_mul_eq_zero_iff (hq i)).mpr hjk
  · exact (sub_maxRatio_mul_eq_zero_iff (hq i)).mpr ((hi h).1)

private lemma sum_maxKeepSupport_erase_sub_mul {n : ℕ} {p q : Fin n → ℝ} {jk : Fin n}
    (hq : ∀ i, 0 < q i) (hjk : p jk / q jk = maxRatio p q) (g : Fin n → ℝ) :
    ∑ i ∈ (maxKeepSupport p q jk).erase jk, (p i - maxRatio p q * q i) * g i =
      ∑ i : Fin n, (p i - maxRatio p q * q i) * g i := by
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [Finset.mem_erase, mem_maxKeepSupport] at hi
  push Not at hi
  have hzero : p i - maxRatio p q * q i = 0 := by
    by_cases h : i = jk
    · subst h; exact (sub_maxRatio_mul_eq_zero_iff (hq i)).mpr hjk
    · exact (sub_maxRatio_mul_eq_zero_iff (hq i)).mpr ((hi h).1)
  rw [hzero, zero_mul]

private lemma sum_maxKeepSupport_erase_sub_smul {n : ℕ} {p q : Fin n → ℝ} {jk : Fin n}
    (hq : ∀ i, 0 < q i) (hjk : p jk / q jk = maxRatio p q) (x : Fin n → E) :
    ∑ i ∈ (maxKeepSupport p q jk).erase jk, (p i - maxRatio p q * q i) • x i =
      ∑ i : Fin n, (p i - maxRatio p q * q i) • x i := by
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [Finset.mem_erase, mem_maxKeepSupport] at hi
  push Not at hi
  have hzero : p i - maxRatio p q * q i = 0 := by
    by_cases h : i = jk
    · subst h; exact (sub_maxRatio_mul_eq_zero_iff (hq i)).mpr hjk
    · exact (sub_maxRatio_mul_eq_zero_iff (hq i)).mpr ((hi h).1)
  rw [hzero, zero_smul]

/-- Core step invariants for the maximum-ratio recursion: at every step $k < N$, the tracked index
$j_k$ attains $M_k > 0$, weights sum to $1$, and for $1 \le k \le N$, the weight at $j_k$ is
strictly positive while all other weights are strictly negative. -/
private lemma reducedMax_invariants {n₁ N : ℕ} {p₁ : Fin n₁ → ℝ} {j₁ : Fin n₁}
    {q : ℕ → ℕ → ℝ} (hp₁_sum : ∑ i, p₁ i = 1)
    (hj₁ : p₁ j₁ / q 0 j₁.val = maxRatio p₁ (fun i ↦ q 0 i.val))
    (hq_pos : ∀ k < N, ∀ i : Fin (reducedMaxDim p₁ j₁ q k), 0 < q k i.val)
    (hq_sum : ∀ k < N, ∑ i : Fin (reducedMaxDim p₁ j₁ q k), q k i.val = 1) :
    ∀ k ≤ N,
      (∑ i, reducedMaxWeights p₁ j₁ q k i = 1) ∧
      (1 ≤ k → 0 < reducedMaxWeights p₁ j₁ q k (reducedMaxIndex p₁ j₁ q k) ∧
        ∀ r, r ≠ reducedMaxIndex p₁ j₁ q k → reducedMaxWeights p₁ j₁ q k r < 0) ∧
      (k < N → reducedMaxWeights p₁ j₁ q k (reducedMaxIndex p₁ j₁ q k) /
          reducedMaxSlice p₁ j₁ q k (reducedMaxIndex p₁ j₁ q k) =
        reducedMaxRatio p₁ j₁ q k ∧ 0 < reducedMaxRatio p₁ j₁ q k) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨hp₁_sum, fun h ↦ absurd h (by omega), fun hkN ↦ ?_⟩
    exact ⟨hj₁, maxRatio_pos (hq_pos 0 hkN) hp₁_sum (hq_sum 0 hkN)⟩
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hk
    obtain ⟨hpk_sum, _, hMax_k⟩ := ih hkN.le
    obtain ⟨hjk_att, hMk_pos⟩ := hMax_k hkN
    let pk := reducedMaxWeights p₁ j₁ q k
    let jk := reducedMaxIndex p₁ j₁ q k
    let qk := reducedMaxSlice p₁ j₁ q k
    let K := maxKeepSupport pk qk jk
    let emb := K.orderEmbOfFin rfl
    let jNext : Fin (reducedMaxDim p₁ j₁ q (k + 1)) := nextMaxIndex pk qk jk
    have hqk_pos : ∀ i, 0 < qk i := hq_pos k hkN
    have hneg : ∀ r : Fin (reducedMaxDim p₁ j₁ q (k + 1)), r ≠ jNext →
        pk (emb r) - reducedMaxRatio p₁ j₁ q k * qk (emb r) < 0 := by
      intro r hr
      have hmem : emb r ∈ K := Finset.orderEmbOfFin_mem K rfl r
      have hne_jk : emb r ≠ jk := mt (orderEmbOfFin_eq_self_iff_eq_nextMaxIndex pk qk jk r).mp hr
      have hne_max : pk (emb r) / qk (emb r) ≠ maxRatio pk qk := by
        rcases mem_maxKeepSupport.mp hmem with h1 | h2
        · exact h1
        · exact absurd h2 hne_jk
      have hne_zero : pk (emb r) - maxRatio pk qk * qk (emb r) ≠ 0 :=
        mt (sub_maxRatio_mul_eq_zero_iff (hqk_pos (emb r))).mp hne_max
      have hle_zero : pk (emb r) - maxRatio pk qk * qk (emb r) ≤ 0 := by
        linarith [maxRatio_mul_sub_nonneg (p := pk) (hqk_pos (emb r))]
      exact lt_of_le_of_ne hle_zero hne_zero
    have hsum_next : ∑ r : Fin (reducedMaxDim p₁ j₁ q (k + 1)),
        reducedMaxWeights p₁ j₁ q (k + 1) r = 1 := by
      rw [← Finset.add_sum_erase Finset.univ (fun r ↦ reducedMaxWeights p₁ j₁ q (k + 1) r)
        (Finset.mem_univ jNext)]
      have h_at : reducedMaxWeights p₁ j₁ q (k + 1) jNext = reducedMaxRatio p₁ j₁ q k := by
        rw [reducedMaxWeights_succ]
        dsimp only
        simp only [reducedMaxIndex_succ, jNext, pk, jk, qk]
        simp
      have h_rest : ∑ r ∈ Finset.univ.erase jNext, reducedMaxWeights p₁ j₁ q (k + 1) r =
          ∑ i ∈ K.erase jk, (pk i - maxRatio pk qk * qk i) := by
        have hcongr : ∑ r ∈ Finset.univ.erase jNext, reducedMaxWeights p₁ j₁ q (k + 1) r =
            ∑ r ∈ Finset.univ.erase (nextMaxIndex pk qk jk),
              (pk ((maxKeepSupport pk qk jk).orderEmbOfFin rfl r) -
                maxRatio pk qk * qk ((maxKeepSupport pk qk jk).orderEmbOfFin rfl r)) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hr_ne : r ≠ jNext := Finset.ne_of_mem_erase hr
          rw [reducedMaxWeights_succ]
          dsimp only
          simp only [reducedMaxIndex_succ, hr_ne, ↓reduceIte, jNext, pk, jk, qk,
            reducedMaxRatio_def]
          rfl
        exact hcongr.trans (sum_maxKeepSupport_erase_eq pk qk jk
          (fun i ↦ pk i - maxRatio pk qk * qk i))
      rw [h_at, h_rest, sum_maxKeepSupport_erase_sub hqk_pos hjk_att, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hpk_sum, show (∑ i, qk i) = 1 from hq_sum k hkN, mul_one,
        reducedMaxRatio_def]
      ring
    have hsigns : 0 < reducedMaxWeights p₁ j₁ q (k + 1) (reducedMaxIndex p₁ j₁ q (k + 1)) ∧
        ∀ r, r ≠ reducedMaxIndex p₁ j₁ q (k + 1) → reducedMaxWeights p₁ j₁ q (k + 1) r < 0 := by
      refine ⟨?_, fun r hr ↦ ?_⟩
      · rw [reducedMaxWeights_succ, reducedMaxIndex_succ]
        simpa [pk, jk, qk] using hMk_pos
      · rw [reducedMaxWeights_succ, reducedMaxIndex_succ]
        rw [reducedMaxIndex_succ] at hr
        dsimp only
        have hr' : r ≠ jNext := hr
        simp only [hr', ↓reduceIte, jNext, pk, jk, qk]
        exact hneg r hr'
    refine ⟨hsum_next, fun _ ↦ hsigns, fun hk1N ↦ ?_⟩
    have hq1_pos := hq_pos (k + 1) hk1N
    have hM1_pos : 0 < reducedMaxRatio p₁ j₁ q (k + 1) :=
      maxRatio_pos hq1_pos hsum_next (hq_sum (k + 1) hk1N)
    refine ⟨?_, hM1_pos⟩
    have hj1_pos : 0 < reducedMaxWeights p₁ j₁ q (k + 1) (reducedMaxIndex p₁ j₁ q (k + 1)) /
        reducedMaxSlice p₁ j₁ q (k + 1) (reducedMaxIndex p₁ j₁ q (k + 1)) :=
      div_pos hsigns.1 (hq1_pos _)
    refine le_antisymm (div_le_maxRatio _ _ _) ?_
    rw [reducedMaxRatio_def, maxRatio_le_iff ⟨reducedMaxIndex p₁ j₁ q (k + 1), Finset.mem_univ _⟩]
    intro r
    by_cases hr : r = reducedMaxIndex p₁ j₁ q (k + 1)
    · subst hr; exact le_rfl
    · exact (div_neg_of_neg_of_pos (hsigns.2 r hr) (hq1_pos r)).le.trans hj1_pos.le

lemma reducedMaxWeights_sum {n₁ N : ℕ} {p₁ : Fin n₁ → ℝ} {j₁ : Fin n₁} {q : ℕ → ℕ → ℝ}
    (hp₁_sum : ∑ i, p₁ i = 1)
    (hj₁ : p₁ j₁ / q 0 j₁.val = maxRatio p₁ (fun i ↦ q 0 i.val))
    (hq_pos : ∀ k < N, ∀ i : Fin (reducedMaxDim p₁ j₁ q k), 0 < q k i.val)
    (hq_sum : ∀ k < N, ∑ i : Fin (reducedMaxDim p₁ j₁ q k), q k i.val = 1)
    {k : ℕ} (hk : k ≤ N) :
    ∑ i, reducedMaxWeights p₁ j₁ q k i = 1 :=
  (reducedMax_invariants hp₁_sum hj₁ hq_pos hq_sum k hk).1

lemma reducedMaxWeights_index_pos {n₁ N : ℕ} {p₁ : Fin n₁ → ℝ} {j₁ : Fin n₁} {q : ℕ → ℕ → ℝ}
    (hp₁_sum : ∑ i, p₁ i = 1)
    (hj₁ : p₁ j₁ / q 0 j₁.val = maxRatio p₁ (fun i ↦ q 0 i.val))
    (hq_pos : ∀ k < N, ∀ i : Fin (reducedMaxDim p₁ j₁ q k), 0 < q k i.val)
    (hq_sum : ∀ k < N, ∑ i : Fin (reducedMaxDim p₁ j₁ q k), q k i.val = 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    0 < reducedMaxWeights p₁ j₁ q k (reducedMaxIndex p₁ j₁ q k) :=
  ((reducedMax_invariants hp₁_sum hj₁ hq_pos hq_sum k hkN).2.1 hk1).1

lemma reducedMaxWeights_neg_of_ne {n₁ N : ℕ} {p₁ : Fin n₁ → ℝ} {j₁ : Fin n₁} {q : ℕ → ℕ → ℝ}
    (hp₁_sum : ∑ i, p₁ i = 1)
    (hj₁ : p₁ j₁ / q 0 j₁.val = maxRatio p₁ (fun i ↦ q 0 i.val))
    (hq_pos : ∀ k < N, ∀ i : Fin (reducedMaxDim p₁ j₁ q k), 0 < q k i.val)
    (hq_sum : ∀ k < N, ∑ i : Fin (reducedMaxDim p₁ j₁ q k), q k i.val = 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) {r : Fin (reducedMaxDim p₁ j₁ q k)}
    (hr : r ≠ reducedMaxIndex p₁ j₁ q k) :
    reducedMaxWeights p₁ j₁ q k r < 0 :=
  ((reducedMax_invariants hp₁_sum hj₁ hq_pos hq_sum k hkN).2.1 hk1).2 r hr

lemma reducedMaxIndex_attains_maxRatio {n₁ N : ℕ} {p₁ : Fin n₁ → ℝ} {j₁ : Fin n₁}
    {q : ℕ → ℕ → ℝ} (hp₁_sum : ∑ i, p₁ i = 1)
    (hj₁ : p₁ j₁ / q 0 j₁.val = maxRatio p₁ (fun i ↦ q 0 i.val))
    (hq_pos : ∀ k < N, ∀ i : Fin (reducedMaxDim p₁ j₁ q k), 0 < q k i.val)
    (hq_sum : ∀ k < N, ∑ i : Fin (reducedMaxDim p₁ j₁ q k), q k i.val = 1)
    {k : ℕ} (hkN : k < N) :
    reducedMaxWeights p₁ j₁ q k (reducedMaxIndex p₁ j₁ q k) /
        reducedMaxSlice p₁ j₁ q k (reducedMaxIndex p₁ j₁ q k) =
      reducedMaxRatio p₁ j₁ q k :=
  ((reducedMax_invariants hp₁_sum hj₁ hq_pos hq_sum k hkN.le).2.2 hkN).1

lemma reducedMaxRatio_pos {n₁ N : ℕ} {p₁ : Fin n₁ → ℝ} {j₁ : Fin n₁} {q : ℕ → ℕ → ℝ}
    (hp₁_sum : ∑ i, p₁ i = 1)
    (hj₁ : p₁ j₁ / q 0 j₁.val = maxRatio p₁ (fun i ↦ q 0 i.val))
    (hq_pos : ∀ k < N, ∀ i : Fin (reducedMaxDim p₁ j₁ q k), 0 < q k i.val)
    (hq_sum : ∀ k < N, ∑ i : Fin (reducedMaxDim p₁ j₁ q k), q k i.val = 1)
    {k : ℕ} (hkN : k < N) :
    0 < reducedMaxRatio p₁ j₁ q k :=
  ((reducedMax_invariants hp₁_sum hj₁ hq_pos hq_sum k hkN.le).2.2 hkN).2

/-- At every step $1 \le k < N$, all coordinates other than $j_k$ have strictly negative weight and
hence strictly negative ratio $p_{i, k} / q_{i, k} < 0 < M_k$, so `maxKeepSupport` equals the
entire index set `Finset.univ`. -/
lemma maxKeepSupport_eq_univ_of_one_le {n₁ N : ℕ} {p₁ : Fin n₁ → ℝ} {j₁ : Fin n₁}
    {q : ℕ → ℕ → ℝ} (hp₁_sum : ∑ i, p₁ i = 1)
    (hj₁ : p₁ j₁ / q 0 j₁.val = maxRatio p₁ (fun i ↦ q 0 i.val))
    (hq_pos : ∀ k < N, ∀ i : Fin (reducedMaxDim p₁ j₁ q k), 0 < q k i.val)
    (hq_sum : ∀ k < N, ∑ i : Fin (reducedMaxDim p₁ j₁ q k), q k i.val = 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) :
    maxKeepSupport (reducedMaxWeights p₁ j₁ q k) (reducedMaxSlice p₁ j₁ q k)
        (reducedMaxIndex p₁ j₁ q k) =
      Finset.univ := by
  ext r
  simp only [mem_maxKeepSupport, Finset.mem_univ, iff_true]
  by_cases hr : r = reducedMaxIndex p₁ j₁ q k
  · exact Or.inr hr
  · left
    have hneg := reducedMaxWeights_neg_of_ne hp₁_sum hj₁ hq_pos hq_sum hk1 hkN.le hr
    have hdiv_neg := div_neg_of_neg_of_pos hneg (hq_pos k hkN r)
    have hM_pos := reducedMaxRatio_pos hp₁_sum hj₁ hq_pos hq_sum hkN
    rw [← reducedMaxRatio_def]
    exact ne_of_lt (hdiv_neg.trans hM_pos)

/-- Dimension and tracked-index stabilization: for all $1 \le k \le N$,
$n_k = \text{`reducedMaxDim p₁ j₁ q 1`}$ and $(j_k).\mathrm{val} =
(\text{`reducedMaxIndex p₁ j₁ q 1`}).\mathrm{val}$. -/
theorem reducedMaxDim_and_index_eq_one {n₁ N : ℕ} {p₁ : Fin n₁ → ℝ} {j₁ : Fin n₁}
    {q : ℕ → ℕ → ℝ} (hp₁_sum : ∑ i, p₁ i = 1)
    (hj₁ : p₁ j₁ / q 0 j₁.val = maxRatio p₁ (fun i ↦ q 0 i.val))
    (hq_pos : ∀ k < N, ∀ i : Fin (reducedMaxDim p₁ j₁ q k), 0 < q k i.val)
    (hq_sum : ∀ k < N, ∑ i : Fin (reducedMaxDim p₁ j₁ q k), q k i.val = 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    reducedMaxDim p₁ j₁ q k = reducedMaxDim p₁ j₁ q 1 ∧
      (reducedMaxIndex p₁ j₁ q k).val = (reducedMaxIndex p₁ j₁ q 1).val := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk1
  induction d with
  | zero => simp
  | succ d ih =>
    have h1d_le : 1 ≤ 1 + d := by omega
    have h1d_lt : 1 + d < N := by omega
    obtain ⟨hdim, hidx⟩ := ih h1d_le h1d_lt.le
    have hK := maxKeepSupport_eq_univ_of_one_le hp₁_sum hj₁ hq_pos hq_sum h1d_le h1d_lt
    have hdim_succ : reducedMaxDim p₁ j₁ q (1 + d + 1) = reducedMaxDim p₁ j₁ q (1 + d) := by
      rw [reducedMaxDim_succ, hK, Finset.card_univ, Fintype.card_fin]
    refine ⟨hdim_succ.trans hdim, ?_⟩
    have hemb := orderEmbOfFin_nextMaxIndex (reducedMaxWeights p₁ j₁ q (1 + d))
      (reducedMaxSlice p₁ j₁ q (1 + d)) (reducedMaxIndex p₁ j₁ q (1 + d))
    have hval := orderEmbOfFin_val_eq_of_eq_univ hK
      (nextMaxIndex (reducedMaxWeights p₁ j₁ q (1 + d)) (reducedMaxSlice p₁ j₁ q (1 + d))
        (reducedMaxIndex p₁ j₁ q (1 + d)))
    rw [hemb] at hval
    have heq_val : (reducedMaxIndex p₁ j₁ q (1 + d + 1)).val =
        (reducedMaxIndex p₁ j₁ q (1 + d)).val := by
      rw [reducedMaxIndex_succ, ← hval]
    exact heq_val.trans hidx

/-- Sharp tracked-index product formula: for all $k < N$,
$$M_k = \frac{p_{j_1, 1}}{\prod_{m=0}^k q_m(j_m)}.$$ -/
theorem reducedMaxRatio_eq_div_prod {n₁ N : ℕ} {p₁ : Fin n₁ → ℝ} {j₁ : Fin n₁}
    {q : ℕ → ℕ → ℝ} (hp₁_sum : ∑ i, p₁ i = 1)
    (hj₁ : p₁ j₁ / q 0 j₁.val = maxRatio p₁ (fun i ↦ q 0 i.val))
    (hq_pos : ∀ k < N, ∀ i : Fin (reducedMaxDim p₁ j₁ q k), 0 < q k i.val)
    (hq_sum : ∀ k < N, ∑ i : Fin (reducedMaxDim p₁ j₁ q k), q k i.val = 1)
    {k : ℕ} (hkN : k < N) :
    reducedMaxRatio p₁ j₁ q k =
      p₁ j₁ / ∏ m ∈ Finset.range (k + 1), q m (reducedMaxIndex p₁ j₁ q m).val := by
  induction k with
  | zero =>
    rw [Finset.prod_range_one, reducedMaxIndex_zero, reducedMaxRatio_def, reducedMaxWeights_zero]
    exact hj₁.symm
  | succ k ih =>
    have hk_lt : k < N := Nat.lt_of_succ_lt hkN
    have hatt := reducedMaxIndex_attains_maxRatio hp₁_sum hj₁ hq_pos hq_sum hkN
    have hwt : reducedMaxWeights p₁ j₁ q (k + 1) (reducedMaxIndex p₁ j₁ q (k + 1)) =
        reducedMaxRatio p₁ j₁ q k := by
      rw [reducedMaxWeights_succ, reducedMaxIndex_succ]
      simp
    rw [← hatt, hwt, ih hk_lt, reducedMaxSlice_apply, Finset.prod_range_succ (n := k + 1), div_div]

/-- Convex-set closure of the iterated points $\mathbf{x}_k$ in the maximum-ratio recursion. -/
lemma reducedMaxPoints_mem {C : Set E} {n₁ N : ℕ} {p₁ : Fin n₁ → ℝ} {j₁ : Fin n₁}
    {x₁ : Fin n₁ → E} {q : ℕ → ℕ → ℝ} (hC : Convex ℝ C) (hx₁ : ∀ i, x₁ i ∈ C)
    (hq_pos : ∀ k < N, ∀ i : Fin (reducedMaxDim p₁ j₁ q k), 0 < q k i.val)
    (hq_sum : ∀ k < N, ∑ i : Fin (reducedMaxDim p₁ j₁ q k), q k i.val = 1) :
    ∀ k ≤ N, ∀ i, reducedMaxPoints p₁ j₁ x₁ q k i ∈ C := by
  intro k hk
  induction k with
  | zero => exact hx₁
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hk
    have hxk := ih hkN.le
    intro r
    rw [reducedMaxPoints_succ]
    dsimp only
    split_ifs
    · exact barycenter_mem hC (fun i ↦ (hq_pos k hkN i).le) (hq_sum k hkN) hxk
    · exact hxk _

/-- Barycenter invariance $\sum_i p_{i, k} x_{i, k} = \sum_i p_{i, 1} x_{i, 1}$ across all steps
$k \le N$ of the maximum-ratio recursion. -/
lemma reducedMaxPoints_barycenter {n₁ N : ℕ} {p₁ : Fin n₁ → ℝ} {j₁ : Fin n₁} (x₁ : Fin n₁ → E)
    {q : ℕ → ℕ → ℝ} (hp₁_sum : ∑ i, p₁ i = 1)
    (hj₁ : p₁ j₁ / q 0 j₁.val = maxRatio p₁ (fun i ↦ q 0 i.val))
    (hq_pos : ∀ k < N, ∀ i : Fin (reducedMaxDim p₁ j₁ q k), 0 < q k i.val)
    (hq_sum : ∀ k < N, ∑ i : Fin (reducedMaxDim p₁ j₁ q k), q k i.val = 1) :
    ∀ k ≤ N, ∑ i, reducedMaxWeights p₁ j₁ q k i • reducedMaxPoints p₁ j₁ x₁ q k i =
      ∑ i, p₁ i • x₁ i := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hk
    have hatt := reducedMaxIndex_attains_maxRatio hp₁_sum hj₁ hq_pos hq_sum hkN
    let K := maxKeepSupport (reducedMaxWeights p₁ j₁ q k) (reducedMaxSlice p₁ j₁ q k)
      (reducedMaxIndex p₁ j₁ q k)
    let emb := K.orderEmbOfFin rfl
    let jNext : Fin (reducedMaxDim p₁ j₁ q (k + 1)) :=
      nextMaxIndex (reducedMaxWeights p₁ j₁ q k) (reducedMaxSlice p₁ j₁ q k)
        (reducedMaxIndex p₁ j₁ q k)
    rw [← Finset.add_sum_erase Finset.univ
      (fun r ↦ reducedMaxWeights p₁ j₁ q (k + 1) r • reducedMaxPoints p₁ j₁ x₁ q (k + 1) r)
      (Finset.mem_univ jNext)]
    have h_at : reducedMaxWeights p₁ j₁ q (k + 1) jNext •
        reducedMaxPoints p₁ j₁ x₁ q (k + 1) jNext =
          reducedMaxRatio p₁ j₁ q k •
            ∑ i, reducedMaxSlice p₁ j₁ q k i • reducedMaxPoints p₁ j₁ x₁ q k i := by
      rw [reducedMaxWeights_succ, reducedMaxPoints_succ]
      dsimp only
      simp only [reducedMaxIndex_succ, jNext]
      simp
    have h_rest : ∑ r ∈ Finset.univ.erase jNext,
          reducedMaxWeights p₁ j₁ q (k + 1) r • reducedMaxPoints p₁ j₁ x₁ q (k + 1) r =
        ∑ i ∈ K.erase (reducedMaxIndex p₁ j₁ q k),
          (reducedMaxWeights p₁ j₁ q k i -
            maxRatio (reducedMaxWeights p₁ j₁ q k) (reducedMaxSlice p₁ j₁ q k) *
              reducedMaxSlice p₁ j₁ q k i) •
            reducedMaxPoints p₁ j₁ x₁ q k i := by
      have hcongr : ∑ r ∈ Finset.univ.erase jNext,
            reducedMaxWeights p₁ j₁ q (k + 1) r • reducedMaxPoints p₁ j₁ x₁ q (k + 1) r =
          ∑ r ∈ Finset.univ.erase (nextMaxIndex (reducedMaxWeights p₁ j₁ q k)
            (reducedMaxSlice p₁ j₁ q k) (reducedMaxIndex p₁ j₁ q k)),
            (reducedMaxWeights p₁ j₁ q k (emb r) -
              maxRatio (reducedMaxWeights p₁ j₁ q k) (reducedMaxSlice p₁ j₁ q k) *
                reducedMaxSlice p₁ j₁ q k (emb r)) •
              reducedMaxPoints p₁ j₁ x₁ q k (emb r) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr_ne : r ≠ jNext := Finset.ne_of_mem_erase hr
        rw [reducedMaxWeights_succ, reducedMaxPoints_succ]
        dsimp only
        simp only [reducedMaxIndex_succ, hr_ne, ↓reduceIte, emb, jNext, reducedMaxRatio_def]
        rfl
      exact hcongr.trans (sum_maxKeepSupport_erase_eq
        (reducedMaxWeights p₁ j₁ q k) (reducedMaxSlice p₁ j₁ q k) (reducedMaxIndex p₁ j₁ q k)
        (fun i ↦ (reducedMaxWeights p₁ j₁ q k i -
          maxRatio (reducedMaxWeights p₁ j₁ q k) (reducedMaxSlice p₁ j₁ q k) *
            reducedMaxSlice p₁ j₁ q k i) • reducedMaxPoints p₁ j₁ x₁ q k i))
    rw [h_at, h_rest]
    dsimp only [K]
    simp only [reducedMaxSlice_def]
    rw [sum_maxKeepSupport_erase_sub_smul (hq_pos k hkN) hatt]
    simp only [reducedMaxRatio_def, reducedMaxSlice_def, Finset.smul_sum, sub_smul,
      Finset.sum_sub_distrib, mul_smul]
    rw [← Finset.smul_sum, add_sub_cancel]
    exact ih hkN.le

/-- Exact $N$-step telescoping identity for the maximum-ratio recursion:
$$J_{n_1}(f, \mathbf{x}_1, \mathbf{p}_1) -
  \sum_{k=0}^{N-1} M_k J_{n_k}(f, \mathbf{x}_k, \mathbf{q}_k) =
  J_{n_N}(f, \mathbf{x}_N, \mathbf{p}_N).$$ -/
theorem jensenFunctional_sub_sum_reducedMaxRatio_eq {n₁ N : ℕ} (f : E → ℝ) {p₁ : Fin n₁ → ℝ}
    {j₁ : Fin n₁} (x₁ : Fin n₁ → E) {q : ℕ → ℕ → ℝ}
    (hp₁_sum : ∑ i, p₁ i = 1)
    (hj₁ : p₁ j₁ / q 0 j₁.val = maxRatio p₁ (fun i ↦ q 0 i.val))
    (hq_pos : ∀ k < N, ∀ i : Fin (reducedMaxDim p₁ j₁ q k), 0 < q k i.val)
    (hq_sum : ∀ k < N, ∑ i : Fin (reducedMaxDim p₁ j₁ q k), q k i.val = 1) :
    jensenFunctional f x₁ p₁ -
        ∑ k ∈ Finset.range N, reducedMaxRatio p₁ j₁ q k *
          jensenFunctional f (reducedMaxPoints p₁ j₁ x₁ q k) (reducedMaxSlice p₁ j₁ q k) =
      jensenFunctional f (reducedMaxPoints p₁ j₁ x₁ q N) (reducedMaxWeights p₁ j₁ q N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hq_pos' : ∀ k < N, ∀ i : Fin (reducedMaxDim p₁ j₁ q k), 0 < q k i.val :=
      fun k hk ↦ hq_pos k (Nat.lt_succ_of_lt hk)
    have hq_sum' : ∀ k < N, ∑ i : Fin (reducedMaxDim p₁ j₁ q k), q k i.val = 1 :=
      fun k hk ↦ hq_sum k (Nat.lt_succ_of_lt hk)
    rw [Finset.sum_range_succ, ← sub_sub, ih hq_pos' hq_sum']
    have hatt := reducedMaxIndex_attains_maxRatio hp₁_sum hj₁ hq_pos hq_sum (Nat.lt_succ_self N)
    let K := maxKeepSupport (reducedMaxWeights p₁ j₁ q N) (reducedMaxSlice p₁ j₁ q N)
      (reducedMaxIndex p₁ j₁ q N)
    let emb := K.orderEmbOfFin rfl
    let jNext : Fin (reducedMaxDim p₁ j₁ q (N + 1)) :=
      nextMaxIndex (reducedMaxWeights p₁ j₁ q N) (reducedMaxSlice p₁ j₁ q N)
        (reducedMaxIndex p₁ j₁ q N)
    have hbary : (∑ r, reducedMaxWeights p₁ j₁ q (N + 1) r •
          reducedMaxPoints p₁ j₁ x₁ q (N + 1) r) =
        ∑ i, reducedMaxWeights p₁ j₁ q N i • reducedMaxPoints p₁ j₁ x₁ q N i := by
      rw [reducedMaxPoints_barycenter x₁ hp₁_sum hj₁ hq_pos hq_sum (N + 1) le_rfl,
        reducedMaxPoints_barycenter x₁ hp₁_sum hj₁ hq_pos hq_sum N (Nat.le_succ N)]
    have hval : (∑ r, reducedMaxWeights p₁ j₁ q (N + 1) r *
          f (reducedMaxPoints p₁ j₁ x₁ q (N + 1) r)) =
        (∑ i, (reducedMaxWeights p₁ j₁ q N i -
          maxRatio (reducedMaxWeights p₁ j₁ q N) (reducedMaxSlice p₁ j₁ q N) *
            reducedMaxSlice p₁ j₁ q N i) *
          f (reducedMaxPoints p₁ j₁ x₁ q N i)) +
          maxRatio (reducedMaxWeights p₁ j₁ q N) (reducedMaxSlice p₁ j₁ q N) *
            f (∑ i, reducedMaxSlice p₁ j₁ q N i • reducedMaxPoints p₁ j₁ x₁ q N i) := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun r ↦ reducedMaxWeights p₁ j₁ q (N + 1) r * f (reducedMaxPoints p₁ j₁ x₁ q (N + 1) r))
        (Finset.mem_univ jNext)]
      have h_at : reducedMaxWeights p₁ j₁ q (N + 1) jNext *
            f (reducedMaxPoints p₁ j₁ x₁ q (N + 1) jNext) =
          maxRatio (reducedMaxWeights p₁ j₁ q N) (reducedMaxSlice p₁ j₁ q N) *
            f (∑ i, reducedMaxSlice p₁ j₁ q N i • reducedMaxPoints p₁ j₁ x₁ q N i) := by
        rw [reducedMaxWeights_succ, reducedMaxPoints_succ]
        dsimp only
        simp only [reducedMaxIndex_succ, jNext, reducedMaxRatio_def]
        simp
      have h_rest : ∑ r ∈ Finset.univ.erase jNext,
            reducedMaxWeights p₁ j₁ q (N + 1) r * f (reducedMaxPoints p₁ j₁ x₁ q (N + 1) r) =
          ∑ i ∈ K.erase (reducedMaxIndex p₁ j₁ q N),
            (reducedMaxWeights p₁ j₁ q N i -
              maxRatio (reducedMaxWeights p₁ j₁ q N) (reducedMaxSlice p₁ j₁ q N) *
                reducedMaxSlice p₁ j₁ q N i) *
              f (reducedMaxPoints p₁ j₁ x₁ q N i) := by
        have hcongr : ∑ r ∈ Finset.univ.erase jNext,
              reducedMaxWeights p₁ j₁ q (N + 1) r * f (reducedMaxPoints p₁ j₁ x₁ q (N + 1) r) =
            ∑ r ∈ Finset.univ.erase (nextMaxIndex (reducedMaxWeights p₁ j₁ q N)
              (reducedMaxSlice p₁ j₁ q N) (reducedMaxIndex p₁ j₁ q N)),
              (reducedMaxWeights p₁ j₁ q N (emb r) -
                maxRatio (reducedMaxWeights p₁ j₁ q N) (reducedMaxSlice p₁ j₁ q N) *
                  reducedMaxSlice p₁ j₁ q N (emb r)) *
                f (reducedMaxPoints p₁ j₁ x₁ q N (emb r)) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hr_ne : r ≠ jNext := Finset.ne_of_mem_erase hr
          rw [reducedMaxWeights_succ, reducedMaxPoints_succ]
          dsimp only
          simp only [reducedMaxIndex_succ, hr_ne, ↓reduceIte, emb, jNext, reducedMaxRatio_def]
          rfl
        exact hcongr.trans (sum_maxKeepSupport_erase_eq
          (reducedMaxWeights p₁ j₁ q N) (reducedMaxSlice p₁ j₁ q N) (reducedMaxIndex p₁ j₁ q N)
          (fun i ↦ (reducedMaxWeights p₁ j₁ q N i -
            maxRatio (reducedMaxWeights p₁ j₁ q N) (reducedMaxSlice p₁ j₁ q N) *
              reducedMaxSlice p₁ j₁ q N i) * f (reducedMaxPoints p₁ j₁ x₁ q N i)))
      rw [h_at, h_rest]
      dsimp only [K]
      simp only [reducedMaxSlice_def]
      rw [sum_maxKeepSupport_erase_sub_mul (hq_pos N (Nat.lt_succ_self N)) hatt, add_comm]
    exact jensenFunctional_sub_mul_eq f (reducedMaxPoints p₁ j₁ x₁ q N)
      (reducedMaxWeights p₁ j₁ q N) (reducedMaxSlice p₁ j₁ q N)
      (reducedMaxPoints p₁ j₁ x₁ q (N + 1)) (reducedMaxWeights p₁ j₁ q (N + 1))
      (maxRatio (reducedMaxWeights p₁ j₁ q N) (reducedMaxSlice p₁ j₁ q N)) hbary hval

/-- Reverse Jensen inequality at step $N \ge 1$: because $p_{j_N, N} > 0$ and $p_{r, N} < 0$ for all
$r \neq j_N$ with $\sum_r p_{r, N} = 1$, convexity of $f$ implies
$J_{n_N}(f, \mathbf{x}_N, \mathbf{p}_N) \le 0$. -/
lemma jensenFunctional_reducedMax_nonpos {C : Set E} {f : E → ℝ} {n₁ N : ℕ}
    {p₁ : Fin n₁ → ℝ} {j₁ : Fin n₁} {x₁ : Fin n₁ → E} {q : ℕ → ℕ → ℝ}
    (hf : ConvexOn ℝ C f) (hx₁ : ∀ i, x₁ i ∈ C)
    (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i, p₁ i = 1)
    (hj₁ : p₁ j₁ / q 0 j₁.val = maxRatio p₁ (fun i ↦ q 0 i.val))
    (hq_pos : ∀ k < N, ∀ i : Fin (reducedMaxDim p₁ j₁ q k), 0 < q k i.val)
    (hq_sum : ∀ k < N, ∑ i : Fin (reducedMaxDim p₁ j₁ q k), q k i.val = 1)
    (hN : 1 ≤ N) :
    jensenFunctional f (reducedMaxPoints p₁ j₁ x₁ q N) (reducedMaxWeights p₁ j₁ q N) ≤ 0 := by
  let pN := reducedMaxWeights p₁ j₁ q N
  let jN := reducedMaxIndex p₁ j₁ q N
  let xN := reducedMaxPoints p₁ j₁ x₁ q N
  let bar := ∑ i, p₁ i • x₁ i
  have hbar_mem : bar ∈ C := barycenter_mem hf.1 hp₁ hp₁_sum hx₁
  have hxN_mem : ∀ r, xN r ∈ C := reducedMaxPoints_mem hf.1 hx₁ hq_pos hq_sum N le_rfl
  have hpj_pos : 0 < pN jN := reducedMaxWeights_index_pos hp₁_sum hj₁ hq_pos hq_sum hN le_rfl
  have hp_neg : ∀ r, r ≠ jN → pN r < 0 :=
    fun r hr ↦ reducedMaxWeights_neg_of_ne hp₁_sum hj₁ hq_pos hq_sum hN le_rfl hr
  have hpN_sum : ∑ r, pN r = 1 := reducedMaxWeights_sum hp₁_sum hj₁ hq_pos hq_sum le_rfl
  have hbary_N : ∑ r, pN r • xN r = bar :=
    reducedMaxPoints_barycenter x₁ hp₁_sum hj₁ hq_pos hq_sum N le_rfl
  have hpj_ne : pN jN ≠ 0 := hpj_pos.ne'
  have hinv_nonneg : 0 ≤ (pN jN)⁻¹ := inv_nonneg.mpr hpj_pos.le
  have hw_nonneg : ∀ r ∈ (Finset.univ.erase jN), 0 ≤ -pN r / pN jN := by
    intro r hr
    exact div_nonneg (neg_nonneg.mpr (hp_neg r (Finset.ne_of_mem_erase hr)).le) hpj_pos.le
  have hw_sum : (pN jN)⁻¹ + ∑ r ∈ Finset.univ.erase jN, (-pN r / pN jN) = 1 := by
    have hsplit := Finset.add_sum_erase Finset.univ pN (Finset.mem_univ jN)
    rw [hpN_sum] at hsplit
    have hsum_neg : ∑ r ∈ Finset.univ.erase jN, (-pN r / pN jN) =
        (∑ r ∈ Finset.univ.erase jN, -pN r) / pN jN := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    rw [hsum_neg, Finset.sum_neg_distrib]
    have h1 : 1 - ∑ r ∈ Finset.univ.erase jN, pN r = pN jN := by linarith
    field_simp
    linarith
  have hpt : (pN jN)⁻¹ • bar + ∑ r ∈ Finset.univ.erase jN, (-pN r / pN jN) • xN r = xN jN := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun r ↦ pN r • xN r) (Finset.mem_univ jN)
    rw [hbary_N] at hsplit
    have hbar_eq : bar = pN jN • xN jN + ∑ r ∈ Finset.univ.erase jN, pN r • xN r := hsplit.symm
    rw [hbar_eq, smul_add, inv_smul_smul₀ hpj_ne, Finset.smul_sum]
    have hcancel : (∑ x ∈ Finset.univ.erase jN, (pN jN)⁻¹ • pN x • xN x) +
        ∑ r ∈ Finset.univ.erase jN, (-pN r / pN jN) • xN r = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [smul_smul, ← add_smul]
      have hsc : (pN jN)⁻¹ * pN r + -pN r / pN jN = 0 := by field_simp; ring
      rw [hsc, zero_smul]
    rw [add_assoc, hcancel, add_zero]
  have hjensen := hf.map_add_sum_le hw_nonneg hw_sum (fun r _ ↦ hxN_mem r) hinv_nonneg hbar_mem
  rw [hpt] at hjensen
  simp only [smul_eq_mul] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen hpj_pos.le
  have hrhs : pN jN * ((pN jN)⁻¹ * f bar +
      ∑ r ∈ Finset.univ.erase jN, (-pN r / pN jN) * f (xN r)) =
        f bar - ∑ r ∈ Finset.univ.erase jN, pN r * f (xN r) := by
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hpj_ne, one_mul, Finset.mul_sum]
    have hsum_eq : ∑ r ∈ Finset.univ.erase jN, pN jN * ((-pN r / pN jN) * f (xN r)) =
        -∑ r ∈ Finset.univ.erase jN, pN r * f (xN r) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      field_simp
    rw [hsum_eq, sub_eq_add_neg]
  rw [hrhs] at hmul
  have htot := Finset.add_sum_erase Finset.univ (fun r ↦ pN r * f (xN r)) (Finset.mem_univ jN)
  rw [jensenFunctional_def, hbary_N]
  change (∑ i, pN i * f (xN i)) - f bar ≤ 0
  linarith

/-- Multi-step dimension-reducing upper bound, sharp product formula, and dimension stabilization
on a convex set $C$ in a real vector space for $N \ge 1$. -/
theorem sub_sum_reducedMaxRatio_mul_jensenFunctional_nonpos_and_eq {C : Set E} {f : E → ℝ}
    {n₁ N : ℕ} {p₁ : Fin n₁ → ℝ} {j₁ : Fin n₁} {x₁ : Fin n₁ → E} {q : ℕ → ℕ → ℝ}
    (hf : ConvexOn ℝ C f) (hx₁ : ∀ i, x₁ i ∈ C)
    (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i : Fin n₁, p₁ i = 1)
    (hj₁ : p₁ j₁ / q 0 j₁.val = maxRatio p₁ (fun i ↦ q 0 i.val))
    (hq_pos : ∀ k < N, ∀ i : Fin (reducedMaxDim p₁ j₁ q k), 0 < q k i.val)
    (hq_sum : ∀ k < N, ∑ i : Fin (reducedMaxDim p₁ j₁ q k), q k i.val = 1)
    (hN : 1 ≤ N) :
    (jensenFunctional f x₁ p₁ -
        ∑ k ∈ Finset.range N, reducedMaxRatio p₁ j₁ q k *
          jensenFunctional f (reducedMaxPoints p₁ j₁ x₁ q k) (reducedMaxSlice p₁ j₁ q k) ≤ 0) ∧
      (∀ k < N, reducedMaxRatio p₁ j₁ q k =
        p₁ j₁ / ∏ m ∈ Finset.range (k + 1), q m (reducedMaxIndex p₁ j₁ q m).val) ∧
      (reducedMaxDim p₁ j₁ q 1 ≤ n₁ ∧
        ∀ k, 1 ≤ k → k ≤ N → reducedMaxDim p₁ j₁ q k = reducedMaxDim p₁ j₁ q 1) := by
  refine ⟨?_, fun k hk ↦ reducedMaxRatio_eq_div_prod hp₁_sum hj₁ hq_pos hq_sum hk,
    reducedMaxDim_one_le_init p₁ j₁ q,
    fun k hk1 hkN ↦ (reducedMaxDim_and_index_eq_one hp₁_sum hj₁ hq_pos hq_sum hk1 hkN).1⟩
  rw [jensenFunctional_sub_sum_reducedMaxRatio_eq f x₁ hp₁_sum hj₁ hq_pos hq_sum]
  exact jensenFunctional_reducedMax_nonpos hf hx₁ hp₁ hp₁_sum hj₁ hq_pos hq_sum hN

/-- Multi-step dimension-reducing upper bound, sharp product formula, and dimension stabilization
specialized to a convex function $f$ on a half-open interval $[a, b)$ for $N \ge 1$. -/
theorem sub_sum_reducedMaxRatio_mul_jensenFunctional_nonpos_and_eq_Ico {a b : ℝ} {f : ℝ → ℝ}
    {n₁ N : ℕ} {p₁ x₁ : Fin n₁ → ℝ} {j₁ : Fin n₁} {q : ℕ → ℕ → ℝ}
    (hf : ConvexOn ℝ (Set.Ico a b) f) (hx₁ : ∀ i, x₁ i ∈ Set.Ico a b)
    (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i : Fin n₁, p₁ i = 1)
    (hj₁ : p₁ j₁ / q 0 j₁.val = maxRatio p₁ (fun i ↦ q 0 i.val))
    (hq_pos : ∀ k < N, ∀ i : Fin (reducedMaxDim p₁ j₁ q k), 0 < q k i.val)
    (hq_sum : ∀ k < N, ∑ i : Fin (reducedMaxDim p₁ j₁ q k), q k i.val = 1)
    (hN : 1 ≤ N) :
    (jensenFunctional f x₁ p₁ -
        ∑ k ∈ Finset.range N, reducedMaxRatio p₁ j₁ q k *
          jensenFunctional f (reducedMaxPoints p₁ j₁ x₁ q k) (reducedMaxSlice p₁ j₁ q k) ≤ 0) ∧
      (∀ k < N, reducedMaxRatio p₁ j₁ q k =
        p₁ j₁ / ∏ m ∈ Finset.range (k + 1), q m (reducedMaxIndex p₁ j₁ q m).val) ∧
      (reducedMaxDim p₁ j₁ q 1 ≤ n₁ ∧
        ∀ k, 1 ≤ k → k ≤ N → reducedMaxDim p₁ j₁ q k = reducedMaxDim p₁ j₁ q 1) :=
  sub_sum_reducedMaxRatio_mul_jensenFunctional_nonpos_and_eq hf hx₁ hp₁ hp₁_sum hj₁ hq_pos hq_sum
    hN

/-! ### Strict Initial Maximality Specialization (Coincidence with Fixed Dimension) -/

/-- Under strict initial maximality $p_{i, 1} / q_{i, 1} < p_{j_1, 1} / q_{j_1, 1}$ for all
$i \neq j_1$, the initial surviving set `maxKeepSupport` is already `Finset.univ`. -/
lemma maxKeepSupport_init_eq_univ_of_strict {n₁ : ℕ} {p₁ : Fin n₁ → ℝ} {j₁ : Fin n₁}
    {q : ℕ → ℕ → ℝ} (hj₁ : p₁ j₁ / q 0 j₁.val = maxRatio p₁ (fun i ↦ q 0 i.val))
    (hstrict : ∀ i ≠ j₁, p₁ i / q 0 i.val < p₁ j₁ / q 0 j₁.val) :
    maxKeepSupport (reducedMaxWeights p₁ j₁ q 0) (reducedMaxSlice p₁ j₁ q 0)
        (reducedMaxIndex p₁ j₁ q 0) =
      Finset.univ := by
  ext i
  rw [mem_maxKeepSupport]
  simp only [Finset.mem_univ, iff_true]
  by_cases hi : i = j₁
  · exact Or.inr hi
  · left
    let i' : Fin n₁ := i
    change p₁ i' / q 0 i'.val ≠ maxRatio p₁ (fun k ↦ q 0 k.val)
    rw [← hj₁]
    exact (hstrict i' hi).ne

/-- Under strict initial maximality, no dimension reduction occurs at any step $k \le N$:
$n_k = n_1$. -/
theorem reducedMaxDim_eq_of_strict_init {n₁ N : ℕ} {p₁ : Fin n₁ → ℝ} {j₁ : Fin n₁}
    {q : ℕ → ℕ → ℝ} (hp₁_sum : ∑ i, p₁ i = 1)
    (hj₁ : p₁ j₁ / q 0 j₁.val = maxRatio p₁ (fun i ↦ q 0 i.val))
    (hstrict : ∀ i ≠ j₁, p₁ i / q 0 i.val < p₁ j₁ / q 0 j₁.val)
    (hq_pos : ∀ k < N, ∀ i : Fin (reducedMaxDim p₁ j₁ q k), 0 < q k i.val)
    (hq_sum : ∀ k < N, ∑ i : Fin (reducedMaxDim p₁ j₁ q k), q k i.val = 1)
    {k : ℕ} (hkN : k ≤ N) :
    reducedMaxDim p₁ j₁ q k = n₁ := by
  have hd1 : reducedMaxDim p₁ j₁ q 1 = n₁ := by
    rw [reducedMaxDim_succ, maxKeepSupport_init_eq_univ_of_strict hj₁ hstrict, Finset.card_univ,
      Fintype.card_fin, reducedMaxDim_zero]
  cases k with
  | zero => exact reducedMaxDim_zero p₁ j₁ q
  | succ k =>
    exact (reducedMaxDim_and_index_eq_one hp₁_sum hj₁ hq_pos hq_sum (Nat.succ_pos k) hkN).1.trans
      hd1

/-- Under strict initial maximality, the tracked index value remains equal to $j_1.\mathrm{val}$
at every step $k \le N$. -/
theorem reducedMaxIndex_val_eq_of_strict_init {n₁ N : ℕ} {p₁ : Fin n₁ → ℝ} {j₁ : Fin n₁}
    {q : ℕ → ℕ → ℝ} (hp₁_sum : ∑ i, p₁ i = 1)
    (hj₁ : p₁ j₁ / q 0 j₁.val = maxRatio p₁ (fun i ↦ q 0 i.val))
    (hstrict : ∀ i ≠ j₁, p₁ i / q 0 i.val < p₁ j₁ / q 0 j₁.val)
    (hq_pos : ∀ k < N, ∀ i : Fin (reducedMaxDim p₁ j₁ q k), 0 < q k i.val)
    (hq_sum : ∀ k < N, ∑ i : Fin (reducedMaxDim p₁ j₁ q k), q k i.val = 1)
    {k : ℕ} (hkN : k ≤ N) :
    (reducedMaxIndex p₁ j₁ q k).val = j₁.val := by
  have hj1_step : (reducedMaxIndex p₁ j₁ q 1).val = j₁.val := by
    have hK0 := maxKeepSupport_init_eq_univ_of_strict (q := q) hj₁ hstrict
    have hval := orderEmbOfFin_val_eq_of_eq_univ hK0
      (nextMaxIndex (reducedMaxWeights p₁ j₁ q 0) (reducedMaxSlice p₁ j₁ q 0)
        (reducedMaxIndex p₁ j₁ q 0))
    have hemb := orderEmbOfFin_nextMaxIndex (reducedMaxWeights p₁ j₁ q 0)
      (reducedMaxSlice p₁ j₁ q 0) (reducedMaxIndex p₁ j₁ q 0)
    rw [hemb, reducedMaxIndex_zero] at hval
    rw [reducedMaxIndex_succ]
    exact hval.symm
  cases k with
  | zero => rfl
  | succ k =>
    exact (reducedMaxDim_and_index_eq_one hp₁_sum hj₁ hq_pos hq_sum (Nat.succ_pos k) hkN).2.trans
      hj1_step

/-- Under strict initial maximality, the unshifted product formula
$M_k = p_{j_1, 1} / \prod_{m=0}^k q_m(j_1)$ holds for all $k < N$. -/
theorem reducedMaxRatio_eq_div_prod_init_of_strict {n₁ N : ℕ} {p₁ : Fin n₁ → ℝ} {j₁ : Fin n₁}
    {q : ℕ → ℕ → ℝ} (hp₁_sum : ∑ i, p₁ i = 1)
    (hj₁ : p₁ j₁ / q 0 j₁.val = maxRatio p₁ (fun i ↦ q 0 i.val))
    (hstrict : ∀ i ≠ j₁, p₁ i / q 0 i.val < p₁ j₁ / q 0 j₁.val)
    (hq_pos : ∀ k < N, ∀ i : Fin (reducedMaxDim p₁ j₁ q k), 0 < q k i.val)
    (hq_sum : ∀ k < N, ∑ i : Fin (reducedMaxDim p₁ j₁ q k), q k i.val = 1)
    {k : ℕ} (hkN : k < N) :
    reducedMaxRatio p₁ j₁ q k = p₁ j₁ / ∏ m ∈ Finset.range (k + 1), q m j₁.val := by
  rw [reducedMaxRatio_eq_div_prod hp₁_sum hj₁ hq_pos hq_sum hkN]
  have hprod : ∏ m ∈ Finset.range (k + 1), q m (reducedMaxIndex p₁ j₁ q m).val =
      ∏ m ∈ Finset.range (k + 1), q m j₁.val := by
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    have hm_lt : m < k + 1 := Finset.mem_range.mp hm
    have hmN : m ≤ N := by omega
    rw [reducedMaxIndex_val_eq_of_strict_init hp₁_sum hj₁ hstrict hq_pos hq_sum hmN]
  rw [hprod]

/-- Complete characterization of the strict initial maximality regime: dimension $n_k = n_1$ and
maximizing position $j_k = j_1$ remain invariant across all $k \le N$, the unshifted product
formula holds for all $k < N$, and at every coordinate $r < n_1$ the step weights and points
follow the exact fixed-dimension update rule without coordinate shifts. -/
theorem reducedMax_eq_fixed_of_strict_init {n₁ N : ℕ} {p₁ : Fin n₁ → ℝ} {j₁ : Fin n₁}
    (x₁ : Fin n₁ → E) {q : ℕ → ℕ → ℝ} (hp₁_sum : ∑ i, p₁ i = 1)
    (hj₁ : p₁ j₁ / q 0 j₁.val = maxRatio p₁ (fun i ↦ q 0 i.val))
    (hstrict : ∀ i ≠ j₁, p₁ i / q 0 i.val < p₁ j₁ / q 0 j₁.val)
    (hq_pos : ∀ k < N, ∀ i : Fin (reducedMaxDim p₁ j₁ q k), 0 < q k i.val)
    (hq_sum : ∀ k < N, ∑ i : Fin (reducedMaxDim p₁ j₁ q k), q k i.val = 1) :
    (∀ k ≤ N, reducedMaxDim p₁ j₁ q k = n₁) ∧
      (∀ k ≤ N, (reducedMaxIndex p₁ j₁ q k).val = j₁.val) ∧
      (∀ k < N, reducedMaxRatio p₁ j₁ q k = p₁ j₁ / ∏ m ∈ Finset.range (k + 1), q m j₁.val) ∧
      (∀ k < N, ∀ (r : ℕ) (hr0 : r < reducedMaxDim p₁ j₁ q k)
          (hr1 : r < reducedMaxDim p₁ j₁ q (k + 1)),
        reducedMaxWeights p₁ j₁ q (k + 1) ⟨r, hr1⟩ =
          (if r = j₁.val then reducedMaxRatio p₁ j₁ q k
           else reducedMaxWeights p₁ j₁ q k ⟨r, hr0⟩ -
             reducedMaxRatio p₁ j₁ q k * q k r) ∧
        reducedMaxPoints p₁ j₁ x₁ q (k + 1) ⟨r, hr1⟩ =
          (if r = j₁.val then
             ∑ i : Fin (reducedMaxDim p₁ j₁ q k),
               q k i.val • reducedMaxPoints p₁ j₁ x₁ q k i
           else reducedMaxPoints p₁ j₁ x₁ q k ⟨r, hr0⟩)) := by
  refine ⟨fun k hk ↦ reducedMaxDim_eq_of_strict_init hp₁_sum hj₁ hstrict hq_pos hq_sum hk,
    fun k hk ↦ reducedMaxIndex_val_eq_of_strict_init hp₁_sum hj₁ hstrict hq_pos hq_sum hk,
    fun k hk ↦ reducedMaxRatio_eq_div_prod_init_of_strict hp₁_sum hj₁ hstrict hq_pos hq_sum hk,
    fun k hk r hr0 hr1 ↦ ?_⟩
  have hK : maxKeepSupport (reducedMaxWeights p₁ j₁ q k) (reducedMaxSlice p₁ j₁ q k)
      (reducedMaxIndex p₁ j₁ q k) = Finset.univ := by
    cases k with
    | zero => exact maxKeepSupport_init_eq_univ_of_strict hj₁ hstrict
    | succ m => exact maxKeepSupport_eq_univ_of_one_le hp₁_sum hj₁ hq_pos hq_sum (Nat.succ_pos m) hk
  have hemb : ((maxKeepSupport (reducedMaxWeights p₁ j₁ q k) (reducedMaxSlice p₁ j₁ q k)
      (reducedMaxIndex p₁ j₁ q k)).orderEmbOfFin (reducedMaxDim_succ p₁ j₁ q k).symm) ⟨r, hr1⟩ =
        ⟨r, hr0⟩ := by
    apply Fin.ext
    exact orderEmbOfFin_val_eq_of_eq_univ hK ⟨r, hr1⟩
  have hidx_iff : (⟨r, hr1⟩ : Fin (reducedMaxDim p₁ j₁ q (k + 1))) =
      nextMaxIndex (reducedMaxWeights p₁ j₁ q k) (reducedMaxSlice p₁ j₁ q k)
        (reducedMaxIndex p₁ j₁ q k) ↔ r = j₁.val := by
    rw [← reducedMaxIndex_succ, Fin.ext_iff,
      reducedMaxIndex_val_eq_of_strict_init hp₁_sum hj₁ hstrict hq_pos hq_sum
        (Nat.succ_le_of_lt hk)]
  rw [reducedMaxWeights_succ, reducedMaxPoints_succ]
  dsimp only
  simp only [reducedMaxIndex_succ, hidx_iff, reducedMaxSlice_apply]
  rw [hemb]
  exact ⟨rfl, rfl⟩

end ReducedMaxAPI

/-! ### Counterexamples for Unshifted Product Denominator and Intended-Domain Benchmark -/

private lemma convexOn_sq_Ico (a b : ℝ) :
    ConvexOn ℝ (Set.Ico a b) (fun t : ℝ ↦ t ^ 2) := by
  refine ⟨convex_Ico a b, fun x _ y _ a_wt b_wt ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hnonneg : 0 ≤ a_wt * b_wt * (x - y) ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have hid : (a_wt + b_wt) * (a_wt * x ^ 2 + b_wt * y ^ 2) - (a_wt * x + b_wt * y) ^ 2 =
      a_wt * b_wt * (x - y) ^ 2 := by ring
  rw [hab, one_mul] at hid
  linarith

/-- Concrete 3-point configuration on $C = [0, 1)$ with $f(t) = t^2$, $N = 2$,
$p_1 = (2/5, 2/5, 1/5)$, $q_0 = (3/10, 3/10, 4/10)$, $q_1 = (1/4, 3/4)$, $x_1 = (0, 1/3, 2/3)$,
and $j_1 = 1$ (0-based, corresponding to 1-based $j_1 = 2$) satisfying all hypotheses of the
maximum-ratio theorem with $j_1 < n_2 = 2$ in-bounds, while $M_2 = 16/3$ differs from the
unshifted product $p_{j_1, 1} / (q_{j_1, 1} q_{j_1, 2}) = 16/9$. -/
theorem counterexample_theorem9_literal_eq217 :
    let C : Set ℝ := Set.Ico 0 1
    let f : ℝ → ℝ := fun t ↦ t ^ 2
    let p₁ : Fin 3 → ℝ := ![2 / 5, 2 / 5, 1 / 5]
    let q : ℕ → ℕ → ℝ := fun k i ↦
      match k with
      | 0 => if h : i < 3 then (![3 / 10, 3 / 10, 4 / 10] : Fin 3 → ℝ) ⟨i, h⟩ else 0
      | 1 => if h : i < 2 then (![1 / 4, 3 / 4] : Fin 2 → ℝ) ⟨i, h⟩ else 0
      | _ => 0
    let x₁ : Fin 3 → ℝ := ![0, 1 / 3, 2 / 3]
    let j₁ : Fin 3 := 1
    ConvexOn ℝ C f ∧ (∀ i, x₁ i ∈ C) ∧ (∀ i, 0 ≤ p₁ i) ∧ (∑ i : Fin 3, p₁ i = 1) ∧
      (p₁ j₁ / q 0 j₁.val = maxRatio p₁ (fun i ↦ q 0 i.val)) ∧
      (∀ k < 2, ∀ i : Fin (reducedMaxDim p₁ j₁ q k), 0 < q k i.val) ∧
      (∀ k < 2, ∑ i : Fin (reducedMaxDim p₁ j₁ q k), q k i.val = 1) ∧
      j₁.val < reducedMaxDim p₁ j₁ q 1 ∧
      reducedMaxRatio p₁ j₁ q 1 = 16 / 3 ∧
      p₁ j₁ / (∏ m ∈ Finset.range 2, q m j₁.val) = 16 / 9 ∧
      reducedMaxRatio p₁ j₁ q 1 ≠ p₁ j₁ / ∏ m ∈ Finset.range 2, q m j₁.val := by
  intro C f p₁ q x₁ j₁
  have hq0_0 : q 0 0 = 3 / 10 := rfl
  have hq0_1 : q 0 1 = 3 / 10 := rfl
  have hq0_2 : q 0 2 = 4 / 10 := rfl
  have hq1_0 : q 1 0 = 1 / 4 := rfl
  have hq1_1 : q 1 1 = 3 / 4 := rfl
  have hq0_eq : (fun i : Fin 3 ↦ q 0 i.val) = ![3 / 10, 3 / 10, 4 / 10] := by
    ext i; fin_cases i <;> simp [hq0_0, hq0_1, hq0_2]
  have hM0 : maxRatio p₁ (fun i : Fin 3 ↦ q 0 i.val) = 4 / 3 := by
    rw [hq0_eq]
    refine le_antisymm
      ((maxRatio_le_iff ⟨0, Finset.mem_univ 0⟩).mpr fun i ↦ by fin_cases i <;> norm_num [p₁])
      ((by norm_num [p₁] : (4 / 3 : ℝ) = p₁ 1 / (![3 / 10, 3 / 10, 4 / 10] : Fin 3 → ℝ) 1).trans_le
        (div_le_maxRatio _ _ 1))
  have hj₁_att : p₁ j₁ / q 0 j₁.val = maxRatio p₁ (fun i ↦ q 0 i.val) := by
    rw [hM0]; norm_num [p₁, hq0_1, j₁]
  have hK0 : maxKeepSupport (reducedMaxWeights p₁ j₁ q 0) (reducedMaxSlice p₁ j₁ q 0)
      (reducedMaxIndex p₁ j₁ q 0) = ({(1 : Fin 3), (2 : Fin 3)} : Finset (Fin 3)) := by
    change maxKeepSupport p₁ (fun i : Fin 3 ↦ q 0 i.val) j₁ = {(1 : Fin 3), (2 : Fin 3)}
    ext i
    simp only [mem_maxKeepSupport, Finset.mem_insert, Finset.mem_singleton]
    rw [hM0]
    fin_cases i <;> norm_num [p₁, hq0_0, hq0_1, hq0_2, j₁]
  have hdim1 : reducedMaxDim p₁ j₁ q 1 = 2 := by rw [reducedMaxDim_succ, hK0]; decide
  have hq_pos : ∀ k < 2, ∀ i : Fin (reducedMaxDim p₁ j₁ q k), 0 < q k i.val := by
    intro k hk i
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · fin_cases i <;> norm_num [hq0_0, hq0_1, hq0_2]
    · have hi2 : i.val < 2 := hdim1 ▸ i.isLt
      have hi_cases : i.val = 0 ∨ i.val = 1 := by omega
      rcases hi_cases with h0 | h1
      · rw [h0]; norm_num [hq1_0]
      · rw [h1]; norm_num [hq1_1]
  have hq_sum : ∀ k < 2, ∑ i : Fin (reducedMaxDim p₁ j₁ q k), q k i.val = 1 := by
    intro k hk
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · change ∑ i : Fin 3, q 0 i.val = 1
      rw [Fin.sum_univ_three]; norm_num [hq0_0, hq0_1, hq0_2]
    · rw [← Equiv.sum_comp (finCongr hdim1.symm) (fun i ↦ q 1 i.val), Fin.sum_univ_two]
      norm_num [hq1_0, hq1_1]
  have hcardK0 : (maxKeepSupport (reducedMaxWeights p₁ j₁ q 0) (reducedMaxSlice p₁ j₁ q 0)
      (reducedMaxIndex p₁ j₁ q 0)).card = 2 := by rw [hK0]; decide
  have hemb0 : ((maxKeepSupport (reducedMaxWeights p₁ j₁ q 0) (reducedMaxSlice p₁ j₁ q 0)
      (reducedMaxIndex p₁ j₁ q 0)).orderEmbOfFin rfl ⟨0, by rw [hcardK0]; omega⟩) =
        (1 : Fin 3) := by
    have hv := orderEmbOfFin_eq_vec hcardK0 ![(1 : Fin 3), (2 : Fin 3)]
      (fun r ↦ by
        rw [hK0]
        fin_cases r
        · exact Finset.mem_insert_self (1 : Fin 3) {(2 : Fin 3)}
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self (2 : Fin 3)))
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all)
      ⟨0, by rw [hcardK0]; omega⟩
    rw [hv]
    rfl
  have hj_idx1 : (reducedMaxIndex p₁ j₁ q 1).val = 0 := by
    have h1 : (maxKeepSupport (reducedMaxWeights p₁ j₁ q 0) (reducedMaxSlice p₁ j₁ q 0)
        (reducedMaxIndex p₁ j₁ q 0)).orderEmbOfFin rfl ⟨0, by rw [hcardK0]; omega⟩ =
          reducedMaxIndex p₁ j₁ q 0 := by
      rw [hemb0, reducedMaxIndex_zero]
    have h2 := (orderEmbOfFin_eq_self_iff_eq_nextMaxIndex
      (reducedMaxWeights p₁ j₁ q 0) (reducedMaxSlice p₁ j₁ q 0)
      (reducedMaxIndex p₁ j₁ q 0) ⟨0, by rw [hcardK0]; omega⟩).mp h1
    rw [← reducedMaxIndex_succ] at h2
    exact (congrArg Fin.val h2).symm
  have hp₁_sum : ∑ i : Fin 3, p₁ i = 1 := by rw [Fin.sum_univ_three]; norm_num [p₁]
  have hM1 : reducedMaxRatio p₁ j₁ q 1 = 16 / 3 := by
    rw [reducedMaxRatio_eq_div_prod hp₁_sum hj₁_att hq_pos hq_sum (by omega : 1 < 2),
      Finset.prod_range_succ, Finset.prod_range_one, reducedMaxIndex_zero, hj_idx1]
    norm_num [p₁, hq0_1, hq1_0, j₁]
  have hlit : p₁ j₁ / (∏ m ∈ Finset.range 2, q m j₁.val) = 16 / 9 := by
    rw [Finset.prod_range_succ, Finset.prod_range_one]
    norm_num [p₁, hq0_1, hq1_1, j₁]
  refine ⟨convexOn_sq_Ico 0 1, fun i ↦ by fin_cases i <;> norm_num [C, x₁],
    fun i ↦ by fin_cases i <;> norm_num [p₁], hp₁_sum, hj₁_att, hq_pos, hq_sum,
    by rw [hdim1]; decide, hM1, hlit, ?_⟩
  rw [hM1, hlit]; norm_num

/-- Out-of-bounds companion counterexample on $C = [0, 1)$: for $p_1' = (1/5, 2/5, 2/5)$,
$q_0' = (4/10, 3/10, 3/10)$, and $j_1' = 2$ (0-based, corresponding to 1-based $j_1' = 3$),
eliminating the tied index $1 < 2$ drops the step-1 dimension to $n_2 = 2 \le j_1'$, so $j_1'$ is
no longer even a valid coordinate of $\mathbf{q}_2 \in \mathbb{R}^{n_2}$. -/
theorem counterexample_theorem9_literal_eq217_out_of_bounds :
    let p₁' : Fin 3 → ℝ := ![1 / 5, 2 / 5, 2 / 5]
    let q' : ℕ → ℕ → ℝ := fun k i ↦
      match k with
      | 0 => if h : i < 3 then (![4 / 10, 3 / 10, 3 / 10] : Fin 3 → ℝ) ⟨i, h⟩ else 0
      | 1 => if h : i < 2 then (![1 / 4, 3 / 4] : Fin 2 → ℝ) ⟨i, h⟩ else 0
      | _ => 0
    let j₁' : Fin 3 := 2
    (∀ i, 0 ≤ p₁' i) ∧ (∑ i : Fin 3, p₁' i = 1) ∧
      (p₁' j₁' / q' 0 j₁'.val = maxRatio p₁' (fun i ↦ q' 0 i.val)) ∧
      (∀ k < 2, ∀ i : Fin (reducedMaxDim p₁' j₁' q' k), 0 < q' k i.val) ∧
      (∀ k < 2, ∑ i : Fin (reducedMaxDim p₁' j₁' q' k), q' k i.val = 1) ∧
      reducedMaxDim p₁' j₁' q' 1 = 2 ∧
      reducedMaxDim p₁' j₁' q' 1 ≤ j₁'.val := by
  intro p₁' q' j₁'
  have hq0_0 : q' 0 0 = 4 / 10 := rfl
  have hq0_1 : q' 0 1 = 3 / 10 := rfl
  have hq0_2 : q' 0 2 = 3 / 10 := rfl
  have hq1_0 : q' 1 0 = 1 / 4 := rfl
  have hq1_1 : q' 1 1 = 3 / 4 := rfl
  have hq0_eq : (fun i : Fin 3 ↦ q' 0 i.val) = ![4 / 10, 3 / 10, 3 / 10] := by
    ext i; fin_cases i <;> simp [hq0_0, hq0_1, hq0_2]
  have hM0 : maxRatio p₁' (fun i : Fin 3 ↦ q' 0 i.val) = 4 / 3 := by
    rw [hq0_eq]
    refine le_antisymm
      ((maxRatio_le_iff ⟨0, Finset.mem_univ 0⟩).mpr fun i ↦ by fin_cases i <;> norm_num [p₁'])
      ((by norm_num [p₁'] :
        (4 / 3 : ℝ) = p₁' 2 / (![4 / 10, 3 / 10, 3 / 10] : Fin 3 → ℝ) 2).trans_le
        (div_le_maxRatio _ _ 2))
  have hj₁_att : p₁' j₁' / q' 0 j₁'.val = maxRatio p₁' (fun i ↦ q' 0 i.val) := by
    rw [hM0]; norm_num [p₁', hq0_2, j₁']
  have hK0 : maxKeepSupport (reducedMaxWeights p₁' j₁' q' 0) (reducedMaxSlice p₁' j₁' q' 0)
      (reducedMaxIndex p₁' j₁' q' 0) = ({(0 : Fin 3), (2 : Fin 3)} : Finset (Fin 3)) := by
    change maxKeepSupport p₁' (fun i : Fin 3 ↦ q' 0 i.val) j₁' = {(0 : Fin 3), (2 : Fin 3)}
    ext i
    simp only [mem_maxKeepSupport, Finset.mem_insert, Finset.mem_singleton]
    rw [hM0]
    fin_cases i <;> norm_num [p₁', hq0_0, hq0_1, hq0_2, j₁']
  have hdim1 : reducedMaxDim p₁' j₁' q' 1 = 2 := by rw [reducedMaxDim_succ, hK0]; decide
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [p₁'],
    by rw [Fin.sum_univ_three]; norm_num [p₁'], hj₁_att, ?_, ?_, hdim1,
    by rw [hdim1]; decide⟩
  · intro k hk i
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · fin_cases i <;> norm_num [hq0_0, hq0_1, hq0_2]
    · have hi2 : i.val < 2 := hdim1 ▸ i.isLt
      have hi_cases : i.val = 0 ∨ i.val = 1 := by omega
      rcases hi_cases with h0 | h1
      · rw [h0]; norm_num [hq1_0]
      · rw [h1]; norm_num [hq1_1]
  · intro k hk
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · change ∑ i : Fin 3, q' 0 i.val = 1
      rw [Fin.sum_univ_three]; norm_num [hq0_0, hq0_1, hq0_2]
    · rw [← Equiv.sum_comp (finCongr hdim1.symm) (fun i ↦ q' 1 i.val), Fin.sum_univ_two]
      norm_num [hq1_0, hq1_1]

/-- Concrete intended-domain non-vacuity benchmark on $C = [0, 4)$ for $f(t) = t^2$ with distinct
points $x_1 = (0, 1, 3)$, step count $N = 2$, and tied extremal ratios:
* for $p_1 = (1/4, 1/4, 1/2)$ and $q_0 = (1/3, 1/3, 1/3)$, $q_1 = (1/2, 1/2)$, the minimum ratio
  $m_0 = 3/4$ has multiplicity $2$, yielding strict dimension drop $n_2 = 2 < 3 = n_1$ and strict
  positivity $25/144 > 0$ of the 2-step residual;
* for $p_1^{\max} = (3/8, 3/8, 1/4)$ and $j_1 = 1$, the maximum ratio $M_0 = 9/8$ has multiplicity
  $2$, yielding strict dimension drop $n_2^{\max} = 2 < 3 = n_1$, stabilization $n_3^{\max} = 2$,
  and strict negativity of the 2-step upper-bound residual. -/
theorem nonvacuity_benchmark_reducedDim_Ico :
    let C : Set ℝ := Set.Ico 0 4
    let f : ℝ → ℝ := fun t ↦ t ^ 2
    let x₁ : Fin 3 → ℝ := ![0, 1, 3]
    let p₁ : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]
    let p₁_max : Fin 3 → ℝ := ![3 / 8, 3 / 8, 1 / 4]
    let j₁ : Fin 3 := 1
    let q : ℕ → ℕ → ℝ := fun k i ↦
      match k with
      | 0 => if h : i < 3 then (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) ⟨i, h⟩ else 0
      | 1 => if h : i < 2 then (![1 / 2, 1 / 2] : Fin 2 → ℝ) ⟨i, h⟩ else 0
      | _ => 0
    ConvexOn ℝ C f ∧ (∀ i, x₁ i ∈ C) ∧
      (∀ i, 0 < p₁ i) ∧ (∑ i : Fin 3, p₁ i = 1) ∧
      (∀ k < 2, ∀ i : Fin (reducedMinDim p₁ q k), 0 < q k i.val) ∧
      (∀ k < 2, ∑ i : Fin (reducedMinDim p₁ q k), q k i.val = 1) ∧
      reducedMinDim p₁ q 1 = 2 ∧ reducedMinDim p₁ q 1 < reducedMinDim p₁ q 0 ∧
      0 < jensenFunctional f x₁ p₁ -
        ∑ k ∈ Finset.range 2, reducedMinRatio p₁ q k *
          jensenFunctional f (reducedMinPoints p₁ x₁ q k) (reducedMinSlice p₁ q k) ∧
      (∀ i, 0 < p₁_max i) ∧ (∑ i : Fin 3, p₁_max i = 1) ∧
      (p₁_max j₁ / q 0 j₁.val = maxRatio p₁_max (fun i ↦ q 0 i.val)) ∧
      (∀ k < 2, ∀ i : Fin (reducedMaxDim p₁_max j₁ q k), 0 < q k i.val) ∧
      (∀ k < 2, ∑ i : Fin (reducedMaxDim p₁_max j₁ q k), q k i.val = 1) ∧
      reducedMaxDim p₁_max j₁ q 1 = 2 ∧
      reducedMaxDim p₁_max j₁ q 1 < reducedMaxDim p₁_max j₁ q 0 ∧
      reducedMaxDim p₁_max j₁ q 2 = reducedMaxDim p₁_max j₁ q 1 ∧
      jensenFunctional f x₁ p₁_max -
        ∑ k ∈ Finset.range 2, reducedMaxRatio p₁_max j₁ q k *
          jensenFunctional f (reducedMaxPoints p₁_max j₁ x₁ q k)
            (reducedMaxSlice p₁_max j₁ q k) ≤ 0 := by
  intro C f x₁ p₁ p₁_max j₁ q
  have hconv : ConvexOn ℝ C f := convexOn_sq_Ico 0 4
  have hx₁ : ∀ i, x₁ i ∈ C := fun i ↦ by fin_cases i <;> norm_num [C, x₁]
  have hp₁_pos : ∀ i, 0 < p₁ i := fun i ↦ by fin_cases i <;> norm_num [p₁]
  have hp₁_sum : ∑ i : Fin 3, p₁ i = 1 := by rw [Fin.sum_univ_three]; norm_num [p₁]
  have hq0_0 : q 0 0 = 1 / 3 := rfl
  have hq0_1 : q 0 1 = 1 / 3 := rfl
  have hq0_2 : q 0 2 = 1 / 3 := rfl
  have hq1_0 : q 1 0 = 1 / 2 := rfl
  have hq1_1 : q 1 1 = 1 / 2 := rfl
  have hq0_eq : (fun i : Fin 3 ↦ q 0 i.val) = ![1 / 3, 1 / 3, 1 / 3] := by
    ext i; fin_cases i <;> simp [hq0_0, hq0_1, hq0_2]
  have hm0 : reducedMinRatio p₁ q 0 = 3 / 4 := by
    change minRatio p₁ (fun i : Fin 3 ↦ q 0 i.val) = 3 / 4
    rw [hq0_eq]
    refine le_antisymm
      ((minRatio_le_div p₁ _ 0).trans_eq (by norm_num [p₁]))
      ((le_minRatio_iff ⟨0, Finset.mem_univ 0⟩).mpr fun i ↦ by fin_cases i <;> norm_num [p₁])
  have hS0 : nonMinSupport (reducedMinWeights p₁ q 0) (reducedMinSlice p₁ q 0) =
      ({(2 : Fin 3)} : Finset (Fin 3)) := by
    change nonMinSupport p₁ (fun i : Fin 3 ↦ q 0 i.val) = {(2 : Fin 3)}
    ext i
    simp only [mem_nonMinSupport, Finset.mem_singleton]
    rw [show minRatio p₁ (fun i : Fin 3 ↦ q 0 i.val) = 3 / 4 from hm0]
    fin_cases i <;> norm_num [p₁, hq0_0, hq0_1, hq0_2]
  have hmin_dim1 : reducedMinDim p₁ q 1 = 2 := by rw [reducedMinDim_succ, hS0]; decide
  have hq_min_pos : ∀ k < 2, ∀ i : Fin (reducedMinDim p₁ q k), 0 < q k i.val := by
    intro k hk i
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · fin_cases i <;> norm_num [hq0_0, hq0_1, hq0_2]
    · have hi2 : i.val < 2 := hmin_dim1 ▸ i.isLt
      have hi_cases : i.val = 0 ∨ i.val = 1 := by omega
      rcases hi_cases with h0 | h1
      · rw [h0]; norm_num [hq1_0]
      · rw [h1]; norm_num [hq1_1]
  have hq_min_sum : ∀ k < 2, ∑ i : Fin (reducedMinDim p₁ q k), q k i.val = 1 := by
    intro k hk
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · change ∑ i : Fin 3, q 0 i.val = 1
      rw [Fin.sum_univ_three]; norm_num [hq0_0, hq0_1, hq0_2]
    · rw [← Equiv.sum_comp (finCongr hmin_dim1.symm) (fun i ↦ q 1 i.val), Fin.sum_univ_two]
      norm_num [hq1_0, hq1_1]
  have hcardS0 : (nonMinSupport (reducedMinWeights p₁ q 0)
      (reducedMinSlice p₁ q 0)).card = 1 := by
    rw [hS0]; decide
  have hemb_min0 : ∀ r : Fin (nonMinSupport (reducedMinWeights p₁ q 0)
      (reducedMinSlice p₁ q 0)).card,
      (nonMinSupport (reducedMinWeights p₁ q 0) (reducedMinSlice p₁ q 0)).orderEmbOfFin rfl r =
        (2 : Fin 3) := by
    intro r
    have hv := orderEmbOfFin_eq_vec hcardS0 ![(2 : Fin 3)]
      (fun idx ↦ by
        rw [hS0]
        fin_cases idx
        exact Finset.mem_singleton_self (2 : Fin 3))
      (fun a b hab ↦ by fin_cases a; fin_cases b; simp at hab) r
    have h0 : Fin.cast hcardS0 r = 0 := Subsingleton.elim _ _
    simpa [h0] using hv
  have hp2_0 : reducedMinWeights p₁ q 1 ⟨0, by omega⟩ = 1 / 4 := by
    have hcs : (⟨0, by omega⟩ : Fin (reducedMinDim p₁ q 1)) =
        (⟨0, by rw [hcardS0]; omega⟩ : Fin (nonMinSupport (reducedMinWeights p₁ q 0)
          (reducedMinSlice p₁ q 0)).card).castSucc := by
      apply Fin.ext; rfl
    rw [hcs, reducedMinWeights_succ_castSucc]
    dsimp only
    rw [hemb_min0, hm0]
    change p₁ 2 - 3 / 4 * q 0 2 = 1 / 4
    norm_num [p₁, hq0_2]
  have hp2_1 : reducedMinWeights p₁ q 1 ⟨1, by omega⟩ = 3 / 4 := by
    have hlast : (⟨1, by omega⟩ : Fin (reducedMinDim p₁ q 1)) =
        Fin.last (nonMinSupport (reducedMinWeights p₁ q 0) (reducedMinSlice p₁ q 0)).card := by
      apply Fin.ext; rw [Fin.val_last, hcardS0]
    rw [hlast, reducedMinWeights_succ_last, hm0]
  have hx2_0 : reducedMinPoints p₁ x₁ q 1 ⟨0, by omega⟩ = 3 := by
    have hcs : (⟨0, by omega⟩ : Fin (reducedMinDim p₁ q 1)) =
        (⟨0, by rw [hcardS0]; omega⟩ : Fin (nonMinSupport (reducedMinWeights p₁ q 0)
          (reducedMinSlice p₁ q 0)).card).castSucc := by
      apply Fin.ext; rfl
    rw [hcs, reducedMinPoints_succ_castSucc, hemb_min0]
    norm_num [x₁]
  have hx2_1 : reducedMinPoints p₁ x₁ q 1 ⟨1, by omega⟩ = 4 / 3 := by
    have hlast : (⟨1, by omega⟩ : Fin (reducedMinDim p₁ q 1)) =
        Fin.last (nonMinSupport (reducedMinWeights p₁ q 0) (reducedMinSlice p₁ q 0)).card := by
      apply Fin.ext; rw [Fin.val_last, hcardS0]
    rw [hlast, reducedMinPoints_succ_last]
    change ∑ i : Fin 3, q 0 i.val • x₁ i = 4 / 3
    rw [Fin.sum_univ_three]
    norm_num [hq0_0, hq0_1, hq0_2, x₁]
  have hm1 : reducedMinRatio p₁ q 1 = 1 / 2 := by
    rw [reducedMinRatio_def]
    refine le_antisymm ?_ ?_
    · have hle := minRatio_le_div (reducedMinWeights p₁ q 1) (reducedMinSlice p₁ q 1)
        ⟨0, by omega⟩
      rw [hp2_0, reducedMinSlice_apply] at hle
      exact hle.trans_eq (by norm_num [hq1_0])
    · rw [le_minRatio_iff ⟨⟨0, by omega⟩, Finset.mem_univ _⟩]
      intro i
      have hi2 : i.val < 2 := hmin_dim1 ▸ i.isLt
      have hi_cases : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
        rcases (by omega : i.val = 0 ∨ i.val = 1) with h0 | h1
        · left; exact Fin.ext h0
        · right; exact Fin.ext h1
      rcases hi_cases with hi0 | hi1
      · rw [hi0, hp2_0, reducedMinSlice_apply]; norm_num [hq1_0]
      · rw [hi1, hp2_1, reducedMinSlice_apply]; norm_num [hq1_1]
  have hJ_init : jensenFunctional f x₁ p₁ = 27 / 16 := by
    rw [jensenFunctional_real_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [f, x₁, p₁]
  have hJ_q0 : jensenFunctional f (reducedMinPoints p₁ x₁ q 0) (reducedMinSlice p₁ q 0) =
      14 / 9 := by
    change jensenFunctional f x₁ (fun i : Fin 3 ↦ q 0 i.val) = 14 / 9
    rw [hq0_eq, jensenFunctional_real_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [f, x₁]
  have hJ_q1 : jensenFunctional f (reducedMinPoints p₁ x₁ q 1) (reducedMinSlice p₁ q 1) =
      25 / 36 := by
    rw [← jensenFunctional_reindex (finCongr hmin_dim1.symm), jensenFunctional_real_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Function.comp_apply, finCongr_apply]
    change ((q 1 0 * f (reducedMinPoints p₁ x₁ q 1 ⟨0, by omega⟩) +
        q 1 1 * f (reducedMinPoints p₁ x₁ q 1 ⟨1, by omega⟩)) -
      f (q 1 0 * reducedMinPoints p₁ x₁ q 1 ⟨0, by omega⟩ +
        q 1 1 * reducedMinPoints p₁ x₁ q 1 ⟨1, by omega⟩)) = 25 / 36
    rw [hx2_0, hx2_1]
    norm_num [hq1_0, hq1_1, f]
  have hres_pos : 0 < jensenFunctional f x₁ p₁ -
      ∑ k ∈ Finset.range 2, reducedMinRatio p₁ q k *
        jensenFunctional f (reducedMinPoints p₁ x₁ q k) (reducedMinSlice p₁ q k) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, hJ_init, hm0, hJ_q0, hm1, hJ_q1]
    norm_num
  have hpmax_pos : ∀ i, 0 < p₁_max i := fun i ↦ by fin_cases i <;> norm_num [p₁_max]
  have hpmax_sum : ∑ i : Fin 3, p₁_max i = 1 := by rw [Fin.sum_univ_three]; norm_num [p₁_max]
  have hM0_max : maxRatio p₁_max (fun i : Fin 3 ↦ q 0 i.val) = 9 / 8 := by
    rw [hq0_eq]
    refine le_antisymm
      ((maxRatio_le_iff ⟨0, Finset.mem_univ 0⟩).mpr fun i ↦ by fin_cases i <;> norm_num [p₁_max])
      ((by norm_num [p₁_max] :
        (9 / 8 : ℝ) = p₁_max 1 / (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) 1).trans_le
          (div_le_maxRatio _ _ 1))
  have hj₁_max_att : p₁_max j₁ / q 0 j₁.val = maxRatio p₁_max (fun i ↦ q 0 i.val) := by
    rw [hM0_max]; norm_num [p₁_max, hq0_1, j₁]
  have hK0_max : maxKeepSupport (reducedMaxWeights p₁_max j₁ q 0)
      (reducedMaxSlice p₁_max j₁ q 0) (reducedMaxIndex p₁_max j₁ q 0) =
      ({(1 : Fin 3), (2 : Fin 3)} : Finset (Fin 3)) := by
    change maxKeepSupport p₁_max (fun i : Fin 3 ↦ q 0 i.val) j₁ = {(1 : Fin 3), (2 : Fin 3)}
    ext i
    simp only [mem_maxKeepSupport, Finset.mem_insert, Finset.mem_singleton]
    rw [hM0_max]
    fin_cases i <;> norm_num [p₁_max, hq0_0, hq0_1, hq0_2, j₁]
  have hmax_dim1 : reducedMaxDim p₁_max j₁ q 1 = 2 := by rw [reducedMaxDim_succ, hK0_max]; decide
  have hq_max_pos : ∀ k < 2, ∀ i : Fin (reducedMaxDim p₁_max j₁ q k), 0 < q k i.val := by
    intro k hk i
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · fin_cases i <;> norm_num [hq0_0, hq0_1, hq0_2]
    · have hi2 : i.val < 2 := hmax_dim1 ▸ i.isLt
      have hi_cases : i.val = 0 ∨ i.val = 1 := by omega
      rcases hi_cases with h0 | h1
      · rw [h0]; norm_num [hq1_0]
      · rw [h1]; norm_num [hq1_1]
  have hq_max_sum : ∀ k < 2, ∑ i : Fin (reducedMaxDim p₁_max j₁ q k), q k i.val = 1 := by
    intro k hk
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · change ∑ i : Fin 3, q 0 i.val = 1
      rw [Fin.sum_univ_three]; norm_num [hq0_0, hq0_1, hq0_2]
    · rw [← Equiv.sum_comp (finCongr hmax_dim1.symm) (fun i ↦ q 1 i.val), Fin.sum_univ_two]
      norm_num [hq1_0, hq1_1]
  have hthm9 := sub_sum_reducedMaxRatio_mul_jensenFunctional_nonpos_and_eq_Ico hconv hx₁
    (fun i ↦ (hpmax_pos i).le) hpmax_sum hj₁_max_att hq_max_pos hq_max_sum (by omega : 1 ≤ 2)
  refine ⟨hconv, hx₁, hp₁_pos, hp₁_sum, hq_min_pos, hq_min_sum, hmin_dim1,
    by rw [hmin_dim1, reducedMinDim_zero]; omega, hres_pos, hpmax_pos, hpmax_sum, hj₁_max_att,
    hq_max_pos, hq_max_sum, hmax_dim1, by rw [hmax_dim1, reducedMaxDim_zero]; omega,
    hthm9.2.2.2 2 (by omega) le_rfl, hthm9.1⟩

end Papers.arxiv_2405_15680
