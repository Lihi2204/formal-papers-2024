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

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2405_15680.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dimension-Reducing Minimum-Ratio Refinements of the Normalized Jensen Functional

This module formalizes under standard Lean axioms the minimum-ratio dimension-reducing
multi-step refinements of the normalized Jensen functional and the partial-replacement unification
from Section 2 of Shoshana Abramovich, *"More on Jensen functional and convexity"*
(`arXiv:2405.15680v1`):

* the minimum-ratio support-pruning recursion (`nonMinSupport`, `reducedMinState`, `reducedMinDim`,
  `reducedMinWeights`, `reducedMinSlice`, `reducedMinRatio`, `reducedMinPoints`), proving monotone
  dimension reduction $n_1 \ge n_2 \ge \dots \ge n_{N+1} \ge 1$, weight nonnegativity and
  normalization, barycenter preservation, and the telescoping inequality
  $J_{n_1}(f, \mathbf{x}_1, \mathbf{p}_1) - \sum_{k=1}^N m_k J_{n_k}(f, \mathbf{x}_k, \mathbf{q}_k)
  \ge 0$;
* the partial-replacement minimum-ratio recursion (`partialMinState`, `partialMinPoints`) replacing
  eliminated minimum-ratio terms with $r_k$ copies ($1 \le r_k \le s_k$) of the step barycenter at
  weight $m_k / r_k$, unifying the fixed-dimension ($r_k = s_k$) and single-copy ($r_k = 1$)
  iterations.

## Main declarations

* `Papers.«arxiv-2405.15680».nonMinSupport`, `Papers.«arxiv-2405.15680».reducedMinDim`,
  `Papers.«arxiv-2405.15680».reducedMinWeights`, `Papers.«arxiv-2405.15680».reducedMinPoints`,
  `Papers.«arxiv-2405.15680».reducedMinRatio`: minimum-ratio dimension-reducing iteration.
* `Papers.«arxiv-2405.15680».sub_sum_reducedMinRatio_mul_jensenFunctional_nonneg`,
  `Papers.«arxiv-2405.15680».sub_sum_reducedMinRatio_mul_jensenFunctional_nonneg_Icc`:
  multi-step lower bound with monotone dimension reduction on general convex sets and $[a, b]$.
* `Papers.«arxiv-2405.15680».partialMinDim`, `Papers.«arxiv-2405.15680».partialMinWeights`,
  `Papers.«arxiv-2405.15680».partialMinPoints`, `Papers.«arxiv-2405.15680».partialMinRatio`,
  `Papers.«arxiv-2405.15680».sub_sum_partialMinRatio_mul_jensenFunctional_nonneg`:
  partial-replacement ($1 \le r_k \le s_k$) multi-step lower bound.
* `Papers.«arxiv-2405.15680».partialMinState_eq_reducedMinState_of_one`,
  `Papers.«arxiv-2405.15680».partialMinDim_eq_init_of_max_mult`: specializations to single-copy
  and constant-dimension regimes.

## Source correspondence

* Equations (`\label{2.8}`, `\label{2.9}`, `main.tex` lines 426–460) ↔ `nonMinSupport`,
  `reducedMinState`, `reducedMinDim`, `reducedMinWeights`, `reducedMinPoints`.
* Equations (`\label{2.10}`–`\label{2.13}`, `main.tex` lines 490–558) ↔
  `reducedMin_step_val_eq`, `reducedMinWeights_sum`, `reducedMinPoints_barycenter`,
  `jensenFunctional_sub_sum_reducedMinRatio_eq`.
* Theorem 8 (`\label{Th8}`, `main.tex` lines 465–486) ↔
  `sub_sum_reducedMinRatio_mul_jensenFunctional_nonneg_Icc` (and general convex-set form
  `sub_sum_reducedMinRatio_mul_jensenFunctional_nonneg`).
* Concluding Remarks (`main.tex` lines 741–757) ↔ `partialMinState`, `partialMinPoints`,
  `sub_sum_partialMinRatio_mul_jensenFunctional_nonneg`, `partialMinDim_eq_reducedMinDim_of_one`,
  `partialMinDim_eq_init_of_max_mult`.
-/

@[expose] public section

namespace Papers.arxiv_2405_15680

/-! ### Order-Embedding Summation and Concrete Enumeration Helpers -/

lemma sum_orderEmbOfFin {M : Type*} [AddCommMonoid M] {n : ℕ}
    (S : Finset (Fin n)) (g : Fin n → M) :
    ∑ r : Fin S.card, g (S.orderEmbOfFin rfl r) = ∑ i ∈ S, g i := by
  have himg := S.map_orderEmbOfFin_univ (h := rfl)
  conv_rhs => rw [← himg]
  rw [Finset.sum_map]
  rfl

lemma orderEmbOfFin_val_eq_of_eq_univ {n : ℕ} {S : Finset (Fin n)}
    (hS : S = Finset.univ) (r : Fin S.card) :
    (S.orderEmbOfFin rfl r).val = r.val := by
  subst hS
  have heq : (fun i : Fin Finset.univ.card ↦
        (⟨i.val, lt_of_lt_of_le i.isLt (by simp)⟩ : Fin n)) =
      (Finset.univ : Finset (Fin n)).orderEmbOfFin rfl := by
    apply Finset.orderEmbOfFin_unique rfl (fun _ ↦ Finset.mem_univ _)
    intro a b hab
    exact hab
  have hr := congrArg Fin.val (congrFun heq.symm r)
  simpa using hr

lemma orderEmbOfFin_eq_vec {n m : ℕ} {S : Finset (Fin n)} (hcard : S.card = m)
    (v : Fin m → Fin n) (hmem : ∀ r, v r ∈ S) (hmono : StrictMono v) (r : Fin S.card) :
    S.orderEmbOfFin rfl r = v (Fin.cast hcard r) := by
  have heq := Finset.orderEmbOfFin_unique (s := S) (h := rfl)
    (f := fun idx : Fin S.card ↦ v (Fin.cast hcard idx))
    (fun idx ↦ hmem _) (hmono.comp (Fin.cast_strictMono hcard))
  exact (congrFun heq r).symm

/-! ### Reduced-Dimension Minimum-Ratio Recursion and Multi-Step Lower Bound -/

/-- Support subset $\{i \in \mathrm{Fin}\,n : p_i / q_i \neq \min_j (p_j / q_j)\}$ of indices not
attaining the minimum weight ratio. -/
noncomputable def nonMinSupport {n : ℕ} (p q : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ p i / q i ≠ minRatio p q)

/-- Dimension and weight state $\langle n_k, \mathbf{p}_k \rangle$ for the minimum-ratio
dimension-reducing recursion, starting from $\langle n_1, \mathbf{p}_1 \rangle$ at $k = 0$ and
transitioning to $\mathrm{card}(S_k) + 1$ entries consisting of surviving residuals
$p_{i, k} - m_k q_{i, k}$ followed by a single consolidated weight $m_k$. -/
noncomputable def reducedMinState {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) :
    ℕ → Σ nk : ℕ, Fin nk → ℝ
  | 0 => ⟨n₁, p₁⟩
  | k + 1 =>
    let st := reducedMinState p₁ q k
    let nk := st.1
    let pk := st.2
    let qk : Fin nk → ℝ := fun i ↦ q k i.val
    let mk := minRatio pk qk
    let S := nonMinSupport pk qk
    let emb := S.orderEmbOfFin rfl
    ⟨S.card + 1, Fin.lastCases mk (fun r ↦ pk (emb r) - mk * qk (emb r))⟩

/-- Dimension $n_k$ at step $k$ of the minimum-ratio dimension-reducing recursion. -/
noncomputable def reducedMinDim {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) (k : ℕ) : ℕ :=
  (reducedMinState p₁ q k).1

/-- Weight tuple $\mathbf{p}_k : \mathrm{Fin}\,n_k \to \mathbb{R}$ at step $k$ of the minimum-ratio
dimension-reducing recursion. -/
noncomputable def reducedMinWeights {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) (k : ℕ) :
    Fin (reducedMinDim p₁ q k) → ℝ :=
  (reducedMinState p₁ q k).2

/-- Step-$k$ reference weight slice $\mathbf{q}_k : \mathrm{Fin}\,n_k \to \mathbb{R}$ given by
$i \mapsto q(k, i)$. -/
def reducedMinSlice {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) (k : ℕ) :
    Fin (reducedMinDim p₁ q k) → ℝ :=
  fun i ↦ q k i.val

/-- Minimum coordinatewise ratio $m_k = \min_{i} (p_{i, k} / q_{i, k})$ at step $k$ of the
minimum-ratio dimension-reducing recursion. -/
noncomputable def reducedMinRatio {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  minRatio (reducedMinWeights p₁ q k) (reducedMinSlice p₁ q k)

/-- Point tuple $\mathbf{x}_k : \mathrm{Fin}\,n_k \to E$ at step $k$ of the minimum-ratio
dimension-reducing recursion, retaining surviving points $x_{\mathrm{emb}(r), k}$ on the first
$n_{k+1} - 1$ coordinates and placing the $\mathbf{q}_k$-barycenter $\sum_i q_{i, k} x_{i, k}$ in
the final coordinate. -/
noncomputable def reducedMinPoints {E : Type*} [AddCommGroup E] [Module ℝ E] {n₁ : ℕ}
    (p₁ : Fin n₁ → ℝ) (x₁ : Fin n₁ → E) (q : ℕ → ℕ → ℝ) :
    (k : ℕ) → Fin (reducedMinDim p₁ q k) → E
  | 0 => x₁
  | k + 1 =>
    let pk := reducedMinWeights p₁ q k
    let xk := reducedMinPoints p₁ x₁ q k
    let qk := reducedMinSlice p₁ q k
    let S := nonMinSupport pk qk
    let emb := S.orderEmbOfFin rfl
    Fin.lastCases (∑ i, qk i • xk i) (fun r ↦ xk (emb r))

section ReducedMinAPI

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

lemma nonMinSupport_def {n : ℕ} (p q : Fin n → ℝ) :
    nonMinSupport p q = Finset.univ.filter (fun i ↦ p i / q i ≠ minRatio p q) :=
  rfl

@[simp, grind =]
lemma mem_nonMinSupport {n : ℕ} {p q : Fin n → ℝ} {i : Fin n} :
    i ∈ nonMinSupport p q ↔ p i / q i ≠ minRatio p q := by
  simp [nonMinSupport]

lemma nonMinSupport_eq_residualSupport {n : ℕ} {p q : Fin n → ℝ} (hq : ∀ i, 0 < q i) :
    nonMinSupport p q = residualSupport p q := by
  ext i
  rw [mem_nonMinSupport, mem_residualSupport, not_iff_not, sub_minRatio_mul_eq_zero_iff (hq i)]

lemma nonMinSupport_card_lt {n : ℕ} {p q : Fin n → ℝ} (hn : 0 < n) :
    (nonMinSupport p q).card < n := by
  obtain ⟨i₀, hi₀⟩ := exists_eq_minRatio p q hn
  have hlt := Finset.card_lt_card (s := nonMinSupport p q) (t := Finset.univ)
    ⟨Finset.subset_univ _, fun hsub ↦ by
      have hmem := hsub (Finset.mem_univ i₀)
      exact (mem_nonMinSupport.mp hmem) hi₀⟩
  simpa using hlt

private lemma sum_nonMinSupport_sub {n : ℕ} {p q : Fin n → ℝ} (hq : ∀ i, 0 < q i) :
    ∑ i ∈ nonMinSupport p q, (p i - minRatio p q * q i) =
      ∑ i : Fin n, (p i - minRatio p q * q i) := by
  rw [nonMinSupport_eq_residualSupport hq, sum_residualSupport_sub]

private lemma sum_nonMinSupport_sub_mul {n : ℕ} {p q : Fin n → ℝ} (hq : ∀ i, 0 < q i)
    (g : Fin n → ℝ) :
    ∑ i ∈ nonMinSupport p q, (p i - minRatio p q * q i) * g i =
      ∑ i : Fin n, (p i - minRatio p q * q i) * g i := by
  rw [nonMinSupport_eq_residualSupport hq, sum_residualSupport_sub_mul]

private lemma sum_nonMinSupport_sub_smul {n : ℕ} {p q : Fin n → ℝ} (hq : ∀ i, 0 < q i)
    (x : Fin n → E) :
    ∑ i ∈ nonMinSupport p q, (p i - minRatio p q * q i) • x i =
      ∑ i : Fin n, (p i - minRatio p q * q i) • x i := by
  rw [nonMinSupport_eq_residualSupport hq, sum_residualSupport_sub_smul]

lemma reducedMinDim_def {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) (k : ℕ) :
    reducedMinDim p₁ q k = (reducedMinState p₁ q k).1 :=
  rfl

@[simp, grind =]
lemma reducedMinDim_zero {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) :
    reducedMinDim p₁ q 0 = n₁ :=
  rfl

@[simp, grind =]
lemma reducedMinDim_succ {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) (k : ℕ) :
    reducedMinDim p₁ q (k + 1) =
      (nonMinSupport (reducedMinWeights p₁ q k) (reducedMinSlice p₁ q k)).card + 1 :=
  rfl

lemma reducedMinWeights_def {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) (k : ℕ) :
    reducedMinWeights p₁ q k = (reducedMinState p₁ q k).2 :=
  rfl

@[simp, grind =]
lemma reducedMinWeights_zero {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) :
    reducedMinWeights p₁ q 0 = p₁ :=
  rfl

@[simp]
lemma reducedMinWeights_succ {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) (k : ℕ) :
    reducedMinWeights p₁ q (k + 1) =
      Fin.lastCases (reducedMinRatio p₁ q k)
        (fun r ↦
          let emb := (nonMinSupport (reducedMinWeights p₁ q k)
            (reducedMinSlice p₁ q k)).orderEmbOfFin rfl
          reducedMinWeights p₁ q k (emb r) -
            reducedMinRatio p₁ q k * reducedMinSlice p₁ q k (emb r)) :=
  rfl

@[simp, grind =]
lemma reducedMinWeights_succ_last {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) (k : ℕ) :
    reducedMinWeights p₁ q (k + 1)
        (Fin.last (nonMinSupport (reducedMinWeights p₁ q k) (reducedMinSlice p₁ q k)).card) =
      reducedMinRatio p₁ q k := by
  exact @Fin.lastCases_last
    (nonMinSupport (reducedMinWeights p₁ q k) (reducedMinSlice p₁ q k)).card
    (fun _ ↦ ℝ) _ _

@[simp, grind =]
lemma reducedMinWeights_succ_castSucc {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) (k : ℕ)
    (r : Fin (nonMinSupport (reducedMinWeights p₁ q k) (reducedMinSlice p₁ q k)).card) :
    reducedMinWeights p₁ q (k + 1) r.castSucc =
      let emb := (nonMinSupport (reducedMinWeights p₁ q k)
        (reducedMinSlice p₁ q k)).orderEmbOfFin rfl
      reducedMinWeights p₁ q k (emb r) -
        reducedMinRatio p₁ q k * reducedMinSlice p₁ q k (emb r) := by
  exact @Fin.lastCases_castSucc
    (nonMinSupport (reducedMinWeights p₁ q k) (reducedMinSlice p₁ q k)).card
    (fun _ ↦ ℝ) _ _ r

lemma reducedMinSlice_def {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) (k : ℕ) :
    reducedMinSlice p₁ q k = fun i ↦ q k i.val :=
  rfl

@[simp, grind =]
lemma reducedMinSlice_apply {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) (k : ℕ)
    (i : Fin (reducedMinDim p₁ q k)) :
    reducedMinSlice p₁ q k i = q k i.val :=
  rfl

lemma reducedMinRatio_def {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) (k : ℕ) :
    reducedMinRatio p₁ q k = minRatio (reducedMinWeights p₁ q k) (reducedMinSlice p₁ q k) :=
  rfl

@[simp, grind =]
lemma reducedMinPoints_zero {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (x₁ : Fin n₁ → E) (q : ℕ → ℕ → ℝ) :
    reducedMinPoints p₁ x₁ q 0 = x₁ :=
  rfl

@[simp]
lemma reducedMinPoints_succ {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (x₁ : Fin n₁ → E) (q : ℕ → ℕ → ℝ)
    (k : ℕ) :
    reducedMinPoints p₁ x₁ q (k + 1) =
      Fin.lastCases (∑ i, reducedMinSlice p₁ q k i • reducedMinPoints p₁ x₁ q k i)
        (fun r ↦
          let emb := (nonMinSupport (reducedMinWeights p₁ q k)
            (reducedMinSlice p₁ q k)).orderEmbOfFin rfl
          reducedMinPoints p₁ x₁ q k (emb r)) :=
  rfl

@[simp, grind =]
lemma reducedMinPoints_succ_last {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (x₁ : Fin n₁ → E) (q : ℕ → ℕ → ℝ)
    (k : ℕ) :
    reducedMinPoints p₁ x₁ q (k + 1)
        (Fin.last (nonMinSupport (reducedMinWeights p₁ q k) (reducedMinSlice p₁ q k)).card) =
      ∑ i, reducedMinSlice p₁ q k i • reducedMinPoints p₁ x₁ q k i := by
  exact @Fin.lastCases_last
    (nonMinSupport (reducedMinWeights p₁ q k) (reducedMinSlice p₁ q k)).card
    (fun _ ↦ E) _ _

@[simp, grind =]
lemma reducedMinPoints_succ_castSucc {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (x₁ : Fin n₁ → E)
    (q : ℕ → ℕ → ℝ) (k : ℕ)
    (r : Fin (nonMinSupport (reducedMinWeights p₁ q k) (reducedMinSlice p₁ q k)).card) :
    reducedMinPoints p₁ x₁ q (k + 1) r.castSucc =
      reducedMinPoints p₁ x₁ q k
        ((nonMinSupport (reducedMinWeights p₁ q k)
          (reducedMinSlice p₁ q k)).orderEmbOfFin rfl r) := by
  exact @Fin.lastCases_castSucc
    (nonMinSupport (reducedMinWeights p₁ q k) (reducedMinSlice p₁ q k)).card
    (fun _ ↦ E) _ _ r

/-- Every dimension $n_k$ in the minimum-ratio recursion is strictly positive whenever $n_1 > 0$.
-/
lemma reducedMinDim_pos_of_pos {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ)
    (hn₁ : 0 < n₁) (k : ℕ) :
    0 < reducedMinDim p₁ q k := by
  cases k with
  | zero => exact hn₁
  | succ k => simp

/-- Every dimension $n_k$ in the minimum-ratio recursion is strictly positive when $\sum p_{i,1}=1$.
-/
lemma reducedMinDim_pos {n₁ : ℕ} {p₁ : Fin n₁ → ℝ} (q : ℕ → ℕ → ℝ)
    (hp₁_sum : ∑ i : Fin n₁, p₁ i = 1) (k : ℕ) :
    0 < reducedMinDim p₁ q k :=
  reducedMinDim_pos_of_pos p₁ q (pos_of_sum_eq_one hp₁_sum) k

/-- Monotone dimension reduction $n_{k+1} \le n_k$ at every step of the minimum-ratio recursion
whenever $n_1 > 0$, because the minimum ratio is attained at least once. -/
lemma reducedMinDim_succ_le_of_pos {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ)
    (hn₁ : 0 < n₁) (k : ℕ) :
    reducedMinDim p₁ q (k + 1) ≤ reducedMinDim p₁ q k := by
  rw [reducedMinDim_succ]
  exact Nat.succ_le_of_lt (nonMinSupport_card_lt (reducedMinDim_pos_of_pos p₁ q hn₁ k))

/-- Monotone dimension reduction $n_{k+1} \le n_k$ when $\sum_{i=1}^{n_1} p_{i, 1} = 1$. -/
lemma reducedMinDim_succ_le {n₁ : ℕ} {p₁ : Fin n₁ → ℝ} (q : ℕ → ℕ → ℝ)
    (hp₁_sum : ∑ i : Fin n₁, p₁ i = 1) (k : ℕ) :
    reducedMinDim p₁ q (k + 1) ≤ reducedMinDim p₁ q k :=
  reducedMinDim_succ_le_of_pos p₁ q (pos_of_sum_eq_one hp₁_sum) k

/-- Strict positivity of the surviving residual weights on the first $n_{k+1} - 1$ coordinates
at step $k + 1$. -/
lemma reducedMinWeights_succ_castSucc_pos {n₁ : ℕ} {p₁ : Fin n₁ → ℝ} {q : ℕ → ℕ → ℝ} {k : ℕ}
    (hqk : ∀ i : Fin (reducedMinDim p₁ q k), 0 < q k i.val)
    (r : Fin (nonMinSupport (reducedMinWeights p₁ q k) (reducedMinSlice p₁ q k)).card) :
    0 < reducedMinWeights p₁ q (k + 1) r.castSucc := by
  have hqk' : ∀ i : Fin (reducedMinDim p₁ q k), 0 < reducedMinSlice p₁ q k i := hqk
  rw [reducedMinWeights_succ_castSucc, reducedMinRatio_def]
  let emb := (nonMinSupport (reducedMinWeights p₁ q k)
    (reducedMinSlice p₁ q k)).orderEmbOfFin rfl
  have hmem : emb r ∈ nonMinSupport (reducedMinWeights p₁ q k) (reducedMinSlice p₁ q k) :=
    Finset.orderEmbOfFin_mem _ rfl r
  have hne : reducedMinWeights p₁ q k (emb r) -
      minRatio (reducedMinWeights p₁ q k) (reducedMinSlice p₁ q k) *
        reducedMinSlice p₁ q k (emb r) ≠ 0 := by
    rw [mem_nonMinSupport] at hmem
    exact mt (sub_minRatio_mul_eq_zero_iff (hqk' (emb r))).mp hmem
  have hnonneg : 0 ≤ reducedMinWeights p₁ q k (emb r) -
      minRatio (reducedMinWeights p₁ q k) (reducedMinSlice p₁ q k) *
        reducedMinSlice p₁ q k (emb r) :=
    sub_minRatio_mul_nonneg (hqk (emb r))
  exact lt_of_le_of_ne hnonneg hne.symm

private lemma sum_univ_reducedMin {M : Type*} [AddCommMonoid M] {n₁ : ℕ}
    {p₁ : Fin n₁ → ℝ} {q : ℕ → ℕ → ℝ} {k : ℕ}
    (f : Fin (reducedMinDim p₁ q (k + 1)) → M) :
    ∑ i : Fin (reducedMinDim p₁ q (k + 1)), f i =
      (∑ r : Fin (nonMinSupport (reducedMinWeights p₁ q k) (reducedMinSlice p₁ q k)).card,
        f r.castSucc) +
      f (Fin.last (nonMinSupport (reducedMinWeights p₁ q k) (reducedMinSlice p₁ q k)).card) :=
  Fin.sum_univ_castSucc f

/-- Nonnegativity and normalization $\sum_{i=1}^{n_k} p_{i, k} = 1$ for all $k \le N$ in the
minimum-ratio recursion. -/
lemma reducedMinWeights_nonneg_and_sum {n₁ N : ℕ} {p₁ : Fin n₁ → ℝ} {q : ℕ → ℕ → ℝ}
    (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i, p₁ i = 1)
    (hq_pos : ∀ k < N, ∀ i : Fin (reducedMinDim p₁ q k), 0 < q k i.val)
    (hq_sum : ∀ k < N, ∑ i : Fin (reducedMinDim p₁ q k), q k i.val = 1) :
    ∀ k ≤ N, (∀ i, 0 ≤ reducedMinWeights p₁ q k i) ∧ ∑ i, reducedMinWeights p₁ q k i = 1 := by
  intro k hk
  induction k with
  | zero => exact ⟨hp₁, hp₁_sum⟩
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hk
    obtain ⟨hpk_nonneg, hpk_sum⟩ := ih hkN.le
    have hqk_pos : ∀ i : Fin (reducedMinDim p₁ q k), 0 < reducedMinSlice p₁ q k i := hq_pos k hkN
    refine ⟨?_, ?_⟩
    · refine Fin.lastCases ?_ (fun r ↦ ?_)
      · change 0 ≤ reducedMinWeights p₁ q (k + 1)
          (Fin.last (nonMinSupport (reducedMinWeights p₁ q k) (reducedMinSlice p₁ q k)).card)
        rw [reducedMinWeights_succ_last, reducedMinRatio_def]
        exact minRatio_nonneg hpk_nonneg hqk_pos
      · exact (reducedMinWeights_succ_castSucc_pos hqk_pos r).le
    · rw [sum_univ_reducedMin, reducedMinWeights_succ_last]
      simp only [reducedMinWeights_succ_castSucc, reducedMinRatio_def]
      rw [sum_orderEmbOfFin _ (fun i ↦ reducedMinWeights p₁ q k i -
          minRatio (reducedMinWeights p₁ q k) (reducedMinSlice p₁ q k) * reducedMinSlice p₁ q k i),
        sum_nonMinSupport_sub hqk_pos, Finset.sum_sub_distrib, ← Finset.mul_sum, hpk_sum,
        show (∑ i, reducedMinSlice p₁ q k i) = 1 from hq_sum k hkN, mul_one]
      ring

lemma reducedMinWeights_nonneg {n₁ N : ℕ} {p₁ : Fin n₁ → ℝ} {q : ℕ → ℕ → ℝ}
    (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i, p₁ i = 1)
    (hq_pos : ∀ k < N, ∀ i : Fin (reducedMinDim p₁ q k), 0 < q k i.val)
    (hq_sum : ∀ k < N, ∑ i : Fin (reducedMinDim p₁ q k), q k i.val = 1)
    {k : ℕ} (hk : k ≤ N) (i : Fin (reducedMinDim p₁ q k)) :
    0 ≤ reducedMinWeights p₁ q k i :=
  (reducedMinWeights_nonneg_and_sum hp₁ hp₁_sum hq_pos hq_sum k hk).1 i

lemma reducedMinWeights_sum {n₁ N : ℕ} {p₁ : Fin n₁ → ℝ} {q : ℕ → ℕ → ℝ}
    (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i, p₁ i = 1)
    (hq_pos : ∀ k < N, ∀ i : Fin (reducedMinDim p₁ q k), 0 < q k i.val)
    (hq_sum : ∀ k < N, ∑ i : Fin (reducedMinDim p₁ q k), q k i.val = 1)
    {k : ℕ} (hk : k ≤ N) :
    ∑ i, reducedMinWeights p₁ q k i = 1 :=
  (reducedMinWeights_nonneg_and_sum hp₁ hp₁_sum hq_pos hq_sum k hk).2

/-- Convex-set closure of the iterated points $\mathbf{x}_k$ for all $k \le N$. -/
lemma reducedMinPoints_mem {C : Set E} {n₁ N : ℕ} {p₁ : Fin n₁ → ℝ} {x₁ : Fin n₁ → E}
    {q : ℕ → ℕ → ℝ} (hC : Convex ℝ C) (hx₁ : ∀ i, x₁ i ∈ C)
    (hq_pos : ∀ k < N, ∀ i : Fin (reducedMinDim p₁ q k), 0 < q k i.val)
    (hq_sum : ∀ k < N, ∑ i : Fin (reducedMinDim p₁ q k), q k i.val = 1) :
    ∀ k ≤ N, ∀ i, reducedMinPoints p₁ x₁ q k i ∈ C := by
  intro k hk
  induction k with
  | zero => exact hx₁
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hk
    have hxk := ih hkN.le
    refine Fin.lastCases ?_ (fun r ↦ ?_)
    · change reducedMinPoints p₁ x₁ q (k + 1)
          (Fin.last (nonMinSupport (reducedMinWeights p₁ q k) (reducedMinSlice p₁ q k)).card) ∈ C
      rw [reducedMinPoints_succ_last]
      exact barycenter_mem hC (fun i ↦ (hq_pos k hkN i).le) (hq_sum k hkN) hxk
    · change Fin.lastCases _ _ r.castSucc ∈ C
      rw [Fin.lastCases_castSucc]
      exact hxk _

/-- Barycenter invariance $\sum_i p_{i, k} x_{i, k} = \sum_i p_{i, 1} x_{i, 1}$ across all steps
$k \le N$ of the minimum-ratio recursion. -/
lemma reducedMinPoints_barycenter {n₁ N : ℕ} {p₁ : Fin n₁ → ℝ} (x₁ : Fin n₁ → E)
    {q : ℕ → ℕ → ℝ} (hq_pos : ∀ k < N, ∀ i : Fin (reducedMinDim p₁ q k), 0 < q k i.val) :
    ∀ k ≤ N, ∑ i, reducedMinWeights p₁ q k i • reducedMinPoints p₁ x₁ q k i =
      ∑ i, p₁ i • x₁ i := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hk
    have hqk_pos : ∀ i : Fin (reducedMinDim p₁ q k), 0 < reducedMinSlice p₁ q k i := hq_pos k hkN
    rw [sum_univ_reducedMin, reducedMinWeights_succ_last, reducedMinPoints_succ_last]
    simp only [reducedMinWeights_succ_castSucc, reducedMinPoints_succ_castSucc, reducedMinRatio_def]
    rw [sum_orderEmbOfFin _ (fun i ↦
        (reducedMinWeights p₁ q k i -
          minRatio (reducedMinWeights p₁ q k) (reducedMinSlice p₁ q k) *
            reducedMinSlice p₁ q k i) • reducedMinPoints p₁ x₁ q k i),
      sum_nonMinSupport_sub_smul hqk_pos]
    simp only [Finset.smul_sum, sub_smul, Finset.sum_sub_distrib, mul_smul]
    rw [← ih hkN.le]
    abel

/-- Single-step value decomposition at step $k$:
$$\sum_i p_{i, k} f(x_{i, k}) - m_k J_{n_k}(f, \mathbf{x}_k, \mathbf{q}_k) =
  \sum_i p_{i, k+1} f(x_{i, k+1}).$$ -/
lemma reducedMin_step_val_eq {n₁ : ℕ} (f : E → ℝ) {p₁ : Fin n₁ → ℝ} (x₁ : Fin n₁ → E)
    {q : ℕ → ℕ → ℝ} {k : ℕ}
    (hqk_pos : ∀ i : Fin (reducedMinDim p₁ q k), 0 < q k i.val) :
    (∑ i, reducedMinWeights p₁ q k i * f (reducedMinPoints p₁ x₁ q k i)) -
        reducedMinRatio p₁ q k *
          jensenFunctional f (reducedMinPoints p₁ x₁ q k) (reducedMinSlice p₁ q k) =
      ∑ r, reducedMinWeights p₁ q (k + 1) r * f (reducedMinPoints p₁ x₁ q (k + 1) r) := by
  have hqk' : ∀ i : Fin (reducedMinDim p₁ q k), 0 < reducedMinSlice p₁ q k i := hqk_pos
  rw [sum_univ_reducedMin (fun r ↦
      reducedMinWeights p₁ q (k + 1) r * f (reducedMinPoints p₁ x₁ q (k + 1) r)),
    reducedMinWeights_succ_last, reducedMinPoints_succ_last]
  simp only [reducedMinWeights_succ_castSucc, reducedMinPoints_succ_castSucc, reducedMinRatio_def]
  rw [sum_orderEmbOfFin _ (fun i ↦
      (reducedMinWeights p₁ q k i -
        minRatio (reducedMinWeights p₁ q k) (reducedMinSlice p₁ q k) *
          reducedMinSlice p₁ q k i) * f (reducedMinPoints p₁ x₁ q k i)),
    sum_nonMinSupport_sub_mul hqk', jensenFunctional_def]
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, reducedMinSlice_apply,
    ← Finset.mul_sum]
  ring

/-- Single-step Jensen functional telescoping identity at step $k$. -/
lemma jensenFunctional_reducedMin_step {n₁ : ℕ} (f : E → ℝ) {p₁ : Fin n₁ → ℝ} (x₁ : Fin n₁ → E)
    {q : ℕ → ℕ → ℝ} {k : ℕ}
    (hqk_pos : ∀ i : Fin (reducedMinDim p₁ q k), 0 < q k i.val) :
    jensenFunctional f (reducedMinPoints p₁ x₁ q k) (reducedMinWeights p₁ q k) -
        reducedMinRatio p₁ q k *
          jensenFunctional f (reducedMinPoints p₁ x₁ q k) (reducedMinSlice p₁ q k) =
      jensenFunctional f (reducedMinPoints p₁ x₁ q (k + 1)) (reducedMinWeights p₁ q (k + 1)) := by
  have hqk' : ∀ i : Fin (reducedMinDim p₁ q k), 0 < reducedMinSlice p₁ q k i := hqk_pos
  have hbary : (∑ r, reducedMinWeights p₁ q (k + 1) r • reducedMinPoints p₁ x₁ q (k + 1) r) =
      ∑ i, reducedMinWeights p₁ q k i • reducedMinPoints p₁ x₁ q k i := by
    rw [sum_univ_reducedMin (fun r ↦
        reducedMinWeights p₁ q (k + 1) r • reducedMinPoints p₁ x₁ q (k + 1) r),
      reducedMinWeights_succ_last, reducedMinPoints_succ_last]
    simp only [reducedMinWeights_succ_castSucc, reducedMinPoints_succ_castSucc, reducedMinRatio_def]
    rw [sum_orderEmbOfFin _ (fun i ↦
        (reducedMinWeights p₁ q k i -
          minRatio (reducedMinWeights p₁ q k) (reducedMinSlice p₁ q k) *
            reducedMinSlice p₁ q k i) • reducedMinPoints p₁ x₁ q k i),
      sum_nonMinSupport_sub_smul hqk']
    simp only [Finset.smul_sum, sub_smul, Finset.sum_sub_distrib, mul_smul]
    abel
  have hstep := reducedMin_step_val_eq f x₁ hqk_pos
  rw [jensenFunctional_def, jensenFunctional_def (x := reducedMinPoints p₁ x₁ q (k + 1)), hbary]
  linarith

/-- Exact $N$-step telescoping residual identity:
$$J_{n_1}(f, \mathbf{x}_1, \mathbf{p}_1) -
  \sum_{k=0}^{N-1} m_k J_{n_k}(f, \mathbf{x}_k, \mathbf{q}_k) =
  J_{n_N}(f, \mathbf{x}_N, \mathbf{p}_N).$$ -/
theorem jensenFunctional_sub_sum_reducedMinRatio_eq {n₁ N : ℕ} (f : E → ℝ) {p₁ : Fin n₁ → ℝ}
    (x₁ : Fin n₁ → E) {q : ℕ → ℕ → ℝ}
    (hq_pos : ∀ k < N, ∀ i : Fin (reducedMinDim p₁ q k), 0 < q k i.val) :
    jensenFunctional f x₁ p₁ -
        ∑ k ∈ Finset.range N, reducedMinRatio p₁ q k *
          jensenFunctional f (reducedMinPoints p₁ x₁ q k) (reducedMinSlice p₁ q k) =
      jensenFunctional f (reducedMinPoints p₁ x₁ q N) (reducedMinWeights p₁ q N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← sub_sub,
      ih (fun k hk ↦ hq_pos k (Nat.lt_succ_of_lt hk)),
      jensenFunctional_reducedMin_step f x₁ (hq_pos N (Nat.lt_succ_self N))]

/-- Multi-step dimension-reducing lower bound on a convex set $C$ in a real vector space:
for a convex function $f$ on $C$, initial points $x_{i, 1} \in C$, nonnegative normalized weights
$p_{i, 1}$, and strictly positive normalized slice weights $q_{i, k}$ for $k < N$,
$$0 \le J_{n_1}(f, \mathbf{x}_1, \mathbf{p}_1) -
  \sum_{k=0}^{N-1} m_k J_{n_k}(f, \mathbf{x}_k, \mathbf{q}_k)$$
and $n_{k+1} \le n_k$ for all $k < N$. -/
theorem sub_sum_reducedMinRatio_mul_jensenFunctional_nonneg {C : Set E} {f : E → ℝ} {n₁ N : ℕ}
    {p₁ : Fin n₁ → ℝ} {x₁ : Fin n₁ → E} {q : ℕ → ℕ → ℝ}
    (hf : ConvexOn ℝ C f) (hx₁ : ∀ i, x₁ i ∈ C)
    (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i : Fin n₁, p₁ i = 1)
    (hq_pos : ∀ k < N, ∀ i : Fin (reducedMinDim p₁ q k), 0 < q k i.val)
    (hq_sum : ∀ k < N, ∑ i : Fin (reducedMinDim p₁ q k), q k i.val = 1) :
    0 ≤ jensenFunctional f x₁ p₁ -
        ∑ k ∈ Finset.range N, reducedMinRatio p₁ q k *
          jensenFunctional f (reducedMinPoints p₁ x₁ q k) (reducedMinSlice p₁ q k) ∧
      ∀ k < N, reducedMinDim p₁ q (k + 1) ≤ reducedMinDim p₁ q k := by
  refine ⟨?_, fun k _ ↦ reducedMinDim_succ_le q hp₁_sum k⟩
  rw [jensenFunctional_sub_sum_reducedMinRatio_eq f x₁ hq_pos]
  exact jensenFunctional_nonneg hf
    (reducedMinWeights_nonneg hp₁ hp₁_sum hq_pos hq_sum le_rfl)
    (reducedMinWeights_sum hp₁ hp₁_sum hq_pos hq_sum le_rfl)
    (reducedMinPoints_mem hf.1 hx₁ hq_pos hq_sum N le_rfl)

/-- Multi-step dimension-reducing lower bound specialized to a convex function $f$ on a closed real
interval $[a, b]$. -/
theorem sub_sum_reducedMinRatio_mul_jensenFunctional_nonneg_Icc {a b : ℝ} {f : ℝ → ℝ} {n₁ N : ℕ}
    {p₁ x₁ : Fin n₁ → ℝ} {q : ℕ → ℕ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hx₁ : ∀ i, x₁ i ∈ Set.Icc a b)
    (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i : Fin n₁, p₁ i = 1)
    (hq_pos : ∀ k < N, ∀ i : Fin (reducedMinDim p₁ q k), 0 < q k i.val)
    (hq_sum : ∀ k < N, ∑ i : Fin (reducedMinDim p₁ q k), q k i.val = 1) :
    0 ≤ jensenFunctional f x₁ p₁ -
        ∑ k ∈ Finset.range N, reducedMinRatio p₁ q k *
          jensenFunctional f (reducedMinPoints p₁ x₁ q k) (reducedMinSlice p₁ q k) ∧
      ∀ k < N, reducedMinDim p₁ q (k + 1) ≤ reducedMinDim p₁ q k :=
  sub_sum_reducedMinRatio_mul_jensenFunctional_nonneg hf hx₁ hp₁ hp₁_sum hq_pos hq_sum

end ReducedMinAPI

/-! ### Partial-Replacement Minimum-Ratio Recursion ($1 \le r_k \le s_k$) -/

/-- Dimension and weight state $\langle n_k, \mathbf{p}_k \rangle$ for the partial-replacement
minimum-ratio recursion, replacing the $s_k$ eliminated minimum-ratio terms at step $k$ with
$r_k$ copies ($1 \le r_k \le s_k$) of weight $m_k / r_k$ via `Fin.append`. -/
noncomputable def partialMinState {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ)
    (r : ℕ → ℕ) : ℕ → Σ nk : ℕ, Fin nk → ℝ
  | 0 => ⟨n₁, p₁⟩
  | k + 1 =>
    let st := partialMinState p₁ q r k
    let nk := st.1
    let pk := st.2
    let qk : Fin nk → ℝ := fun i ↦ q k i.val
    let mk := minRatio pk qk
    let S := nonMinSupport pk qk
    let emb := S.orderEmbOfFin rfl
    ⟨S.card + r k,
      Fin.append (fun j ↦ pk (emb j) - mk * qk (emb j))
        (fun _ : Fin (r k) ↦ mk / (r k : ℝ))⟩

/-- Dimension $n_k$ at step $k$ of the partial-replacement minimum-ratio recursion. -/
noncomputable def partialMinDim {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) (r : ℕ → ℕ)
    (k : ℕ) : ℕ :=
  (partialMinState p₁ q r k).1

/-- Weight tuple $\mathbf{p}_k : \mathrm{Fin}\,n_k \to \mathbb{R}$ at step $k$ of the
partial-replacement minimum-ratio recursion. -/
noncomputable def partialMinWeights {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) (r : ℕ → ℕ)
    (k : ℕ) : Fin (partialMinDim p₁ q r k) → ℝ :=
  (partialMinState p₁ q r k).2

/-- Step-$k$ reference weight slice $\mathbf{q}_k : \mathrm{Fin}\,n_k \to \mathbb{R}$ in the
partial-replacement minimum-ratio recursion. -/
def partialMinSlice {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) (r : ℕ → ℕ) (k : ℕ) :
    Fin (partialMinDim p₁ q r k) → ℝ :=
  fun i ↦ q k i.val

/-- Minimum coordinatewise ratio $m_k$ at step $k$ of the partial-replacement recursion. -/
noncomputable def partialMinRatio {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) (r : ℕ → ℕ)
    (k : ℕ) : ℝ :=
  minRatio (partialMinWeights p₁ q r k) (partialMinSlice p₁ q r k)

/-- Point tuple $\mathbf{x}_k : \mathrm{Fin}\,n_k \to E$ at step $k$ of the partial-replacement
minimum-ratio recursion, appending $r_k$ copies of the $\mathbf{q}_k$-barycenter to the surviving
points. -/
noncomputable def partialMinPoints {E : Type*} [AddCommGroup E] [Module ℝ E] {n₁ : ℕ}
    (p₁ : Fin n₁ → ℝ) (x₁ : Fin n₁ → E) (q : ℕ → ℕ → ℝ) (r : ℕ → ℕ) :
    (k : ℕ) → Fin (partialMinDim p₁ q r k) → E
  | 0 => x₁
  | k + 1 =>
    let pk := partialMinWeights p₁ q r k
    let xk := partialMinPoints p₁ x₁ q r k
    let qk := partialMinSlice p₁ q r k
    let S := nonMinSupport pk qk
    let emb := S.orderEmbOfFin rfl
    Fin.append (fun j ↦ xk (emb j)) (fun _ : Fin (r k) ↦ ∑ i, qk i • xk i)

section PartialMinAPI

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

lemma partialMinDim_def {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) (r : ℕ → ℕ) (k : ℕ) :
    partialMinDim p₁ q r k = (partialMinState p₁ q r k).1 :=
  rfl

@[simp, grind =]
lemma partialMinDim_zero {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) (r : ℕ → ℕ) :
    partialMinDim p₁ q r 0 = n₁ :=
  rfl

@[simp, grind =]
lemma partialMinDim_succ {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) (r : ℕ → ℕ) (k : ℕ) :
    partialMinDim p₁ q r (k + 1) =
      (nonMinSupport (partialMinWeights p₁ q r k) (partialMinSlice p₁ q r k)).card + r k :=
  rfl

lemma partialMinWeights_def {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) (r : ℕ → ℕ) (k : ℕ) :
    partialMinWeights p₁ q r k = (partialMinState p₁ q r k).2 :=
  rfl

@[simp, grind =]
lemma partialMinWeights_zero {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) (r : ℕ → ℕ) :
    partialMinWeights p₁ q r 0 = p₁ :=
  rfl

@[simp]
lemma partialMinWeights_succ {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) (r : ℕ → ℕ) (k : ℕ) :
    partialMinWeights p₁ q r (k + 1) =
      Fin.append
        (fun j ↦
          let emb := (nonMinSupport (partialMinWeights p₁ q r k)
            (partialMinSlice p₁ q r k)).orderEmbOfFin rfl
          partialMinWeights p₁ q r k (emb j) -
            partialMinRatio p₁ q r k * partialMinSlice p₁ q r k (emb j))
        (fun _ : Fin (r k) ↦ partialMinRatio p₁ q r k / (r k : ℝ)) :=
  rfl

@[simp]
lemma partialMinWeights_succ_castAdd {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) (r : ℕ → ℕ)
    (k : ℕ) (j : Fin (nonMinSupport (partialMinWeights p₁ q r k) (partialMinSlice p₁ q r k)).card) :
    partialMinWeights p₁ q r (k + 1) (Fin.castAdd (r k) j) =
      let emb := (nonMinSupport (partialMinWeights p₁ q r k)
        (partialMinSlice p₁ q r k)).orderEmbOfFin rfl
      partialMinWeights p₁ q r k (emb j) -
        partialMinRatio p₁ q r k * partialMinSlice p₁ q r k (emb j) := by
  rw [partialMinWeights_succ]
  exact Fin.append_left _ _ j

@[simp]
lemma partialMinWeights_succ_natAdd {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) (r : ℕ → ℕ)
    (k : ℕ) (t : Fin (r k)) :
    partialMinWeights p₁ q r (k + 1)
        (Fin.natAdd
          (nonMinSupport (partialMinWeights p₁ q r k) (partialMinSlice p₁ q r k)).card t) =
      partialMinRatio p₁ q r k / (r k : ℝ) := by
  rw [partialMinWeights_succ]
  exact Fin.append_right _ _ t

lemma partialMinSlice_def {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) (r : ℕ → ℕ) (k : ℕ) :
    partialMinSlice p₁ q r k = fun i ↦ q k i.val :=
  rfl

@[simp, grind =]
lemma partialMinSlice_apply {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) (r : ℕ → ℕ) (k : ℕ)
    (i : Fin (partialMinDim p₁ q r k)) :
    partialMinSlice p₁ q r k i = q k i.val :=
  rfl

lemma partialMinRatio_def {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) (r : ℕ → ℕ) (k : ℕ) :
    partialMinRatio p₁ q r k =
      minRatio (partialMinWeights p₁ q r k) (partialMinSlice p₁ q r k) :=
  rfl

@[simp, grind =]
lemma partialMinPoints_zero {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (x₁ : Fin n₁ → E) (q : ℕ → ℕ → ℝ)
    (r : ℕ → ℕ) :
    partialMinPoints p₁ x₁ q r 0 = x₁ :=
  rfl

@[simp]
lemma partialMinPoints_succ {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (x₁ : Fin n₁ → E) (q : ℕ → ℕ → ℝ)
    (r : ℕ → ℕ) (k : ℕ) :
    partialMinPoints p₁ x₁ q r (k + 1) =
      Fin.append
        (fun j ↦
          let emb := (nonMinSupport (partialMinWeights p₁ q r k)
            (partialMinSlice p₁ q r k)).orderEmbOfFin rfl
          partialMinPoints p₁ x₁ q r k (emb j))
        (fun _ : Fin (r k) ↦ ∑ i, partialMinSlice p₁ q r k i • partialMinPoints p₁ x₁ q r k i) :=
  rfl

@[simp]
lemma partialMinPoints_succ_castAdd {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (x₁ : Fin n₁ → E)
    (q : ℕ → ℕ → ℝ) (r : ℕ → ℕ) (k : ℕ)
    (j : Fin (nonMinSupport (partialMinWeights p₁ q r k) (partialMinSlice p₁ q r k)).card) :
    partialMinPoints p₁ x₁ q r (k + 1) (Fin.castAdd (r k) j) =
      partialMinPoints p₁ x₁ q r k
        ((nonMinSupport (partialMinWeights p₁ q r k)
          (partialMinSlice p₁ q r k)).orderEmbOfFin rfl j) :=
  Fin.append_left _ _ j

@[simp]
lemma partialMinPoints_succ_natAdd {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (x₁ : Fin n₁ → E)
    (q : ℕ → ℕ → ℝ) (r : ℕ → ℕ) (k : ℕ) (t : Fin (r k)) :
    partialMinPoints p₁ x₁ q r (k + 1)
        (Fin.natAdd
          (nonMinSupport (partialMinWeights p₁ q r k) (partialMinSlice p₁ q r k)).card t) =
      ∑ i, partialMinSlice p₁ q r k i • partialMinPoints p₁ x₁ q r k i :=
  Fin.append_right _ _ t

/-- Strict positivity $1 \le n_k$ of all dimensions in the partial-replacement recursion for
$k \le N$ whenever $1 \le r_m$ for $m < N$. -/
lemma one_le_partialMinDim {n₁ N : ℕ} {p₁ : Fin n₁ → ℝ} (q : ℕ → ℕ → ℝ) {r : ℕ → ℕ}
    (hp₁_sum : ∑ i : Fin n₁, p₁ i = 1) (hr_pos : ∀ k < N, 1 ≤ r k) :
    ∀ k ≤ N, 1 ≤ partialMinDim p₁ q r k := by
  intro k hk
  cases k with
  | zero => exact pos_of_sum_eq_one hp₁_sum
  | succ k =>
    rw [partialMinDim_succ]
    have h1 := hr_pos k (Nat.lt_of_succ_le hk)
    omega

/-- Monotone dimension reduction $n_{k+1} \le n_k$ whenever $r_k \le s_k$. -/
lemma partialMinDim_succ_le {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) (r : ℕ → ℕ) {k : ℕ}
    (hr_le : r k ≤ (Finset.univ.filter (fun i ↦
      partialMinWeights p₁ q r k i / partialMinSlice p₁ q r k i =
        partialMinRatio p₁ q r k)).card) :
    partialMinDim p₁ q r (k + 1) ≤ partialMinDim p₁ q r k := by
  rw [partialMinDim_succ]
  let pk := partialMinWeights p₁ q r k
  let qk := partialMinSlice p₁ q r k
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (p := fun i : Fin (partialMinDim p₁ q r k) ↦ pk i / qk i = minRatio pk qk)
  simp only [Finset.card_univ, Fintype.card_fin] at hpart
  have hnon : nonMinSupport pk qk =
      Finset.univ.filter (fun i ↦ ¬(pk i / qk i = minRatio pk qk)) := rfl
  rw [← hnon] at hpart
  change (nonMinSupport pk qk).card + r k ≤ partialMinDim p₁ q r k
  change r k ≤ (Finset.univ.filter (fun i ↦ pk i / qk i = minRatio pk qk)).card at hr_le
  omega

private lemma sum_univ_add_partialMin {M : Type*} [AddCommMonoid M] {n₁ : ℕ}
    {p₁ : Fin n₁ → ℝ} {q : ℕ → ℕ → ℝ} {r : ℕ → ℕ} {k : ℕ}
    (f : Fin (partialMinDim p₁ q r (k + 1)) → M) :
    ∑ i : Fin (partialMinDim p₁ q r (k + 1)), f i =
      (∑ j : Fin (nonMinSupport (partialMinWeights p₁ q r k) (partialMinSlice p₁ q r k)).card,
        f (Fin.castAdd (r k) j)) +
      ∑ t : Fin (r k), f (Fin.natAdd
        (nonMinSupport (partialMinWeights p₁ q r k) (partialMinSlice p₁ q r k)).card t) :=
  Fin.sum_univ_add f

/-- Nonnegativity and normalization $\sum_i p_{i, k} = 1$ across all steps $k \le N$ of the
partial-replacement recursion. -/
lemma partialMinWeights_nonneg_and_sum {n₁ N : ℕ} {p₁ : Fin n₁ → ℝ} {q : ℕ → ℕ → ℝ} {r : ℕ → ℕ}
    (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i, p₁ i = 1)
    (hq_pos : ∀ k < N, ∀ i : Fin (partialMinDim p₁ q r k), 0 < q k i.val)
    (hq_sum : ∀ k < N, ∑ i : Fin (partialMinDim p₁ q r k), q k i.val = 1)
    (hr_pos : ∀ k < N, 1 ≤ r k) :
    ∀ k ≤ N,
      (∀ i, 0 ≤ partialMinWeights p₁ q r k i) ∧ ∑ i, partialMinWeights p₁ q r k i = 1 := by
  intro k hk
  induction k with
  | zero => exact ⟨hp₁, hp₁_sum⟩
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hk
    obtain ⟨hpk_nonneg, hpk_sum⟩ := ih hkN.le
    have hqk_pos : ∀ i : Fin (partialMinDim p₁ q r k), 0 < partialMinSlice p₁ q r k i :=
      hq_pos k hkN
    have hrk_pos : (0 : ℝ) < r k := Nat.cast_pos.mpr (hr_pos k hkN)
    refine ⟨?_, ?_⟩
    · intro idx
      rcases Nat.lt_or_ge idx.val (nonMinSupport (partialMinWeights p₁ q r k)
          (partialMinSlice p₁ q r k)).card with hlt | hge
      · let j : Fin (nonMinSupport (partialMinWeights p₁ q r k)
            (partialMinSlice p₁ q r k)).card := ⟨idx.val, hlt⟩
        have hcast : idx = Fin.castAdd (r k) j := by apply Fin.ext; rfl
        have hle : 0 ≤ partialMinWeights p₁ q r (k + 1) (Fin.castAdd (r k) j) := by
          rw [partialMinWeights_succ_castAdd p₁ q r k j, partialMinRatio_def]
          exact sub_minRatio_mul_nonneg (hqk_pos _)
        exact hcast ▸ hle
      · have hidx_lt : idx.val < (nonMinSupport (partialMinWeights p₁ q r k)
            (partialMinSlice p₁ q r k)).card + r k := idx.isLt
        let t : Fin (r k) := ⟨idx.val - (nonMinSupport (partialMinWeights p₁ q r k)
          (partialMinSlice p₁ q r k)).card, by omega⟩
        have hcast : idx = Fin.natAdd (nonMinSupport (partialMinWeights p₁ q r k)
            (partialMinSlice p₁ q r k)).card t := by
          apply Fin.ext; simp [t, hge]
        have hle : 0 ≤ partialMinWeights p₁ q r (k + 1) (Fin.natAdd (nonMinSupport
            (partialMinWeights p₁ q r k) (partialMinSlice p₁ q r k)).card t) := by
          rw [partialMinWeights_succ_natAdd p₁ q r k t, partialMinRatio_def]
          exact div_nonneg (minRatio_nonneg hpk_nonneg hqk_pos) hrk_pos.le
        exact hcast ▸ hle
    · rw [sum_univ_add_partialMin]
      have hl : (∑ j : Fin (nonMinSupport (partialMinWeights p₁ q r k)
            (partialMinSlice p₁ q r k)).card,
          partialMinWeights p₁ q r (k + 1) (Fin.castAdd (r k) j)) =
          ∑ i ∈ nonMinSupport (partialMinWeights p₁ q r k) (partialMinSlice p₁ q r k),
            (partialMinWeights p₁ q r k i -
              minRatio (partialMinWeights p₁ q r k) (partialMinSlice p₁ q r k) *
                partialMinSlice p₁ q r k i) := by
        rw [← sum_orderEmbOfFin (nonMinSupport (partialMinWeights p₁ q r k)
          (partialMinSlice p₁ q r k)) (fun i ↦ partialMinWeights p₁ q r k i -
            minRatio (partialMinWeights p₁ q r k) (partialMinSlice p₁ q r k) *
              partialMinSlice p₁ q r k i)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [partialMinWeights_succ_castAdd, partialMinRatio_def]
      have hr_sum : (∑ t : Fin (r k),
          partialMinWeights p₁ q r (k + 1) (Fin.natAdd
            (nonMinSupport (partialMinWeights p₁ q r k) (partialMinSlice p₁ q r k)).card t)) =
          minRatio (partialMinWeights p₁ q r k) (partialMinSlice p₁ q r k) := by
        have hconst : ∀ t : Fin (r k),
            partialMinWeights p₁ q r (k + 1) (Fin.natAdd
              (nonMinSupport (partialMinWeights p₁ q r k) (partialMinSlice p₁ q r k)).card t) =
              minRatio (partialMinWeights p₁ q r k) (partialMinSlice p₁ q r k) / (r k : ℝ) := by
          intro t
          rw [partialMinWeights_succ_natAdd, partialMinRatio_def]
        simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ _ hrk_pos.ne']
      rw [hl, hr_sum, sum_nonMinSupport_sub hqk_pos, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hpk_sum, show (∑ i, partialMinSlice p₁ q r k i) = 1 from hq_sum k hkN, mul_one]
      ring

/-- Convex-set closure of `partialMinPoints` for all $k \le N$. -/
lemma partialMinPoints_mem {C : Set E} {n₁ N : ℕ} {p₁ : Fin n₁ → ℝ} {x₁ : Fin n₁ → E}
    {q : ℕ → ℕ → ℝ} {r : ℕ → ℕ} (hC : Convex ℝ C) (hx₁ : ∀ i, x₁ i ∈ C)
    (hq_pos : ∀ k < N, ∀ i : Fin (partialMinDim p₁ q r k), 0 < q k i.val)
    (hq_sum : ∀ k < N, ∑ i : Fin (partialMinDim p₁ q r k), q k i.val = 1) :
    ∀ k ≤ N, ∀ i, partialMinPoints p₁ x₁ q r k i ∈ C := by
  intro k hk
  induction k with
  | zero => exact hx₁
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hk
    have hxk := ih hkN.le
    intro idx
    rcases Nat.lt_or_ge idx.val (nonMinSupport (partialMinWeights p₁ q r k)
        (partialMinSlice p₁ q r k)).card with hlt | hge
    · let j : Fin (nonMinSupport (partialMinWeights p₁ q r k)
          (partialMinSlice p₁ q r k)).card := ⟨idx.val, hlt⟩
      have hcast : idx = Fin.castAdd (r k) j := by apply Fin.ext; rfl
      have hmem : partialMinPoints p₁ x₁ q r (k + 1) (Fin.castAdd (r k) j) ∈ C := by
        rw [partialMinPoints_succ_castAdd p₁ x₁ q r k j]
        exact hxk _
      exact hcast ▸ hmem
    · have hidx_lt : idx.val < (nonMinSupport (partialMinWeights p₁ q r k)
          (partialMinSlice p₁ q r k)).card + r k := idx.isLt
      let t : Fin (r k) := ⟨idx.val - (nonMinSupport (partialMinWeights p₁ q r k)
        (partialMinSlice p₁ q r k)).card, by omega⟩
      have hcast : idx = Fin.natAdd (nonMinSupport (partialMinWeights p₁ q r k)
          (partialMinSlice p₁ q r k)).card t := by
        apply Fin.ext; simp [t, hge]
      have hmem : partialMinPoints p₁ x₁ q r (k + 1) (Fin.natAdd (nonMinSupport
          (partialMinWeights p₁ q r k) (partialMinSlice p₁ q r k)).card t) ∈ C := by
        rw [partialMinPoints_succ_natAdd p₁ x₁ q r k t]
        exact barycenter_mem hC (fun i ↦ (hq_pos k hkN i).le) (hq_sum k hkN) hxk
      exact hcast ▸ hmem

/-- Exact $N$-step telescoping identity for the partial-replacement recursion. -/
theorem jensenFunctional_sub_sum_partialMinRatio_eq {n₁ N : ℕ} (f : E → ℝ) {p₁ : Fin n₁ → ℝ}
    (x₁ : Fin n₁ → E) {q : ℕ → ℕ → ℝ} {r : ℕ → ℕ}
    (hq_pos : ∀ k < N, ∀ i : Fin (partialMinDim p₁ q r k), 0 < q k i.val)
    (hr_pos : ∀ k < N, 1 ≤ r k) :
    jensenFunctional f x₁ p₁ -
        ∑ k ∈ Finset.range N, partialMinRatio p₁ q r k *
          jensenFunctional f (partialMinPoints p₁ x₁ q r k) (partialMinSlice p₁ q r k) =
      jensenFunctional f (partialMinPoints p₁ x₁ q r N) (partialMinWeights p₁ q r N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← sub_sub,
      ih (fun k hk ↦ hq_pos k (Nat.lt_succ_of_lt hk))
         (fun k hk ↦ hr_pos k (Nat.lt_succ_of_lt hk))]
    have hqN_pos : ∀ i : Fin (partialMinDim p₁ q r N), 0 < partialMinSlice p₁ q r N i :=
      hq_pos N (Nat.lt_succ_self N)
    have hrN_pos : (0 : ℝ) < r N := Nat.cast_pos.mpr (hr_pos N (Nat.lt_succ_self N))
    let pN := partialMinWeights p₁ q r N
    let xN := partialMinPoints p₁ x₁ q r N
    let qN := partialMinSlice p₁ q r N
    let SN := nonMinSupport pN qN
    have hbary_left : (∑ j : Fin SN.card,
          partialMinWeights p₁ q r (N + 1) (Fin.castAdd (r N) j) •
            partialMinPoints p₁ x₁ q r (N + 1) (Fin.castAdd (r N) j)) =
        ∑ i ∈ SN, (pN i - minRatio pN qN * qN i) • xN i := by
      rw [← sum_orderEmbOfFin SN]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [partialMinWeights_succ_castAdd, partialMinPoints_succ_castAdd, partialMinRatio_def]
    have hbary_right : (∑ t : Fin (r N),
          partialMinWeights p₁ q r (N + 1) (Fin.natAdd SN.card t) •
            partialMinPoints p₁ x₁ q r (N + 1) (Fin.natAdd SN.card t)) =
        minRatio pN qN • ∑ i, qN i • xN i := by
      have hterm : ∀ t : Fin (r N),
          partialMinWeights p₁ q r (N + 1) (Fin.natAdd SN.card t) •
            partialMinPoints p₁ x₁ q r (N + 1) (Fin.natAdd SN.card t) =
            (minRatio pN qN / (r N : ℝ)) • ∑ i, qN i • xN i := by
        intro t
        rw [partialMinWeights_succ_natAdd, partialMinPoints_succ_natAdd, partialMinRatio_def]
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ hrN_pos.ne']
    have hbary : (∑ idx, partialMinWeights p₁ q r (N + 1) idx •
          partialMinPoints p₁ x₁ q r (N + 1) idx) = ∑ i, pN i • xN i := by
      rw [sum_univ_add_partialMin, hbary_left, hbary_right, sum_nonMinSupport_sub_smul hqN_pos]
      simp only [Finset.smul_sum, sub_smul, Finset.sum_sub_distrib, mul_smul]
      abel
    have hval_left : (∑ j : Fin SN.card,
          partialMinWeights p₁ q r (N + 1) (Fin.castAdd (r N) j) *
            f (partialMinPoints p₁ x₁ q r (N + 1) (Fin.castAdd (r N) j))) =
        ∑ i ∈ SN, (pN i - minRatio pN qN * qN i) * f (xN i) := by
      rw [← sum_orderEmbOfFin SN]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [partialMinWeights_succ_castAdd, partialMinPoints_succ_castAdd, partialMinRatio_def]
    have hval_right : (∑ t : Fin (r N),
          partialMinWeights p₁ q r (N + 1) (Fin.natAdd SN.card t) *
            f (partialMinPoints p₁ x₁ q r (N + 1) (Fin.natAdd SN.card t))) =
        minRatio pN qN * f (∑ i, qN i • xN i) := by
      have hterm : ∀ t : Fin (r N),
          partialMinWeights p₁ q r (N + 1) (Fin.natAdd SN.card t) *
            f (partialMinPoints p₁ x₁ q r (N + 1) (Fin.natAdd SN.card t)) =
            (minRatio pN qN / (r N : ℝ)) * f (∑ i, qN i • xN i) := by
        intro t
        rw [partialMinWeights_succ_natAdd, partialMinPoints_succ_natAdd, partialMinRatio_def]
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, mul_div_cancel₀ _ hrN_pos.ne']
    have hval : (∑ idx, partialMinWeights p₁ q r (N + 1) idx *
          f (partialMinPoints p₁ x₁ q r (N + 1) idx)) =
        (∑ i, (pN i - minRatio pN qN * qN i) * f (xN i)) +
          minRatio pN qN * f (∑ i, qN i • xN i) := by
      rw [sum_univ_add_partialMin, hval_left, hval_right, sum_nonMinSupport_sub_mul hqN_pos]
    exact jensenFunctional_sub_mul_eq f xN pN qN
      (partialMinPoints p₁ x₁ q r (N + 1)) (partialMinWeights p₁ q r (N + 1))
      (minRatio pN qN) hbary hval

/-- Unifying multi-step partial-replacement lower bound ($1 \le r_k \le s_k$):
when at step $k < N$ the $s_k$ minimum-ratio terms are replaced by $r_k$ copies of the barycenter
with $1 \le r_k \le s_k$, dimensions satisfy $1 \le n_k$ and $n_{k+1} \le n_k$, and
$$0 \le J_{n_1}(f, \mathbf{x}_1, \mathbf{p}_1) -
  \sum_{k=0}^{N-1} m_k J_{n_k}(f, \mathbf{x}_k, \mathbf{q}_k).$$ -/
theorem sub_sum_partialMinRatio_mul_jensenFunctional_nonneg {C : Set E} {f : E → ℝ} {n₁ N : ℕ}
    {p₁ : Fin n₁ → ℝ} {x₁ : Fin n₁ → E} {q : ℕ → ℕ → ℝ} {r : ℕ → ℕ}
    (hf : ConvexOn ℝ C f) (hx₁ : ∀ i, x₁ i ∈ C)
    (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₁_sum : ∑ i : Fin n₁, p₁ i = 1)
    (hq_pos : ∀ k < N, ∀ i : Fin (partialMinDim p₁ q r k), 0 < q k i.val)
    (hq_sum : ∀ k < N, ∑ i : Fin (partialMinDim p₁ q r k), q k i.val = 1)
    (hr : ∀ k < N, 1 ≤ r k ∧ r k ≤ (Finset.univ.filter (fun i ↦
      partialMinWeights p₁ q r k i / partialMinSlice p₁ q r k i =
        partialMinRatio p₁ q r k)).card) :
    (∀ k ≤ N, 1 ≤ partialMinDim p₁ q r k) ∧
      (∀ k < N, partialMinDim p₁ q r (k + 1) ≤ partialMinDim p₁ q r k) ∧
      0 ≤ jensenFunctional f x₁ p₁ -
        ∑ k ∈ Finset.range N, partialMinRatio p₁ q r k *
          jensenFunctional f (partialMinPoints p₁ x₁ q r k) (partialMinSlice p₁ q r k) := by
  have hr_pos : ∀ k < N, 1 ≤ r k := fun k hk ↦ (hr k hk).1
  refine ⟨one_le_partialMinDim q hp₁_sum hr_pos,
    fun k hk ↦ partialMinDim_succ_le p₁ q r (hr k hk).2, ?_⟩
  rw [jensenFunctional_sub_sum_partialMinRatio_eq f x₁ hq_pos hr_pos]
  obtain ⟨hpN_nonneg, hpN_sum⟩ :=
    partialMinWeights_nonneg_and_sum hp₁ hp₁_sum hq_pos hq_sum hr_pos N le_rfl
  exact jensenFunctional_nonneg hf hpN_nonneg hpN_sum
    (partialMinPoints_mem hf.1 hx₁ hq_pos hq_sum N le_rfl)

/-- Single-copy specialization ($r_k = 1$): `partialMinState` agrees identically with
`reducedMinState` at every step $k$. -/
theorem partialMinState_eq_reducedMinState_of_one {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ)
    (k : ℕ) :
    partialMinState p₁ q (fun _ ↦ 1) k = reducedMinState p₁ q k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (let st := partialMinState p₁ q (fun _ ↦ 1) k
      let nk := st.1
      let pk := st.2
      let qk : Fin nk → ℝ := fun i ↦ q k i.val
      let mk := minRatio pk qk
      let S := nonMinSupport pk qk
      let emb := S.orderEmbOfFin rfl
      (⟨S.card + 1, Fin.append (fun j ↦ pk (emb j) - mk * qk (emb j))
        (fun _ : Fin 1 ↦ mk / (1 : ℕ))⟩ : Σ m : ℕ, Fin m → ℝ)) =
      (let st := reducedMinState p₁ q k
      let nk := st.1
      let pk := st.2
      let qk : Fin nk → ℝ := fun i ↦ q k i.val
      let mk := minRatio pk qk
      let S := nonMinSupport pk qk
      let emb := S.orderEmbOfFin rfl
      ⟨S.card + 1, Fin.lastCases mk (fun r ↦ pk (emb r) - mk * qk (emb r))⟩)
    rw [ih]
    dsimp only
    congr 1
    ext idx
    refine Fin.lastCases ?_ (fun j ↦ ?_) idx
    · change Fin.append _ _ (Fin.natAdd _ (0 : Fin 1)) = _
      rw [Fin.append_right, Fin.lastCases_last, Nat.cast_one, div_one]
    · change Fin.append _ _ (Fin.castAdd 1 j) = _
      rw [Fin.append_left, Fin.lastCases_castSucc]

/-- Single-copy dimension coincidence ($r_k = 1$): `partialMinDim` equals `reducedMinDim`. -/
lemma partialMinDim_eq_reducedMinDim_of_one {n₁ : ℕ} (p₁ : Fin n₁ → ℝ) (q : ℕ → ℕ → ℝ) (k : ℕ) :
    partialMinDim p₁ q (fun _ ↦ 1) k = reducedMinDim p₁ q k :=
  congrArg Sigma.fst (partialMinState_eq_reducedMinState_of_one p₁ q k)

/-- Full-multiplicity specialization ($r_k = s_k$): when every step replaces all $s_k$ eliminated
minimum-ratio terms, the dimension remains constant at $n_1$ across all steps $k \le N$. -/
theorem partialMinDim_eq_init_of_max_mult {n₁ N : ℕ} {p₁ : Fin n₁ → ℝ} {q : ℕ → ℕ → ℝ}
    {r : ℕ → ℕ}
    (hr_eq : ∀ k < N, r k = (Finset.univ.filter (fun i ↦
      partialMinWeights p₁ q r k i / partialMinSlice p₁ q r k i =
        partialMinRatio p₁ q r k)).card) :
    ∀ k ≤ N, partialMinDim p₁ q r k = n₁ := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hk
    rw [partialMinDim_succ, hr_eq k hkN]
    let pk := partialMinWeights p₁ q r k
    let qk := partialMinSlice p₁ q r k
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i : Fin (partialMinDim p₁ q r k) ↦ pk i / qk i = minRatio pk qk)
    simp only [Finset.card_univ, Fintype.card_fin] at hpart
    have hnon : nonMinSupport pk qk =
        Finset.univ.filter (fun i ↦ ¬(pk i / qk i = minRatio pk qk)) := rfl
    rw [← hnon] at hpart
    have hstep : (nonMinSupport pk qk).card +
        (Finset.univ.filter (fun i ↦ pk i / qk i = partialMinRatio p₁ q r k)).card =
          partialMinDim p₁ q r k := by
      change (nonMinSupport pk qk).card +
          (Finset.univ.filter (fun i ↦ pk i / qk i = minRatio pk qk)).card =
            partialMinDim p₁ q r k
      omega
    exact hstep.trans (ih hkN.le)

end PartialMinAPI

end Papers.arxiv_2405_15680
