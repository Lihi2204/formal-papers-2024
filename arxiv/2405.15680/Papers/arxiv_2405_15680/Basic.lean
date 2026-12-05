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

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized Jensen Functional, Extremal Weight Ratios, and Single-Step Bounds

This module formalizes under standard Lean axioms the foundational definitions and introductory
single-step inequalities from Section 1 of Shoshana Abramovich, *"More on Jensen functional and
convexity"* (`arXiv:2405.15680v1`):

* the normalized Jensen functional $J_n(f, \mathbf{x}, \mathbf{p})$ on a real vector space and its
  convexity, invariance, and telescoping properties;
* the extremal coordinatewise weight ratios $m = \min_i (p_i / q_i)$ (`minRatio`) and
  $M = \max_i (p_i / q_i)$ (`maxRatio`), together with order, scaling, and residual-weight APIs;
* Dragomir's two-sided comparison bounds between $J_n(f, \mathbf{x}, \mathbf{p})$ and
  $J_n(f, \mathbf{x}, \mathbf{q})$;
* the Sayyari–Dehghanian–Barsam bounds comparing $J_n(f, \mathbf{x}, \alpha)$ against
  $J_n(f, \mathbf{x}, \beta) + J_n(f, \mathbf{x}, \gamma)$ and the midpoint-weight functional
  $J_n(f, \mathbf{x}, (\beta + \gamma)/2)$;
* the repaired Pham–Doan–Duong modified-weight refinement in terms of `residualSupport` and
  `auxiliaryFunctional`, accompanied by a concrete counterexample for the unscaled index set, as
  well as a joint intended-domain non-vacuity benchmark on $[0, 6]$.

## Main declarations

* `Papers.«arxiv-2405.15680».jensenFunctional`: normalized Jensen functional
  $J_n(f, \mathbf{x}, \mathbf{p}) = \sum_{i=1}^n p_i f(x_i) - f(\sum_{i=1}^n p_i x_i)$.
* `Papers.«arxiv-2405.15680».univ_nonempty_of_sum_eq_one`,
  `Papers.«arxiv-2405.15680».pos_of_sum_eq_one`,
  `Papers.«arxiv-2405.15680».barycenter_mem`: simplex nonemptiness and barycenter closure helpers.
* `Papers.«arxiv-2405.15680».minRatio`, `Papers.«arxiv-2405.15680».maxRatio`: extremal weight
  ratios $\min_i (p_i / q_i)$ and $\max_i (p_i / q_i)$.
* `Papers.«arxiv-2405.15680».dragomir_jensen_bounds`,
  `Papers.«arxiv-2405.15680».dragomir_jensen_bounds_of_nonneg`: Dragomir's lower and upper bounds
  on the normalized Jensen functional.
* `Papers.«arxiv-2405.15680».jensenFunctional_bounds_add_weights`,
  `Papers.«arxiv-2405.15680».jensenFunctional_bounds_add_weights_Icc`:
  Sayyari–Dehghanian–Barsam bounds with respect to summed weights $\beta + \gamma$.
* `Papers.«arxiv-2405.15680».auxiliaryFunctional`,
  `Papers.«arxiv-2405.15680».residualSupport`,
  `Papers.«arxiv-2405.15680».minModifiedWeight`,
  `Papers.«arxiv-2405.15680».maxModifiedWeight`,
  `Papers.«arxiv-2405.15680».jensenFunctional_bounds_modifiedWeights`: repaired
  Pham–Doan–Duong modified-weight refinement.
* `Papers.«arxiv-2405.15680».unscaledDiffSupport`,
  `Papers.«arxiv-2405.15680».counterexample_theorem5_unscaledDiffSupport`: counterexample showing
  that the unscaled support $\{i : \alpha_i - \beta_i \neq 0\}$ violates the upper bound.
* `Papers.«arxiv-2405.15680».nonvacuity_benchmark_quad_Icc`: joint 3-point benchmark on $[0, 6]$
  witnessing strict positivity and strict separation across all bounds.

## Source correspondence

* Normalized Jensen functional (`main.tex` lines 66–71) ↔ `jensenFunctional`.
* Extremal weight ratios (`main.tex` lines 94–97) ↔ `minRatio`, `maxRatio`.
* Theorem 1 (`\label{Th1}`, `main.tex` lines 75–98) ↔ `dragomir_jensen_bounds` (and
  `dragomir_jensen_bounds_of_nonneg`, `minRatio_mul_jensenFunctional_le`,
  `jensenFunctional_le_maxRatio_mul`).
* Theorem 4 (`\label{Th4}`, `main.tex` lines 231–246) ↔ `jensenFunctional_bounds_add_weights_Icc`
  (and general convex-set form `jensenFunctional_bounds_add_weights`).
* Theorem 5 (`\label{Th5}`, `main.tex` lines 248–267) ↔ `jensenFunctional_bounds_modifiedWeights`
  (and `jensenFunctional_bounds_modifiedWeights_of_nonneg`).
-/

public section

namespace Papers.arxiv_2405_15680

/-! ### Simplex Helpers and Normalized Jensen Functional -/

/-- If a tuple of real weights on `Fin n` sums to `1`, the dimension `n` is strictly positive. -/
lemma pos_of_sum_eq_one {n : ℕ} {w : Fin n → ℝ} (hw : ∑ i : Fin n, w i = 1) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hw
  · exact hn

/-- If a tuple of real weights on `Fin n` sums to `1`, then `Finset.univ : Finset (Fin n)` is
nonempty. -/
lemma univ_nonempty_of_sum_eq_one {n : ℕ} {w : Fin n → ℝ}
    (hw : ∑ i : Fin n, w i = 1) : (Finset.univ : Finset (Fin n)).Nonempty :=
  ⟨⟨0, pos_of_sum_eq_one hw⟩, Finset.mem_univ _⟩

/-- The barycenter $\sum_{i=1}^n p_i x_i$ of points in a convex set $C$ with nonnegative weights
summing to $1$ belongs to $C$. -/
lemma barycenter_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E} {n : ℕ}
    {x : Fin n → E} {p : Fin n → ℝ} (hC : Convex ℝ C) (hp : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i, p i = 1) (hx : ∀ i, x i ∈ C) :
    (∑ i : Fin n, p i • x i) ∈ C :=
  hC.sum_mem (fun i _ ↦ hp i) hp_sum (fun i _ ↦ hx i)

/-- The normalized Jensen functional
$$J_n(f, \mathbf{x}, \mathbf{p}) = \sum_{i=1}^n p_i f(x_i) - f\!\left(\sum_{i=1}^n p_i x_i\right)$$
associated with a function $f : E \to \mathbb{R}$, a tuple of points $x : \mathrm{Fin}\,n \to E$,
and scalar weights $p : \mathrm{Fin}\,n \to \mathbb{R}$. -/
def jensenFunctional {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (f : E → ℝ) (x : Fin n → E) (p : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, p i * f (x i)) - f (∑ i : Fin n, p i • x i)

section JensenFunctionalAPI

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

lemma jensenFunctional_def {n : ℕ} (f : E → ℝ) (x : Fin n → E) (p : Fin n → ℝ) :
    jensenFunctional f x p =
      (∑ i : Fin n, p i * f (x i)) - f (∑ i : Fin n, p i • x i) := by
  rfl

lemma jensenFunctional_real_eq {n : ℕ} (f : ℝ → ℝ) (x p : Fin n → ℝ) :
    jensenFunctional f x p =
      (∑ i : Fin n, p i * f (x i)) - f (∑ i : Fin n, p i * x i) := by
  simp only [jensenFunctional, smul_eq_mul]

@[simp]
lemma jensenFunctional_zero_dim (f : E → ℝ) (x : Fin 0 → E) (p : Fin 0 → ℝ) :
    jensenFunctional f x p = -f 0 := by
  simp [jensenFunctional]

lemma jensenFunctional_const {n : ℕ} (c : ℝ) (x : Fin n → E) {p : Fin n → ℝ}
    (hp_sum : ∑ i : Fin n, p i = 1) :
    jensenFunctional (fun _ ↦ c) x p = 0 := by
  rw [jensenFunctional, ← Finset.sum_mul, hp_sum, one_mul, sub_self]

lemma jensenFunctional_eq_zero_of_const_points {n : ℕ} (f : E → ℝ) {x : Fin n → E}
    {p : Fin n → ℝ} (c : E) (hx : ∀ i, x i = c) (hp_sum : ∑ i : Fin n, p i = 1) :
    jensenFunctional f x p = 0 := by
  have h1 : (∑ i : Fin n, p i * f (x i)) = f c := by
    simp_rw [hx, ← Finset.sum_mul, hp_sum, one_mul]
  have h2 : (∑ i : Fin n, p i • x i) = c := by
    simp_rw [hx, ← Finset.sum_smul, hp_sum, one_smul]
  rw [jensenFunctional, h1, h2, sub_self]

lemma jensenFunctional_add_fun {n : ℕ} (f g : E → ℝ) (x : Fin n → E) (p : Fin n → ℝ) :
    jensenFunctional (fun v ↦ f v + g v) x p =
      jensenFunctional f x p + jensenFunctional g x p := by
  simp only [jensenFunctional, mul_add, Finset.sum_add_distrib]
  ring

lemma jensenFunctional_smul_fun {n : ℕ} (c : ℝ) (f : E → ℝ) (x : Fin n → E) (p : Fin n → ℝ) :
    jensenFunctional (fun v ↦ c * f v) x p = c * jensenFunctional f x p := by
  simp only [jensenFunctional]
  have hsum : (∑ i : Fin n, p i * (c * f (x i))) = c * ∑ i : Fin n, p i * f (x i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum]
  ring

lemma jensenFunctional_reindex {m n : ℕ} (e : Fin m ≃ Fin n) (f : E → ℝ)
    (x : Fin n → E) (p : Fin n → ℝ) :
    jensenFunctional f (x ∘ e) (p ∘ e) = jensenFunctional f x p := by
  simp only [jensenFunctional, Function.comp_apply]
  rw [Equiv.sum_comp e (fun i ↦ p i * f (x i)), Equiv.sum_comp e (fun i ↦ p i • x i)]

/-- Algebraic telescoping identity expressing $J_n(f, \mathbf{x}, \mathbf{p}) -
c J_n(f, \mathbf{x}, \mathbf{q})$ as a single Jensen functional $J_m(f, \mathbf{x}', \mathbf{p}')$
whenever $(\mathbf{x}', \mathbf{p}')$ has the same barycenter as $(\mathbf{x}, \mathbf{p})$ and
the corresponding residual linear combination of function values. -/
lemma jensenFunctional_sub_mul_eq {n m : ℕ} (f : E → ℝ) (x : Fin n → E) (p q : Fin n → ℝ)
    (x' : Fin m → E) (p' : Fin m → ℝ) (c : ℝ)
    (hbary : (∑ j : Fin m, p' j • x' j) = ∑ i : Fin n, p i • x i)
    (hval : (∑ j : Fin m, p' j * f (x' j)) =
      (∑ i : Fin n, (p i - c * q i) * f (x i)) + c * f (∑ i : Fin n, q i • x i)) :
    jensenFunctional f x p - c * jensenFunctional f x q = jensenFunctional f x' p' := by
  have hlin : (∑ i : Fin n, (p i - c * q i) * f (x i)) =
      (∑ i : Fin n, p i * f (x i)) - c * ∑ i : Fin n, q i * f (x i) := by
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  rw [jensenFunctional, jensenFunctional, jensenFunctional, hbary, hval, hlin]
  ring

/-- Jensen's inequality in functional form: if $f$ is convex on $C$, the points $x_i$ lie in $C$,
and the weights $p_i$ are nonnegative and sum to $1$, then $0 \le J_n(f, \mathbf{x}, \mathbf{p})$.
-/
lemma jensenFunctional_nonneg {C : Set E} {n : ℕ} {f : E → ℝ} {x : Fin n → E} {p : Fin n → ℝ}
    (hf : ConvexOn ℝ C f) (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin n, p i = 1)
    (hx : ∀ i, x i ∈ C) :
    0 ≤ jensenFunctional f x p := by
  have hle := hf.map_sum_le (t := Finset.univ) (fun i _ ↦ hp i) hp_sum (fun i _ ↦ hx i)
  simp only [smul_eq_mul] at hle
  rw [jensenFunctional]
  linarith

/-- Strict positivity of the normalized Jensen functional for a strictly convex function with
strictly positive weights summing to $1$ at non-constant points. -/
lemma jensenFunctional_pos_of_strictConvexOn {C : Set E} {n : ℕ} {f : E → ℝ}
    {x : Fin n → E} {p : Fin n → ℝ} (hf : StrictConvexOn ℝ C f) (hp : ∀ i, 0 < p i)
    (hp_sum : ∑ i : Fin n, p i = 1) (hx : ∀ i, x i ∈ C) (hne : ∃ i j : Fin n, x i ≠ x j) :
    0 < jensenFunctional f x p := by
  obtain ⟨i, j, hij⟩ := hne
  have hlt := hf.map_sum_lt (t := Finset.univ) (fun k _ ↦ hp k) hp_sum (fun k _ ↦ hx k)
    ⟨i, Finset.mem_univ i, j, Finset.mem_univ j, hij⟩
  simp only [smul_eq_mul] at hlt
  rw [jensenFunctional]
  linarith

end JensenFunctionalAPI

/-! ### Extremal Coordinatewise Weight Ratios `minRatio` and `maxRatio` -/

/-- Minimum coordinatewise ratio $\min_{1 \le i \le n} (p_i / q_i)$ of two weight tuples
$p, q : \mathrm{Fin}\,n \to \mathbb{R}$, defaulting to $0$ when $n = 0$. -/
noncomputable def minRatio {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.inf' h (fun i ↦ p i / q i)
  else 0

/-- Maximum coordinatewise ratio $\max_{1 \le i \le n} (p_i / q_i)$ of two weight tuples
$p, q : \mathrm{Fin}\,n \to \mathbb{R}$, defaulting to $0$ when $n = 0$. -/
noncomputable def maxRatio {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h (fun i ↦ p i / q i)
  else 0

section RatioAPI

lemma minRatio_def {n : ℕ} (p q : Fin n → ℝ) :
    minRatio p q =
      if h : (Finset.univ : Finset (Fin n)).Nonempty then
        Finset.univ.inf' h (fun i ↦ p i / q i)
      else 0 := by rfl

lemma maxRatio_def {n : ℕ} (p q : Fin n → ℝ) :
    maxRatio p q =
      if h : (Finset.univ : Finset (Fin n)).Nonempty then
        Finset.univ.sup' h (fun i ↦ p i / q i)
      else 0 := by rfl

@[simp]
lemma minRatio_zero_dim (p q : Fin 0 → ℝ) : minRatio p q = 0 := by simp [minRatio]

@[simp]
lemma maxRatio_zero_dim (p q : Fin 0 → ℝ) : maxRatio p q = 0 := by simp [maxRatio]

lemma minRatio_eq_inf' {n : ℕ} (p q : Fin n → ℝ)
    (h : (Finset.univ : Finset (Fin n)).Nonempty) :
    minRatio p q = Finset.univ.inf' h (fun i ↦ p i / q i) := by
  unfold minRatio; split_ifs; rfl

lemma maxRatio_eq_sup' {n : ℕ} (p q : Fin n → ℝ)
    (h : (Finset.univ : Finset (Fin n)).Nonempty) :
    maxRatio p q = Finset.univ.sup' h (fun i ↦ p i / q i) := by
  unfold maxRatio; split_ifs; rfl

lemma minRatio_le_div {n : ℕ} (p q : Fin n → ℝ) (i : Fin n) :
    minRatio p q ≤ p i / q i := by
  rw [minRatio_eq_inf' p q ⟨i, Finset.mem_univ i⟩]
  exact Finset.inf'_le (fun j ↦ p j / q j) (Finset.mem_univ i)

lemma div_le_maxRatio {n : ℕ} (p q : Fin n → ℝ) (i : Fin n) :
    p i / q i ≤ maxRatio p q := by
  rw [maxRatio_eq_sup' p q ⟨i, Finset.mem_univ i⟩]
  exact Finset.le_sup' (fun j ↦ p j / q j) (Finset.mem_univ i)

lemma le_minRatio_iff {n : ℕ} {p q : Fin n → ℝ} {c : ℝ}
    (h : (Finset.univ : Finset (Fin n)).Nonempty) :
    c ≤ minRatio p q ↔ ∀ i : Fin n, c ≤ p i / q i := by
  rw [minRatio_eq_inf' p q h, Finset.le_inf'_iff]; simp

lemma maxRatio_le_iff {n : ℕ} {p q : Fin n → ℝ} {c : ℝ}
    (h : (Finset.univ : Finset (Fin n)).Nonempty) :
    maxRatio p q ≤ c ↔ ∀ i : Fin n, p i / q i ≤ c := by
  rw [maxRatio_eq_sup' p q h, Finset.sup'_le_iff]; simp

lemma minRatio_le_maxRatio {n : ℕ} (p q : Fin n → ℝ) :
    minRatio p q ≤ maxRatio p q := by
  by_cases h : (Finset.univ : Finset (Fin n)).Nonempty
  · exact (minRatio_le_div p q h.choose).trans (div_le_maxRatio p q h.choose)
  · simp [minRatio, maxRatio, h]

lemma exists_eq_minRatio_of_nonempty {n : ℕ} (p q : Fin n → ℝ)
    (h : (Finset.univ : Finset (Fin n)).Nonempty) :
    ∃ i : Fin n, p i / q i = minRatio p q := by
  rw [minRatio_eq_inf' p q h]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' h (fun j ↦ p j / q j)
  exact ⟨i, hi.symm⟩

lemma exists_eq_maxRatio_of_nonempty {n : ℕ} (p q : Fin n → ℝ)
    (h : (Finset.univ : Finset (Fin n)).Nonempty) :
    ∃ i : Fin n, p i / q i = maxRatio p q := by
  rw [maxRatio_eq_sup' p q h]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' h (fun j ↦ p j / q j)
  exact ⟨i, hi.symm⟩

lemma exists_eq_minRatio {n : ℕ} (p q : Fin n → ℝ) (hn : 0 < n) :
    ∃ i : Fin n, p i / q i = minRatio p q :=
  exists_eq_minRatio_of_nonempty p q ⟨⟨0, hn⟩, Finset.mem_univ _⟩

lemma exists_eq_maxRatio {n : ℕ} (p q : Fin n → ℝ) (hn : 0 < n) :
    ∃ i : Fin n, p i / q i = maxRatio p q :=
  exists_eq_maxRatio_of_nonempty p q ⟨⟨0, hn⟩, Finset.mem_univ _⟩

lemma sub_minRatio_mul_nonneg {n : ℕ} {p q : Fin n → ℝ} {i : Fin n} (hq : 0 < q i) :
    0 ≤ p i - minRatio p q * q i := by
  linarith [(le_div_iff₀ hq).mp (minRatio_le_div p q i)]

lemma maxRatio_mul_sub_nonneg {n : ℕ} {p q : Fin n → ℝ} {i : Fin n} (hq : 0 < q i) :
    0 ≤ maxRatio p q * q i - p i := by
  linarith [(div_le_iff₀ hq).mp (div_le_maxRatio p q i)]

lemma sub_minRatio_mul_eq_zero_iff {n : ℕ} {p q : Fin n → ℝ} {i : Fin n} (hq : 0 < q i) :
    p i - minRatio p q * q i = 0 ↔ p i / q i = minRatio p q := by
  rw [sub_eq_zero, div_eq_iff hq.ne']

lemma sub_maxRatio_mul_eq_zero_iff {n : ℕ} {p q : Fin n → ℝ} {i : Fin n} (hq : 0 < q i) :
    p i - maxRatio p q * q i = 0 ↔ p i / q i = maxRatio p q := by
  rw [sub_eq_zero, div_eq_iff hq.ne']

lemma minRatio_nonneg {n : ℕ} {p q : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) : 0 ≤ minRatio p q := by
  by_cases h : (Finset.univ : Finset (Fin n)).Nonempty
  · exact (le_minRatio_iff h).mpr fun i ↦ div_nonneg (hp i) (hq i).le
  · simp [minRatio, h]

lemma minRatio_pos {n : ℕ} {p q : Fin n → ℝ}
    (hn : 0 < n) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) : 0 < minRatio p q := by
  obtain ⟨i, hi⟩ := exists_eq_minRatio p q hn
  exact hi ▸ div_pos (hp i) (hq i)

lemma minRatio_le_one {n : ℕ} {p q : Fin n → ℝ}
    (hq : ∀ i, 0 < q i) (hp_sum : ∑ i : Fin n, p i = 1) (hq_sum : ∑ i : Fin n, q i = 1) :
    minRatio p q ≤ 1 := by
  have hle : ∑ i : Fin n, minRatio p q * q i ≤ ∑ i : Fin n, p i :=
    Finset.sum_le_sum fun i _ ↦ by linarith [sub_minRatio_mul_nonneg (p := p) (hq i)]
  rwa [← Finset.mul_sum, hq_sum, mul_one, hp_sum] at hle

lemma one_le_maxRatio {n : ℕ} {p q : Fin n → ℝ}
    (hq : ∀ i, 0 < q i) (hp_sum : ∑ i : Fin n, p i = 1) (hq_sum : ∑ i : Fin n, q i = 1) :
    1 ≤ maxRatio p q := by
  have hle : ∑ i : Fin n, p i ≤ ∑ i : Fin n, maxRatio p q * q i :=
    Finset.sum_le_sum fun i _ ↦ by linarith [maxRatio_mul_sub_nonneg (p := p) (hq i)]
  rwa [← Finset.mul_sum, hq_sum, mul_one, hp_sum] at hle

lemma maxRatio_pos {n : ℕ} {p q : Fin n → ℝ}
    (hq : ∀ i, 0 < q i) (hp_sum : ∑ i : Fin n, p i = 1) (hq_sum : ∑ i : Fin n, q i = 1) :
    0 < maxRatio p q :=
  zero_lt_one.trans_le (one_le_maxRatio hq hp_sum hq_sum)

lemma minRatio_smul_left {n : ℕ} (p q : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    minRatio (fun i ↦ c * p i) q = c * minRatio p q := by
  by_cases h : (Finset.univ : Finset (Fin n)).Nonempty
  · rw [minRatio_eq_inf' _ _ h, minRatio_eq_inf' _ _ h]
    have hmono : Monotone (fun t : ℝ ↦ c * t) := fun a b hab ↦ mul_le_mul_of_nonneg_left hab hc
    rw [Finset.apply_inf'_eq_inf'_comp h (fun t : ℝ ↦ c * t) hmono.map_inf]
    exact (Finset.inf'_congr h rfl fun i _ ↦ by simp [Function.comp_apply, mul_div_assoc]).symm
  · simp [minRatio, h]

lemma maxRatio_smul_left {n : ℕ} (p q : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    maxRatio (fun i ↦ c * p i) q = c * maxRatio p q := by
  by_cases h : (Finset.univ : Finset (Fin n)).Nonempty
  · rw [maxRatio_eq_sup' _ _ h, maxRatio_eq_sup' _ _ h]
    have hmono : Monotone (fun t : ℝ ↦ c * t) := fun a b hab ↦ mul_le_mul_of_nonneg_left hab hc
    rw [Finset.apply_sup'_eq_sup'_comp h (fun t : ℝ ↦ c * t) hmono.map_sup]
    exact (Finset.sup'_congr h rfl fun i _ ↦ by simp [Function.comp_apply, mul_div_assoc]).symm
  · simp [maxRatio, h]

lemma minRatio_smul_right {n : ℕ} (p q : Fin n → ℝ) {c : ℝ} (hc : 0 < c) :
    minRatio p (fun i ↦ c * q i) = c⁻¹ * minRatio p q := by
  have heq : minRatio p (fun i ↦ c * q i) = minRatio (fun i ↦ c⁻¹ * p i) q := by
    unfold minRatio; split_ifs with h
    · refine Finset.inf'_congr h rfl fun i _ ↦ ?_
      dsimp only; rw [mul_div_assoc, inv_mul_eq_div, div_div, mul_comm c (q i)]
    · rfl
  rw [heq, minRatio_smul_left p q (inv_nonneg.mpr hc.le)]

lemma maxRatio_smul_right {n : ℕ} (p q : Fin n → ℝ) {c : ℝ} (hc : 0 < c) :
    maxRatio p (fun i ↦ c * q i) = c⁻¹ * maxRatio p q := by
  have heq : maxRatio p (fun i ↦ c * q i) = maxRatio (fun i ↦ c⁻¹ * p i) q := by
    unfold maxRatio; split_ifs with h
    · refine Finset.sup'_congr h rfl fun i _ ↦ ?_
      dsimp only; rw [mul_div_assoc, inv_mul_eq_div, div_div, mul_comm c (q i)]
    · rfl
  rw [heq, maxRatio_smul_left p q (inv_nonneg.mpr hc.le)]

lemma minRatio_uniform_right {n : ℕ} (p : Fin n → ℝ)
    (h : (Finset.univ : Finset (Fin n)).Nonempty) :
    minRatio p (fun _ ↦ 1 / (n : ℝ)) = (n : ℝ) * Finset.univ.inf' h p := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr h.choose.pos
  have hmono : Monotone (fun t : ℝ ↦ (n : ℝ) * t) :=
    fun a b hab ↦ mul_le_mul_of_nonneg_left hab hn.le
  rw [minRatio_eq_inf' _ _ h,
    Finset.apply_inf'_eq_inf'_comp h (fun t : ℝ ↦ (n : ℝ) * t) hmono.map_inf]
  refine Finset.inf'_congr h rfl fun i _ ↦ ?_
  simp only [Function.comp_apply, one_div, div_inv_eq_mul, mul_comm]

lemma maxRatio_uniform_right {n : ℕ} (p : Fin n → ℝ)
    (h : (Finset.univ : Finset (Fin n)).Nonempty) :
    maxRatio p (fun _ ↦ 1 / (n : ℝ)) = (n : ℝ) * Finset.univ.sup' h p := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr h.choose.pos
  have hmono : Monotone (fun t : ℝ ↦ (n : ℝ) * t) :=
    fun a b hab ↦ mul_le_mul_of_nonneg_left hab hn.le
  rw [maxRatio_eq_sup' _ _ h,
    Finset.apply_sup'_eq_sup'_comp h (fun t : ℝ ↦ (n : ℝ) * t) hmono.map_sup]
  refine Finset.sup'_congr h rfl fun i _ ↦ ?_
  simp only [Function.comp_apply, one_div, div_inv_eq_mul, mul_comm]

end RatioAPI

/-! ### Dragomir's Two-Sided Bounds on the Normalized Jensen Functional -/

section DragomirBounds

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Dragomir's lower bound for nonnegative weights $p$: if $f$ is convex on $C$, $x_i \in C$,
$p_i \ge 0$, $q_i > 0$, and $\sum_i p_i = \sum_i q_i = 1$, then
$\min_i (p_i / q_i) J_n(f, \mathbf{x}, \mathbf{q}) \le J_n(f, \mathbf{x}, \mathbf{p})$. -/
theorem minRatio_mul_jensenFunctional_le {C : Set E} {f : E → ℝ} {n : ℕ}
    {x : Fin n → E} {p q : Fin n → ℝ} (hf : ConvexOn ℝ C f) (hx : ∀ i, x i ∈ C)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hp_sum : ∑ i : Fin n, p i = 1) (hq_sum : ∑ i : Fin n, q i = 1) :
    minRatio p q * jensenFunctional f x q ≤ jensenFunctional f x p := by
  let m := minRatio p q
  let bar_q := ∑ j : Fin n, q j • x j
  have hm : 0 ≤ m := minRatio_nonneg hp hq
  have hbar_q : bar_q ∈ C := barycenter_mem hf.1 (fun i ↦ (hq i).le) hq_sum hx
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ p i - m * q i :=
    fun i _ ↦ sub_minRatio_mul_nonneg (hq i)
  have hw_sum : m + ∑ i : Fin n, (p i - m * q i) = 1 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum, hq_sum, mul_one]
    ring
  have hbary : m • bar_q + ∑ i : Fin n, (p i - m * q i) • x i = ∑ i : Fin n, p i • x i := by
    simp only [bar_q, Finset.smul_sum, sub_smul, Finset.sum_sub_distrib, mul_smul]
    abel
  have hjensen := hf.map_add_sum_le hw_nonneg hw_sum (fun i _ ↦ hx i) hm hbar_q
  rw [hbary] at hjensen
  simp only [smul_eq_mul, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc] at hjensen
  have hjensen' : f (∑ i : Fin n, p i • x i) ≤
      m * f bar_q + ((∑ i : Fin n, p i * f (x i)) - m * ∑ i : Fin n, q i * f (x i)) := by
    simpa only [Finset.mul_sum, mul_assoc] using hjensen
  rw [jensenFunctional, jensenFunctional]
  linarith

/-- Dragomir's upper bound for nonnegative weights $p$: if $f$ is convex on $C$, $x_i \in C$,
$p_i \ge 0$, $q_i > 0$, and $\sum_i p_i = \sum_i q_i = 1$, then
$J_n(f, \mathbf{x}, \mathbf{p}) \le \max_i (p_i / q_i) J_n(f, \mathbf{x}, \mathbf{q})$. -/
theorem jensenFunctional_le_maxRatio_mul {C : Set E} {f : E → ℝ} {n : ℕ}
    {x : Fin n → E} {p q : Fin n → ℝ} (hf : ConvexOn ℝ C f) (hx : ∀ i, x i ∈ C)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hp_sum : ∑ i : Fin n, p i = 1) (hq_sum : ∑ i : Fin n, q i = 1) :
    jensenFunctional f x p ≤ maxRatio p q * jensenFunctional f x q := by
  let M := maxRatio p q
  let bar_p := ∑ j : Fin n, p j • x j
  have hM_pos : 0 < M := maxRatio_pos hq hp_sum hq_sum
  have hM_ne : M ≠ 0 := hM_pos.ne'
  have hMinv_nonneg : 0 ≤ M⁻¹ := inv_nonneg.mpr hM_pos.le
  have hbar_p : bar_p ∈ C := barycenter_mem hf.1 hp hp_sum hx
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ q i - M⁻¹ * p i := by
    intro i _
    have hsub := maxRatio_mul_sub_nonneg (p := p) (hq i)
    have hmul := mul_nonneg hMinv_nonneg hsub
    have heq : M⁻¹ * (M * q i - p i) = q i - M⁻¹ * p i := by
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hM_ne, one_mul]
    rwa [heq] at hmul
  have hw_sum : M⁻¹ + ∑ i : Fin n, (q i - M⁻¹ * p i) = 1 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hq_sum, hp_sum, mul_one]
    ring
  have hbary : M⁻¹ • bar_p + ∑ i : Fin n, (q i - M⁻¹ * p i) • x i = ∑ i : Fin n, q i • x i := by
    simp only [bar_p, Finset.smul_sum, sub_smul, Finset.sum_sub_distrib, mul_smul]
    abel
  have hjensen := hf.map_add_sum_le hw_nonneg hw_sum (fun i _ ↦ hx i) hMinv_nonneg hbar_p
  rw [hbary] at hjensen
  simp only [smul_eq_mul, sub_mul, Finset.sum_sub_distrib] at hjensen
  have hlin : (∑ i : Fin n, M⁻¹ * p i * f (x i)) = M⁻¹ * ∑ i : Fin n, p i * f (x i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
  rw [hlin] at hjensen
  have hinv_le : M⁻¹ * jensenFunctional f x p ≤ jensenFunctional f x q := by
    rw [jensenFunctional, jensenFunctional]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hinv_le hM_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hM_ne, one_mul] at hmul

/-- Combined Dragomir bounds on the normalized Jensen functional for nonnegative weights $p$ and
strictly positive weights $q$ summing to $1$. -/
theorem dragomir_jensen_bounds_of_nonneg {C : Set E} {f : E → ℝ} {n : ℕ}
    {x : Fin n → E} {p q : Fin n → ℝ} (hf : ConvexOn ℝ C f) (hx : ∀ i, x i ∈ C)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hp_sum : ∑ i : Fin n, p i = 1) (hq_sum : ∑ i : Fin n, q i = 1) :
    minRatio p q * jensenFunctional f x q ≤ jensenFunctional f x p ∧
      jensenFunctional f x p ≤ maxRatio p q * jensenFunctional f x q :=
  ⟨minRatio_mul_jensenFunctional_le hf hx hp hq hp_sum hq_sum,
    jensenFunctional_le_maxRatio_mul hf hx hp hq hp_sum hq_sum⟩

/-- Dragomir's two-sided comparison theorem for the normalized Jensen functional of a convex
function $f$ on a convex subset $C$ of a real vector space, for strictly positive weight tuples
$p, q$ summing to $1$. -/
theorem dragomir_jensen_bounds {C : Set E} {f : E → ℝ} {n : ℕ}
    {x : Fin n → E} {p q : Fin n → ℝ} (hf : ConvexOn ℝ C f) (hx : ∀ i, x i ∈ C)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hp_sum : ∑ i : Fin n, p i = 1) (hq_sum : ∑ i : Fin n, q i = 1) :
    minRatio p q * jensenFunctional f x q ≤ jensenFunctional f x p ∧
      jensenFunctional f x p ≤ maxRatio p q * jensenFunctional f x q :=
  dragomir_jensen_bounds_of_nonneg hf hx (fun i ↦ (hp i).le) hq hp_sum hq_sum

end DragomirBounds

/-! ### Sayyari–Dehghanian–Barsam Bounds for Summed Weight Tuples -/

section AddWeightsBounds

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Midpoint-weight superadditivity of the normalized Jensen functional: for a convex function $f$
on $C$ and two nonnegative weight tuples $\beta, \gamma$ summing to $1$,
$J_n(f, \mathbf{x}, \beta) + J_n(f, \mathbf{x}, \gamma) \le
2 J_n(f, \mathbf{x}, (\beta + \gamma)/2)$. -/
lemma jensenFunctional_add_le_two_mul_midpoint {C : Set E} {f : E → ℝ} {n : ℕ}
    {x : Fin n → E} {β γ : Fin n → ℝ} (hf : ConvexOn ℝ C f) (hx : ∀ i, x i ∈ C)
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_sum : ∑ i : Fin n, β i = 1)
    (hγ_nonneg : ∀ i, 0 ≤ γ i) (hγ_sum : ∑ i : Fin n, γ i = 1) :
    jensenFunctional f x β + jensenFunctional f x γ ≤
      2 * jensenFunctional f x (fun i ↦ (β i + γ i) / 2) := by
  let bar_β := ∑ i : Fin n, β i • x i
  let bar_γ := ∑ i : Fin n, γ i • x i
  have hbar_β : bar_β ∈ C := barycenter_mem hf.1 hβ_nonneg hβ_sum hx
  have hbar_γ : bar_γ ∈ C := barycenter_mem hf.1 hγ_nonneg hγ_sum hx
  have hmid_pt : (∑ i : Fin n, ((β i + γ i) / 2) • x i) =
      (1 / 2 : ℝ) • bar_β + (1 / 2 : ℝ) • bar_γ := by
    have hrew : ∀ i : Fin n, ((β i + γ i) / 2) • x i =
        (1 / 2 : ℝ) • (β i • x i) + (1 / 2 : ℝ) • (γ i • x i) := by
      intro i
      have hsc : (β i + γ i) / 2 = (1 / 2 : ℝ) * β i + (1 / 2 : ℝ) * γ i := by ring
      rw [hsc, add_smul, mul_smul, mul_smul]
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.smul_sum]
    rfl
  have hconv := hf.2 hbar_β hbar_γ (by positivity : (0 : ℝ) ≤ 1 / 2)
    (by positivity : (0 : ℝ) ≤ 1 / 2) (by ring : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hconv
  rw [← hmid_pt] at hconv
  have hlin : 2 * (∑ i : Fin n, ((β i + γ i) / 2) * f (x i)) =
      (∑ i : Fin n, β i * f (x i)) + ∑ i : Fin n, γ i * f (x i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [jensenFunctional, jensenFunctional, jensenFunctional]
  linarith

/-- Two-sided Sayyari–Dehghanian–Barsam bounds on a general convex set $C$ in a real vector space:
for nonnegative normalized weights $\alpha, \beta, \gamma$ with $\beta_i + \gamma_i > 0$,
$\min_i \frac{\alpha_i}{\beta_i + \gamma_i} (J_n(f, \mathbf{x}, \beta) +
J_n(f, \mathbf{x}, \gamma)) \le J_n(f, \mathbf{x}, \alpha) \le
2 \max_i \frac{\alpha_i}{\beta_i + \gamma_i} J_n(f, \mathbf{x}, (\beta + \gamma)/2)$. -/
theorem jensenFunctional_bounds_add_weights {C : Set E} {f : E → ℝ} {n : ℕ}
    {x : Fin n → E} {α β γ : Fin n → ℝ} (hf : ConvexOn ℝ C f) (hx : ∀ i, x i ∈ C)
    (hα_nonneg : ∀ i, 0 ≤ α i) (hα_sum : ∑ i : Fin n, α i = 1)
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_sum : ∑ i : Fin n, β i = 1)
    (hγ_nonneg : ∀ i, 0 ≤ γ i) (hγ_sum : ∑ i : Fin n, γ i = 1)
    (hβγ_pos : ∀ i, 0 < β i + γ i) :
    minRatio α (β + γ) * (jensenFunctional f x β + jensenFunctional f x γ) ≤
        jensenFunctional f x α ∧
      jensenFunctional f x α ≤
        2 * maxRatio α (β + γ) * jensenFunctional f x (fun i ↦ (β i + γ i) / 2) := by
  let μ : Fin n → ℝ := fun i ↦ (β i + γ i) / 2
  have hμ_pos : ∀ i, 0 < μ i := fun i ↦ half_pos (hβγ_pos i)
  have hμ_sum : ∑ i : Fin n, μ i = 1 := by
    have hrew : (∑ i : Fin n, (β i + γ i) / 2) =
        (1 / 2 : ℝ) * ((∑ i : Fin n, β i) + ∑ i : Fin n, γ i) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    change (∑ i : Fin n, (β i + γ i) / 2) = 1
    rw [hrew, hβ_sum, hγ_sum]
    ring
  have hμ_eq : μ = fun i ↦ (1 / 2 : ℝ) * (β + γ) i := by
    ext i
    simp only [μ, Pi.add_apply]
    ring
  have hmin_μ : minRatio α μ = 2 * minRatio α (β + γ) := by
    rw [hμ_eq, minRatio_smul_right α (β + γ) (by positivity : (0 : ℝ) < 1 / 2)]
    ring
  have hmax_μ : maxRatio α μ = 2 * maxRatio α (β + γ) := by
    rw [hμ_eq, maxRatio_smul_right α (β + γ) (by positivity : (0 : ℝ) < 1 / 2)]
    ring
  obtain ⟨hlow, hhigh⟩ := dragomir_jensen_bounds_of_nonneg hf hx hα_nonneg hμ_pos hα_sum hμ_sum
  have hmid := jensenFunctional_add_le_two_mul_midpoint hf hx hβ_nonneg hβ_sum hγ_nonneg hγ_sum
  have hm_nonneg : 0 ≤ minRatio α (β + γ) :=
    minRatio_nonneg hα_nonneg (fun i ↦ by simpa only [Pi.add_apply] using hβγ_pos i)
  refine ⟨?_, ?_⟩
  · calc
      minRatio α (β + γ) * (jensenFunctional f x β + jensenFunctional f x γ)
        ≤ minRatio α (β + γ) * (2 * jensenFunctional f x μ) :=
          mul_le_mul_of_nonneg_left hmid hm_nonneg
      _ = minRatio α μ * jensenFunctional f x μ := by rw [hmin_μ]; ring
      _ ≤ jensenFunctional f x α := hlow
  · rw [hmax_μ] at hhigh
    exact hhigh

/-- Sayyari–Dehghanian–Barsam bounds specialized to a convex function $f$ on a closed real interval
$[a, b]$ with points $x_i \in [a, b]$. -/
theorem jensenFunctional_bounds_add_weights_Icc {a b : ℝ} {f : ℝ → ℝ} {n : ℕ}
    {x α β γ : Fin n → ℝ} (hf : ConvexOn ℝ (Set.Icc a b) f) (hx : ∀ i, x i ∈ Set.Icc a b)
    (hα_nonneg : ∀ i, 0 ≤ α i) (hα_sum : ∑ i : Fin n, α i = 1)
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_sum : ∑ i : Fin n, β i = 1)
    (hγ_nonneg : ∀ i, 0 ≤ γ i) (hγ_sum : ∑ i : Fin n, γ i = 1)
    (hβγ_pos : ∀ i, 0 < β i + γ i) :
    minRatio α (β + γ) * (jensenFunctional f x β + jensenFunctional f x γ) ≤
        jensenFunctional f x α ∧
      jensenFunctional f x α ≤
        2 * maxRatio α (β + γ) * jensenFunctional f x (fun i ↦ (β i + γ i) / 2) :=
  jensenFunctional_bounds_add_weights hf hx hα_nonneg hα_sum hβ_nonneg hβ_sum hγ_nonneg hγ_sum
    hβγ_pos

end AddWeightsBounds

/-! ### Pham–Doan–Duong Modified-Weight Bounds and Unscaled-Support Counterexample -/

/-- Auxiliary uniform-weight Jensen functional
$$H_J = \frac{1}{|J| + 1}\!\left(\sum_{i \in J} f(x_i) +
    f\!\left(\sum_{i=1}^n \beta_i x_i\right)\right)
  - f\!\left(\frac{1}{|J| + 1}\!\left(\sum_{i \in J} x_i +
    \sum_{i=1}^n \beta_i x_i\right)\right)$$
evaluated on the points $\{x_i : i \in J\}$ together with the $\beta$-barycenter
$\sum_{i=1}^n \beta_i x_i$. -/
noncomputable def auxiliaryFunctional {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (f : E → ℝ) (x : Fin n → E) (β : Fin n → ℝ) (J : Finset (Fin n)) : ℝ :=
  (1 / ((J.card : ℝ) + 1)) * ((∑ i ∈ J, f (x i)) + f (∑ i : Fin n, β i • x i)) -
    f ((1 / ((J.card : ℝ) + 1)) • ((∑ i ∈ J, x i) + ∑ i : Fin n, β i • x i))

/-- Repaired residual-weight support set
$J = \{i \in \mathrm{Fin}\,n : \alpha_i - \min_j(\alpha_j / \beta_j)\,\beta_i \neq 0\}$. -/
noncomputable def residualSupport {n : ℕ} (α β : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ α i - minRatio α β * β i ≠ 0)

/-- Minimum modified residual weight $\min (\{m\} \cup \{\alpha_i - m\beta_i : i \in J\})$ where
$m = \min_j (\alpha_j / \beta_j)$, parameterized by an arbitrary index subset $J$. -/
noncomputable def minModifiedWeightOn {n : ℕ} (α β : Fin n → ℝ) (J : Finset (Fin n)) : ℝ :=
  (insert (minRatio α β) (J.image (fun i ↦ α i - minRatio α β * β i))).inf'
    (Finset.insert_nonempty _ _) id

/-- Maximum modified residual weight $\max (\{m\} \cup \{\alpha_i - m\beta_i : i \in J\})$ where
$m = \min_j (\alpha_j / \beta_j)$, parameterized by an arbitrary index subset $J$. -/
noncomputable def maxModifiedWeightOn {n : ℕ} (α β : Fin n → ℝ) (J : Finset (Fin n)) : ℝ :=
  (insert (minRatio α β) (J.image (fun i ↦ α i - minRatio α β * β i))).sup'
    (Finset.insert_nonempty _ _) id

/-- Minimum modified weight $\mathbf{m}^*$ over `residualSupport α β`. -/
noncomputable def minModifiedWeight {n : ℕ} (α β : Fin n → ℝ) : ℝ :=
  minModifiedWeightOn α β (residualSupport α β)

/-- Maximum modified weight $\mathbf{M}^*$ over `residualSupport α β`. -/
noncomputable def maxModifiedWeight {n : ℕ} (α β : Fin n → ℝ) : ℝ :=
  maxModifiedWeightOn α β (residualSupport α β)

/-- Unscaled difference support $\{i \in \mathrm{Fin}\,n : \alpha_i - \beta_i \neq 0\}$. -/
noncomputable def unscaledDiffSupport {n : ℕ} (α β : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ α i - β i ≠ 0)

section ModifiedWeightsAPI

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

lemma auxiliaryFunctional_def {n : ℕ} (f : E → ℝ) (x : Fin n → E) (β : Fin n → ℝ)
    (J : Finset (Fin n)) :
    auxiliaryFunctional f x β J =
      (1 / ((J.card : ℝ) + 1)) * ((∑ i ∈ J, f (x i)) + f (∑ i : Fin n, β i • x i)) -
        f ((1 / ((J.card : ℝ) + 1)) • ((∑ i ∈ J, x i) + ∑ i : Fin n, β i • x i)) := by
  rfl

lemma residualSupport_def {n : ℕ} (α β : Fin n → ℝ) :
    residualSupport α β = Finset.univ.filter (fun i ↦ α i - minRatio α β * β i ≠ 0) := by
  rfl

@[simp]
lemma mem_residualSupport {n : ℕ} {α β : Fin n → ℝ} {i : Fin n} :
    i ∈ residualSupport α β ↔ α i - minRatio α β * β i ≠ 0 := by
  simp [residualSupport]

lemma minModifiedWeightOn_def {n : ℕ} (α β : Fin n → ℝ) (J : Finset (Fin n)) :
    minModifiedWeightOn α β J =
      (insert (minRatio α β) (J.image (fun i ↦ α i - minRatio α β * β i))).inf'
        (Finset.insert_nonempty _ _) id := by
  rfl

lemma maxModifiedWeightOn_def {n : ℕ} (α β : Fin n → ℝ) (J : Finset (Fin n)) :
    maxModifiedWeightOn α β J =
      (insert (minRatio α β) (J.image (fun i ↦ α i - minRatio α β * β i))).sup'
        (Finset.insert_nonempty _ _) id := by
  rfl

lemma minModifiedWeight_def {n : ℕ} (α β : Fin n → ℝ) :
    minModifiedWeight α β = minModifiedWeightOn α β (residualSupport α β) := by
  rfl

lemma maxModifiedWeight_def {n : ℕ} (α β : Fin n → ℝ) :
    maxModifiedWeight α β = maxModifiedWeightOn α β (residualSupport α β) := by
  rfl

lemma unscaledDiffSupport_def {n : ℕ} (α β : Fin n → ℝ) :
    unscaledDiffSupport α β = Finset.univ.filter (fun i ↦ α i - β i ≠ 0) := by
  rfl

@[simp]
lemma mem_unscaledDiffSupport {n : ℕ} {α β : Fin n → ℝ} {i : Fin n} :
    i ∈ unscaledDiffSupport α β ↔ α i - β i ≠ 0 := by
  simp [unscaledDiffSupport]

lemma le_minModifiedWeightOn_iff {n : ℕ} {α β : Fin n → ℝ} {J : Finset (Fin n)} {c : ℝ} :
    c ≤ minModifiedWeightOn α β J ↔
      c ≤ minRatio α β ∧ ∀ i ∈ J, c ≤ α i - minRatio α β * β i := by
  rw [minModifiedWeightOn, Finset.le_inf'_iff]
  simp only [Finset.mem_insert, Finset.mem_image, id_eq, forall_eq_or_imp, forall_exists_index,
    and_imp]
  exact ⟨fun h ↦ ⟨h.1, fun i hi ↦ h.2 _ i hi rfl⟩,
    fun h ↦ ⟨h.1, fun _ i hi hEq ↦ hEq ▸ h.2 i hi⟩⟩

lemma maxModifiedWeightOn_le_iff {n : ℕ} {α β : Fin n → ℝ} {J : Finset (Fin n)} {c : ℝ} :
    maxModifiedWeightOn α β J ≤ c ↔
      minRatio α β ≤ c ∧ ∀ i ∈ J, α i - minRatio α β * β i ≤ c := by
  rw [maxModifiedWeightOn, Finset.sup'_le_iff]
  simp only [Finset.mem_insert, Finset.mem_image, id_eq, forall_eq_or_imp, forall_exists_index,
    and_imp]
  exact ⟨fun h ↦ ⟨h.1, fun i hi ↦ h.2 _ i hi rfl⟩,
    fun h ↦ ⟨h.1, fun _ i hi hEq ↦ hEq ▸ h.2 i hi⟩⟩

lemma minModifiedWeightOn_le_minRatio {n : ℕ} (α β : Fin n → ℝ) (J : Finset (Fin n)) :
    minModifiedWeightOn α β J ≤ minRatio α β :=
  ((le_minModifiedWeightOn_iff).mp le_rfl).1

lemma minModifiedWeightOn_le_sub {n : ℕ} (α β : Fin n → ℝ) {J : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ J) :
    minModifiedWeightOn α β J ≤ α i - minRatio α β * β i :=
  ((le_minModifiedWeightOn_iff).mp le_rfl).2 i hi

lemma minRatio_le_maxModifiedWeightOn {n : ℕ} (α β : Fin n → ℝ) (J : Finset (Fin n)) :
    minRatio α β ≤ maxModifiedWeightOn α β J :=
  ((maxModifiedWeightOn_le_iff).mp le_rfl).1

lemma sub_le_maxModifiedWeightOn {n : ℕ} (α β : Fin n → ℝ) {J : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ J) :
    α i - minRatio α β * β i ≤ maxModifiedWeightOn α β J :=
  ((maxModifiedWeightOn_le_iff).mp le_rfl).2 i hi

lemma minModifiedWeightOn_eq_inf'_min {n : ℕ} (α β : Fin n → ℝ) {J : Finset (Fin n)}
    (hJ : J.Nonempty) :
    minModifiedWeightOn α β J =
      J.inf' hJ (fun i ↦ min (minRatio α β) (α i - minRatio α β * β i)) := by
  refine eq_of_forall_le_iff fun c ↦ ?_
  rw [le_minModifiedWeightOn_iff, Finset.le_inf'_iff]
  obtain ⟨i₀, hi₀⟩ := hJ
  simp only [le_min_iff]
  exact ⟨fun ⟨hm, h⟩ i hi ↦ ⟨hm, h i hi⟩, fun h ↦ ⟨(h i₀ hi₀).1, fun i hi ↦ (h i hi).2⟩⟩

lemma maxModifiedWeightOn_eq_sup'_max {n : ℕ} (α β : Fin n → ℝ) {J : Finset (Fin n)}
    (hJ : J.Nonempty) :
    maxModifiedWeightOn α β J =
      J.sup' hJ (fun i ↦ max (minRatio α β) (α i - minRatio α β * β i)) := by
  refine eq_of_forall_ge_iff fun c ↦ ?_
  rw [maxModifiedWeightOn_le_iff, Finset.sup'_le_iff]
  obtain ⟨i₀, hi₀⟩ := hJ
  simp only [max_le_iff]
  exact ⟨fun ⟨hm, h⟩ i hi ↦ ⟨hm, h i hi⟩, fun h ↦ ⟨(h i₀ hi₀).1, fun i hi ↦ (h i hi).2⟩⟩

lemma minModifiedWeightOn_nonneg {n : ℕ} {α β : Fin n → ℝ} (J : Finset (Fin n))
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 < β i) :
    0 ≤ minModifiedWeightOn α β J :=
  le_minModifiedWeightOn_iff.mpr
    ⟨minRatio_nonneg hα hβ, fun i _ ↦ sub_minRatio_mul_nonneg (hβ i)⟩

/-- Nonnegativity of the auxiliary uniform-weight Jensen functional $H_J$ for any convex function
$f$ on $C$, points $x_i \in C$, and nonnegative weights $\beta$ summing to $1$. -/
lemma auxiliaryFunctional_nonneg {C : Set E} {f : E → ℝ} {n : ℕ}
    {x : Fin n → E} {β : Fin n → ℝ} (J : Finset (Fin n))
    (hf : ConvexOn ℝ C f) (hx : ∀ i, x i ∈ C)
    (hβ : ∀ i, 0 ≤ β i) (hβ_sum : ∑ i : Fin n, β i = 1) :
    0 ≤ auxiliaryFunctional f x β J := by
  let N : ℝ := (J.card : ℝ) + 1
  let u : ℝ := 1 / N
  let bar_β := ∑ i : Fin n, β i • x i
  have hN_pos : 0 < N := by positivity
  have hu_nonneg : 0 ≤ u := by positivity
  have hbar_β : bar_β ∈ C := barycenter_mem hf.1 hβ hβ_sum hx
  have hw_sum : u + ∑ _i ∈ J, u = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    simp only [u, N]
    field_simp
    ring
  have hbary : u • bar_β + ∑ i ∈ J, u • x i = u • ((∑ i ∈ J, x i) + bar_β) := by
    rw [← Finset.smul_sum, ← smul_add, add_comm]
  have hjensen := hf.map_add_sum_le (fun _ _ ↦ hu_nonneg) hw_sum (fun i _ ↦ hx i) hu_nonneg hbar_β
  rw [hbary] at hjensen
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  rw [auxiliaryFunctional]
  linarith

lemma sum_residualSupport_sub {n : ℕ} (α β : Fin n → ℝ) :
    ∑ i ∈ residualSupport α β, (α i - minRatio α β * β i) =
      ∑ i : Fin n, (α i - minRatio α β * β i) := by
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rwa [mem_residualSupport, not_not] at hi

lemma sum_residualSupport_sub_mul {n : ℕ} (α β g : Fin n → ℝ) :
    ∑ i ∈ residualSupport α β, (α i - minRatio α β * β i) * g i =
      ∑ i : Fin n, (α i - minRatio α β * β i) * g i := by
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [mem_residualSupport, not_not] at hi
  rw [hi, zero_mul]

lemma sum_residualSupport_sub_smul {n : ℕ} (α β : Fin n → ℝ) (x : Fin n → E) :
    ∑ i ∈ residualSupport α β, (α i - minRatio α β * β i) • x i =
      ∑ i : Fin n, (α i - minRatio α β * β i) • x i := by
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [mem_residualSupport, not_not] at hi
  rw [hi, zero_smul]

/-- Repaired Pham–Doan–Duong modified-weight refinement for nonnegative weights $\alpha$ and
strictly positive weights $\beta$ summing to $1$, using $J = \text{`residualSupport α β`}$. -/
theorem jensenFunctional_bounds_modifiedWeights_of_nonneg {C : Set E} {f : E → ℝ} {n : ℕ}
    {x : Fin n → E} {α β : Fin n → ℝ} (hf : ConvexOn ℝ C f) (hx : ∀ i, x i ∈ C)
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 < β i)
    (hα_sum : ∑ i : Fin n, α i = 1) (hβ_sum : ∑ i : Fin n, β i = 1) :
    minRatio α β * jensenFunctional f x β +
        minModifiedWeight α β * (((residualSupport α β).card : ℝ) + 1) *
          auxiliaryFunctional f x β (residualSupport α β) ≤
      jensenFunctional f x α ∧
    jensenFunctional f x α ≤
      minRatio α β * jensenFunctional f x β +
        maxModifiedWeight α β * (((residualSupport α β).card : ℝ) + 1) *
          auxiliaryFunctional f x β (residualSupport α β) := by
  let J := residualSupport α β
  let m := minRatio α β
  let k := J.card
  let e : Fin k ≃ { i // i ∈ J } := J.equivFin.symm
  let bar_β := ∑ i : Fin n, β i • x i
  let N : ℝ := (k : ℝ) + 1
  let X : Fin (k + 1) → E := Fin.lastCases bar_β (fun j ↦ x (e j).1)
  let P : Fin (k + 1) → ℝ := Fin.lastCases m (fun j ↦ α (e j).1 - m * β (e j).1)
  let Q : Fin (k + 1) → ℝ := fun _ ↦ 1 / N
  have hN_pos : 0 < N := by positivity
  have hbar_β : bar_β ∈ C := barycenter_mem hf.1 (fun i ↦ (hβ i).le) hβ_sum hx
  have hX : ∀ r, X r ∈ C := by
    refine Fin.lastCases ?_ fun j ↦ ?_
    · simpa [X] using hbar_β
    · simpa [X] using hx (e j).1
  have hP_nonneg : ∀ r, 0 ≤ P r := by
    refine Fin.lastCases ?_ fun j ↦ ?_
    · simpa [P, m] using minRatio_nonneg hα hβ
    · simpa [P, m] using sub_minRatio_mul_nonneg (p := α) (hβ (e j).1)
  have hQ_pos : ∀ r, 0 < Q r := fun _ ↦ by positivity
  have hsum_e : ∀ g : Fin n → ℝ, ∑ j : Fin k, g (e j).1 = ∑ i ∈ J, g i := fun g ↦ by
    rw [← Finset.sum_coe_sort J g]
    exact Equiv.sum_comp e (fun s : { i // i ∈ J } ↦ g s.1)
  have hsmul_e : ∀ g : Fin n → E, ∑ j : Fin k, g (e j).1 = ∑ i ∈ J, g i := fun g ↦ by
    rw [← Finset.sum_coe_sort J g]
    exact Equiv.sum_comp e (fun s : { i // i ∈ J } ↦ g s.1)
  have hP_sum : ∑ r : Fin (k + 1), P r = 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [P, Fin.lastCases_last, Fin.lastCases_castSucc]
    rw [hsum_e (fun i ↦ α i - m * β i), sum_residualSupport_sub, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hα_sum, hβ_sum, mul_one]
    ring
  have hQ_sum : ∑ r : Fin (k + 1), Q r = 1 := by
    simp only [Q, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one, N]
    field_simp
  have hJP : jensenFunctional f X P = jensenFunctional f x α - m * jensenFunctional f x β := by
    have hbary : (∑ r : Fin (k + 1), P r • X r) = ∑ i : Fin n, α i • x i := by
      rw [Fin.sum_univ_castSucc]
      simp only [P, X, Fin.lastCases_last, Fin.lastCases_castSucc]
      rw [hsmul_e (fun i ↦ (α i - m * β i) • x i), sum_residualSupport_sub_smul]
      simp only [bar_β, Finset.smul_sum, sub_smul, Finset.sum_sub_distrib, mul_smul]
      abel
    have hval : (∑ r : Fin (k + 1), P r * f (X r)) =
        (∑ i : Fin n, (α i - m * β i) * f (x i)) + m * f bar_β := by
      rw [Fin.sum_univ_castSucc]
      simp only [P, X, Fin.lastCases_last, Fin.lastCases_castSucc]
      rw [hsum_e (fun i ↦ (α i - m * β i) * f (x i)), sum_residualSupport_sub_mul, add_comm]
    exact (jensenFunctional_sub_mul_eq f x α β X P m hbary hval).symm
  have hJQ : jensenFunctional f X Q = auxiliaryFunctional f x β J := by
    rw [jensenFunctional_def, auxiliaryFunctional_def, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc]
    simp only [Q, X, Fin.lastCases_last, Fin.lastCases_castSucc, ← Finset.mul_sum,
      ← Finset.smul_sum, ← mul_add, ← smul_add, N, k, bar_β]
    rw [hsum_e (fun i ↦ f (x i)), hsmul_e x]
  have huniv : (Finset.univ : Finset (Fin (k + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hQ_eq : Q = fun _ ↦ 1 / ((k + 1 : ℕ) : ℝ) := by
    ext r
    simp [Q, N]
  have hmin_PQ : minRatio P Q = N * minModifiedWeight α β := by
    rw [hQ_eq, minRatio_uniform_right P huniv, Nat.cast_add, Nat.cast_one]
    congr 1
    refine eq_of_forall_le_iff fun c ↦ ?_
    rw [Finset.le_inf'_iff, minModifiedWeight_def, le_minModifiedWeightOn_iff]
    simp only [Finset.mem_univ, true_implies, Fin.forall_fin_succ', P, Fin.lastCases_last,
      Fin.lastCases_castSucc]
    refine ⟨fun ⟨h1, hm_le⟩ ↦ ⟨hm_le, fun i hi ↦ ?_⟩,
      fun ⟨hm_le, hsub⟩ ↦ ⟨fun j ↦ hsub (e j).1 (e j).2, hm_le⟩⟩
    simpa [e] using h1 (J.equivFin ⟨i, hi⟩)
  have hmax_PQ : maxRatio P Q = N * maxModifiedWeight α β := by
    rw [hQ_eq, maxRatio_uniform_right P huniv, Nat.cast_add, Nat.cast_one]
    congr 1
    refine eq_of_forall_ge_iff fun c ↦ ?_
    rw [Finset.sup'_le_iff, maxModifiedWeight_def, maxModifiedWeightOn_le_iff]
    simp only [Finset.mem_univ, true_implies, Fin.forall_fin_succ', P, Fin.lastCases_last,
      Fin.lastCases_castSucc]
    refine ⟨fun ⟨h1, hm_le⟩ ↦ ⟨hm_le, fun i hi ↦ ?_⟩,
      fun ⟨hm_le, hsub⟩ ↦ ⟨fun j ↦ hsub (e j).1 (e j).2, hm_le⟩⟩
    simpa [e] using h1 (J.equivFin ⟨i, hi⟩)
  obtain ⟨hlow, hhigh⟩ := dragomir_jensen_bounds_of_nonneg hf hX hP_nonneg hQ_pos hP_sum hQ_sum
  rw [hJP, hJQ, hmin_PQ] at hlow
  rw [hJP, hJQ, hmax_PQ] at hhigh
  simp only [N, k, J, m] at hlow hhigh
  exact ⟨by linarith, by linarith⟩

/-- Repaired Pham–Doan–Duong modified-weight bounds for a convex function $f$ on $C$ and strictly
positive weight tuples $\alpha, \beta$ summing to $1$, with residual support
$J = \{i : \alpha_i - \min_j(\alpha_j / \beta_j)\,\beta_i \neq 0\}$. -/
theorem jensenFunctional_bounds_modifiedWeights {C : Set E} {f : E → ℝ} {n : ℕ}
    {x : Fin n → E} {α β : Fin n → ℝ} (hf : ConvexOn ℝ C f) (hx : ∀ i, x i ∈ C)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hα_sum : ∑ i : Fin n, α i = 1) (hβ_sum : ∑ i : Fin n, β i = 1) :
    minRatio α β * jensenFunctional f x β +
        minModifiedWeight α β * (((residualSupport α β).card : ℝ) + 1) *
          auxiliaryFunctional f x β (residualSupport α β) ≤
      jensenFunctional f x α ∧
    jensenFunctional f x α ≤
      minRatio α β * jensenFunctional f x β +
        maxModifiedWeight α β * (((residualSupport α β).card : ℝ) + 1) *
          auxiliaryFunctional f x β (residualSupport α β) :=
  jensenFunctional_bounds_modifiedWeights_of_nonneg hf hx (fun i ↦ (hα i).le) hβ hα_sum hβ_sum

end ModifiedWeightsAPI

/-! ### Concrete Counterexample for Unscaled Support and Intended-Domain Benchmark -/

private lemma strictConvexOn_sq (s : Set ℝ) (hs : Convex ℝ s) :
    StrictConvexOn ℝ s (fun t : ℝ ↦ t ^ 2) := by
  refine ⟨hs, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hpos : 0 < a * b * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  have hid : (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    ring
  rw [hab, one_mul] at hid
  linarith

private lemma convexOn_sq_Icc (a b : ℝ) :
    ConvexOn ℝ (Set.Icc a b) (fun t : ℝ ↦ t ^ 2) :=
  (strictConvexOn_sq (Set.Icc a b) (convex_Icc a b)).convexOn

/-- Concrete 3-point configuration on $C = [0, 6]$ with $f(t) = t^2$,
$\alpha = (1/6, 1/2, 1/3)$, $\beta = (1/3, 1/3, 1/3)$, and $x = (0, 0, 6)$ satisfying all
positivity, normalization, convexity, and nonemptiness hypotheses, while the modified-weight
upper expression evaluated over `unscaledDiffSupport α β` equals $16/3 < 8 = J_3(f, x, \alpha)$.
-/
theorem counterexample_theorem5_unscaledDiffSupport :
    let C : Set ℝ := Set.Icc 0 6
    let f : ℝ → ℝ := fun t ↦ t ^ 2
    let α : Fin 3 → ℝ := ![1 / 6, 1 / 2, 1 / 3]
    let β : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    let x : Fin 3 → ℝ := ![0, 0, 6]
    let J := unscaledDiffSupport α β
    ConvexOn ℝ C f ∧ (∀ i, x i ∈ C) ∧ (∀ i, 0 < α i) ∧ (∀ i, 0 < β i) ∧
      (∑ i : Fin 3, α i = 1) ∧ (∑ i : Fin 3, β i = 1) ∧ J.Nonempty ∧
      minRatio α β * jensenFunctional f x β +
          maxModifiedWeightOn α β J * ((J.card : ℝ) + 1) * auxiliaryFunctional f x β J =
        16 / 3 ∧
      jensenFunctional f x α = 8 ∧
      minRatio α β * jensenFunctional f x β +
          maxModifiedWeightOn α β J * ((J.card : ℝ) + 1) * auxiliaryFunctional f x β J <
        jensenFunctional f x α := by
  intro C f α β x J
  have hJ_eq : J = {0, 1} := by
    ext i; simp only [J, mem_unscaledDiffSupport, Finset.mem_insert, Finset.mem_singleton]
    fin_cases i <;> norm_num [α, β]
  have hJ_card : J.card = 2 := by rw [hJ_eq]; decide
  have hm : minRatio α β = 1 / 2 := le_antisymm
    ((minRatio_le_div α β 0).trans_eq (by norm_num [α, β]))
    ((le_minRatio_iff ⟨0, Finset.mem_univ 0⟩).mpr fun i ↦ by fin_cases i <;> norm_num [α, β])
  have hMStar : maxModifiedWeightOn α β J = 1 / 2 := le_antisymm
    ((maxModifiedWeightOn_le_iff).mpr ⟨hm.le, fun i hi ↦ by
      rw [hJ_eq] at hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> rw [hm] <;> norm_num [α, β]⟩)
    (hm.symm.trans_le (minRatio_le_maxModifiedWeightOn α β J))
  have hJα : jensenFunctional f x α = 8 := by
    rw [jensenFunctional_real_eq, Fin.sum_univ_three, Fin.sum_univ_three]; norm_num [f, x, α]
  have hJβ : jensenFunctional f x β = 8 := by
    rw [jensenFunctional_real_eq, Fin.sum_univ_three, Fin.sum_univ_three]; norm_num [f, x, β]
  have hHJ : auxiliaryFunctional f x β J = 8 / 9 := by
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    rw [auxiliaryFunctional_def, hJ_card, hJ_eq, Finset.sum_pair h01, Finset.sum_pair h01,
      Fin.sum_univ_three]
    norm_num [f, x, β]
  have hrhs : minRatio α β * jensenFunctional f x β +
      maxModifiedWeightOn α β J * ((J.card : ℝ) + 1) * auxiliaryFunctional f x β J = 16 / 3 := by
    rw [hm, hJβ, hMStar, hJ_card, hHJ]; norm_num
  refine ⟨convexOn_sq_Icc 0 6, fun i ↦ by fin_cases i <;> simp [C, x],
    fun i ↦ by fin_cases i <;> norm_num [α], fun i ↦ by fin_cases i <;> norm_num [β],
    by rw [Fin.sum_univ_three]; norm_num [α], by rw [Fin.sum_univ_three]; norm_num [β],
    hJ_eq ▸ Finset.insert_nonempty _ _, hrhs, hJα, ?_⟩
  rw [hrhs, hJα]; norm_num

/-- Non-degenerate 3-point benchmark on $[0, 6]$ for $f(t) = t^2$ with distinct points
$x = (0, 3, 6)$ and strictly positive normalized weights $\alpha = (1/6, 1/2, 1/3)$,
$\beta = (1/3, 1/3, 1/3)$, and $\gamma = (1/2, 1/4, 1/4)$, verifying joint satisfiability,
strict positivity of all ratios and functionals, and strict separation of all bounds. -/
theorem nonvacuity_benchmark_quad_Icc :
    let C : Set ℝ := Set.Icc 0 6
    let f : ℝ → ℝ := fun t ↦ t ^ 2
    let x : Fin 3 → ℝ := ![0, 3, 6]
    let α : Fin 3 → ℝ := ![1 / 6, 1 / 2, 1 / 3]
    let β : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    let γ : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
    ConvexOn ℝ C f ∧ (∀ i, x i ∈ C) ∧ (∀ i, 0 < α i) ∧ (∀ i, 0 < β i) ∧ (∀ i, 0 < γ i) ∧
      (∀ i, 0 < β i + γ i) ∧ (∑ i : Fin 3, α i = 1) ∧ (∑ i : Fin 3, β i = 1) ∧
      (∑ i : Fin 3, γ i = 1) ∧ 0 < minRatio α β ∧ 0 < minRatio α (β + γ) ∧
      0 < minModifiedWeight α β ∧ 0 < jensenFunctional f x α ∧ 0 < jensenFunctional f x β ∧
      0 < jensenFunctional f x γ ∧ 0 < auxiliaryFunctional f x β (residualSupport α β) ∧
      minRatio α β * jensenFunctional f x β < jensenFunctional f x α ∧
      jensenFunctional f x α < maxRatio α β * jensenFunctional f x β ∧
      minRatio α (β + γ) * (jensenFunctional f x β + jensenFunctional f x γ) <
        jensenFunctional f x α ∧
      minRatio α β * jensenFunctional f x β +
          minModifiedWeight α β * (((residualSupport α β).card : ℝ) + 1) *
            auxiliaryFunctional f x β (residualSupport α β) <
        jensenFunctional f x α ∧
      jensenFunctional f x α <
        minRatio α β * jensenFunctional f x β +
          maxModifiedWeight α β * (((residualSupport α β).card : ℝ) + 1) *
            auxiliaryFunctional f x β (residualSupport α β) := by
  intro C f x α β γ
  have hα : ∀ i : Fin 3, 0 < α i := fun i ↦ by fin_cases i <;> norm_num [α]
  have hβ : ∀ i : Fin 3, 0 < β i := fun i ↦ by fin_cases i <;> norm_num [β]
  have hγ : ∀ i : Fin 3, 0 < γ i := fun i ↦ by fin_cases i <;> norm_num [γ]
  have hm_αβ : minRatio α β = 1 / 2 := le_antisymm
    ((minRatio_le_div α β 0).trans_eq (by norm_num [α, β]))
    ((le_minRatio_iff ⟨0, Finset.mem_univ 0⟩).mpr fun i ↦ by fin_cases i <;> norm_num [α, β])
  have hM_αβ : maxRatio α β = 3 / 2 := le_antisymm
    ((maxRatio_le_iff ⟨0, Finset.mem_univ 0⟩).mpr fun i ↦ by fin_cases i <;> norm_num [α, β])
    ((by norm_num [α, β] : (3 / 2 : ℝ) = α 1 / β 1).trans_le (div_le_maxRatio α β 1))
  have hm_αβγ : minRatio α (β + γ) = 1 / 5 := le_antisymm
    ((minRatio_le_div α (β + γ) 0).trans_eq (by norm_num [α, β, γ]))
    ((le_minRatio_iff ⟨0, Finset.mem_univ 0⟩).mpr fun i ↦ by fin_cases i <;> norm_num [α, β, γ])
  have hres : residualSupport α β = {1, 2} := by
    ext i; simp only [mem_residualSupport, hm_αβ, Finset.mem_insert, Finset.mem_singleton]
    fin_cases i <;> norm_num [α, β]
  have hres_card : (residualSupport α β).card = 2 := by rw [hres]; decide
  have hmStar : minModifiedWeight α β = 1 / 6 := by
    rw [minModifiedWeight_def]
    refine le_antisymm ?_ ?_
    · have h2 : (2 : Fin 3) ∈ residualSupport α β := by rw [hres]; simp
      exact (minModifiedWeightOn_le_sub α β h2).trans_eq (by rw [hm_αβ]; norm_num [α, β])
    · rw [le_minModifiedWeightOn_iff, hm_αβ, hres]
      refine ⟨by norm_num, fun i hi ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> norm_num [α, β]
  have hMStar : maxModifiedWeight α β = 1 / 2 := by
    rw [maxModifiedWeight_def]
    exact le_antisymm
      ((maxModifiedWeightOn_le_iff).mpr ⟨hm_αβ.le, fun i hi ↦ by
        rw [hres] at hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> rw [hm_αβ] <;> norm_num [α, β]⟩)
      (hm_αβ.symm.trans_le (minRatio_le_maxModifiedWeightOn α β _))
  have hJα : jensenFunctional f x α = 17 / 4 := by
    rw [jensenFunctional_real_eq, Fin.sum_univ_three, Fin.sum_univ_three]; norm_num [f, x, α]
  have hJβ : jensenFunctional f x β = 6 := by
    rw [jensenFunctional_real_eq, Fin.sum_univ_three, Fin.sum_univ_three]; norm_num [f, x, β]
  have hJγ : jensenFunctional f x γ = 99 / 16 := by
    rw [jensenFunctional_real_eq, Fin.sum_univ_three, Fin.sum_univ_three]; norm_num [f, x, γ]
  have hHJ : auxiliaryFunctional f x β (residualSupport α β) = 2 := by
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    rw [auxiliaryFunctional_def, hres_card, hres, Finset.sum_pair h12, Finset.sum_pair h12,
      Fin.sum_univ_three]
    norm_num [f, x, β]
  refine ⟨convexOn_sq_Icc 0 6, fun i ↦ by fin_cases i <;> norm_num [C, x],
    hα, hβ, hγ, fun i ↦ add_pos (hβ i) (hγ i),
    by rw [Fin.sum_univ_three]; norm_num [α], by rw [Fin.sum_univ_three]; norm_num [β],
    by rw [Fin.sum_univ_three]; norm_num [γ], ?_⟩
  rw [hm_αβ, hM_αβ, hm_αβγ, hmStar, hMStar, hres_card, hJα, hJβ, hJγ, hHJ]
  norm_num

end Papers.arxiv_2405_15680
