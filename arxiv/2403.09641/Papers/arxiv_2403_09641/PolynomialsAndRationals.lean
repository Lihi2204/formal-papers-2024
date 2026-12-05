module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joel Q. L. Chang, "Reformulating
   $\epsilon$-$\delta$ Limits in a Pedagogically Cleaner Way", arXiv:2403.09641 (v1),
   https://arxiv.org/abs/2403.09641v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2403_09641.Reformulation

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuity of Polynomials and Rational Functions via Centered-at-Zero Limits

This module formalizes the polynomial and rational-function continuity theorems, worked pedagogical
examples, and explicit centered-at-zero binomial $\delta$-constructions from Joel Q. L. Chang,
*Reformulating $\epsilon$-$\delta$ Limits in a Pedagogically Cleaner Way*, `arXiv:2403.09641v1`, in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_09641.hasEpsDeltaLimit_polynomial_eval`,
  `Papers.arxiv_2403_09641.isFizzle_polynomial_shifted`: continuity $\lim_{x \to c} p(x) = p(c)$
  for every polynomial $p \in \mathbb{R}[X]$ on any subset $A \subseteq \mathbb{R}$, together with
  the centered-at-zero fizzle formulation $\lim_{t \to 0} (p(c + t) - p(c)) = 0$.
* `Papers.arxiv_2403_09641.polyShiftCoeff`,
  `Papers.arxiv_2403_09641.polynomial_eval_add_sub_eq_sum_polyShiftCoeff`,
  `Papers.arxiv_2403_09641.abs_polynomial_eval_add_sub_le`: shifted binomial expansion
  $p(c + t) - p(c) = \sum_{j=1}^n b_j t^j$ and triangle-inequality output-error bound.
* `Papers.arxiv_2403_09641.polyDeltaLinear`, `Papers.arxiv_2403_09641.polyShiftSupport`,
  `Papers.arxiv_2403_09641.polyDeltaRoot`,
  `Papers.arxiv_2403_09641.abs_polynomial_eval_add_sub_lt_of_lt_polyDeltaLinear`,
  `Papers.arxiv_2403_09641.abs_polynomial_eval_add_sub_lt_of_lt_polyDeltaRoot`: both explicit
  centered-at-zero $\delta$-constructions for non-constant polynomials ($0 < \deg p$).
* `Papers.arxiv_2403_09641.hasEpsDeltaLimit_example_quad`,
  `Papers.arxiv_2403_09641.example_quad_shifted_eq`,
  `Papers.arxiv_2403_09641.example_quad_delta_two_bound`,
  `Papers.arxiv_2403_09641.not_example_quad_paper_delta_one`,
  `Papers.arxiv_2403_09641.example_quad_repaired_delta_one_bound`: worked quadratic limit
  $\lim_{x \to 1} (x^2 + 3x) = 4$ and explicit $\delta$-bounds.
* `Papers.arxiv_2403_09641.exists_delta_abs_polynomial_eval_add_gt_half`,
  `Papers.arxiv_2403_09641.exists_pos_lower_bound_polynomial_eval_add`: punctured-neighborhood
  lower bound $|p(c + t)| > |p(c)| / 2 > 0$ when $p(c) \neq 0$.
* `Papers.arxiv_2403_09641.abs_rational_eval_add_sub_le`,
  `Papers.arxiv_2403_09641.isFizzle_rational_shifted`,
  `Papers.arxiv_2403_09641.hasEpsDeltaLimit_rational_divOn`,
  `Papers.arxiv_2403_09641.hasEpsDeltaLimit_rational_eval`: rational-function continuity
  $\lim_{x \to c} p(x) / q(x) = p(c) / q(c)$ whenever $q(c) \neq 0$, both on `nonzeroSubdom` via
  `divOn` and on arbitrary subsets $A \subseteq \mathbb{R}$.
* `Papers.arxiv_2403_09641.exampleRational`,
  `Papers.arxiv_2403_09641.exampleRational_shifted_sub_eq`,
  `Papers.arxiv_2403_09641.inv_abs_one_add_gt_two_thirds`,
  `Papers.arxiv_2403_09641.inv_abs_one_add_lt_two`,
  `Papers.arxiv_2403_09641.example_rational_paper_delta_bound`,
  `Papers.arxiv_2403_09641.example_rational_factor_delta_bound`,
  `Papers.arxiv_2403_09641.hasEpsDeltaLimit_exampleRational`: worked rational limit
  $\lim_{x \to 2} (x + 1) / ((x - 1)(x^2 + 1)) = 3 / 5$.

## Source correspondence

Formalizes Section 3, the polynomial corollary in Section 5, and the polynomial/rational proofs in
Section 8 (Appendix) of `arXiv:2403.09641v1` (`outline_raw.tex`):
* `thm: polynomial_cty` and unlabelled Section 5 corollary (`outline_raw.tex:59-61, 327-329`) ->
  `hasEpsDeltaLimit_polynomial_eval`, `isFizzle_polynomial_shifted`
* Proof of `thm: polynomial_cty` (`outline_raw.tex:491-535`) -> `polyShiftCoeff`,
  `polynomial_eval_add_sub_eq_sum_polyShiftCoeff`, `abs_polynomial_eval_add_sub_le`,
  `sum_abs_polyShiftCoeff_const_eq_zero`, `exists_nonzero_poly_sum_abs_polyShiftCoeff_eq_zero`,
  `sum_abs_polyShiftCoeff_pos_of_natDegree_pos`, `polyDeltaLinear`, `polyDeltaLinear_pos`,
  `abs_polynomial_eval_add_sub_lt_of_lt_polyDeltaLinear`, `polyShiftSupport`, `polyDeltaRoot`,
  `polyDeltaRoot_pos`, `abs_polynomial_eval_add_sub_lt_of_lt_polyDeltaRoot`
* `eg: polynomial` (`outline_raw.tex:65-96`) -> `hasEpsDeltaLimit_example_quad`,
  `example_quad_shifted_eq`, `example_quad_delta_two_bound`, `not_example_quad_paper_delta_one`,
  `example_quad_repaired_delta_one_bound`
* `thm: continuity_positivity` (`outline_raw.tex:536-555`) ->
  `exists_delta_abs_polynomial_eval_add_gt_half`, `exists_pos_lower_bound_polynomial_eval_add`
* `thm: rational_functions` and Appendix proof (`outline_raw.tex:97-100, 556-584`) ->
  `abs_rational_eval_add_sub_le`, `isFizzle_rational_shifted`, `hasEpsDeltaLimit_rational_divOn`,
  `hasEpsDeltaLimit_rational_eval`
* `eg: rational_limit` (`outline_raw.tex:104-130`) -> `exampleRational`,
  `exampleRational_shifted_sub_eq`, `inv_abs_one_add_gt_two_thirds`, `inv_abs_one_add_lt_two`,
  `example_rational_paper_delta_bound`, `example_rational_factor_delta_bound`,
  `hasEpsDeltaLimit_exampleRational`, `hasEpsDeltaLimit_exampleRational_univ`

## Formalization Notes

In `arXiv:2403.09641v1`:
1. In the solution to `eg: polynomial` (i) (`outline_raw.tex:79-85`), the threshold is written as
   $\delta = \min\{(\varepsilon/2)^{1/2}, (\varepsilon/10)^{1/2}\}$ instead of
   $\delta = \min\{(\varepsilon/2)^{1/2}, \varepsilon/10\}$ (where the linear $j = 1$ term takes
   exponent $1/1 = 1$ per the Appendix root formula). For $\varepsilon = 1/10$ and $t = 1/20$,
   $0 < |t| < \min\{(\varepsilon/2)^{1/2}, (\varepsilon/10)^{1/2}\} = 1/10$ holds while
   $|(1 + t)^2 + 3(1 + t) - 4| = 101/400 \ge 1/10$ (`not_example_quad_paper_delta_one`); the
   intended exponent $1$ gives `example_quad_repaired_delta_one_bound`.
2. In the Appendix proof of `thm: polynomial_cty` (`outline_raw.tex:530-533`), positivity of
   $\sum_{j=1}^n |b_j|$ (and nonemptiness of $\{j \in \{1, \dots, n\} \mid b_j \neq 0\}$) requires
   $p$ to be non-constant ($\deg p \ge 1$) rather than merely nonzero: for a nonzero constant
   polynomial such as $p(x) = 1$, the empty sum $\sum_{j=1}^0 |b_j|$ equals $0$
   (`exists_nonzero_poly_sum_abs_polyShiftCoeff_eq_zero`), whereas `0 < p.natDegree` suffices
   (`sum_abs_polyShiftCoeff_pos_of_natDegree_pos`). Meanwhile, `thm: polynomial_cty` and
   `thm: rational_functions` themselves hold for all polynomials without requiring $p \neq 0$ or
   $q \neq 0$ beyond $q(c) \neq 0$.
3. In the solution to `eg: rational_limit` (`outline_raw.tex:108, 121-129`), line 108 has a display
   typo $-2/5$ for $-3/5$ (corrected to $-3/5$ on lines 111, 116, and 126), and line 121 writes
   $|1 + t| > 1/2 \Rightarrow 1/|1 + t| < 1/2$ instead of $1/|1 + t| < 2$ (for every $|t| < 1/2$,
   $1/|1 + t| > 2/3 > 1/2$, proved in `inv_abs_one_add_gt_two_thirds`). Using the loose factor
   bounds $1/|1 + t| < 2$, $1/((2 + t)^2 + 1) \le 1$, and $22 + 15|t| + 3|t|^2 < 40$ gives the
   threshold $\delta = \min\{1/2, \varepsilon/16\}$ (`example_rational_factor_delta_bound`), while
   incorporating $(2 + t)^2 + 1 > 13/4$ on $|t| < 1/2$ shows that the stated threshold
   $\delta = \min\{1/2, \varepsilon/4\}$ itself remains valid
   (`example_rational_paper_delta_bound`).
-/

public section

namespace Papers.arxiv_2403_09641

/-! ### Polynomial continuity via algebraic limit laws -/

/-- Every polynomial $p \in \mathbb{R}[X]$ has $\varepsilon$-$\delta$ limit $p(c)$ at every point
$c \in \mathbb{R}$ on any subset $A \subseteq \mathbb{R}$. -/
theorem hasEpsDeltaLimit_polynomial_eval (A : Set ℝ) (p : Polynomial ℝ) (c : ℝ) :
    HasEpsDeltaLimit (fun x : A ↦ p.eval (x : ℝ)) c (p.eval c) := by
  have hsum :
      HasEpsDeltaLimit
        (fun x : A ↦ ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (x : ℝ) ^ k)
        c (∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * c ^ k) := by
    refine HasEpsDeltaLimit.sum (Finset.range (p.natDegree + 1)) fun k _ ↦ ?_
    exact (((hasEpsDeltaLimit_id A c).pow k).const_smul (p.coeff k)).congr fun _ ↦ rfl
  rw [← Polynomial.eval_eq_sum_range c] at hsum
  exact hsum.congr fun x ↦ (Polynomial.eval_eq_sum_range (x : ℝ)).symm

/-- Centered-at-zero polynomial continuity: for any polynomial $p \in \mathbb{R}[X]$ and
$c \in \mathbb{R}$, the shifted difference $t \mapsto p(c + t) - p(c)$ on $\mathbb{R}$ is a fizzle
function. -/
theorem isFizzle_polynomial_shifted (p : Polynomial ℝ) (c : ℝ) :
    IsFizzle (Set.univ.domRestrict (fun t : ℝ ↦ p.eval (c + t) - p.eval c)) := by
  have hlim := (hasEpsDeltaLimit_iff_isFizzle
    (fun x : (Set.univ : Set ℝ) ↦ p.eval (x : ℝ)) c (p.eval c)).mp
    (hasEpsDeltaLimit_polynomial_eval Set.univ p c)
  have hsub : (Set.univ : Set ℝ) ⊆ shiftedDom Set.univ c := fun _ _ ↦ trivial
  refine (hlim.mono_dom hsub).congr fun t ↦ ?_
  simp only [shiftedError_apply, Set.domRestrict_apply]

/-! ### Shifted binomial expansion and explicit $\delta$-constructions -/

/-- Shifted binomial coefficient
$b_j = \sum_{k=j}^{\deg p} a_k \binom{k}{j} c^{k - j}$ in the expansion
$p(c + t) - p(c) = \sum_{j=1}^{\deg p} b_j t^j$. -/
noncomputable def polyShiftCoeff (p : Polynomial ℝ) (c : ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc j p.natDegree, p.coeff k * (Nat.choose k j : ℝ) * c ^ (k - j)

/-- Unfolding equation for `polyShiftCoeff`. -/
theorem polyShiftCoeff_def (p : Polynomial ℝ) (c : ℝ) (j : ℕ) :
    polyShiftCoeff p c j =
      ∑ k ∈ Finset.Icc j p.natDegree, p.coeff k * (Nat.choose k j : ℝ) * c ^ (k - j) := by
  rfl

@[simp, grind =]
theorem polyShiftCoeff_apply (p : Polynomial ℝ) (c : ℝ) (j : ℕ) :
    polyShiftCoeff p c j =
      ∑ k ∈ Finset.Icc j p.natDegree, p.coeff k * (Nat.choose k j : ℝ) * c ^ (k - j) := by
  rfl

private lemma add_pow_sub_pow_eq_sum_Icc (c t : ℝ) (k : ℕ) :
    (c + t) ^ k - c ^ k =
      ∑ j ∈ Finset.Icc 1 k, (Nat.choose k j : ℝ) * c ^ (k - j) * t ^ j := by
  have hpart : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 k := by
    simp only [Finset.mem_Icc]
    omega
  rw [add_comm c t, add_pow, hpart, Finset.sum_insert h0]
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one,
    add_sub_cancel_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Shifted binomial expansion of a real polynomial around $c \in \mathbb{R}$:
$p(c + t) - p(c) = \sum_{j=1}^{\deg p} b_j t^j$. -/
theorem polynomial_eval_add_sub_eq_sum_polyShiftCoeff (p : Polynomial ℝ) (c t : ℝ) :
    p.eval (c + t) - p.eval c =
      ∑ j ∈ Finset.Icc 1 p.natDegree, polyShiftCoeff p c j * t ^ j := by
  rw [Polynomial.eval_eq_sum_range (c + t), Polynomial.eval_eq_sum_range c,
    ← Finset.sum_sub_distrib]
  have hterm :
      (∑ k ∈ Finset.range (p.natDegree + 1), (p.coeff k * (c + t) ^ k - p.coeff k * c ^ k)) =
        ∑ k ∈ Finset.range (p.natDegree + 1),
          ∑ j ∈ Finset.Icc 1 k, p.coeff k * (Nat.choose k j : ℝ) * c ^ (k - j) * t ^ j := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_sub, add_pow_sub_pow_eq_sum_Icc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hterm, Finset.sum_sigma']
  symm
  simp only [polyShiftCoeff_def, Finset.sum_mul]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx ⊢
    omega
  · rintro ⟨j₁, k₁⟩ _ ⟨j₂, k₂⟩ _ h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    exact Sigma.ext h.2 (heq_of_eq h.1)
  · rintro ⟨k, j⟩ hkj
    refine ⟨⟨j, k⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hkj ⊢
    omega
  · intro _ _
    rfl

/-- Triangle-inequality upper bound on the shifted polynomial output error:
$|p(c + t) - p(c)| \leq \sum_{j=1}^{\deg p} |b_j| |t|^j$. -/
theorem abs_polynomial_eval_add_sub_le (p : Polynomial ℝ) (c t : ℝ) :
    |p.eval (c + t) - p.eval c| ≤
      ∑ j ∈ Finset.Icc 1 p.natDegree, |polyShiftCoeff p c j| * |t| ^ j := by
  rw [polynomial_eval_add_sub_eq_sum_polyShiftCoeff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [abs_mul, abs_pow]

/-- For every constant polynomial $p(x) = a$, the shifted-coefficient sum
$\sum_{j=1}^{\deg p} |b_j|$ vanishes identically. -/
theorem sum_abs_polyShiftCoeff_const_eq_zero (a c : ℝ) :
    (∑ j ∈ Finset.Icc 1 (Polynomial.C a).natDegree, |polyShiftCoeff (Polynomial.C a) c j|) = 0 := by
  rw [Polynomial.natDegree_C]
  rfl

/-- Nonzero constant polynomials witness that $p \neq 0$ alone does not make
$\sum_{j=1}^{\deg p} |b_j|$ positive. -/
theorem exists_nonzero_poly_sum_abs_polyShiftCoeff_eq_zero :
    ∃ p : Polynomial ℝ,
      p ≠ 0 ∧ ∀ c : ℝ, (∑ j ∈ Finset.Icc 1 p.natDegree, |polyShiftCoeff p c j|) = 0 :=
  ⟨Polynomial.C 1, Polynomial.C_ne_zero.mpr one_ne_zero, sum_abs_polyShiftCoeff_const_eq_zero 1⟩

/-- The top shifted binomial coefficient $b_{\deg p}$ equals the leading coefficient of $p$. -/
theorem polyShiftCoeff_natDegree (p : Polynomial ℝ) (c : ℝ) :
    polyShiftCoeff p c p.natDegree = p.leadingCoeff := by
  rw [polyShiftCoeff_def, Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
    Nat.sub_self, pow_zero, mul_one, mul_one, Polynomial.coeff_natDegree]

/-- For every non-constant polynomial ($0 < \deg p$), the sum $\sum_{j=1}^{\deg p} |b_j|$ is
strictly positive at every center $c \in \mathbb{R}$. -/
theorem sum_abs_polyShiftCoeff_pos_of_natDegree_pos {p : Polynomial ℝ}
    (hdeg : 0 < p.natDegree) (c : ℝ) :
    0 < ∑ j ∈ Finset.Icc 1 p.natDegree, |polyShiftCoeff p c j| := by
  have hp_ne : p ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hdeg
  have hlead_pos : 0 < |polyShiftCoeff p c p.natDegree| := by
    rw [polyShiftCoeff_natDegree]
    exact abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
  have hmem : p.natDegree ∈ Finset.Icc 1 p.natDegree :=
    Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hdeg, le_rfl⟩
  exact lt_of_lt_of_le hlead_pos
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (polyShiftCoeff p c j)) hmem)

/-- Linear-factorization input threshold
$\delta = \min\{1, \varepsilon / \sum_{j=1}^{\deg p} |b_j|\}$ for centered-at-zero polynomial
continuity. -/
noncomputable def polyDeltaLinear (p : Polynomial ℝ) (c ε : ℝ) : ℝ :=
  min 1 (ε / ∑ j ∈ Finset.Icc 1 p.natDegree, |polyShiftCoeff p c j|)

/-- Unfolding equation for `polyDeltaLinear`. -/
theorem polyDeltaLinear_def (p : Polynomial ℝ) (c ε : ℝ) :
    polyDeltaLinear p c ε =
      min 1 (ε / ∑ j ∈ Finset.Icc 1 p.natDegree, |polyShiftCoeff p c j|) := by
  rfl

/-- Positivity of `polyDeltaLinear p c ε` for non-constant $p$ and $\varepsilon > 0$. -/
theorem polyDeltaLinear_pos {p : Polynomial ℝ} (hdeg : 0 < p.natDegree) (c : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    0 < polyDeltaLinear p c ε :=
  lt_min zero_lt_one (div_pos hε (sum_abs_polyShiftCoeff_pos_of_natDegree_pos hdeg c))

/-- Explicit output-error bound for the linear-factorization threshold `polyDeltaLinear`:
for any non-constant polynomial $p$ and $\varepsilon > 0$,
$|t| < \mathrm{polyDeltaLinear}(p, c, \varepsilon)$ implies $|p(c + t) - p(c)| < \varepsilon$. -/
theorem abs_polynomial_eval_add_sub_lt_of_lt_polyDeltaLinear {p : Polynomial ℝ}
    (hdeg : 0 < p.natDegree) (c : ℝ) {ε t : ℝ} (hε : 0 < ε)
    (ht : |t| < polyDeltaLinear p c ε) :
    |p.eval (c + t) - p.eval c| < ε := by
  let S : ℝ := ∑ j ∈ Finset.Icc 1 p.natDegree, |polyShiftCoeff p c j|
  let δ : ℝ := polyDeltaLinear p c ε
  have hS_pos : 0 < S := sum_abs_polyShiftCoeff_pos_of_natDegree_pos hdeg c
  have hδ_pos : 0 < δ := polyDeltaLinear_pos hdeg c hε
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_div : δ ≤ ε / S := min_le_right _ _
  have hsum_le :
      (∑ j ∈ Finset.Icc 1 p.natDegree, |polyShiftCoeff p c j| * |t| ^ j) ≤
        |t| * ∑ j ∈ Finset.Icc 1 p.natDegree, |polyShiftCoeff p c j| * δ ^ (j - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_pos : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_eq : j = j - 1 + 1 := (Nat.sub_add_cancel hj_pos).symm
    have hpow : |t| ^ j ≤ |t| * δ ^ (j - 1) := by
      conv_lhs => rw [hj_eq, pow_succ']
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg t) ht.le (j - 1)) (abs_nonneg t)
    calc |polyShiftCoeff p c j| * |t| ^ j
        ≤ |polyShiftCoeff p c j| * (|t| * δ ^ (j - 1)) :=
          mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      _ = |t| * (|polyShiftCoeff p c j| * δ ^ (j - 1)) := by ring
  have hδ_sum_le :
      (∑ j ∈ Finset.Icc 1 p.natDegree, |polyShiftCoeff p c j| * δ ^ (j - 1)) ≤ S := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc |polyShiftCoeff p c j| * δ ^ (j - 1)
        ≤ |polyShiftCoeff p c j| * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hδ_pos.le hδ_le_one) (abs_nonneg _)
      _ = |polyShiftCoeff p c j| := mul_one _
  calc |p.eval (c + t) - p.eval c|
      ≤ ∑ j ∈ Finset.Icc 1 p.natDegree, |polyShiftCoeff p c j| * |t| ^ j :=
        abs_polynomial_eval_add_sub_le p c t
    _ ≤ |t| * ∑ j ∈ Finset.Icc 1 p.natDegree, |polyShiftCoeff p c j| * δ ^ (j - 1) := hsum_le
    _ ≤ |t| * S := mul_le_mul_of_nonneg_left hδ_sum_le (abs_nonneg t)
    _ < δ * S := mul_lt_mul_of_pos_right ht hS_pos
    _ ≤ (ε / S) * S := mul_le_mul_of_nonneg_right hδ_le_div hS_pos.le
    _ = ε := div_mul_cancel₀ ε hS_pos.ne'

/-- Finset of indices $j \in \{1, \dots, \deg p\}$ for which the shifted binomial coefficient
$b_j$ is nonzero. -/
noncomputable def polyShiftSupport (p : Polynomial ℝ) (c : ℝ) : Finset ℕ :=
  let _ : DecidablePred (fun j ↦ polyShiftCoeff p c j ≠ 0) := Classical.decPred _
  (Finset.Icc 1 p.natDegree).filter (fun j ↦ polyShiftCoeff p c j ≠ 0)

/-- Unfolding characterization of `polyShiftSupport`. -/
theorem polyShiftSupport_def (p : Polynomial ℝ) (c : ℝ) :
    polyShiftSupport p c =
      @Finset.filter ℕ (fun j ↦ polyShiftCoeff p c j ≠ 0) (Classical.decPred _)
        (Finset.Icc 1 p.natDegree) := by
  rfl

@[simp, grind =]
theorem mem_polyShiftSupport {p : Polynomial ℝ} {c : ℝ} {j : ℕ} :
    j ∈ polyShiftSupport p c ↔ j ∈ Finset.Icc 1 p.natDegree ∧ polyShiftCoeff p c j ≠ 0 := by
  rw [polyShiftSupport_def]
  exact @Finset.mem_filter ℕ _ (Classical.decPred _) _ j

/-- For any non-constant polynomial $p$, the top index $\deg p$ belongs to
`polyShiftSupport p c`. -/
theorem natDegree_mem_polyShiftSupport {p : Polynomial ℝ} (hdeg : 0 < p.natDegree) (c : ℝ) :
    p.natDegree ∈ polyShiftSupport p c := by
  rw [mem_polyShiftSupport, polyShiftCoeff_natDegree]
  exact ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hdeg, le_rfl⟩,
    Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hdeg)⟩

/-- For any non-constant polynomial $p$, `polyShiftSupport p c` is nonempty. -/
theorem polyShiftSupport_nonempty {p : Polynomial ℝ} (hdeg : 0 < p.natDegree) (c : ℝ) :
    (polyShiftSupport p c).Nonempty :=
  ⟨p.natDegree, natDegree_mem_polyShiftSupport hdeg c⟩

/-- Root-minimum input threshold
$\delta = \min \{ (\varepsilon / (n |b_j|))^{1/j} \mid 1 \leq j \leq n,\, b_j \neq 0 \}$
for centered-at-zero polynomial continuity (taking value $0$ when `polyShiftSupport p c` is
empty). -/
noncomputable def polyDeltaRoot (p : Polynomial ℝ) (c ε : ℝ) : ℝ :=
  if h : (polyShiftSupport p c).Nonempty then
    (polyShiftSupport p c).inf' h fun j ↦
      (ε / ((p.natDegree : ℝ) * |polyShiftCoeff p c j|)) ^ ((1 : ℝ) / (j : ℝ))
  else 0

/-- Unfolding equation for `polyDeltaRoot`. -/
theorem polyDeltaRoot_def (p : Polynomial ℝ) (c ε : ℝ) :
    polyDeltaRoot p c ε =
      if h : (polyShiftSupport p c).Nonempty then
        (polyShiftSupport p c).inf' h fun j ↦
          (ε / ((p.natDegree : ℝ) * |polyShiftCoeff p c j|)) ^ ((1 : ℝ) / (j : ℝ))
      else 0 := by
  rfl

/-- Representation of `polyDeltaRoot` as `Finset.inf'` over `polyShiftSupport p c` for non-constant
polynomials. -/
theorem polyDeltaRoot_eq_inf' {p : Polynomial ℝ} (hdeg : 0 < p.natDegree) (c ε : ℝ) :
    polyDeltaRoot p c ε =
      (polyShiftSupport p c).inf' (polyShiftSupport_nonempty hdeg c) fun j ↦
        (ε / ((p.natDegree : ℝ) * |polyShiftCoeff p c j|)) ^ ((1 : ℝ) / (j : ℝ)) := by
  rw [polyDeltaRoot_def]
  have _ : (polyShiftSupport p c).Nonempty := polyShiftSupport_nonempty hdeg c
  split_ifs
  rfl

/-- Positivity of `polyDeltaRoot p c ε` for non-constant $p$ and $\varepsilon > 0$. -/
theorem polyDeltaRoot_pos {p : Polynomial ℝ} (hdeg : 0 < p.natDegree) (c : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    0 < polyDeltaRoot p c ε := by
  rw [polyDeltaRoot_eq_inf' hdeg c ε, Finset.lt_inf'_iff]
  intro j hj
  obtain ⟨_, hbj⟩ := mem_polyShiftSupport.mp hj
  have hn_pos : 0 < (p.natDegree : ℝ) := Nat.cast_pos.mpr hdeg
  have hbj_pos : 0 < |polyShiftCoeff p c j| := abs_pos.mpr hbj
  exact Real.rpow_pos_of_pos (div_pos hε (mul_pos hn_pos hbj_pos)) _

/-- Explicit output-error bound for the root-minimum threshold `polyDeltaRoot`:
for any non-constant polynomial $p$ and $\varepsilon > 0$,
$|t| < \mathrm{polyDeltaRoot}(p, c, \varepsilon)$ implies $|p(c + t) - p(c)| < \varepsilon$. -/
theorem abs_polynomial_eval_add_sub_lt_of_lt_polyDeltaRoot {p : Polynomial ℝ}
    (hdeg : 0 < p.natDegree) (c : ℝ) {ε t : ℝ} (hε : 0 < ε)
    (ht : |t| < polyDeltaRoot p c ε) :
    |p.eval (c + t) - p.eval c| < ε := by
  let δ : ℝ := polyDeltaRoot p c ε
  have hδ_pos : 0 < δ := polyDeltaRoot_pos hdeg c hε
  have hn_pos : 0 < (p.natDegree : ℝ) := Nat.cast_pos.mpr hdeg
  have hsum_lt :
      (∑ j ∈ Finset.Icc 1 p.natDegree, |polyShiftCoeff p c j| * |t| ^ j) <
        ∑ j ∈ Finset.Icc 1 p.natDegree, |polyShiftCoeff p c j| * δ ^ j := by
    refine Finset.sum_lt_sum ?_ ⟨p.natDegree,
      Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hdeg, le_rfl⟩, ?_⟩
    · intro j _
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht.le j) (abs_nonneg _)
    · have hlead_pos : 0 < |polyShiftCoeff p c p.natDegree| := by
        rw [polyShiftCoeff_natDegree]
        exact abs_pos.mpr
          (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hdeg))
      exact mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ ht (abs_nonneg t) hdeg.ne') hlead_pos
  have hterm_le :
      ∀ j ∈ Finset.Icc 1 p.natDegree,
        |polyShiftCoeff p c j| * δ ^ j ≤ ε / (p.natDegree : ℝ) := by
    intro j hj
    rcases eq_or_ne (polyShiftCoeff p c j) 0 with hbj0 | hbj
    · rw [hbj0, abs_zero, zero_mul]
      exact (div_pos hε hn_pos).le
    · have hj_mem : j ∈ polyShiftSupport p c := mem_polyShiftSupport.mpr ⟨hj, hbj⟩
      have hδ_le :
          δ ≤ (ε / ((p.natDegree : ℝ) * |polyShiftCoeff p c j|)) ^ ((1 : ℝ) / (j : ℝ)) := by
        rw [show δ = polyDeltaRoot p c ε from rfl, polyDeltaRoot_eq_inf' hdeg c ε]
        exact Finset.inf'_le _ hj_mem
      have hbj_pos : 0 < |polyShiftCoeff p c j| := abs_pos.mpr hbj
      have hbase_pos : 0 < ε / ((p.natDegree : ℝ) * |polyShiftCoeff p c j|) :=
        div_pos hε (mul_pos hn_pos hbj_pos)
      have hj_pos : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpow_le : δ ^ j ≤ ε / ((p.natDegree : ℝ) * |polyShiftCoeff p c j|) := by
        calc δ ^ j
            ≤ ((ε / ((p.natDegree : ℝ) * |polyShiftCoeff p c j|)) ^ ((1 : ℝ) / (j : ℝ))) ^ j :=
              pow_le_pow_left₀ hδ_pos.le hδ_le j
          _ = ((ε / ((p.natDegree : ℝ) * |polyShiftCoeff p c j|)) ^
                ((1 : ℝ) / (j : ℝ))) ^ (j : ℝ) :=
              (Real.rpow_natCast _ j).symm
          _ = (ε / ((p.natDegree : ℝ) * |polyShiftCoeff p c j|)) ^
                (((1 : ℝ) / (j : ℝ)) * (j : ℝ)) :=
              (Real.rpow_mul hbase_pos.le _ _).symm
          _ = (ε / ((p.natDegree : ℝ) * |polyShiftCoeff p c j|)) ^ (1 : ℝ) := by
              rw [one_div_mul_cancel hj_ne]
          _ = ε / ((p.natDegree : ℝ) * |polyShiftCoeff p c j|) := Real.rpow_one _
      calc |polyShiftCoeff p c j| * δ ^ j
          ≤ |polyShiftCoeff p c j| * (ε / ((p.natDegree : ℝ) * |polyShiftCoeff p c j|)) :=
            mul_le_mul_of_nonneg_left hpow_le hbj_pos.le
        _ = ε / (p.natDegree : ℝ) := by
            field_simp [hbj_pos.ne', hn_pos.ne']
  calc |p.eval (c + t) - p.eval c|
      ≤ ∑ j ∈ Finset.Icc 1 p.natDegree, |polyShiftCoeff p c j| * |t| ^ j :=
        abs_polynomial_eval_add_sub_le p c t
    _ < ∑ j ∈ Finset.Icc 1 p.natDegree, |polyShiftCoeff p c j| * δ ^ j := hsum_lt
    _ ≤ ∑ _j ∈ Finset.Icc 1 p.natDegree, ε / (p.natDegree : ℝ) := Finset.sum_le_sum hterm_le
    _ = ((Finset.Icc 1 p.natDegree).card : ℝ) * (ε / (p.natDegree : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (p.natDegree : ℝ) * (ε / (p.natDegree : ℝ)) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
    _ = ε := mul_div_cancel₀ ε hn_pos.ne'

/-! ### Worked quadratic polynomial limit example -/

/-- Worked quadratic limit: $\lim_{x \to 1} (x^2 + 3x) = 4$ on any subset
$A \subseteq \mathbb{R}$. -/
theorem hasEpsDeltaLimit_example_quad (A : Set ℝ) :
    HasEpsDeltaLimit (fun x : A ↦ (x : ℝ) ^ 2 + 3 * (x : ℝ)) 1 4 := by
  let p : Polynomial ℝ := Polynomial.X ^ 2 + Polynomial.C (3 : ℝ) * Polynomial.X
  have hp := hasEpsDeltaLimit_polynomial_eval A p 1
  have heval : ∀ y : ℝ, p.eval y = y ^ 2 + 3 * y := fun y ↦ by simp [p]
  rw [heval 1] at hp
  norm_num at hp
  exact hp.congr fun x ↦ heval (x : ℝ)

/-- Shifted algebraic identity for the quadratic limit at $c = 1$:
$(1 + t)^2 + 3(1 + t) - 4 = t^2 + 5t$. -/
theorem example_quad_shifted_eq (t : ℝ) :
    (1 + t) ^ 2 + 3 * (1 + t) - 4 = t ^ 2 + 5 * t := by
  ring

/-- Linear-factorization $\delta$-bound for the worked quadratic limit: if $\varepsilon > 0$ and
$0 < |t| < \min\{1, \varepsilon / 6\}$, then $|t^2 + 5t| < \varepsilon$. -/
theorem example_quad_delta_two_bound {ε t : ℝ} (hε : 0 < ε)
    (ht : 0 < |t| ∧ |t| < min 1 (ε / 6)) :
    |t ^ 2 + 5 * t| < ε := by
  let δ : ℝ := min 1 (ε / 6)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by norm_num))
  calc |t ^ 2 + 5 * t|
      ≤ |t ^ 2| + |5 * t| := abs_add_le _ _
    _ = |t| ^ 2 + 5 * |t| := by
        rw [abs_pow, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)]
    _ < δ ^ 2 + 5 * δ :=
        add_lt_add (pow_lt_pow_left₀ ht.2 (abs_nonneg t) two_ne_zero)
          (mul_lt_mul_of_pos_left ht.2 (by norm_num))
    _ = δ * (δ + 5) := by ring
    _ ≤ δ * (1 + 5) :=
        mul_le_mul_of_nonneg_left (add_le_add_left (min_le_left 1 (ε / 6)) 5) hδ_pos.le
    _ = 6 * δ := by ring
    _ ≤ 6 * (ε / 6) := mul_le_mul_of_nonneg_left (min_le_right 1 (ε / 6)) (by norm_num)
    _ = ε := by ring

/-- Counterexample showing that the literal threshold
$\delta = \min\{(\varepsilon / 2)^{1/2}, (\varepsilon / 10)^{1/2}\}$ does not force
$|(1 + t)^2 + 3(1 + t) - 4| < \varepsilon$ (witnessed at $\varepsilon = 1/10$, $t = 1/20$). -/
theorem not_example_quad_paper_delta_one :
    ∃ ε > (0 : ℝ), ∃ t : ℝ,
      0 < |t| ∧ |t| < min ((ε / 2) ^ ((1 : ℝ) / 2)) ((ε / 10) ^ ((1 : ℝ) / 2)) ∧
        ¬ |(1 + t) ^ 2 + 3 * (1 + t) - 4| < ε := by
  refine ⟨1 / 10, by norm_num, 1 / 20, ?_, ?_, ?_⟩
  · norm_num
  · have h_tenth : (((1 : ℝ) / 10 / 10) ^ ((1 : ℝ) / 2)) = 1 / 10 := by
      have hsq : (1 : ℝ) / 10 / 10 = ((1 : ℝ) / 10) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      rw [hsq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 10)]
      norm_num
    have h_le :
        (((1 : ℝ) / 10 / 10) ^ ((1 : ℝ) / 2)) ≤ (((1 : ℝ) / 10 / 2) ^ ((1 : ℝ) / 2)) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have hmin_eq :
        min (((1 : ℝ) / 10 / 2) ^ ((1 : ℝ) / 2)) (((1 : ℝ) / 10 / 10) ^ ((1 : ℝ) / 2)) =
          1 / 10 := by
      rw [min_eq_right h_le, h_tenth]
    rw [hmin_eq]
    norm_num
  · norm_num

/-- Repaired root-minimum $\delta$-bound for the worked quadratic limit: if $\varepsilon > 0$ and
$0 < |t| < \min\{(\varepsilon / 2)^{1/2}, \varepsilon / 10\}$, then $|t^2 + 5t| < \varepsilon$. -/
theorem example_quad_repaired_delta_one_bound {ε t : ℝ} (hε : 0 < ε)
    (ht : 0 < |t| ∧ |t| < min ((ε / 2) ^ ((1 : ℝ) / 2)) (ε / 10)) :
    |t ^ 2 + 5 * t| < ε := by
  have ht_sq : |t| ^ 2 < ε / 2 := by
    have hlt₁ : |t| < (ε / 2) ^ ((1 : ℝ) / 2) := lt_of_lt_of_le ht.2 (min_le_left _ _)
    calc |t| ^ 2
        < ((ε / 2) ^ ((1 : ℝ) / 2)) ^ 2 := pow_lt_pow_left₀ hlt₁ (abs_nonneg t) two_ne_zero
      _ = ((ε / 2) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      _ = (ε / 2) ^ (((1 : ℝ) / 2) * 2) := (Real.rpow_mul (half_pos hε).le _ _).symm
      _ = (ε / 2) ^ (1 : ℝ) := by norm_num
      _ = ε / 2 := Real.rpow_one _
  have ht_lin : 5 * |t| < ε / 2 := by
    have hlt₂ : |t| < ε / 10 := lt_of_lt_of_le ht.2 (min_le_right _ _)
    calc 5 * |t|
        < 5 * (ε / 10) := mul_lt_mul_of_pos_left hlt₂ (by norm_num)
      _ = ε / 2 := by ring
  calc |t ^ 2 + 5 * t|
      ≤ |t ^ 2| + |5 * t| := abs_add_le _ _
    _ = |t| ^ 2 + 5 * |t| := by
        rw [abs_pow, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)]
    _ < ε / 2 + ε / 2 := add_lt_add ht_sq ht_lin
    _ = ε := add_halves ε

/-! ### Punctured-neighborhood positivity and continuity of rational functions -/

/-- For any polynomial $p \in \mathbb{R}[X]$ and $c \in \mathbb{R}$ with $p(c) \neq 0$, there
exists $\delta > 0$ such that $0 < |t| < \delta$ implies $|p(c)| / 2 < |p(c + t)|$. -/
theorem exists_delta_abs_polynomial_eval_add_gt_half (p : Polynomial ℝ) {c : ℝ}
    (hc : p.eval c ≠ 0) :
    ∃ δ > 0, ∀ t : ℝ, 0 < |t| ∧ |t| < δ → |p.eval c| / 2 < |p.eval (c + t)| := by
  have hhalf_pos : 0 < |p.eval c| / 2 := half_pos (abs_pos.mpr hc)
  obtain ⟨δ, hδ, hlt⟩ :=
    (isFizzle_def _).mp (isFizzle_polynomial_shifted p c) (|p.eval c| / 2) hhalf_pos
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have herr : |p.eval (c + t) - p.eval c| < |p.eval c| / 2 := by
    simpa only [Set.domRestrict_apply] using hlt ⟨t, trivial⟩ ht
  have hrev : |p.eval c| - |p.eval (c + t)| ≤ |p.eval (c + t) - p.eval c| := by
    rw [abs_sub_comm]
    exact abs_sub_abs_le_abs_sub (p.eval c) (p.eval (c + t))
  linarith

/-- For any polynomial $p \in \mathbb{R}[X]$ and $c \in \mathbb{R}$ with $p(c) \neq 0$, there
exist $r > 0$ and $\delta > 0$ such that $0 < |t| < \delta$ implies $r < |p(c + t)|$. -/
theorem exists_pos_lower_bound_polynomial_eval_add (p : Polynomial ℝ) {c : ℝ}
    (hc : p.eval c ≠ 0) :
    ∃ r > 0, ∃ δ > 0, ∀ t : ℝ, 0 < |t| ∧ |t| < δ → r < |p.eval (c + t)| :=
  ⟨|p.eval c| / 2, half_pos (abs_pos.mpr hc), exists_delta_abs_polynomial_eval_add_gt_half p hc⟩

/-- Algebraic output-error bound for shifted rational functions: whenever $q(c) \neq 0$ and
$0 < r < |q(c + t)|$,
$|p(c + t) / q(c + t) - p(c) / q(c)| \leq \frac{1}{r}\bigl(|p(c + t) - p(c)| +
\frac{|p(c)|}{|q(c)|} |q(c + t) - q(c)|\bigr)$. -/
theorem abs_rational_eval_add_sub_le (p q : Polynomial ℝ) {c t r : ℝ}
    (hqc : q.eval c ≠ 0) (hr : 0 < r) (hqt : r < |q.eval (c + t)|) :
    |p.eval (c + t) / q.eval (c + t) - p.eval c / q.eval c| ≤
      (1 / r) * (|p.eval (c + t) - p.eval c| +
        (|p.eval c| / |q.eval c|) * |q.eval (c + t) - q.eval c|) := by
  have hqt_pos : 0 < |q.eval (c + t)| := lt_trans hr hqt
  have hqt_ne : q.eval (c + t) ≠ 0 := abs_pos.mp hqt_pos
  have hdecomp :
      p.eval (c + t) / q.eval (c + t) - p.eval c / q.eval c =
        (p.eval (c + t) - p.eval c) / q.eval (c + t) -
          (p.eval c / q.eval c) * ((q.eval (c + t) - q.eval c) / q.eval (c + t)) := by
    field_simp [hqc, hqt_ne]
    ring
  have hinv_le : 1 / |q.eval (c + t)| ≤ 1 / r := one_div_le_one_div_of_le hr hqt.le
  have hnonneg :
      0 ≤ |p.eval (c + t) - p.eval c| +
        (|p.eval c| / |q.eval c|) * |q.eval (c + t) - q.eval c| := by
    positivity
  rw [hdecomp]
  calc |(p.eval (c + t) - p.eval c) / q.eval (c + t) -
          (p.eval c / q.eval c) * ((q.eval (c + t) - q.eval c) / q.eval (c + t))|
      ≤ |(p.eval (c + t) - p.eval c) / q.eval (c + t)| +
          |(p.eval c / q.eval c) * ((q.eval (c + t) - q.eval c) / q.eval (c + t))| :=
        abs_sub _ _
    _ = (1 / |q.eval (c + t)|) *
          (|p.eval (c + t) - p.eval c| +
            (|p.eval c| / |q.eval c|) * |q.eval (c + t) - q.eval c|) := by
        simp only [abs_div, abs_mul]
        ring
    _ ≤ (1 / r) *
          (|p.eval (c + t) - p.eval c| +
            (|p.eval c| / |q.eval c|) * |q.eval (c + t) - q.eval c|) :=
        mul_le_mul_of_nonneg_right hinv_le hnonneg

/-- Centered-at-zero rational continuity proved directly from the shifted error bound:
for any polynomials $p, q \in \mathbb{R}[X]$ and $c \in \mathbb{R}$ with $q(c) \neq 0$,
$t \mapsto p(c + t) / q(c + t) - p(c) / q(c)$ is a fizzle function on $\mathbb{R}$. -/
theorem isFizzle_rational_shifted (p q : Polynomial ℝ) {c : ℝ} (hqc : q.eval c ≠ 0) :
    IsFizzle (Set.univ.domRestrict
      (fun t : ℝ ↦ p.eval (c + t) / q.eval (c + t) - p.eval c / q.eval c)) := by
  rw [isFizzle_def]
  intro ε hε
  obtain ⟨r, hr, δ₁, hδ₁, hqr⟩ := exists_pos_lower_bound_polynomial_eval_add q hqc
  obtain ⟨δ₂, hδ₂, hp_lt⟩ :=
    (isFizzle_def _).mp (isFizzle_polynomial_shifted p c) (r / 2 * ε)
      (mul_pos (half_pos hr) hε)
  rcases eq_or_ne (p.eval c) 0 with hpc0 | hpc
  · refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ⟨hne, hlt⟩ ↦ ?_⟩
    have ht₁ : r < |q.eval (c + (t : ℝ))| :=
      hqr (t : ℝ) ⟨hne, lt_of_lt_of_le hlt (min_le_left _ _)⟩
    have ht₂ : |p.eval (c + (t : ℝ)) - p.eval c| < r / 2 * ε := by
      simpa only [Set.domRestrict_apply] using
        hp_lt t ⟨hne, lt_of_lt_of_le hlt (min_le_right _ _)⟩
    rw [Set.domRestrict_apply]
    calc |p.eval (c + (t : ℝ)) / q.eval (c + (t : ℝ)) - p.eval c / q.eval c|
        ≤ (1 / r) * (|p.eval (c + (t : ℝ)) - p.eval c| +
            (|p.eval c| / |q.eval c|) * |q.eval (c + (t : ℝ)) - q.eval c|) :=
          abs_rational_eval_add_sub_le p q hqc hr ht₁
      _ = (1 / r) * |p.eval (c + (t : ℝ)) - p.eval c| := by
          rw [hpc0, abs_zero, zero_div, zero_mul, add_zero]
      _ < (1 / r) * (r / 2 * ε) := mul_lt_mul_of_pos_left ht₂ (one_div_pos.mpr hr)
      _ = ε / 2 := by
          field_simp [hr.ne']
      _ < ε := half_lt_self hε
  · have hpc_pos : 0 < |p.eval c| := abs_pos.mpr hpc
    have hqc_pos : 0 < |q.eval c| := abs_pos.mpr hqc
    have hthresh_pos : 0 < r * |q.eval c| / (2 * |p.eval c|) * ε :=
      mul_pos (div_pos (mul_pos hr hqc_pos) (mul_pos two_pos hpc_pos)) hε
    obtain ⟨δ₃, hδ₃, hq_lt⟩ :=
      (isFizzle_def _).mp (isFizzle_polynomial_shifted q c)
        (r * |q.eval c| / (2 * |p.eval c|) * ε) hthresh_pos
    refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun t ⟨hne, hlt⟩ ↦ ?_⟩
    have ht₁ : r < |q.eval (c + (t : ℝ))| :=
      hqr (t : ℝ) ⟨hne, lt_of_lt_of_le hlt (min_le_left _ _)⟩
    have hlt₂₃ : |(t : ℝ)| < min δ₂ δ₃ := lt_of_lt_of_le hlt (min_le_right _ _)
    have ht₂ : |p.eval (c + (t : ℝ)) - p.eval c| < r / 2 * ε := by
      simpa only [Set.domRestrict_apply] using
        hp_lt t ⟨hne, lt_of_lt_of_le hlt₂₃ (min_le_left _ _)⟩
    have ht₃ : |q.eval (c + (t : ℝ)) - q.eval c| < r * |q.eval c| / (2 * |p.eval c|) * ε := by
      simpa only [Set.domRestrict_apply] using
        hq_lt t ⟨hne, lt_of_lt_of_le hlt₂₃ (min_le_right _ _)⟩
    rw [Set.domRestrict_apply]
    calc |p.eval (c + (t : ℝ)) / q.eval (c + (t : ℝ)) - p.eval c / q.eval c|
        ≤ (1 / r) * (|p.eval (c + (t : ℝ)) - p.eval c| +
            (|p.eval c| / |q.eval c|) * |q.eval (c + (t : ℝ)) - q.eval c|) :=
          abs_rational_eval_add_sub_le p q hqc hr ht₁
      _ < (1 / r) * (r / 2 * ε +
            (|p.eval c| / |q.eval c|) * (r * |q.eval c| / (2 * |p.eval c|) * ε)) :=
          mul_lt_mul_of_pos_left
            (add_lt_add ht₂ (mul_lt_mul_of_pos_left ht₃ (div_pos hpc_pos hqc_pos)))
            (one_div_pos.mpr hr)
      _ = ε := by
          field_simp [hr.ne', hpc_pos.ne', hqc_pos.ne']
          ring

/-- Continuity of rational functions on any subset $A \subseteq \mathbb{R}$: for any polynomials
$p, q \in \mathbb{R}[X]$ and $c \in \mathbb{R}$ with $q(c) \neq 0$,
$\lim_{x \to c} p(x) / q(x) = p(c) / q(c)$. -/
theorem hasEpsDeltaLimit_rational_eval (A : Set ℝ) (p q : Polynomial ℝ) {c : ℝ}
    (hqc : q.eval c ≠ 0) :
    HasEpsDeltaLimit (fun x : A ↦ p.eval (x : ℝ) / q.eval (x : ℝ)) c (p.eval c / q.eval c) :=
  (hasEpsDeltaLimit_polynomial_eval A p c).div (hasEpsDeltaLimit_polynomial_eval A q c) hqc

/-- Continuity of rational functions on their non-vanishing domain `nonzeroSubdom` via `divOn`:
for any polynomials $p, q \in \mathbb{R}[X]$ and $c \in \mathbb{R}$ with $q(c) \neq 0$,
$\lim_{x \to c} \mathrm{divOn}(p, q)(x) = p(c) / q(c)$. -/
theorem hasEpsDeltaLimit_rational_divOn (p q : Polynomial ℝ) {c : ℝ}
    (hqc : q.eval c ≠ 0) :
    HasEpsDeltaLimit
      (divOn (Set.univ.domRestrict fun x ↦ p.eval x) (Set.univ.domRestrict fun x ↦ q.eval x))
      c (p.eval c / q.eval c) :=
  (hasEpsDeltaLimit_polynomial_eval Set.univ p c).divOn
    (hasEpsDeltaLimit_polynomial_eval Set.univ q c) hqc

/-! ### Worked rational limit example -/

/-- Worked rational function $x \mapsto \frac{x + 1}{(x - 1)(x^2 + 1)}$. -/
noncomputable def exampleRational (x : ℝ) : ℝ :=
  (x + 1) / ((x - 1) * (x ^ 2 + 1))

/-- Unfolding equation for `exampleRational`. -/
theorem exampleRational_def (x : ℝ) :
    exampleRational x = (x + 1) / ((x - 1) * (x ^ 2 + 1)) := by
  rfl

@[simp, grind =]
theorem exampleRational_apply (x : ℝ) :
    exampleRational x = (x + 1) / ((x - 1) * (x ^ 2 + 1)) := by
  rfl

/-- Shifted algebraic identity for `exampleRational` at $c = 2$: whenever $1 + t \neq 0$,
$\mathrm{exampleRational}(2 + t) - \frac{3}{5} =
\frac{-22 t - 15 t^2 - 3 t^3}{5 (1 + t)((2 + t)^2 + 1)}$. -/
theorem exampleRational_shifted_sub_eq {t : ℝ} (ht : 1 + t ≠ 0) :
    exampleRational (2 + t) - 3 / 5 =
      (-22 * t - 15 * t ^ 2 - 3 * t ^ 3) / (5 * (1 + t) * ((2 + t) ^ 2 + 1)) := by
  rw [exampleRational_apply, show (2 + t) - 1 = 1 + t by ring]
  have hsq_ne : (2 + t) ^ 2 + 1 ≠ 0 := by positivity
  field_simp [ht, hsq_ne]
  ring

/-- Triangle-inequality upper bound on $|\mathrm{exampleRational}(2 + t) - 3 / 5|$ into five
elementary factors whenever $1 + t \neq 0$. -/
theorem exampleRational_abs_shifted_sub_le {t : ℝ} (ht : 1 + t ≠ 0) :
    |exampleRational (2 + t) - 3 / 5| ≤
      (1 / 5) * (1 / |1 + t|) * (1 / ((2 + t) ^ 2 + 1)) *
        (22 + 15 * |t| + 3 * |t| ^ 2) * |t| := by
  rw [exampleRational_shifted_sub_eq ht]
  have hnum :
      |-22 * t - 15 * t ^ 2 - 3 * t ^ 3| ≤ (22 + 15 * |t| + 3 * |t| ^ 2) * |t| := by
    have hfac : -22 * t - 15 * t ^ 2 - 3 * t ^ 3 = -(22 + 15 * t + 3 * t ^ 2) * t := by ring
    rw [hfac, abs_mul, abs_neg]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg t)
    calc |22 + 15 * t + 3 * t ^ 2|
        ≤ |22 + 15 * t| + |3 * t ^ 2| := abs_add_le _ _
      _ ≤ (|22| + |15 * t|) + |3 * t ^ 2| := add_le_add_left (abs_add_le _ _) _
      _ = 22 + 15 * |t| + 3 * |t| ^ 2 := by
          rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 22), abs_mul,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 15), abs_mul,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_pow]
  have h1t_pos : 0 < |1 + t| := abs_pos.mpr ht
  have hsq_pos : 0 < (2 + t) ^ 2 + 1 := by positivity
  have hden_pos : 0 < 5 * |1 + t| * ((2 + t) ^ 2 + 1) :=
    mul_pos (mul_pos (by norm_num) h1t_pos) hsq_pos
  have hden_abs :
      |5 * (1 + t) * ((2 + t) ^ 2 + 1)| = 5 * |1 + t| * ((2 + t) ^ 2 + 1) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5), abs_of_pos hsq_pos]
  rw [abs_div, hden_abs]
  calc |-22 * t - 15 * t ^ 2 - 3 * t ^ 3| / (5 * |1 + t| * ((2 + t) ^ 2 + 1))
      ≤ ((22 + 15 * |t| + 3 * |t| ^ 2) * |t|) / (5 * |1 + t| * ((2 + t) ^ 2 + 1)) :=
        div_le_div_of_nonneg_right hnum hden_pos.le
    _ = (1 / 5) * (1 / |1 + t|) * (1 / ((2 + t) ^ 2 + 1)) *
          (22 + 15 * |t| + 3 * |t| ^ 2) * |t| := by
        field_simp [h1t_pos.ne', hsq_pos.ne']

/-- For every $|t| < 1 / 2$, $|1 + t| < 3 / 2$ forces $2 / 3 < 1 / |1 + t|$, showing that the
inverted inequality $1 / |1 + t| < 1 / 2$ never holds on $|t| < 1 / 2$. -/
theorem inv_abs_one_add_gt_two_thirds {t : ℝ} (ht : |t| < 1 / 2) :
    2 / 3 < 1 / |1 + t| := by
  obtain ⟨ht_lo, ht_hi⟩ := abs_lt.mp ht
  have hpos : 0 < 1 + t := by linarith
  have hlt : |1 + t| < 3 / 2 := by
    rw [abs_of_pos hpos]
    linarith
  calc (2 : ℝ) / 3
      = 1 / (3 / 2) := by norm_num
    _ < 1 / |1 + t| := one_div_lt_one_div_of_lt (abs_pos.mpr hpos.ne') hlt

/-- Corollary disproving $1 / |1 + t| < 1 / 2$ for every $t \in (-1 / 2, 1 / 2)$. -/
theorem not_inv_abs_one_add_lt_half {t : ℝ} (ht : |t| < 1 / 2) :
    ¬ (1 / |1 + t| < 1 / 2) :=
  not_lt_of_ge (le_trans (by norm_num : (1 : ℝ) / 2 ≤ 2 / 3)
    (inv_abs_one_add_gt_two_thirds ht).le)

/-- Correct reciprocal upper bound on $|t| < 1 / 2$: $|1 + t| > 1 / 2$ implies
$1 / |1 + t| < 2$. -/
theorem inv_abs_one_add_lt_two {t : ℝ} (ht : |t| < 1 / 2) :
    1 / |1 + t| < 2 := by
  have ht_lo : -(1 / 2) < t := (abs_lt.mp ht).1
  have hgt : 1 / 2 < |1 + t| := by
    have hpos : 0 < 1 + t := by linarith
    rw [abs_of_pos hpos]
    linarith
  calc 1 / |1 + t|
      < 1 / (1 / 2) := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1 / 2) hgt
    _ = 2 := by norm_num

/-- Validity of the threshold $\delta = \min\{1 / 2, \varepsilon / 4\}$ for `exampleRational`:
for any $\varepsilon > 0$ and $0 < |t| < \min\{1 / 2, \varepsilon / 4\}$,
$|\mathrm{exampleRational}(2 + t) - 3 / 5| < \varepsilon$ (since $(2 + t)^2 + 1 > 13 / 4$ on
$|t| < 1 / 2$ yields combined prefactor $242 / 65 < 4$). -/
theorem example_rational_paper_delta_bound {ε t : ℝ} (hε : 0 < ε)
    (ht : 0 < |t| ∧ |t| < min (1 / 2) (ε / 4)) :
    |exampleRational (2 + t) - 3 / 5| < ε := by
  let δ : ℝ := min (1 / 2) (ε / 4)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by norm_num))
  have ht_half : |t| < 1 / 2 := lt_of_lt_of_le ht.2 (min_le_left _ _)
  have ht_lo : -(1 / 2) < t := (abs_lt.mp ht_half).1
  have h1t_ne : 1 + t ≠ 0 := by linarith
  have hinv1 : 1 / |1 + t| ≤ 2 := (inv_abs_one_add_lt_two ht_half).le
  have hinv2 : 1 / ((2 + t) ^ 2 + 1) ≤ 4 / 13 := by
    have h2t : 3 / 2 < 2 + t := by linarith
    have hsq : (13 : ℝ) / 4 < (2 + t) ^ 2 + 1 := by nlinarith
    calc 1 / ((2 + t) ^ 2 + 1)
        ≤ 1 / (13 / 4) := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 13 / 4) hsq.le
      _ = 4 / 13 := by norm_num
  have hpoly : 22 + 15 * |t| + 3 * |t| ^ 2 ≤ 121 / 4 := by
    have hsq : |t| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht_half.le 2
    linarith
  have hprod_le :
      (1 / 5) * (1 / |1 + t|) * (1 / ((2 + t) ^ 2 + 1)) * (22 + 15 * |t| + 3 * |t| ^ 2) ≤
        242 / 65 := by
    have h₁ : (1 / 5 : ℝ) * (1 / |1 + t|) ≤ (1 / 5) * 2 :=
      mul_le_mul_of_nonneg_left hinv1 (by norm_num)
    have h₂ : (1 / 5 : ℝ) * (1 / |1 + t|) * (1 / ((2 + t) ^ 2 + 1)) ≤ (1 / 5) * 2 * (4 / 13) :=
      mul_le_mul h₁ hinv2 (by positivity) (by norm_num)
    calc (1 / 5 : ℝ) * (1 / |1 + t|) * (1 / ((2 + t) ^ 2 + 1)) * (22 + 15 * |t| + 3 * |t| ^ 2)
        ≤ (1 / 5) * 2 * (4 / 13) * (121 / 4) :=
          mul_le_mul h₂ hpoly (by positivity) (by norm_num)
      _ = 242 / 65 := by norm_num
  calc |exampleRational (2 + t) - 3 / 5|
      ≤ (1 / 5) * (1 / |1 + t|) * (1 / ((2 + t) ^ 2 + 1)) *
          (22 + 15 * |t| + 3 * |t| ^ 2) * |t| :=
        exampleRational_abs_shifted_sub_le h1t_ne
    _ ≤ (242 / 65) * |t| := mul_le_mul_of_nonneg_right hprod_le (abs_nonneg t)
    _ < (242 / 65) * δ := mul_lt_mul_of_pos_left ht.2 (by norm_num)
    _ ≤ 4 * δ := mul_le_mul_of_nonneg_right (by norm_num : (242 : ℝ) / 65 ≤ 4) hδ_pos.le
    _ ≤ 4 * (ε / 4) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    _ = ε := by ring

/-- Factor-by-factor $\delta$-bound using the loose bounds $1 / |1 + t| < 2$,
$1 / ((2 + t)^2 + 1) \leq 1$, and $22 + 15 |t| + 3 |t|^2 < 40$: for any $\varepsilon > 0$ and
$0 < |t| < \min\{1 / 2, \varepsilon / 16\}$,
$|\mathrm{exampleRational}(2 + t) - 3 / 5| < \varepsilon$. -/
theorem example_rational_factor_delta_bound {ε t : ℝ} (hε : 0 < ε)
    (ht : 0 < |t| ∧ |t| < min (1 / 2) (ε / 16)) :
    |exampleRational (2 + t) - 3 / 5| < ε := by
  let δ : ℝ := min (1 / 2) (ε / 16)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by norm_num))
  have hδ_le_one : δ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have ht_half : |t| < 1 / 2 := lt_of_lt_of_le ht.2 (min_le_left _ _)
  have ht_lo : -(1 / 2) < t := (abs_lt.mp ht_half).1
  have h1t_ne : 1 + t ≠ 0 := by linarith
  have hinv1 : 1 / |1 + t| ≤ 2 := (inv_abs_one_add_lt_two ht_half).le
  have hinv2 : 1 / ((2 + t) ^ 2 + 1) ≤ 1 := by
    have hge : 1 ≤ (2 + t) ^ 2 + 1 := by nlinarith
    simpa only [one_div_one] using one_div_le_one_div_of_le zero_lt_one hge
  have hpoly : 22 + 15 * |t| + 3 * |t| ^ 2 ≤ 40 := by
    have ht_le_δ : |t| ≤ δ := ht.2.le
    have hδ_sq : δ ^ 2 ≤ 1 := pow_le_one₀ hδ_pos.le hδ_le_one
    have ht_sq : |t| ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht_le_δ 2
    linarith
  have hprod_le :
      (1 / 5) * (1 / |1 + t|) * (1 / ((2 + t) ^ 2 + 1)) * (22 + 15 * |t| + 3 * |t| ^ 2) ≤ 16 := by
    have h₁ : (1 / 5 : ℝ) * (1 / |1 + t|) ≤ (1 / 5) * 2 :=
      mul_le_mul_of_nonneg_left hinv1 (by norm_num)
    have h₂ : (1 / 5 : ℝ) * (1 / |1 + t|) * (1 / ((2 + t) ^ 2 + 1)) ≤ (1 / 5) * 2 * 1 :=
      mul_le_mul h₁ hinv2 (by positivity) (by norm_num)
    calc (1 / 5 : ℝ) * (1 / |1 + t|) * (1 / ((2 + t) ^ 2 + 1)) * (22 + 15 * |t| + 3 * |t| ^ 2)
        ≤ (1 / 5) * 2 * 1 * 40 :=
          mul_le_mul h₂ hpoly (by positivity) (by norm_num)
      _ = 16 := by norm_num
  calc |exampleRational (2 + t) - 3 / 5|
      ≤ (1 / 5) * (1 / |1 + t|) * (1 / ((2 + t) ^ 2 + 1)) *
          (22 + 15 * |t| + 3 * |t| ^ 2) * |t| :=
        exampleRational_abs_shifted_sub_le h1t_ne
    _ ≤ 16 * |t| := mul_le_mul_of_nonneg_right hprod_le (abs_nonneg t)
    _ < 16 * δ := mul_lt_mul_of_pos_left ht.2 (by norm_num)
    _ ≤ 16 * (ε / 16) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    _ = ε := by ring

/-- Limit $\lim_{x \to 2} \mathrm{exampleRational}(x) = 3 / 5$ on $\mathbb{R}$, proved directly
from the centered-at-zero threshold $\delta = \min\{1 / 2, \varepsilon / 4\}$. -/
theorem hasEpsDeltaLimit_exampleRational_univ :
    HasEpsDeltaLimit (Set.univ.domRestrict exampleRational) 2 (3 / 5) := by
  rw [hasEpsDeltaLimit_iff_isFizzle, isFizzle_def]
  intro ε hε
  refine ⟨min (1 / 2) (ε / 4), lt_min (by norm_num) (div_pos hε (by norm_num)), fun t ht ↦ ?_⟩
  rw [shiftedError_apply, Set.domRestrict_apply]
  exact example_rational_paper_delta_bound hε ht

/-- Limit $\lim_{x \to 2} \frac{x + 1}{(x - 1)(x^2 + 1)} = \frac{3}{5}$ on the non-vanishing
domain `nonzeroSubdom` via `divOn`. -/
theorem hasEpsDeltaLimit_exampleRational :
    HasEpsDeltaLimit
      (divOn (Set.univ.domRestrict fun x : ℝ ↦ x + 1)
        (Set.univ.domRestrict fun x : ℝ ↦ (x - 1) * (x ^ 2 + 1)))
      2 (3 / 5) :=
  (hasEpsDeltaLimit_exampleRational_univ.mono_dom
    (nonzeroSubdom_subset (Set.univ.domRestrict fun x : ℝ ↦ (x - 1) * (x ^ 2 + 1)))).congr
    fun x ↦ by simp only [Set.domRestrict_apply, divOn_apply, exampleRational_apply]

end Papers.arxiv_2403_09641
