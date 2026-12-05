module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suei-Wen Chen, "A Fuzzy Decomposition
   Method to Establish Functional Inequalities", arXiv:2410.17301,
   https://arxiv.org/abs/2410.17301. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Reversible Finite-State Markov Generators and Functional Inequalities

Core definitions and elementary properties for finite-state reversible continuous-time Markov
chains and their functional inequalities from Section 1.1 and Section 3 of Suei-Wen Chen,
*A Fuzzy Decomposition Method to Establish Functional Inequalities* (`arXiv:2410.17301`):

- Expectation $\mathbb{E}_\pi[f]$, variance $\mathrm{Var}_\pi(f)$, and entropy $\mathrm{Ent}_\pi(f)$
  with respect to a finite probability distribution $\pi$ (`ProbabilityTheory.IsProbDist`).
- Continuous-time Markov generators $Q$ (`IsMarkovGenerator`) reversible under $\pi$
  (`ProbabilityTheory.IsReversibleMeasure`), their Dirichlet forms
  $\mathcal{E}(f, g) = \langle -Qf, g \rangle_\pi$, and pairwise symmetric expansions.
- Poincaré constant $\lambda(Q)$, modified log-Sobolev constant $\alpha(Q)$, and log-Sobolev
  constant $\rho(Q)$, together with the comparison chain $2\lambda(Q) \ge \alpha(Q) \ge 4\rho(Q)$.

## Main declarations

- `Papers.arxiv_2410_17301.IsMarkovGenerator`: off-diagonal nonnegativity and zero row sums.
- `Papers.arxiv_2410_17301.expectation`, `Papers.arxiv_2410_17301.variance`,
  `Papers.arxiv_2410_17301.entropy`, `Papers.arxiv_2410_17301.dirichletForm`: stationary
  functionals and Dirichlet form.
- `Papers.arxiv_2410_17301.dirichletForm_eq_half_sum`: reversible pairwise difference formula.
- `Papers.arxiv_2410_17301.poincareConstant`, `Papers.arxiv_2410_17301.mlsiConstant`,
  `Papers.arxiv_2410_17301.lsiConstant`: Poincaré, modified log-Sobolev, and log-Sobolev
  constants.
- `Papers.arxiv_2410_17301.four_mul_lsiConstant_le_mlsiConstant`,
  `Papers.arxiv_2410_17301.mlsiConstant_le_two_mul_poincareConstant`: comparison inequalities.

## Source correspondence

`main.tex` (`arXiv:2410.17301`):
- Section 1.1 (lines 87–110): `IsMarkovGenerator`, `expectation`, `variance`, `entropy`,
  `dirichletForm`, `poincareConstant`, `mlsiConstant`, `lsiConstant`,
  `four_mul_lsiConstant_le_mlsiConstant`, `mlsiConstant_le_two_mul_poincareConstant`.
- Section 3 (lines 268–278): `dirichletForm_eq_half_sum`.
-/

@[expose] public section

namespace Papers.arxiv_2410_17301

open scoped BigOperators Matrix
open Finset ProbabilityTheory

/-! ### 1. Markov Generators, Stationary Functionals, and Dirichlet Forms -/

section ChainDefs

variable {Ω : Type*} [Fintype Ω]

/-- A real matrix $Q$ on a finite state space $\Omega$ is a continuous-time Markov generator if its
off-diagonal entries are nonnegative and every row sums to zero. -/
def IsMarkovGenerator (Q : Matrix Ω Ω ℝ) : Prop :=
  (∀ x y : Ω, x ≠ y → 0 ≤ Q x y) ∧ ∀ x : Ω, ∑ y : Ω, Q x y = 0

/-- Definitional unfolding of `IsMarkovGenerator`. -/
@[simp, grind =]
lemma isMarkovGenerator_iff {Q : Matrix Ω Ω ℝ} :
    IsMarkovGenerator Q ↔ (∀ x y : Ω, x ≠ y → 0 ≤ Q x y) ∧ ∀ x : Ω, ∑ y : Ω, Q x y = 0 :=
  Iff.rfl

/-- Expectation $\mathbb{E}_\pi[f] = \sum_{x \in \Omega} \pi(x) f(x)$ under $\pi$. -/
def expectation (π f : Ω → ℝ) : ℝ :=
  ∑ x : Ω, π x * f x

/-- Definitional unfolding of `expectation`. -/
lemma expectation_def (π f : Ω → ℝ) : expectation π f = ∑ x : Ω, π x * f x := rfl

/-- Variance $\mathrm{Var}_\pi(f) = \mathbb{E}_\pi[f^2] - (\mathbb{E}_\pi[f])^2$. -/
def variance (π f : Ω → ℝ) : ℝ :=
  expectation π (fun x ↦ f x ^ 2) - (expectation π f) ^ 2

/-- Definitional unfolding of `variance`. -/
lemma variance_def (π f : Ω → ℝ) :
    variance π f = expectation π (fun x ↦ f x ^ 2) - (expectation π f) ^ 2 := rfl

/-- Entropy
$\mathrm{Ent}_\pi(f) = \mathbb{E}_\pi[f \log f] - \mathbb{E}_\pi[f]\log \mathbb{E}_\pi[f]$. -/
noncomputable def entropy (π f : Ω → ℝ) : ℝ :=
  expectation π (fun x ↦ f x * Real.log (f x)) -
    expectation π f * Real.log (expectation π f)

/-- Definitional unfolding of `entropy`. -/
lemma entropy_def (π f : Ω → ℝ) :
    entropy π f = expectation π (fun x ↦ f x * Real.log (f x)) -
      expectation π f * Real.log (expectation π f) := rfl

/-- Dirichlet form
$\mathcal{E}(f, g) = \langle -Qf, g \rangle_\pi = -\sum_x (Qf)(x) g(x) \pi(x)$. -/
def dirichletForm (Q : Matrix Ω Ω ℝ) (π f g : Ω → ℝ) : ℝ :=
  l2Inner π (-Q *ᵥ f) g

/-- Definitional unfolding of `dirichletForm`. -/
lemma dirichletForm_def (Q : Matrix Ω Ω ℝ) (π f g : Ω → ℝ) :
    dirichletForm Q π f g = l2Inner π (-Q *ᵥ f) g := rfl

/-- Explicit double-sum expansion of `dirichletForm`. -/
lemma dirichletForm_eq_neg_sum (Q : Matrix Ω Ω ℝ) (π f g : Ω → ℝ) :
    dirichletForm Q π f g = -∑ x : Ω, ∑ y : Ω, π x * Q x y * f y * g x := by
  simp only [dirichletForm_def, l2Inner_def, Matrix.neg_mulVec, Pi.neg_apply,
    Matrix.mulVec, dotProduct, mul_neg, neg_mul, sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_mul, mul_sum]
  exact sum_congr rfl fun y _ ↦ by ring

/-- When $Q$ has zero row sums,
$\mathcal{E}(f, g) = \sum_{x, y} \pi(x) Q(x, y) (f(x) - f(y)) g(x)$. -/
lemma dirichletForm_eq_sum_sub_left {Q : Matrix Ω Ω ℝ} (hrow : ∀ x : Ω, ∑ y : Ω, Q x y = 0)
    (π f g : Ω → ℝ) :
    dirichletForm Q π f g = ∑ x : Ω, ∑ y : Ω, π x * Q x y * (f x - f y) * g x := by
  rw [dirichletForm_eq_neg_sum]
  have hzero : ∑ x : Ω, ∑ y : Ω, π x * Q x y * f x * g x = 0 := by
    refine sum_eq_zero fun x _ ↦ ?_
    have : ∑ y : Ω, π x * Q x y * f x * g x = (π x * f x * g x) * ∑ y : Ω, Q x y := by
      rw [mul_sum]; exact sum_congr rfl fun y _ ↦ by ring
    rw [this, hrow x, mul_zero]
  linarith [show ∑ x : Ω, ∑ y : Ω, π x * Q x y * (f x - f y) * g x =
      (∑ x : Ω, ∑ y : Ω, π x * Q x y * f x * g x) -
        ∑ x : Ω, ∑ y : Ω, π x * Q x y * f y * g x by
    simp only [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring]

/-- Reversible Dirichlet form representation (Section 3, Eq. (1)):
$\mathcal{E}(f, g) = \frac{1}{2} \sum_{(x,y) \in \Omega^2}
  \pi(x) Q(x, y) (f(x) - f(y))(g(x) - g(y))$. -/
theorem dirichletForm_eq_half_sum {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ}
    (hQ : IsMarkovGenerator Q) (hrev : IsReversibleMeasure Q π) (f g : Ω → ℝ) :
    dirichletForm Q π f g =
      (1 / 2 : ℝ) * ∑ x : Ω, ∑ y : Ω, π x * Q x y * (f x - f y) * (g x - g y) := by
  have h1 := dirichletForm_eq_sum_sub_left hQ.2 π f g
  have h2 : dirichletForm Q π f g =
      -∑ x : Ω, ∑ y : Ω, π x * Q x y * (f x - f y) * g y := by
    rw [h1, sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [hrev x y]; ring
  have hsum : ∑ x : Ω, ∑ y : Ω, π x * Q x y * (f x - f y) * (g x - g y) =
      (∑ x : Ω, ∑ y : Ω, π x * Q x y * (f x - f y) * g x) -
        ∑ x : Ω, ∑ y : Ω, π x * Q x y * (f x - f y) * g y := by
    simp only [← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Nonnegativity of $\mathcal{E}(f, f)$ for a reversible Markov generator. -/
lemma dirichletForm_self_nonneg {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ}
    (hQ : IsMarkovGenerator Q) (hrev : IsReversibleMeasure Q π) (hπ : ∀ x, 0 ≤ π x)
    (f : Ω → ℝ) : 0 ≤ dirichletForm Q π f f := by
  rw [dirichletForm_eq_half_sum hQ hrev]
  refine mul_nonneg (by norm_num) (sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ ?_)
  by_cases hxy : x = y
  · subst hxy; simp
  · have h1 : 0 ≤ π x * Q x y := mul_nonneg (hπ x) (hQ.1 x y hxy)
    have h2 : 0 ≤ (f x - f y) * (f x - f y) := mul_self_nonneg _
    nlinarith

/-- Expectation of a positive function under a positive probability distribution is positive. -/
lemma expectation_pos {π f : Ω → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (hf : ∀ x, 0 < f x) : 0 < expectation π f := by
  have : Nonempty Ω := hπ.nonempty
  exact sum_pos (fun x _ ↦ mul_pos (hπ_pos x) (hf x)) univ_nonempty

/-- Pairwise identity for variance:
$\mathrm{Var}_\pi(f) = \frac{1}{2} \sum_{x, y \in \Omega} \pi(x) \pi(y) (f(x) - f(y))^2$. -/
theorem variance_eq_half_sum {π : Ω → ℝ} (hπ : IsProbDist π) (f : Ω → ℝ) :
    variance π f = (1 / 2 : ℝ) * ∑ x : Ω, ∑ y : Ω, π x * π y * (f x - f y) ^ 2 := by
  have hexp : ∑ x : Ω, ∑ y : Ω, π x * π y * (f x - f y) ^ 2 =
      (∑ x : Ω, ∑ y : Ω, π x * π y * f x ^ 2) +
        (∑ x : Ω, ∑ y : Ω, π x * π y * f y ^ 2) -
          2 * ∑ x : Ω, ∑ y : Ω, π x * π y * (f x * f y) := by
    rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun _ _ ↦ ?_
    rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hs1 : ∑ x : Ω, ∑ y : Ω, π x * π y * f x ^ 2 = expectation π (fun x ↦ f x ^ 2) := by
    simp only [expectation_def]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [show ∑ y : Ω, π x * π y * f x ^ 2 = (π x * f x ^ 2) * ∑ y : Ω, π y by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring, hπ.sum_eq_one, mul_one]
  have hs2 : ∑ x : Ω, ∑ y : Ω, π x * π y * f y ^ 2 = expectation π (fun x ↦ f x ^ 2) := by
    rw [sum_comm]; simp only [expectation_def]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [show ∑ x : Ω, π x * π y * f y ^ 2 = (π y * f y ^ 2) * ∑ x : Ω, π x by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring, hπ.sum_eq_one, mul_one]
  have hs3 : ∑ x : Ω, ∑ y : Ω, π x * π y * (f x * f y) = (expectation π f) ^ 2 := by
    simp only [expectation_def, sq, sum_mul, mul_sum]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [variance_def, hexp, hs1, hs2, hs3]
  ring

/-- Nonnegativity of `variance π f` for a probability distribution `π`. -/
lemma variance_nonneg {π : Ω → ℝ} (hπ : IsProbDist π) (f : Ω → ℝ) : 0 ≤ variance π f := by
  rw [variance_eq_half_sum hπ]
  exact mul_nonneg (by norm_num) (sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦
    mul_nonneg (mul_nonneg (hπ.nonneg x) (hπ.nonneg y)) (sq_nonneg _))

/-- Adding a constant leaves `variance π` unchanged when `∑ x, π x = 1`. -/
lemma variance_add_const {π : Ω → ℝ} (hπ : IsProbDist π) (f : Ω → ℝ) (c : ℝ) :
    variance π (fun x ↦ f x + c) = variance π f := by
  rw [variance_eq_half_sum hπ, variance_eq_half_sum hπ]
  congr 1
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- Adding a constant leaves `dirichletForm Q π f f` unchanged for a reversible generator. -/
lemma dirichletForm_add_const {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ}
    (hQ : IsMarkovGenerator Q) (hrev : IsReversibleMeasure Q π) (f : Ω → ℝ) (c : ℝ) :
    dirichletForm Q π (fun x ↦ f x + c) (fun x ↦ f x + c) = dirichletForm Q π f f := by
  rw [dirichletForm_eq_half_sum hQ hrev, dirichletForm_eq_half_sum hQ hrev]
  congr 1
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegativity of `entropy π f` for any positive function `f` under a positive probability
distribution `π` (Gibbs' inequality). -/
lemma entropy_nonneg {π f : Ω → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (hf : ∀ x, 0 < f x) : 0 ≤ entropy π f := by
  set m : ℝ := expectation π f
  have hm : 0 < m := expectation_pos hπ hπ_pos hf
  have hgibbs : ∑ x : Ω, π x * (f x - m) ≤
      ∑ x : Ω, π x * (f x * Real.log (f x / m)) := by
    refine sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (hπ.nonneg x)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm (hf x))
    rw [Real.log_div hm.ne' (hf x).ne', sub_le_iff_le_add] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (hf x).le
    have hfx : f x * (m / f x - 1) = m - f x := by field_simp [(hf x).ne']
    rw [Real.log_div (hf x).ne' hm.ne']
    linarith
  have hzero : ∑ x : Ω, π x * (f x - m) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hπ.sum_eq_one, one_mul]
    exact sub_self m
  have hrewrite : ∑ x : Ω, π x * (f x * Real.log (f x / m)) = entropy π f := by
    simp only [entropy_def, expectation_def, Real.log_div (hf _).ne' hm.ne',
      mul_sub, sum_sub_distrib]
    congr 1
    rw [show ∑ x : Ω, π x * (f x * Real.log m) =
        (∑ x : Ω, π x * f x) * Real.log m by
      rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring]
    rfl
  linarith

/-! ### 2. Poincaré, Modified Log-Sobolev, and Log-Sobolev Constants -/

/-- The Poincaré constant $\lambda(Q)$ (Section 1.1): supremum of $\lambda \ge 0$ such that
$\mathcal{E}(f, f) \ge \lambda \mathrm{Var}_\pi(f)$ for all $f : \Omega \to (0, \infty)$. -/
noncomputable def poincareConstant (Q : Matrix Ω Ω ℝ) (π : Ω → ℝ) : ℝ :=
  sSup {c : ℝ | 0 ≤ c ∧ ∀ f : Ω → ℝ, (∀ x, 0 < f x) →
    c * variance π f ≤ dirichletForm Q π f f}

/-- The modified log-Sobolev constant $\alpha(Q)$ (Section 1.1): supremum of $\alpha \ge 0$
such that $\mathcal{E}(f, \log f) \ge \alpha \mathrm{Ent}_\pi(f)$ for all
$f : \Omega \to (0, \infty)$. -/
noncomputable def mlsiConstant (Q : Matrix Ω Ω ℝ) (π : Ω → ℝ) : ℝ :=
  sSup {c : ℝ | 0 ≤ c ∧ ∀ f : Ω → ℝ, (∀ x, 0 < f x) →
    c * entropy π f ≤ dirichletForm Q π f (fun x ↦ Real.log (f x))}

/-- The log-Sobolev constant $\rho(Q)$ (Section 1.1): supremum of $\rho \ge 0$ such that
$\mathcal{E}(\sqrt{f}, \sqrt{f}) \ge \rho \mathrm{Ent}_\pi(f)$ for all
$f : \Omega \to (0, \infty)$. -/
noncomputable def lsiConstant (Q : Matrix Ω Ω ℝ) (π : Ω → ℝ) : ℝ :=
  sSup {c : ℝ | 0 ≤ c ∧ ∀ f : Ω → ℝ, (∀ x, 0 < f x) →
    c * entropy π f ≤ dirichletForm Q π (fun x ↦ Real.sqrt (f x)) (fun x ↦ Real.sqrt (f x))}

/-- Definitional unfolding of `poincareConstant`. -/
lemma poincareConstant_def (Q : Matrix Ω Ω ℝ) (π : Ω → ℝ) :
    poincareConstant Q π = sSup {c : ℝ | 0 ≤ c ∧ ∀ f : Ω → ℝ, (∀ x, 0 < f x) →
      c * variance π f ≤ dirichletForm Q π f f} :=
  rfl

/-- Definitional unfolding of `mlsiConstant`. -/
lemma mlsiConstant_def (Q : Matrix Ω Ω ℝ) (π : Ω → ℝ) :
    mlsiConstant Q π = sSup {c : ℝ | 0 ≤ c ∧ ∀ f : Ω → ℝ, (∀ x, 0 < f x) →
      c * entropy π f ≤ dirichletForm Q π f (fun x ↦ Real.log (f x))} :=
  rfl

/-- Definitional unfolding of `lsiConstant`. -/
lemma lsiConstant_def (Q : Matrix Ω Ω ℝ) (π : Ω → ℝ) :
    lsiConstant Q π = sSup {c : ℝ | 0 ≤ c ∧ ∀ f : Ω → ℝ, (∀ x, 0 < f x) →
      c * entropy π f ≤ dirichletForm Q π (fun x ↦ Real.sqrt (f x)) (fun x ↦ Real.sqrt (f x))} :=
  rfl

/-- Nonnegativity of `poincareConstant`. -/
lemma poincareConstant_nonneg (Q : Matrix Ω Ω ℝ) (π : Ω → ℝ) :
    0 ≤ poincareConstant Q π := by
  rw [poincareConstant_def]
  set S : Set ℝ := {c : ℝ | 0 ≤ c ∧ ∀ f : Ω → ℝ, (∀ x, 0 < f x) →
    c * variance π f ≤ dirichletForm Q π f f}
  by_cases hne : S.Nonempty
  · obtain ⟨c, hc⟩ := hne
    by_cases hbdd : BddAbove S
    · exact hc.1.trans (le_csSup hbdd hc)
    · rw [Real.sSup_of_not_bddAbove hbdd]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Real.sSup_empty]

/-- Nonnegativity of `mlsiConstant`. -/
lemma mlsiConstant_nonneg (Q : Matrix Ω Ω ℝ) (π : Ω → ℝ) :
    0 ≤ mlsiConstant Q π := by
  rw [mlsiConstant_def]
  set S : Set ℝ := {c : ℝ | 0 ≤ c ∧ ∀ f : Ω → ℝ, (∀ x, 0 < f x) →
    c * entropy π f ≤ dirichletForm Q π f (fun x ↦ Real.log (f x))}
  by_cases hne : S.Nonempty
  · obtain ⟨c, hc⟩ := hne
    by_cases hbdd : BddAbove S
    · exact hc.1.trans (le_csSup hbdd hc)
    · rw [Real.sSup_of_not_bddAbove hbdd]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Real.sSup_empty]

/-- Nonnegativity of `lsiConstant`. -/
lemma lsiConstant_nonneg (Q : Matrix Ω Ω ℝ) (π : Ω → ℝ) :
    0 ≤ lsiConstant Q π := by
  rw [lsiConstant_def]
  set S : Set ℝ := {c : ℝ | 0 ≤ c ∧ ∀ f : Ω → ℝ, (∀ x, 0 < f x) →
    c * entropy π f ≤ dirichletForm Q π (fun x ↦ Real.sqrt (f x)) (fun x ↦ Real.sqrt (f x))}
  by_cases hne : S.Nonempty
  · obtain ⟨c, hc⟩ := hne
    by_cases hbdd : BddAbove S
    · exact hc.1.trans (le_csSup hbdd hc)
    · rw [Real.sSup_of_not_bddAbove hbdd]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Real.sSup_empty]

/-- Nonnegativity of $\mathcal{E}(f, \log f)$ for a positive function $f$ and reversible
Markov generator. -/
lemma dirichletForm_log_nonneg {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ}
    (hQ : IsMarkovGenerator Q) (hrev : IsReversibleMeasure Q π) (hπ : ∀ x, 0 ≤ π x)
    {f : Ω → ℝ} (hf : ∀ x, 0 < f x) :
    0 ≤ dirichletForm Q π f (fun x ↦ Real.log (f x)) := by
  rw [dirichletForm_eq_half_sum hQ hrev]
  refine mul_nonneg (by norm_num) (sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ ?_)
  by_cases hxy : x = y
  · subst hxy; simp
  · have hw : 0 ≤ π x * Q x y := mul_nonneg (hπ x) (hQ.1 x y hxy)
    have hpt : 0 ≤ (f x - f y) * (Real.log (f x) - Real.log (f y)) := by
      rcases le_total (f x) (f y) with hle | hle
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
          (sub_nonpos.mpr (Real.log_le_log (hf x) hle))
      · exact mul_nonneg (sub_nonneg.mpr hle)
          (sub_nonneg.mpr (Real.log_le_log (hf y) hle))
    nlinarith

/-- The Poincaré inequality holds at the supremum `poincareConstant Q π`. -/
theorem poincareConstant_mul_variance_le {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ}
    (hQ : IsMarkovGenerator Q) (hrev : IsReversibleMeasure Q π) (hπ : ∀ x, 0 ≤ π x)
    {f : Ω → ℝ} (hf : ∀ x, 0 < f x) :
    poincareConstant Q π * variance π f ≤ dirichletForm Q π f f := by
  set S : Set ℝ := {c : ℝ | 0 ≤ c ∧ ∀ g : Ω → ℝ, (∀ x, 0 < g x) →
    c * variance π g ≤ dirichletForm Q π g g}
  have h0 : (0 : ℝ) ∈ S :=
    ⟨le_rfl, fun g _ ↦ by simpa using dirichletForm_self_nonneg hQ hrev hπ g⟩
  by_cases hbdd : BddAbove S
  · by_cases hv : variance π f ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (poincareConstant_nonneg Q π) hv).trans
        (dirichletForm_self_nonneg hQ hrev hπ f)
    · push Not at hv
      rw [← le_div_iff₀ hv]
      refine csSup_le ⟨0, h0⟩ fun c hc ↦ ?_
      rw [le_div_iff₀ hv]
      exact hc.2 f hf
  · have hzero : poincareConstant Q π = 0 := Real.sSup_of_not_bddAbove hbdd
    rw [hzero, zero_mul]
    exact dirichletForm_self_nonneg hQ hrev hπ f

/-- The modified log-Sobolev inequality holds at the supremum `mlsiConstant Q π`. -/
theorem mlsiConstant_mul_entropy_le {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ}
    (hQ : IsMarkovGenerator Q) (hrev : IsReversibleMeasure Q π) (hπ : ∀ x, 0 ≤ π x)
    {f : Ω → ℝ} (hf : ∀ x, 0 < f x) :
    mlsiConstant Q π * entropy π f ≤ dirichletForm Q π f (fun x ↦ Real.log (f x)) := by
  set S : Set ℝ := {c : ℝ | 0 ≤ c ∧ ∀ g : Ω → ℝ, (∀ x, 0 < g x) →
    c * entropy π g ≤ dirichletForm Q π g (fun x ↦ Real.log (g x))}
  have h0 : (0 : ℝ) ∈ S :=
    ⟨le_rfl, fun g hg ↦ by simpa using dirichletForm_log_nonneg hQ hrev hπ hg⟩
  by_cases hbdd : BddAbove S
  · by_cases he : entropy π f ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (mlsiConstant_nonneg Q π) he).trans
        (dirichletForm_log_nonneg hQ hrev hπ hf)
    · push Not at he
      rw [← le_div_iff₀ he]
      refine csSup_le ⟨0, h0⟩ fun c hc ↦ ?_
      rw [le_div_iff₀ he]
      exact hc.2 f hf
  · have hzero : mlsiConstant Q π = 0 := Real.sSup_of_not_bddAbove hbdd
    rw [hzero, zero_mul]
    exact dirichletForm_log_nonneg hQ hrev hπ hf

/-- The log-Sobolev inequality holds at the supremum `lsiConstant Q π`. -/
theorem lsiConstant_mul_entropy_le {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ}
    (hQ : IsMarkovGenerator Q) (hrev : IsReversibleMeasure Q π) (hπ : ∀ x, 0 ≤ π x)
    {f : Ω → ℝ} (hf : ∀ x, 0 < f x) :
    lsiConstant Q π * entropy π f ≤
      dirichletForm Q π (fun x ↦ Real.sqrt (f x)) (fun x ↦ Real.sqrt (f x)) := by
  set S : Set ℝ := {c : ℝ | 0 ≤ c ∧ ∀ g : Ω → ℝ, (∀ x, 0 < g x) →
    c * entropy π g ≤ dirichletForm Q π (fun x ↦ Real.sqrt (g x)) (fun x ↦ Real.sqrt (g x))}
  have h0 : (0 : ℝ) ∈ S :=
    ⟨le_rfl, fun g _ ↦ by simpa using dirichletForm_self_nonneg hQ hrev hπ _⟩
  by_cases hbdd : BddAbove S
  · by_cases he : entropy π f ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (lsiConstant_nonneg Q π) he).trans
        (dirichletForm_self_nonneg hQ hrev hπ _)
    · push Not at he
      rw [← le_div_iff₀ he]
      refine csSup_le ⟨0, h0⟩ fun c hc ↦ ?_
      rw [le_div_iff₀ he]
      exact hc.2 f hf
  · have hzero : lsiConstant Q π = 0 := Real.sSup_of_not_bddAbove hbdd
    rw [hzero, zero_mul]
    exact dirichletForm_self_nonneg hQ hrev hπ _

/-- Lower bound characterization for `poincareConstant` when a positive-variance function exists. -/
lemma le_poincareConstant_of_exists_pos {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ}
    (hex : ∃ f : Ω → ℝ, (∀ x, 0 < f x) ∧ 0 < variance π f)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ f : Ω → ℝ, (∀ x, 0 < f x) → c * variance π f ≤ dirichletForm Q π f f) :
    c ≤ poincareConstant Q π := by
  obtain ⟨f₀, hf₀, hv₀⟩ := hex
  refine le_csSup ?_ ⟨hc0, hc⟩
  refine ⟨dirichletForm Q π f₀ f₀ / variance π f₀, fun d hd ↦ ?_⟩
  rw [le_div_iff₀ hv₀]
  exact hd.2 f₀ hf₀

/-- Lower bound characterization for `mlsiConstant` when a positive-entropy function exists. -/
lemma le_mlsiConstant_of_exists_pos {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ}
    (hex : ∃ f : Ω → ℝ, (∀ x, 0 < f x) ∧ 0 < entropy π f)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ f : Ω → ℝ, (∀ x, 0 < f x) →
      c * entropy π f ≤ dirichletForm Q π f (fun x ↦ Real.log (f x))) :
    c ≤ mlsiConstant Q π := by
  obtain ⟨f₀, hf₀, he₀⟩ := hex
  refine le_csSup ?_ ⟨hc0, hc⟩
  refine ⟨dirichletForm Q π f₀ (fun x ↦ Real.log (f₀ x)) / entropy π f₀, fun d hd ↦ ?_⟩
  rw [le_div_iff₀ he₀]
  exact hd.2 f₀ hf₀

/-- Lower bound characterization for `lsiConstant` when a positive-entropy function exists. -/
lemma le_lsiConstant_of_exists_pos {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ}
    (hex : ∃ f : Ω → ℝ, (∀ x, 0 < f x) ∧ 0 < entropy π f)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ f : Ω → ℝ, (∀ x, 0 < f x) →
      c * entropy π f ≤ dirichletForm Q π (fun x ↦ Real.sqrt (f x)) (fun x ↦ Real.sqrt (f x))) :
    c ≤ lsiConstant Q π := by
  obtain ⟨f₀, hf₀, he₀⟩ := hex
  refine le_csSup ?_ ⟨hc0, hc⟩
  refine ⟨dirichletForm Q π (fun x ↦ Real.sqrt (f₀ x)) (fun x ↦ Real.sqrt (f₀ x)) /
    entropy π f₀, fun d hd ↦ ?_⟩
  rw [le_div_iff₀ he₀]
  exact hd.2 f₀ hf₀

/-- Elementary logarithmic-mean inequality: $4(\sqrt{u} - \sqrt{v})^2 \le (u - v)(\log u - \log v)$
for all $u, v > 0$. -/
lemma four_mul_sqrt_sub_sq_le_sub_mul_log_sub {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    4 * (Real.sqrt u - Real.sqrt v) ^ 2 ≤ (u - v) * (Real.log u - Real.log v) := by
  suffices h : ∀ a b : ℝ, 0 < a → 0 < b → b ≤ a →
      4 * (a - b) ^ 2 ≤ (a ^ 2 - b ^ 2) * (Real.log (a ^ 2) - Real.log (b ^ 2)) by
    rcases le_total (Real.sqrt u) (Real.sqrt v) with hle | hle
    · have h1 := h (Real.sqrt v) (Real.sqrt u) (Real.sqrt_pos.mpr hv) (Real.sqrt_pos.mpr hu) hle
      rw [Real.sq_sqrt hv.le, Real.sq_sqrt hu.le] at h1
      have hsq_eq : (Real.sqrt v - Real.sqrt u) ^ 2 = (Real.sqrt u - Real.sqrt v) ^ 2 := by ring
      have hprod_eq : (v - u) * (Real.log v - Real.log u) =
          (u - v) * (Real.log u - Real.log v) := by ring
      linarith
    · have h1 := h (Real.sqrt u) (Real.sqrt v) (Real.sqrt_pos.mpr hu) (Real.sqrt_pos.mpr hv) hle
      rw [Real.sq_sqrt hu.le, Real.sq_sqrt hv.le] at h1
      linarith
  intro a b ha hb hba
  have hlog : 2 * (a - b) ≤ (a + b) * (Real.log a - Real.log b) := by
    let g : ℝ → ℝ := fun t ↦ (t + b) * (Real.log t - Real.log b) - 2 * (t - b)
    have hg : ∀ t ∈ Set.Icc b a, HasDerivAt g
        ((Real.log t - Real.log b) - (t - b) / t) t := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hb ht.1
      have h1 : HasDerivAt (fun s ↦ s + b) 1 t := (hasDerivAt_id' t).add_const b
      have h2 : HasDerivAt (fun s ↦ Real.log s - Real.log b) t⁻¹ t :=
        (Real.hasDerivAt_log ht0.ne').sub_const _
      have h3 : HasDerivAt (fun s ↦ 2 * (s - b)) (2 * 1) t :=
        ((hasDerivAt_id' t).sub_const b).const_mul 2
      convert (h1.mul h2).sub h3 using 1
      field_simp [ht0.ne']; ring
    have hmono : MonotoneOn g (Set.Icc b a) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc b a)
        (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      have ht_mem : t ∈ Set.Icc b a := interior_subset ht
      have ht0 : 0 < t := lt_of_lt_of_le hb ht_mem.1
      rw [(hg t ht_mem).deriv]
      have hinv := Real.log_le_sub_one_of_pos (div_pos hb ht0)
      rw [Real.log_div hb.ne' ht0.ne'] at hinv
      have hdiv : 1 - b / t = (t - b) / t := by field_simp [ht0.ne']
      linarith
    have hgb : g b = 0 := by simp [g]
    have hga : g b ≤ g a := hmono ⟨le_rfl, hba⟩ ⟨hba, le_rfl⟩ hba
    dsimp only [g] at hga; linarith
  have hsq : Real.log (a ^ 2) - Real.log (b ^ 2) = 2 * (Real.log a - Real.log b) := by
    simp only [sq, Real.log_mul ha.ne' ha.ne', Real.log_mul hb.ne' hb.ne']; ring
  rw [hsq]
  nlinarith [sub_nonneg.mpr hba]

/-- Comparison $\alpha(Q) \ge 4\rho(Q)$ between modified log-Sobolev and log-Sobolev constants
(Section 1.1, line 109). -/
theorem four_mul_lsiConstant_le_mlsiConstant {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ}
    (hQ : IsMarkovGenerator Q) (hrev : IsReversibleMeasure Q π) (hπ : ∀ x, 0 ≤ π x)
    (hex : ∃ f : Ω → ℝ, (∀ x, 0 < f x) ∧ 0 < entropy π f) :
    4 * lsiConstant Q π ≤ mlsiConstant Q π := by
  refine le_mlsiConstant_of_exists_pos hex
    (mul_nonneg (by norm_num) (lsiConstant_nonneg Q π)) fun f hf ↦ ?_
  calc 4 * lsiConstant Q π * entropy π f
      = 4 * (lsiConstant Q π * entropy π f) := by ring
    _ ≤ 4 * dirichletForm Q π (fun x ↦ Real.sqrt (f x)) (fun x ↦ Real.sqrt (f x)) :=
        mul_le_mul_of_nonneg_left (lsiConstant_mul_entropy_le hQ hrev hπ hf) (by norm_num)
    _ ≤ dirichletForm Q π f (fun x ↦ Real.log (f x)) := by
        rw [dirichletForm_eq_half_sum hQ hrev, dirichletForm_eq_half_sum hQ hrev]
        have hmul : 4 * ((1 / 2 : ℝ) * ∑ x : Ω, ∑ y : Ω,
            π x * Q x y * (Real.sqrt (f x) - Real.sqrt (f y)) *
              (Real.sqrt (f x) - Real.sqrt (f y))) =
            (1 / 2 : ℝ) * ∑ x : Ω, ∑ y : Ω,
              π x * Q x y * (4 * (Real.sqrt (f x) - Real.sqrt (f y)) ^ 2) := by
          simp only [mul_sum]; congr 1; funext x
          exact sum_congr rfl fun _ _ ↦ by ring
        rw [hmul]
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ ?_)
          (by norm_num)
        by_cases hxy : x = y
        · subst hxy; simp
        · have hw : 0 ≤ π x * Q x y := mul_nonneg (hπ x) (hQ.1 x y hxy)
          have hpt := four_mul_sqrt_sub_sq_le_sub_mul_log_sub (hf x) (hf y)
          nlinarith

/-- Comparison $2\lambda(Q) \ge \alpha(Q)$ between Poincaré and modified log-Sobolev constants
(Section 1.1, line 109). -/
theorem mlsiConstant_le_two_mul_poincareConstant {Q : Matrix Ω Ω ℝ} {π : Ω → ℝ}
    (hQ : IsMarkovGenerator Q) (hrev : IsReversibleMeasure Q π)
    (hπ : IsProbDist π)
    (hex : ∃ f : Ω → ℝ, (∀ x, 0 < f x) ∧ 0 < variance π f) :
    mlsiConstant Q π ≤ 2 * poincareConstant Q π := by
  have h1 : mlsiConstant Q π / 2 ≤ poincareConstant Q π := by
    refine le_poincareConstant_of_exists_pos hex
      (div_nonneg (mlsiConstant_nonneg Q π) (by norm_num)) fun f hf ↦ ?_
    by_cases hv : variance π f ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (mlsiConstant_nonneg Q π) (by norm_num)) hv).trans
        (dirichletForm_self_nonneg hQ hrev hπ.nonneg f)
    · push Not at hv
      set m : ℝ := expectation π f
      set h : Ω → ℝ := fun x ↦ f x - m
      have hm_h : expectation π h = 0 := by
        simp only [expectation_def, h, mul_sub, sum_sub_distrib, ← sum_mul,
          hπ.sum_eq_one, one_mul]
        exact sub_self m
      have hv_h : variance π h = variance π f := by
        simpa [h, sub_eq_add_neg] using variance_add_const hπ f (-m)
      have hv_h_pos : 0 < variance π h := hv_h ▸ hv
      have hdir_h : dirichletForm Q π h h = dirichletForm Q π f f := by
        simpa [h, sub_eq_add_neg] using dirichletForm_add_const hQ hrev f (-m)
      set M : ℝ := univ.sup' (Finset.univ_nonempty_iff.mpr hπ.nonempty) (fun x ↦ |h x| + 1)
      have hM_pos : 0 < M := by
        obtain ⟨x₀⟩ := hπ.nonempty
        exact lt_of_lt_of_le (by positivity) (le_sup' (fun x ↦ |h x| + 1) (mem_univ x₀))
      have hM_bound : ∀ x : Ω, |h x| < M := fun x ↦
        lt_of_lt_of_le (lt_add_one _) (le_sup' (fun y ↦ |h y| + 1) (mem_univ x))
      have heps_bound : ∀ ε : ℝ, 0 < ε → ε < 1 / (2 * M) →
          mlsiConstant Q π * (1 / 2 - 2 * M * ε) * variance π h ≤
            dirichletForm Q π h h := by
        intro ε hε0 hεM
        have hεM_half : ε * M < 1 / 2 := by
          rw [lt_div_iff₀ (by positivity)] at hεM; linarith
        have h1Me_pos : 0 < 1 - M * ε := by linarith
        set g : Ω → ℝ := fun x ↦ 1 + ε * h x
        have hg_lo : ∀ x : Ω, 1 - M * ε < g x := by
          intro x
          have habs : |ε * h x| < M * ε := by
            rw [abs_mul, abs_of_pos hε0, mul_comm]
            exact mul_lt_mul_of_pos_right (hM_bound x) hε0
          have hlow := (abs_lt.mp habs).1
          dsimp only [g]; linarith
        have hg_pos : ∀ x : Ω, 0 < g x := fun x ↦ lt_trans h1Me_pos (hg_lo x)
        have hg_mean : expectation π g = 1 := by
          simp only [expectation_def, g, mul_add, sum_add_distrib]
          have h1 : ∑ x : Ω, π x * 1 = 1 := by simpa using hπ.sum_eq_one
          have h2 : ∑ x : Ω, π x * (ε * h x) = ε * expectation π h := by
            simp only [expectation_def, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
          rw [h1, h2, hm_h, mul_zero, add_zero]
        have hent_lower : ε ^ 2 * (1 / 2 - M * ε) * variance π h ≤ entropy π g := by
          have hent_eq : entropy π g = ∑ x : Ω, π x * (g x * Real.log (g x) - ε * h x) := by
            rw [entropy_def, hg_mean, Real.log_one, mul_zero, sub_zero]
            simp only [expectation_def, mul_sub, sum_sub_distrib]
            have h2 : ∑ x : Ω, π x * (ε * h x) = ε * expectation π h := by
              simp only [expectation_def, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
            rw [h2, hm_h, mul_zero, sub_zero]
          have hvar_eq : variance π h = ∑ x : Ω, π x * h x ^ 2 := by
            rw [variance_def, hm_h, expectation_def]; ring
          rw [hent_eq, hvar_eq, mul_sum]
          refine sum_le_sum fun x _ ↦ ?_
          set t : ℝ := ε * h x
          have ht_abs : |t| ≤ M * ε := by
            dsimp only [t]; rw [abs_mul, abs_of_pos hε0, mul_comm]
            exact mul_le_mul_of_nonneg_right (hM_bound x).le hε0.le
          have ht_half : |t| < 1 / 2 := lt_of_le_of_lt ht_abs (by linarith)
          have hlog_pt : (1 / 2 - |t|) * t ^ 2 ≤ (1 + t) * Real.log (1 + t) - t := by
            rcases le_total 0 t with ht0 | ht0
            · rw [abs_of_nonneg ht0]
              let φ : ℝ → ℝ := fun s ↦ (1 + s) * Real.log (1 + s) - s - (1 / 2 - s) * s ^ 2
              have hd1 : ∀ s ∈ Set.Icc (0 : ℝ) t,
                  HasDerivAt φ (Real.log (1 + s) - s + 3 * s ^ 2) s := by
                intro s hs
                have hs1 : 0 < 1 + s := by linarith [hs.1]
                have da : HasDerivAt (fun r : ℝ ↦ (1 + r) * Real.log (1 + r))
                    (Real.log (1 + s) + 1) s := by
                  have d1 := (hasDerivAt_id' s).const_add (1 : ℝ)
                  have d2 := ((hasDerivAt_id' s).const_add (1 : ℝ)).log hs1.ne'
                  convert d1.mul d2 using 1; field_simp [hs1.ne']
                have db := hasDerivAt_id' s
                have dc : HasDerivAt (fun r : ℝ ↦ (1 / 2 - r) * r ^ 2)
                    (s - 3 * s ^ 2) s := by
                  have d1 : HasDerivAt (fun r : ℝ ↦ 1 / 2 - r) (-1) s := by
                    convert (hasDerivAt_id' s).neg.const_add (1 / 2 : ℝ) using 1
                  have d2 := hasDerivAt_pow 2 s
                  convert d1.mul d2 using 1; ring
                convert (da.sub db).sub dc using 1; ring
              have hd2 : ∀ s ∈ Set.Icc (0 : ℝ) t,
                  HasDerivAt (fun r : ℝ ↦ Real.log (1 + r) - r + 3 * r ^ 2)
                    (s * (5 + 6 * s) / (1 + s)) s := by
                intro s hs
                have hs1 : 0 < 1 + s := by linarith [hs.1]
                have d1 := ((hasDerivAt_id' s).const_add (1 : ℝ)).log hs1.ne'
                have d2 := hasDerivAt_id' s
                have d3 := (hasDerivAt_pow 2 s).const_mul 3
                convert (d1.sub d2).add d3 using 1; field_simp [hs1.ne']; ring
              have hmono2 : MonotoneOn (fun r : ℝ ↦ Real.log (1 + r) - r + 3 * r ^ 2)
                  (Set.Icc (0 : ℝ) t) := by
                refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
                  (fun s hs ↦ (hd2 s hs).continuousAt.continuousWithinAt)
                  (fun s hs ↦ (hd2 s (interior_subset hs)).differentiableAt.differentiableWithinAt)
                  fun s hs ↦ ?_
                have hsm := interior_subset hs
                rw [(hd2 s hsm).deriv]
                have hs0 : 0 ≤ s := hsm.1
                have hs1 : 0 < 1 + s := by linarith
                positivity
              have hmono1 : MonotoneOn φ (Set.Icc (0 : ℝ) t) := by
                refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
                  (fun s hs ↦ (hd1 s hs).continuousAt.continuousWithinAt)
                  (fun s hs ↦ (hd1 s (interior_subset hs)).differentiableAt.differentiableWithinAt)
                  fun s hs ↦ ?_
                have hsm := interior_subset hs
                rw [(hd1 s hsm).deriv]
                have h0 := hmono2 ⟨le_rfl, ht0⟩ hsm hsm.1
                simpa using h0
              have h0 := hmono1 ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
              dsimp only [φ] at h0; simp at h0; linarith
            · rw [abs_of_nonpos ht0]
              have ht_neg : -1 / 2 < t := by linarith [abs_lt.mp ht_half]
              let φ : ℝ → ℝ := fun s ↦ (1 + s) * Real.log (1 + s) - s - (1 / 2 + s) * s ^ 2
              have hd1 : ∀ s ∈ Set.Icc t (0 : ℝ),
                  HasDerivAt φ (Real.log (1 + s) - s - 3 * s ^ 2) s := by
                intro s hs
                have hs1 : 0 < 1 + s := by linarith [hs.1]
                have da : HasDerivAt (fun r : ℝ ↦ (1 + r) * Real.log (1 + r))
                    (Real.log (1 + s) + 1) s := by
                  have d1 := (hasDerivAt_id' s).const_add (1 : ℝ)
                  have d2 := ((hasDerivAt_id' s).const_add (1 : ℝ)).log hs1.ne'
                  convert d1.mul d2 using 1; field_simp [hs1.ne']
                have db := hasDerivAt_id' s
                have dc : HasDerivAt (fun r : ℝ ↦ (1 / 2 + r) * r ^ 2)
                    (s + 3 * s ^ 2) s := by
                  have d1 : HasDerivAt (fun r : ℝ ↦ 1 / 2 + r) 1 s :=
                    (hasDerivAt_id' s).const_add (1 / 2 : ℝ)
                  have d2 := hasDerivAt_pow 2 s
                  convert d1.mul d2 using 1; ring
                convert (da.sub db).sub dc using 1; ring
              have hd2 : ∀ s ∈ Set.Icc t (0 : ℝ),
                  HasDerivAt (fun r : ℝ ↦ Real.log (1 + r) - r - 3 * r ^ 2)
                    ((-s) * (7 + 6 * s) / (1 + s)) s := by
                intro s hs
                have hs1 : 0 < 1 + s := by linarith [hs.1]
                have d1 := ((hasDerivAt_id' s).const_add (1 : ℝ)).log hs1.ne'
                have d2 := hasDerivAt_id' s
                have d3 := (hasDerivAt_pow 2 s).const_mul 3
                convert (d1.sub d2).sub d3 using 1; field_simp [hs1.ne']; ring
              have hmono2 : MonotoneOn (fun r : ℝ ↦ Real.log (1 + r) - r - 3 * r ^ 2)
                  (Set.Icc t (0 : ℝ)) := by
                refine monotoneOn_of_deriv_nonneg (convex_Icc t 0)
                  (fun s hs ↦ (hd2 s hs).continuousAt.continuousWithinAt)
                  (fun s hs ↦ (hd2 s (interior_subset hs)).differentiableAt.differentiableWithinAt)
                  fun s hs ↦ ?_
                have hsm := interior_subset hs
                rw [(hd2 s hsm).deriv]
                have hs0 : 0 ≤ -s := by linarith [hsm.2]
                have hs7 : 0 ≤ 7 + 6 * s := by linarith [hsm.1]
                have hs1 : 0 < 1 + s := by linarith [hsm.1]
                positivity
              have hanti1 : AntitoneOn φ (Set.Icc t (0 : ℝ)) := by
                refine antitoneOn_of_deriv_nonpos (convex_Icc t 0)
                  (fun s hs ↦ (hd1 s hs).continuousAt.continuousWithinAt)
                  (fun s hs ↦ (hd1 s (interior_subset hs)).differentiableAt.differentiableWithinAt)
                  fun s hs ↦ ?_
                have hsm := interior_subset hs
                rw [(hd1 s hsm).deriv]
                have h0 := hmono2 hsm ⟨ht0, le_rfl⟩ hsm.2
                simpa using h0
              have h0 := hanti1 ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
              dsimp only [φ] at h0; simp at h0; linarith
          calc ε ^ 2 * (1 / 2 - M * ε) * (π x * h x ^ 2)
              = π x * ((1 / 2 - M * ε) * t ^ 2) := by dsimp only [t]; ring
            _ ≤ π x * ((1 / 2 - |t|) * t ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)) (hπ.nonneg x)
            _ ≤ π x * ((1 + t) * Real.log (1 + t) - t) :=
                mul_le_mul_of_nonneg_left hlog_pt (hπ.nonneg x)
        have hdir_upper : dirichletForm Q π g (fun x ↦ Real.log (g x)) ≤
            (1 / (1 - M * ε)) * ε ^ 2 * dirichletForm Q π h h := by
          rw [dirichletForm_eq_half_sum hQ hrev, dirichletForm_eq_half_sum hQ hrev]
          have hmul : (1 / (1 - M * ε)) * ε ^ 2 *
              ((1 / 2 : ℝ) * ∑ x : Ω, ∑ y : Ω, π x * Q x y * (h x - h y) * (h x - h y)) =
              (1 / 2 : ℝ) * ∑ x : Ω, ∑ y : Ω,
                π x * Q x y * ((1 / (1 - M * ε)) * ε ^ 2 * (h x - h y) ^ 2) := by
            simp only [mul_sum]; congr 1; funext x
            exact sum_congr rfl fun _ _ ↦ by ring
          rw [hmul]
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ ?_)
            (by norm_num)
          by_cases hxy : x = y
          · subst hxy; simp
          · have hw : 0 ≤ π x * Q x y := mul_nonneg (hπ.nonneg x) (hQ.1 x y hxy)
            have hgx := hg_pos x
            have hgy := hg_pos y
            have hgx_lo := hg_lo x
            have hgy_lo := hg_lo y
            have hdiff : g x - g y = ε * (h x - h y) := by dsimp only [g]; ring
            have h1 : Real.log (g x) - Real.log (g y) ≤
                (1 / (1 - M * ε)) * |g x - g y| := by
              have hl := Real.log_le_sub_one_of_pos (div_pos hgx hgy)
              rw [Real.log_div hgx.ne' hgy.ne'] at hl
              have hdiv : g x / g y - 1 = (g x - g y) / g y := by field_simp [hgy.ne']
              rw [hdiv] at hl
              have hle : (g x - g y) / g y ≤ (1 / (1 - M * ε)) * |g x - g y| := by
                rw [div_le_iff₀ hgy, one_div, inv_mul_eq_div, div_mul_eq_mul_div,
                  le_div_iff₀ h1Me_pos]
                nlinarith [le_abs_self (g x - g y), abs_nonneg (g x - g y)]
              linarith
            have h2 : Real.log (g y) - Real.log (g x) ≤
                (1 / (1 - M * ε)) * |g x - g y| := by
              have hl := Real.log_le_sub_one_of_pos (div_pos hgy hgx)
              rw [Real.log_div hgy.ne' hgx.ne'] at hl
              have hdiv : g y / g x - 1 = (g y - g x) / g x := by field_simp [hgx.ne']
              rw [hdiv] at hl
              have hle : (g y - g x) / g x ≤ (1 / (1 - M * ε)) * |g x - g y| := by
                rw [div_le_iff₀ hgx, one_div, inv_mul_eq_div, div_mul_eq_mul_div,
                  le_div_iff₀ h1Me_pos]
                nlinarith [neg_le_abs (g x - g y), abs_nonneg (g x - g y)]
              linarith
            have habs_log : |Real.log (g x) - Real.log (g y)| ≤
                (1 / (1 - M * ε)) * |g x - g y| :=
              abs_le.mpr ⟨by linarith, h1⟩
            have hpt_le : (g x - g y) * (Real.log (g x) - Real.log (g y)) ≤
                (1 / (1 - M * ε)) * ε ^ 2 * (h x - h y) ^ 2 := by
              calc (g x - g y) * (Real.log (g x) - Real.log (g y))
                  ≤ |g x - g y| * |Real.log (g x) - Real.log (g y)| := by
                    rw [← abs_mul]; exact le_abs_self _
                _ ≤ |g x - g y| * ((1 / (1 - M * ε)) * |g x - g y|) :=
                    mul_le_mul_of_nonneg_left habs_log (abs_nonneg _)
                _ = (1 / (1 - M * ε)) * (g x - g y) ^ 2 := by rw [← sq_abs]; ring
                _ = (1 / (1 - M * ε)) * ε ^ 2 * (h x - h y) ^ 2 := by rw [hdiff]; ring
            calc π x * Q x y * (g x - g y) * (Real.log (g x) - Real.log (g y))
                = (π x * Q x y) * ((g x - g y) * (Real.log (g x) - Real.log (g y))) := by ring
              _ ≤ (π x * Q x y) * ((1 / (1 - M * ε)) * ε ^ 2 * (h x - h y) ^ 2) :=
                  mul_le_mul_of_nonneg_left hpt_le hw
        have hchain : ε ^ 2 * (mlsiConstant Q π * (1 / 2 - M * ε) * variance π h) ≤
            ε ^ 2 * ((1 / (1 - M * ε)) * dirichletForm Q π h h) := by
          calc ε ^ 2 * (mlsiConstant Q π * (1 / 2 - M * ε) * variance π h)
              = mlsiConstant Q π * (ε ^ 2 * (1 / 2 - M * ε) * variance π h) := by ring
            _ ≤ mlsiConstant Q π * entropy π g :=
                mul_le_mul_of_nonneg_left hent_lower (mlsiConstant_nonneg Q π)
            _ ≤ dirichletForm Q π g (fun x ↦ Real.log (g x)) :=
                mlsiConstant_mul_entropy_le hQ hrev hπ.nonneg hg_pos
            _ ≤ (1 / (1 - M * ε)) * ε ^ 2 * dirichletForm Q π h h := hdir_upper
            _ = ε ^ 2 * ((1 / (1 - M * ε)) * dirichletForm Q π h h) := by ring
        have hstep1 : mlsiConstant Q π * (1 / 2 - M * ε) * variance π h ≤
            (1 / (1 - M * ε)) * dirichletForm Q π h h :=
          le_of_mul_le_mul_left hchain (sq_pos_of_pos hε0)
        have hstep2 : mlsiConstant Q π * ((1 / 2 - M * ε) * (1 - M * ε)) * variance π h ≤
            dirichletForm Q π h h := by
          have hmul1 := mul_le_mul_of_nonneg_left hstep1 h1Me_pos.le
          have hrhs : (1 - M * ε) * ((1 / (1 - M * ε)) * dirichletForm Q π h h) =
              dirichletForm Q π h h := by field_simp [h1Me_pos.ne']
          have hlhs : (1 - M * ε) * (mlsiConstant Q π * (1 / 2 - M * ε) * variance π h) =
              mlsiConstant Q π * ((1 / 2 - M * ε) * (1 - M * ε)) * variance π h := by ring
          linarith
        have hquad : 1 / 2 - 2 * M * ε ≤ (1 / 2 - M * ε) * (1 - M * ε) := by
          nlinarith [sq_nonneg (M * ε)]
        have hmono_lhs : mlsiConstant Q π * (1 / 2 - 2 * M * ε) * variance π h ≤
            mlsiConstant Q π * ((1 / 2 - M * ε) * (1 - M * ε)) * variance π h := by
          refine mul_le_mul_of_nonneg_right ?_ hv_h_pos.le
          exact mul_le_mul_of_nonneg_left hquad (mlsiConstant_nonneg Q π)
        exact hmono_lhs.trans hstep2
      by_contra hlt
      push Not at hlt
      set A : ℝ := (mlsiConstant Q π / 2) * variance π h
      set B : ℝ := dirichletForm Q π h h
      have hlt' : B < A := by
        rw [← hv_h, ← hdir_h] at hlt
        exact hlt
      set δ : ℝ := A - B
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      have hB_nn : 0 ≤ B := dirichletForm_self_nonneg hQ hrev hπ.nonneg h
      have hα_pos : 0 < mlsiConstant Q π := by
        by_contra hα0; push Not at hα0
        have : A ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hv_h_pos.le
        linarith
      set ε : ℝ := min (1 / (4 * M)) (δ / (4 * mlsiConstant Q π * M * variance π h))
      have hε0 : 0 < ε := by
        refine lt_min (by positivity) ?_
        exact div_pos hδ (by positivity)
      have hεM : ε < 1 / (2 * M) := by
        refine lt_of_le_of_lt (min_le_left _ _) ?_
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hε_small : mlsiConstant Q π * (2 * M * ε) * variance π h ≤ δ / 2 := by
        have hle : ε ≤ δ / (4 * mlsiConstant Q π * M * variance π h) := min_le_right _ _
        have hden : 0 < 4 * mlsiConstant Q π * M * variance π h := by positivity
        rw [le_div_iff₀ hden] at hle
        linarith
      have hb := heps_bound ε hε0 hεM
      have hsub : mlsiConstant Q π * (1 / 2 - 2 * M * ε) * variance π h =
          A - mlsiConstant Q π * (2 * M * ε) * variance π h := by
        dsimp only [A]; ring
      change mlsiConstant Q π * (1 / 2 - 2 * M * ε) * variance π h ≤ B at hb
      linarith
  linarith

end ChainDefs

end Papers.arxiv_2410_17301
