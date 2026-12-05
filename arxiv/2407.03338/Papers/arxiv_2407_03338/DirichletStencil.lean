module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adi Ditkowski, Anne Le Blanc, Chi-Wang Shu,
   "Error Inhibiting Methods for Finite Elements", arXiv:2407.03338 (v1),
   https://arxiv.org/abs/2407.03338v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2407_03338.Defs

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Dirichlet Ghost Extrapolations and Boundary Stencils (`arXiv:2407.03338v1`)

Sixth-order symmetric Taylor ghost-point extrapolations, 1D heat PDE boundary compatibility at
$x = 0, \pi$, modified boundary BFD stencils, degree-$\le 6$ polynomial truncation formulas,
explicit $C^5$ Lagrange $O(h^3)$ bounds, and $C^7$ leading-order $O(h^5)$ asymptotic expansions.

## Main declarations
* `Papers.arxiv_2407_03338.DirichletStencil` declarations: `ghostLeftOuter`, `ghostLeftInner`,
  `ghostRightInner`, `ghostRightOuter`, `exists_ghost_extrapolation_lagrange_remainder`,
  `dirichlet1D_boundary_compatibility`, `dirichletStencilLeftMinus`, `dirichletStencilLeftPlus`,
  `dirichletStencilRightMinus`, `dirichletStencilRightPlus`,
  `dirichletStencils_exact_polynomial_deg4`,
  `dirichletStencilLeftMinus_literal_sign_counterexample`,
  `abs_dirichletStencilLeftMinus_truncation_le`,
  `dirichletStencilLeftMinus_truncation_leading_isBigO`,
  `dirichletStencilLeftMinus_truncation_isBigO`.

## Source correspondence
* `16_05_2024.tex` (`arXiv:2407.03338v1`, §2.3.1, lines 1072–1193):
  `\label{21_dir}`, `\label{dir5}`.

## Formalization Notes
* §2.3.1 (lines 1179–1192) prints the boundary truncation expansions as $Q u - u'' = -T_e$
  with the opposite sign from $\mathbf{T}_e := P(\nabla^2 w) - Q\mathbf{w}$ in `\eqref{Intro_30}`
  (line 246). Formalized with the `\eqref{Intro_30}` sign convention `u'' - Q u`, with a
  counterexample in `dirichletStencilLeftMinus_literal_sign_counterexample`.
-/

public section
open Filter Set Polynomial
open scoped Asymptotics Nat Topology
namespace Papers.arxiv_2407_03338

/-! ### 1. Taylor Jet Infrastructure and Boundary Grid Node Coordinates -/

private noncomputable def taylorJet (f : ℝ → ℝ) (n : ℕ) (x₀ x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((k ! : ℝ)⁻¹ * (x - x₀) ^ k) * iteratedDeriv k f x₀
private lemma iteratedDeriv_comp_add (a b : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv a (iteratedDeriv b f) = iteratedDeriv (a + b) f := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
private lemma contDiff_iteratedDeriv {u : ℝ → ℝ} (m k : ℕ) (hu : ContDiff ℝ (k + m : ℕ) u) :
    ContDiff ℝ k (iteratedDeriv m u) := by
  rw [iteratedDeriv_eq_iterate]; exact hu.iterate_deriv' k m
private lemma exists_taylor_lagrange_uIcc {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ (n + 1) f)
    (x₀ x : ℝ) : ∃ ξ ∈ uIcc x₀ x,
      f x = taylorJet f n x₀ x + iteratedDeriv (n + 1) f ξ * (x - x₀) ^ (n + 1) / (n + 1)! := by
  by_cases hx : x₀ = x
  · subst hx; refine ⟨x₀, left_mem_uIcc, ?_⟩
    unfold taylorJet; rw [Finset.sum_eq_single 0] <;> simp +contextual [zero_pow]
  · obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx hf.contDiffOn
    have htay : taylorWithinEval f n (uIcc x₀ x) x₀ x = taylorJet f n x₀ x := by
      rw [taylor_within_apply]; unfold taylorJet; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : (k : WithTop ℕ∞) ≤ (n + 1 : ℕ) :=
        by exact_mod_cast le_of_lt (Finset.mem_range.mp hk)
      rw [smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
        (hf.of_le hk_le).contDiffAt left_mem_uIcc]
    exact ⟨ξ, Ioo_subset_Icc_self hξ, by linarith⟩
private lemma iteratedDeriv_polynomial_eval (p : ℝ[X]) :
    ∀ m : ℕ, iteratedDeriv m (p.eval ·) = ((Polynomial.derivative^[m] p).eval ·)
  | 0 => by ext x; simp
  | m + 1 => by
      rw [iteratedDeriv_succ, iteratedDeriv_polynomial_eval p m]
      ext x; rw [Polynomial.deriv, Function.iterate_succ_apply']
private lemma polynomial_eval_eq_taylorJet {p : ℝ[X]} {n : ℕ} (hp : p.natDegree ≤ n) (x₀ x : ℝ) :
    p.eval x = taylorJet (p.eval ·) n x₀ x := by
  have hp_cd : ContDiff ℝ (n + 1) (p.eval ·) := by
    simpa [Polynomial.aeval_def] using p.contDiff_aeval (𝕜 := ℝ) (n + 1)
  obtain ⟨ξ, _, hξ⟩ := exists_taylor_lagrange_uIcc (n := n) hp_cd x₀ x
  rw [hξ, congr_fun (iteratedDeriv_polynomial_eval p (n + 1)) ξ,
    Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le hp), Polynomial.eval_zero,
    zero_mul, zero_div, add_zero]

/-- Explicit coordinates $h/4, 3h/4, 5h/4, 7h/4$ of `bfdBlockNode` on the first two cells. -/
theorem bfdBlockNode_first_two_cells (h : ℝ) :
    bfdBlockNode h 0 0 = h / 4 ∧ bfdBlockNode h 0 1 = 3 * h / 4 ∧
      bfdBlockNode h 1 0 = 5 * h / 4 ∧ bfdBlockNode h 1 1 = 7 * h / 4 := by
  simp only [bfdBlockNode_zero, bfdBlockNode_one, bfdCellCenter_def, Nat.cast_zero, Nat.cast_one]
  exact ⟨by ring, by ring, by ring, by ring⟩
/-- Explicit coordinates $\pi - 7h/4, \pi - 5h/4, \pi - 3h/4, \pi - h/4$ on cells $N-2, N-1$. -/
theorem bfdBlockNode_dirichlet_last_two_cells {N : ℕ} (hN : 2 ≤ N) :
    bfdBlockNode (dirichletStep N) (N - 2) 0 = Real.pi - 7 * dirichletStep N / 4 ∧
      bfdBlockNode (dirichletStep N) (N - 2) 1 = Real.pi - 5 * dirichletStep N / 4 ∧
      bfdBlockNode (dirichletStep N) (N - 1) 0 = Real.pi - 3 * dirichletStep N / 4 ∧
      bfdBlockNode (dirichletStep N) (N - 1) 1 = Real.pi - dirichletStep N / 4 := by
  have : NeZero N := ⟨by omega⟩; have hmul := dirichletStep_mul_natCast N
  simp only [bfdBlockNode_zero, bfdBlockNode_one, bfdCellCenter_def,
    show ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 by push_cast [hN]; ring,
    show ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 by push_cast [show 1 ≤ N by omega]; ring]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### 2. Ghost-Point Extrapolations and $O(h^6)$ Accuracy -/

section GhostDefs
variable (u g u2 u4 h : ℝ)
/-- Sixth-order outer left ghost-point extrapolation $u_{-1/4}$ at $x_{-1/4} = -3h/4$. -/
noncomputable def ghostLeftOuter : ℝ :=
  -u + 2 * g + u2 * (3 * h / 4) ^ 2 + (1 / 12) * u4 * (3 * h / 4) ^ 4
theorem ghostLeftOuter_def : ghostLeftOuter u g u2 u4 h =
    -u + 2 * g + u2 * (3 * h / 4) ^ 2 + (1 / 12) * u4 * (3 * h / 4) ^ 4 := by rfl
@[simp, grind =] theorem ghostLeftOuter_apply : ghostLeftOuter u g u2 u4 h =
    -u + 2 * g + u2 * (3 * h / 4) ^ 2 + (1 / 12) * u4 * (3 * h / 4) ^ 4 := by rfl
/-- Sixth-order inner left ghost-point extrapolation $u_{1/4}$ at $x_{1/4} = -h/4$. -/
noncomputable def ghostLeftInner : ℝ := -u + 2 * g + u2 * (h / 4) ^ 2 + (1 / 12) * u4 * (h / 4) ^ 4
theorem ghostLeftInner_def : ghostLeftInner u g u2 u4 h =
    -u + 2 * g + u2 * (h / 4) ^ 2 + (1 / 12) * u4 * (h / 4) ^ 4 := by rfl
@[simp, grind =] theorem ghostLeftInner_apply : ghostLeftInner u g u2 u4 h =
    -u + 2 * g + u2 * (h / 4) ^ 2 + (1 / 12) * u4 * (h / 4) ^ 4 := by rfl
/-- Sixth-order inner right ghost-point extrapolation $u_{(N+1)-1/4}$ at $x = \pi + h/4$. -/
noncomputable def ghostRightInner : ℝ := -u + 2 * g + u2 * (h / 4) ^ 2 + (1 / 12) * u4 * (h / 4) ^ 4
theorem ghostRightInner_def : ghostRightInner u g u2 u4 h =
    -u + 2 * g + u2 * (h / 4) ^ 2 + (1 / 12) * u4 * (h / 4) ^ 4 := by rfl
@[simp, grind =] theorem ghostRightInner_apply : ghostRightInner u g u2 u4 h =
    -u + 2 * g + u2 * (h / 4) ^ 2 + (1 / 12) * u4 * (h / 4) ^ 4 := by rfl
/-- Sixth-order outer right ghost-point extrapolation $u_{(N+1)+1/4}$ at $x = \pi + 3h/4$. -/
noncomputable def ghostRightOuter : ℝ :=
  -u + 2 * g + u2 * (3 * h / 4) ^ 2 + (1 / 12) * u4 * (3 * h / 4) ^ 4
theorem ghostRightOuter_def : ghostRightOuter u g u2 u4 h =
    -u + 2 * g + u2 * (3 * h / 4) ^ 2 + (1 / 12) * u4 * (3 * h / 4) ^ 4 := by rfl
@[simp, grind =] theorem ghostRightOuter_apply : ghostRightOuter u g u2 u4 h =
    -u + 2 * g + u2 * (3 * h / 4) ^ 2 + (1 / 12) * u4 * (3 * h / 4) ^ 4 := by rfl
end GhostDefs

private lemma symmetric_ghost_taylorJet_five (f : ℝ → ℝ) (x₀ d : ℝ) :
    taylorJet f 5 x₀ (x₀ - d) + taylorJet f 5 x₀ (x₀ + d) =
      2 * f x₀ + iteratedDeriv 2 f x₀ * d ^ 2 + (1 / 12) * iteratedDeriv 4 f x₀ * d ^ 4 := by
  unfold taylorJet; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDeriv_zero, Nat.factorial]; norm_num; ring
private lemma symmetric_ghost_poly {p : ℝ[X]} (hp : p.natDegree ≤ 5) (x₀ d : ℝ) :
    -p.eval (x₀ + d) + 2 * p.eval x₀ + iteratedDeriv 2 (p.eval ·) x₀ * d ^ 2 +
        (1 / 12) * iteratedDeriv 4 (p.eval ·) x₀ * d ^ 4 = p.eval (x₀ - d) ∧
    -p.eval (x₀ - d) + 2 * p.eval x₀ + iteratedDeriv 2 (p.eval ·) x₀ * d ^ 2 +
        (1 / 12) * iteratedDeriv 4 (p.eval ·) x₀ * d ^ 4 = p.eval (x₀ + d) := by
  have h1 := polynomial_eval_eq_taylorJet hp x₀ (x₀ - d)
  have h2 := polynomial_eval_eq_taylorJet hp x₀ (x₀ + d)
  have hs := symmetric_ghost_taylorJet_five (p.eval ·) x₀ d
  exact ⟨by linarith, by linarith⟩

/-- Exactness of `ghostLeftOuter` on all real polynomials of degree at most $5$. -/
theorem ghostLeftOuter_polynomial_eq {p : ℝ[X]} (hp : p.natDegree ≤ 5) (h : ℝ) :
    ghostLeftOuter (p.eval (3 * h / 4)) (p.eval 0) (iteratedDeriv 2 (p.eval ·) 0)
      (iteratedDeriv 4 (p.eval ·) 0) h = p.eval (-3 * h / 4) := by
  simpa [ghostLeftOuter_apply, neg_div, neg_mul] using (symmetric_ghost_poly hp 0 (3 * h / 4)).1
/-- Exactness of `ghostLeftInner` on all real polynomials of degree at most $5$. -/
theorem ghostLeftInner_polynomial_eq {p : ℝ[X]} (hp : p.natDegree ≤ 5) (h : ℝ) :
    ghostLeftInner (p.eval (h / 4)) (p.eval 0) (iteratedDeriv 2 (p.eval ·) 0)
      (iteratedDeriv 4 (p.eval ·) 0) h = p.eval (-h / 4) := by
  simpa [ghostLeftInner_apply, neg_div] using (symmetric_ghost_poly hp 0 (h / 4)).1
/-- Exactness of `ghostRightInner` on all real polynomials of degree at most $5$. -/
theorem ghostRightInner_polynomial_eq {p : ℝ[X]} (hp : p.natDegree ≤ 5) (h : ℝ) :
    ghostRightInner (p.eval (Real.pi - h / 4)) (p.eval Real.pi)
      (iteratedDeriv 2 (p.eval ·) Real.pi) (iteratedDeriv 4 (p.eval ·) Real.pi) h =
      p.eval (Real.pi + h / 4) := (symmetric_ghost_poly hp Real.pi (h / 4)).2
/-- Exactness of `ghostRightOuter` on all real polynomials of degree at most $5$. -/
theorem ghostRightOuter_polynomial_eq {p : ℝ[X]} (hp : p.natDegree ≤ 5) (h : ℝ) :
    ghostRightOuter (p.eval (Real.pi - 3 * h / 4)) (p.eval Real.pi)
      (iteratedDeriv 2 (p.eval ·) Real.pi) (iteratedDeriv 4 (p.eval ·) Real.pi) h =
      p.eval (Real.pi + 3 * h / 4) := (symmetric_ghost_poly hp Real.pi (3 * h / 4)).2
/-- Exact sixth-order Lagrange remainder identity for symmetric ghost-point extrapolation of $u$. -/
theorem exists_ghost_extrapolation_lagrange_remainder {u : ℝ → ℝ} (hu : ContDiff ℝ 6 u)
    (x₀ d : ℝ) : ∃ ξ₁ ∈ uIcc x₀ (x₀ - d), ∃ ξ₂ ∈ uIcc x₀ (x₀ + d),
      u (x₀ - d) - (-u (x₀ + d) + 2 * u x₀ + iteratedDeriv 2 u x₀ * d ^ 2 +
          (1 / 12) * iteratedDeriv 4 u x₀ * d ^ 4) =
        (iteratedDeriv 6 u ξ₁ + iteratedDeriv 6 u ξ₂) * d ^ 6 / 720 := by
  obtain ⟨ξ₁, hξ₁, h1⟩ := exists_taylor_lagrange_uIcc (n := 5) hu x₀ (x₀ - d)
  obtain ⟨ξ₂, hξ₂, h2⟩ := exists_taylor_lagrange_uIcc (n := 5) hu x₀ (x₀ + d)
  refine ⟨ξ₁, hξ₁, ξ₂, hξ₂, ?_⟩; have hsym := symmetric_ghost_taylorJet_five u x₀ d
  rw [h1, h2, show ((5 + 1)! : ℝ) = 720 by norm_num [Nat.factorial]]
  linarith [show (x₀ - d - x₀) ^ 6 = d ^ 6 by ring, show (x₀ + d - x₀) ^ 6 = d ^ 6 by ring]

private lemma uIcc_offset_subset_Icc (x₀ a b R : ℝ) (ha : |a| ≤ R) (hb : |b| ≤ R) :
    uIcc (x₀ + a) (x₀ + b) ⊆ Icc (x₀ - R) (x₀ + R) := fun _ hy ↦ by
  rw [mem_uIcc] at hy; obtain ⟨_, _⟩ := abs_le.mp ha; obtain ⟨_, _⟩ := abs_le.mp hb
  rcases hy with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by linarith, by linarith⟩
private lemma abs_ghost_extrapolation_sub_le {u : ℝ → ℝ} {x₀ d M : ℝ} (hu : ContDiff ℝ 6 u)
    (hd : 0 ≤ d) (hM : ∀ y ∈ Icc (x₀ - d) (x₀ + d), |iteratedDeriv 6 u y| ≤ M) :
    |(-u (x₀ + d) + 2 * u x₀ + iteratedDeriv 2 u x₀ * d ^ 2 +
        (1 / 12) * iteratedDeriv 4 u x₀ * d ^ 4) - u (x₀ - d)| ≤ M / 360 * d ^ 6 ∧
    |(-u (x₀ - d) + 2 * u x₀ + iteratedDeriv 2 u x₀ * d ^ 2 +
        (1 / 12) * iteratedDeriv 4 u x₀ * d ^ 4) - u (x₀ + d)| ≤ M / 360 * d ^ 6 := by
  obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, hrem⟩ := exists_ghost_extrapolation_lagrange_remainder hu x₀ d
  have h1 := hM ξ₁ (uIcc_offset_subset_Icc x₀ 0 (-d) d (by rw [abs_zero]; exact hd)
    (by rw [abs_neg, abs_of_nonneg hd]) (by simpa [sub_eq_add_neg] using hξ₁))
  have h2 := hM ξ₂ (uIcc_offset_subset_Icc x₀ 0 d d (by rw [abs_zero]; exact hd)
    (by rw [abs_of_nonneg hd]) (by simpa using hξ₂))
  have hd6 : 0 ≤ d ^ 6 := by positivity
  have hsum : |iteratedDeriv 6 u ξ₁ + iteratedDeriv 6 u ξ₂| ≤ 2 * M :=
    (abs_add_le _ _).trans (by linarith)
  have hbd : |(iteratedDeriv 6 u ξ₁ + iteratedDeriv 6 u ξ₂) * d ^ 6 / 720| ≤ M / 360 * d ^ 6 := by
    rw [abs_div, abs_mul, abs_of_nonneg hd6, show |(720 : ℝ)| = 720 by norm_num]; nlinarith
  exact ⟨by rwa [abs_sub_comm, hrem], by rwa [show (-u (x₀ - d) + 2 * u x₀ +
    iteratedDeriv 2 u x₀ * d ^ 2 + (1 / 12) * iteratedDeriv 4 u x₀ * d ^ 4) - u (x₀ + d) =
    -((iteratedDeriv 6 u ξ₁ + iteratedDeriv 6 u ξ₂) * d ^ 6 / 720) by linarith, abs_neg]⟩

/-- Sixth-order $O(h^6)$ Lagrange error bound for `ghostLeftOuter` on any $C^6$ function $u$. -/
theorem abs_ghostLeftOuter_sub_le {u : ℝ → ℝ} {h M : ℝ} (hu : ContDiff ℝ 6 u) (hh : 0 ≤ h)
    (hM : ∀ y ∈ Icc (-3 * h / 4) (3 * h / 4), |iteratedDeriv 6 u y| ≤ M) :
    |ghostLeftOuter (u (3 * h / 4)) (u 0) (iteratedDeriv 2 u 0) (iteratedDeriv 4 u 0) h -
        u (-3 * h / 4)| ≤ M / 360 * (3 * h / 4) ^ 6 := by
  simpa [ghostLeftOuter_apply, neg_div, neg_mul] using
    (abs_ghost_extrapolation_sub_le hu (x₀ := 0) (d := 3 * h / 4) (by positivity)
      (fun y hy ↦ hM y ⟨by linarith [hy.1], by linarith [hy.2]⟩)).1
/-- Sixth-order $O(h^6)$ Lagrange error bound for `ghostLeftInner` on any $C^6$ function $u$. -/
theorem abs_ghostLeftInner_sub_le {u : ℝ → ℝ} {h M : ℝ} (hu : ContDiff ℝ 6 u) (hh : 0 ≤ h)
    (hM : ∀ y ∈ Icc (-h / 4) (h / 4), |iteratedDeriv 6 u y| ≤ M) :
    |ghostLeftInner (u (h / 4)) (u 0) (iteratedDeriv 2 u 0) (iteratedDeriv 4 u 0) h -
        u (-h / 4)| ≤ M / 360 * (h / 4) ^ 6 := by
  simpa [ghostLeftInner_apply, neg_div] using
    (abs_ghost_extrapolation_sub_le hu (x₀ := 0) (d := h / 4) (by positivity)
      (fun y hy ↦ hM y ⟨by linarith [hy.1], by linarith [hy.2]⟩)).1
/-- Sixth-order $O(h^6)$ Lagrange error bound for `ghostRightInner` on any $C^6$ function $u$. -/
theorem abs_ghostRightInner_sub_le {u : ℝ → ℝ} {h M : ℝ} (hu : ContDiff ℝ 6 u) (hh : 0 ≤ h)
    (hM : ∀ y ∈ Icc (Real.pi - h / 4) (Real.pi + h / 4), |iteratedDeriv 6 u y| ≤ M) :
    |ghostRightInner (u (Real.pi - h / 4)) (u Real.pi) (iteratedDeriv 2 u Real.pi)
          (iteratedDeriv 4 u Real.pi) h - u (Real.pi + h / 4)| ≤ M / 360 * (h / 4) ^ 6 :=
  (abs_ghost_extrapolation_sub_le hu (by positivity) hM).2
/-- Sixth-order $O(h^6)$ Lagrange error bound for `ghostRightOuter` on any $C^6$ function $u$. -/
theorem abs_ghostRightOuter_sub_le {u : ℝ → ℝ} {h M : ℝ} (hu : ContDiff ℝ 6 u) (hh : 0 ≤ h)
    (hM : ∀ y ∈ Icc (Real.pi - 3 * h / 4) (Real.pi + 3 * h / 4), |iteratedDeriv 6 u y| ≤ M) :
    |ghostRightOuter (u (Real.pi - 3 * h / 4)) (u Real.pi) (iteratedDeriv 2 u Real.pi)
          (iteratedDeriv 4 u Real.pi) h - u (Real.pi + 3 * h / 4)| ≤
      M / 360 * (3 * h / 4) ^ 6 :=
  (abs_ghost_extrapolation_sub_le hu (by positivity) hM).2

/-! ### 3. Mixed Partial Commutation and 1D Heat PDE Boundary Compatibility -/

private lemma deriv_partial_fst_eq {w : ℝ × ℝ → ℝ} (hw : Differentiable ℝ w) (x t : ℝ) :
    deriv (fun ξ ↦ w (ξ, t)) x = fderiv ℝ w (x, t) (1, 0) :=
  ((hw (x, t)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))).deriv
private lemma deriv_partial_snd_eq {w : ℝ × ℝ → ℝ} (hw : Differentiable ℝ w) (x t : ℝ) :
    deriv (fun τ ↦ w (x, τ)) t = fderiv ℝ w (x, t) (0, 1) :=
  ((hw (x, t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).deriv
private lemma contDiff_partial_fst {w : ℝ × ℝ → ℝ} {n : ℕ} (hw : ContDiff ℝ (n + 1) w) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ deriv (fun ξ ↦ w (ξ, p.2)) p.1) := by
  rw [funext fun p : ℝ × ℝ ↦ deriv_partial_fst_eq (hw.differentiable (by positivity)) p.1 p.2]
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp (hw.fderiv_right le_rfl)
private lemma contDiff_partial_snd {w : ℝ × ℝ → ℝ} {n : ℕ} (hw : ContDiff ℝ (n + 1) w) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ w (p.1, τ)) p.2) := by
  rw [funext fun p : ℝ × ℝ ↦ deriv_partial_snd_eq (hw.differentiable (by positivity)) p.1 p.2]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp (hw.fderiv_right le_rfl)
private lemma deriv_partial_comm {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 2 w) (x₀ t₀ : ℝ) :
    deriv (fun τ ↦ deriv (fun ξ ↦ w (ξ, τ)) x₀) t₀ =
      deriv (fun ξ ↦ deriv (fun τ ↦ w (ξ, τ)) t₀) x₀ := by
  have hd : Differentiable ℝ w := hw.differentiable two_ne_zero
  have hdf := (hw.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero (x₀, t₀)
  simp_rw [deriv_partial_fst_eq hd, deriv_partial_snd_eq hd]
  have e1 := (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (x₀, t₀)
    hdf.hasFDerivAt).comp_hasDerivAt t₀ ((hasDerivAt_const t₀ x₀).prodMk
      (show HasDerivAt (fun t ↦ t) 1 t₀ from hasDerivAt_id t₀))).deriv
  have e2 := (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (x₀, t₀)
    hdf.hasFDerivAt).comp_hasDerivAt x₀ ((show HasDerivAt (fun x ↦ x) 1 x₀ from
      hasDerivAt_id x₀).prodMk (hasDerivAt_const x₀ t₀))).deriv
  dsimp only [Function.comp_def, ContinuousLinearMap.apply_apply] at e1 e2; rw [e1, e2]
  exact (hw.contDiffAt.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
private lemma deriv_snd_iteratedDeriv_two_fst {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 3 w)
    (x₀ t₀ : ℝ) : deriv (fun τ ↦ iteratedDeriv 2 (fun ξ ↦ w (ξ, τ)) x₀) t₀ =
      iteratedDeriv 2 (fun ξ ↦ deriv (fun τ ↦ w (ξ, τ)) t₀) x₀ := by
  let w₁ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun ξ ↦ w (ξ, p.2)) p.1
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  have hstep2 : (fun ξ ↦ deriv (fun τ ↦ w₁ (ξ, τ)) t₀) =
      fun ξ ↦ deriv (fun ξ' ↦ deriv (fun τ ↦ w (ξ', τ)) t₀) ξ :=
    funext fun ξ ↦ deriv_partial_comm (hw.of_le (by norm_num)) ξ t₀
  simpa [w₁, hstep2] using deriv_partial_comm (contDiff_partial_fst (n := 2) hw) x₀ t₀
private lemma dirichlet1D_uxx_at {u F : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {x₀ : ℝ}
    (hpde : ∀ x t, deriv (fun s ↦ u (x, s)) t = iteratedDeriv 2 (fun y ↦ u (y, t)) x + F (x, t))
    (hg : ∀ t, u (x₀, t) = g t) (t : ℝ) :
    iteratedDeriv 2 (fun x ↦ u (x, t)) x₀ = deriv g t - F (x₀, t) := by
  have hp := hpde x₀ t; rw [show (fun s ↦ u (x₀, s)) = g from funext hg] at hp; linarith
private lemma dirichlet1D_uxxxx_at {u F : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {x₀ : ℝ}
    (hu : ContDiff ℝ 4 u) (hF : ContDiff ℝ 2 F)
    (hpde : ∀ x t, deriv (fun s ↦ u (x, s)) t = iteratedDeriv 2 (fun y ↦ u (y, t)) x + F (x, t))
    (hg : ∀ t, u (x₀, t) = g t) (t : ℝ) :
    iteratedDeriv 4 (fun x ↦ u (x, t)) x₀ = iteratedDeriv 2 g t -
      deriv (fun s ↦ F (x₀, s)) t - iteratedDeriv 2 (fun x ↦ F (x, t)) x₀ := by
  have hut_c2 : ContDiff ℝ 2 (fun x ↦ deriv (fun s ↦ u (x, s)) t) :=
    ((contDiff_partial_snd (n := 3) hu).of_le (by norm_num)).comp
      (contDiff_id.prodMk contDiff_const)
  have hFx_c2 : ContDiff ℝ 2 (fun x ↦ F (x, t)) := hF.comp (contDiff_id.prodMk contDiff_const)
  have hpde_sub : iteratedDeriv 2 (fun x ↦ u (x, t)) =
      (fun y ↦ deriv (fun s ↦ u (y, s)) t) - (fun y ↦ F (y, t)) :=
    funext fun y ↦ by simp only [Pi.sub_apply]; linarith [hpde y t]
  rw [(congr_fun (iteratedDeriv_comp_add 2 2 (fun x ↦ u (x, t))) x₀).symm, hpde_sub,
    iteratedDeriv_sub hut_c2.contDiffAt hFx_c2.contDiffAt,
    ← deriv_snd_iteratedDeriv_two_fst (hu.of_le (by norm_num)) x₀ t,
    funext (dirichlet1D_uxx_at hpde hg)]
  have hg_c4 : ContDiff ℝ 4 g := (funext hg) ▸ hu.comp (contDiff_const.prodMk contDiff_id)
  have hdg : DifferentiableAt ℝ (deriv g) t :=
    ((hg_c4.iterate_deriv' 3 1).differentiable (by positivity)) t
  have hFt : DifferentiableAt ℝ (fun s ↦ F (x₀, s)) t :=
    ((hF.comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero) t
  change deriv ((deriv g) - (fun s ↦ F (x₀, s))) t - _ = _
  rw [deriv_sub hdg hFt]; simp only [iteratedDeriv_succ, iteratedDeriv_zero]

section Compatibility
variable {u F : ℝ × ℝ → ℝ} {g₀ gpi : ℝ → ℝ}
/-- Second spatial derivative compatibility at $x = 0$ for $u_t = u_{xx} + F$, $u(0,t)=g_0(t)$. -/
theorem dirichlet1D_uxx_zero
    (hpde : ∀ x t, deriv (fun s ↦ u (x, s)) t = iteratedDeriv 2 (fun y ↦ u (y, t)) x + F (x, t))
    (hg₀ : ∀ t, u (0, t) = g₀ t) (t : ℝ) :
    iteratedDeriv 2 (fun x ↦ u (x, t)) 0 = deriv g₀ t - F (0, t) := dirichlet1D_uxx_at hpde hg₀ t
/-- Second spatial derivative compatibility at $x = \pi$ for $u_t = u_{xx}+F$, $u(\pi,t)=g_\pi$. -/
theorem dirichlet1D_uxx_pi
    (hpde : ∀ x t, deriv (fun s ↦ u (x, s)) t = iteratedDeriv 2 (fun y ↦ u (y, t)) x + F (x, t))
    (hgpi : ∀ t, u (Real.pi, t) = gpi t) (t : ℝ) :
    iteratedDeriv 2 (fun x ↦ u (x, t)) Real.pi = deriv gpi t - F (Real.pi, t) :=
  dirichlet1D_uxx_at hpde hgpi t
/-- Fourth spatial derivative compatibility at $x = 0$ for a $C^4$ solution of $u_t = u_{xx}+F$. -/
theorem dirichlet1D_uxxxx_zero (hu : ContDiff ℝ 4 u) (hF : ContDiff ℝ 2 F)
    (hpde : ∀ x t, deriv (fun s ↦ u (x, s)) t = iteratedDeriv 2 (fun y ↦ u (y, t)) x + F (x, t))
    (hg₀ : ∀ t, u (0, t) = g₀ t) (t : ℝ) :
    iteratedDeriv 4 (fun x ↦ u (x, t)) 0 = iteratedDeriv 2 g₀ t -
      deriv (fun s ↦ F (0, s)) t - iteratedDeriv 2 (fun x ↦ F (x, t)) 0 :=
  dirichlet1D_uxxxx_at hu hF hpde hg₀ t
/-- Fourth spatial derivative compatibility at $x=\pi$ for a $C^4$ solution of $u_t = u_{xx}+F$. -/
theorem dirichlet1D_uxxxx_pi (hu : ContDiff ℝ 4 u) (hF : ContDiff ℝ 2 F)
    (hpde : ∀ x t, deriv (fun s ↦ u (x, s)) t = iteratedDeriv 2 (fun y ↦ u (y, t)) x + F (x, t))
    (hgpi : ∀ t, u (Real.pi, t) = gpi t) (t : ℝ) :
    iteratedDeriv 4 (fun x ↦ u (x, t)) Real.pi = iteratedDeriv 2 gpi t -
      deriv (fun s ↦ F (Real.pi, s)) t - iteratedDeriv 2 (fun x ↦ F (x, t)) Real.pi :=
  dirichlet1D_uxxxx_at hu hF hpde hgpi t
/-- Combined system of all four second- and fourth-order spatial boundary compatibility identities
at $x = 0$ and $x = \pi$ for the 1D Dirichlet heat initial-boundary value problem. -/
theorem dirichlet1D_boundary_compatibility (hu : ContDiff ℝ 4 u) (hF : ContDiff ℝ 2 F)
    (hpde : ∀ x t, deriv (fun s ↦ u (x, s)) t = iteratedDeriv 2 (fun y ↦ u (y, t)) x + F (x, t))
    (hg₀ : ∀ t, u (0, t) = g₀ t)
    (hgpi : ∀ t, u (Real.pi, t) = gpi t) (t : ℝ) :
    iteratedDeriv 2 (fun x ↦ u (x, t)) 0 = deriv g₀ t - F (0, t) ∧
      iteratedDeriv 2 (fun x ↦ u (x, t)) Real.pi = deriv gpi t - F (Real.pi, t) ∧
      iteratedDeriv 4 (fun x ↦ u (x, t)) 0 =
        iteratedDeriv 2 g₀ t - deriv (fun s ↦ F (0, s)) t - iteratedDeriv 2 (fun x ↦ F (x, t)) 0 ∧
      iteratedDeriv 4 (fun x ↦ u (x, t)) Real.pi = iteratedDeriv 2 gpi t -
        deriv (fun s ↦ F (Real.pi, s)) t - iteratedDeriv 2 (fun x ↦ F (x, t)) Real.pi :=
  ⟨dirichlet1D_uxx_zero hpde hg₀ t, dirichlet1D_uxx_pi hpde hgpi t,
    dirichlet1D_uxxxx_zero hu hF hpde hg₀ t, dirichlet1D_uxxxx_pi hu hF hpde hgpi t⟩
end Compatibility

/-! ### 4. Boundary Stencils, Ghost-Point Substitution, and Polynomial Truncation -/

section InteriorStencils
variable (c h m5 m3 m1 p1 p3 p5 : ℝ)
/-- Six-point interior BFD approximation to $u_{xx}$ at the left node $x_{j-1/4}$ of cell $j$. -/
noncomputable def dirichletInteriorStencilMinus : ℝ :=
  1 / (12 * (h / 2) ^ 2) * ((-m5 + 16 * m3 - 30 * m1 + 16 * p1 - p3) +
    c * (m5 - 5 * m3 + 10 * m1 - 10 * p1 + 5 * p3 - p5))
theorem dirichletInteriorStencilMinus_def : dirichletInteriorStencilMinus c h m5 m3 m1 p1 p3 p5 =
    1 / (12 * (h / 2) ^ 2) * ((-m5 + 16 * m3 - 30 * m1 + 16 * p1 - p3) +
      c * (m5 - 5 * m3 + 10 * m1 - 10 * p1 + 5 * p3 - p5)) := by rfl
@[simp, grind =] theorem dirichletInteriorStencilMinus_apply :
    dirichletInteriorStencilMinus c h m5 m3 m1 p1 p3 p5 = 1 / (12 * (h / 2) ^ 2) *
      ((-m5 + 16 * m3 - 30 * m1 + 16 * p1 - p3) +
        c * (m5 - 5 * m3 + 10 * m1 - 10 * p1 + 5 * p3 - p5)) := by rfl
/-- Six-point interior BFD approximation to $u_{xx}$ at the right node $x_{j+1/4}$ of cell $j$. -/
noncomputable def dirichletInteriorStencilPlus : ℝ :=
  1 / (12 * (h / 2) ^ 2) * ((-m3 + 16 * m1 - 30 * p1 + 16 * p3 - p5) +
    c * (-m5 + 5 * m3 - 10 * m1 + 10 * p1 - 5 * p3 + p5))
theorem dirichletInteriorStencilPlus_def : dirichletInteriorStencilPlus c h m5 m3 m1 p1 p3 p5 =
    1 / (12 * (h / 2) ^ 2) * ((-m3 + 16 * m1 - 30 * p1 + 16 * p3 - p5) +
      c * (-m5 + 5 * m3 - 10 * m1 + 10 * p1 - 5 * p3 + p5)) := by rfl
@[simp, grind =] theorem dirichletInteriorStencilPlus_apply :
    dirichletInteriorStencilPlus c h m5 m3 m1 p1 p3 p5 = 1 / (12 * (h / 2) ^ 2) *
      ((-m3 + 16 * m1 - 30 * p1 + 16 * p3 - p5) +
        c * (-m5 + 5 * m3 - 10 * m1 + 10 * p1 - 5 * p3 + p5)) := by rfl
end InteriorStencils

section BoundaryStencils
variable (c h g u2 u4 a b d e : ℝ)
/-- Boundary BFD stencil approximating $u_{xx}$ at the first left-cell node $x_{1-1/4} = h/4$. -/
noncomputable def dirichletStencilLeftMinus : ℝ :=
  1 / (12 * (h / 2) ^ 2) * ((30 - 8 * c) * g + (7 + 4 * c) * (h / 4) ^ 2 * u2 +
    (-65 + 76 * c) / 12 * (h / 4) ^ 4 * u4 + (-46 * a + 17 * b - d) +
    c * (15 * a - 11 * b + 5 * d - e))
theorem dirichletStencilLeftMinus_def : dirichletStencilLeftMinus c h g u2 u4 a b d e =
    1 / (12 * (h / 2) ^ 2) * ((30 - 8 * c) * g + (7 + 4 * c) * (h / 4) ^ 2 * u2 +
      (-65 + 76 * c) / 12 * (h / 4) ^ 4 * u4 + (-46 * a + 17 * b - d) +
      c * (15 * a - 11 * b + 5 * d - e)) := by rfl
@[simp, grind =] theorem dirichletStencilLeftMinus_apply :
    dirichletStencilLeftMinus c h g u2 u4 a b d e = 1 / (12 * (h / 2) ^ 2) *
      ((30 - 8 * c) * g + (7 + 4 * c) * (h / 4) ^ 2 * u2 + (-65 + 76 * c) / 12 * (h / 4) ^ 4 * u4 +
        (-46 * a + 17 * b - d) + c * (15 * a - 11 * b + 5 * d - e)) := by rfl
/-- Boundary BFD stencil approximating $u_{xx}$ at the second left-cell node $x_{1+1/4} = 3h/4$. -/
noncomputable def dirichletStencilLeftPlus : ℝ :=
  1 / (12 * (h / 2) ^ 2) * ((-2 + 8 * c) * g + (-1 - 4 * c) * (h / 4) ^ 2 * u2 +
    (-1 - 76 * c) / 12 * (h / 4) ^ 4 * u4 + (17 * a - 30 * b + 16 * d - e) +
    c * (-15 * a + 11 * b - 5 * d + e))
theorem dirichletStencilLeftPlus_def : dirichletStencilLeftPlus c h g u2 u4 a b d e =
    1 / (12 * (h / 2) ^ 2) * ((-2 + 8 * c) * g + (-1 - 4 * c) * (h / 4) ^ 2 * u2 +
      (-1 - 76 * c) / 12 * (h / 4) ^ 4 * u4 + (17 * a - 30 * b + 16 * d - e) +
      c * (-15 * a + 11 * b - 5 * d + e)) := by rfl
@[simp, grind =] theorem dirichletStencilLeftPlus_apply :
    dirichletStencilLeftPlus c h g u2 u4 a b d e = 1 / (12 * (h / 2) ^ 2) *
      ((-2 + 8 * c) * g + (-1 - 4 * c) * (h / 4) ^ 2 * u2 + (-1 - 76 * c) / 12 * (h / 4) ^ 4 * u4 +
        (17 * a - 30 * b + 16 * d - e) + c * (-15 * a + 11 * b - 5 * d + e)) := by rfl
/-- Boundary BFD stencil approximating $u_{xx}$ at $x_{N-1/4} = \pi - 3h/4$. -/
noncomputable def dirichletStencilRightMinus : ℝ :=
  1 / (12 * (h / 2) ^ 2) * ((-2 + 8 * c) * g + (-1 - 4 * c) * (h / 4) ^ 2 * u2 +
    (-1 - 76 * c) / 12 * (h / 4) ^ 4 * u4 + (-a + 16 * b - 30 * d + 17 * e) +
    c * (a - 5 * b + 11 * d - 15 * e))
theorem dirichletStencilRightMinus_def : dirichletStencilRightMinus c h g u2 u4 a b d e =
    1 / (12 * (h / 2) ^ 2) * ((-2 + 8 * c) * g + (-1 - 4 * c) * (h / 4) ^ 2 * u2 +
      (-1 - 76 * c) / 12 * (h / 4) ^ 4 * u4 + (-a + 16 * b - 30 * d + 17 * e) +
      c * (a - 5 * b + 11 * d - 15 * e)) := by rfl
@[simp, grind =] theorem dirichletStencilRightMinus_apply :
    dirichletStencilRightMinus c h g u2 u4 a b d e = 1 / (12 * (h / 2) ^ 2) *
      ((-2 + 8 * c) * g + (-1 - 4 * c) * (h / 4) ^ 2 * u2 + (-1 - 76 * c) / 12 * (h / 4) ^ 4 * u4 +
        (-a + 16 * b - 30 * d + 17 * e) + c * (a - 5 * b + 11 * d - 15 * e)) := by rfl
/-- Boundary BFD stencil approximating $u_{xx}$ at $x_{N+1/4} = \pi - h/4$. -/
noncomputable def dirichletStencilRightPlus : ℝ :=
  1 / (12 * (h / 2) ^ 2) * ((30 - 8 * c) * g + (7 + 4 * c) * (h / 4) ^ 2 * u2 +
    (-65 + 76 * c) / 12 * (h / 4) ^ 4 * u4 + (-b + 17 * d - 46 * e) +
    c * (-a + 5 * b - 11 * d + 15 * e))
theorem dirichletStencilRightPlus_def : dirichletStencilRightPlus c h g u2 u4 a b d e =
    1 / (12 * (h / 2) ^ 2) * ((30 - 8 * c) * g + (7 + 4 * c) * (h / 4) ^ 2 * u2 +
      (-65 + 76 * c) / 12 * (h / 4) ^ 4 * u4 + (-b + 17 * d - 46 * e) +
      c * (-a + 5 * b - 11 * d + 15 * e)) := by rfl
@[simp, grind =] theorem dirichletStencilRightPlus_apply :
    dirichletStencilRightPlus c h g u2 u4 a b d e = 1 / (12 * (h / 2) ^ 2) *
      ((30 - 8 * c) * g + (7 + 4 * c) * (h / 4) ^ 2 * u2 + (-65 + 76 * c) / 12 * (h / 4) ^ 4 * u4 +
        (-b + 17 * d - 46 * e) + c * (-a + 5 * b - 11 * d + 15 * e)) := by rfl

/-- Substituting `ghostLeftOuter` and `ghostLeftInner` into `dirichletInteriorStencilMinus`. -/
theorem dirichletInteriorStencilMinus_ghostLeft :
    dirichletInteriorStencilMinus c h (ghostLeftOuter b g u2 u4 h) (ghostLeftInner a g u2 u4 h)
        a b d e = dirichletStencilLeftMinus c h g u2 u4 a b d e := by
  simp only [dirichletInteriorStencilMinus_apply, dirichletStencilLeftMinus_apply,
    ghostLeftOuter_apply, ghostLeftInner_apply]; ring
/-- Substituting `ghostLeftOuter` and `ghostLeftInner` into `dirichletInteriorStencilPlus`. -/
theorem dirichletInteriorStencilPlus_ghostLeft :
    dirichletInteriorStencilPlus c h (ghostLeftOuter b g u2 u4 h) (ghostLeftInner a g u2 u4 h)
        a b d e = dirichletStencilLeftPlus c h g u2 u4 a b d e := by
  simp only [dirichletInteriorStencilPlus_apply, dirichletStencilLeftPlus_apply,
    ghostLeftOuter_apply, ghostLeftInner_apply]; ring
/-- Substituting `ghostRightInner` and `ghostRightOuter` into `dirichletInteriorStencilMinus`. -/
theorem dirichletInteriorStencilMinus_ghostRight :
    dirichletInteriorStencilMinus c h a b d e (ghostRightInner e g u2 u4 h)
        (ghostRightOuter d g u2 u4 h) = dirichletStencilRightMinus c h g u2 u4 a b d e := by
  simp only [dirichletInteriorStencilMinus_apply, dirichletStencilRightMinus_apply,
    ghostRightInner_apply, ghostRightOuter_apply]; ring
/-- Substituting `ghostRightInner` and `ghostRightOuter` into `dirichletInteriorStencilPlus`. -/
theorem dirichletInteriorStencilPlus_ghostRight :
    dirichletInteriorStencilPlus c h a b d e (ghostRightInner e g u2 u4 h)
        (ghostRightOuter d g u2 u4 h) = dirichletStencilRightPlus c h g u2 u4 a b d e := by
  simp only [dirichletInteriorStencilPlus_apply, dirichletStencilRightPlus_apply,
    ghostRightInner_apply, ghostRightOuter_apply]; ring
end BoundaryStencils

private lemma right_stencil_eq_left_neg (c h g u2 u4 a b d e : ℝ) :
    dirichletStencilRightMinus c h g u2 u4 a b d e =
      dirichletStencilLeftPlus c (-h) g u2 u4 e d b a ∧
    dirichletStencilRightPlus c h g u2 u4 a b d e =
      dirichletStencilLeftMinus c (-h) g u2 u4 e d b a := by
  simp only [dirichletStencilRightMinus_apply, dirichletStencilRightPlus_apply,
    dirichletStencilLeftPlus_apply, dirichletStencilLeftMinus_apply]
  exact ⟨by ring, by ring⟩
private lemma pi_neg_nodes (h : ℝ) :
    Real.pi + (-h) / 4 = Real.pi - h / 4 ∧ Real.pi + 3 * (-h) / 4 = Real.pi - 3 * h / 4 ∧
      Real.pi + 5 * (-h) / 4 = Real.pi - 5 * h / 4 ∧
      Real.pi + 7 * (-h) / 4 = Real.pi - 7 * h / 4 := ⟨by ring, by ring, by ring, by ring⟩
private noncomputable def evalStencilLeft (S : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℝ → ℝ) (x₀ c h : ℝ) : ℝ :=
  S c h (u x₀) (iteratedDeriv 2 u x₀) (iteratedDeriv 4 u x₀) (u (x₀ + h / 4)) (u (x₀ + 3 * h / 4))
    (u (x₀ + 5 * h / 4)) (u (x₀ + 7 * h / 4))
private noncomputable def evalStencilJet (S : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (f : ℝ → ℝ) (k : ℕ) (x₀ z c h : ℝ) : ℝ :=
  S c h (taylorJet f (k + 4) z x₀) (taylorJet (iteratedDeriv 2 f) (k + 2) z x₀)
    (taylorJet (iteratedDeriv 4 f) k z x₀) (taylorJet f (k + 4) z (x₀ + h / 4))
    (taylorJet f (k + 4) z (x₀ + 3 * h / 4)) (taylorJet f (k + 4) z (x₀ + 5 * h / 4))
    (taylorJet f (k + 4) z (x₀ + 7 * h / 4))
private lemma jet_stencilLeft_at (f : ℝ → ℝ) (x₀ c : ℝ) {h : ℝ} (hh : h ≠ 0) :
    evalStencilJet dirichletStencilLeftMinus f 0 x₀ (x₀ + h / 4) c h =
      iteratedDeriv 2 f (x₀ + h / 4) ∧
    evalStencilJet dirichletStencilLeftPlus f 0 x₀ (x₀ + 3 * h / 4) c h =
      iteratedDeriv 2 f (x₀ + 3 * h / 4) ∧
    evalStencilJet dirichletStencilLeftMinus f 2 x₀ (x₀ + h / 4) c h -
      iteratedDeriv 2 f (x₀ + h / 4) = -(2359 / 4423680) * h ^ 4 * iteratedDeriv 6 f (x₀ + h / 4) +
        c * (-(h ^ 3 / 96) * iteratedDeriv 5 f (x₀ + h / 4) -
          (3061 / 1105920) * h ^ 4 * iteratedDeriv 6 f (x₀ + h / 4)) ∧
    evalStencilJet dirichletStencilLeftPlus f 2 x₀ (x₀ + 3 * h / 4) c h -
      iteratedDeriv 2 f (x₀ + 3 * h / 4) =
      -(3071 / 4423680) * h ^ 4 * iteratedDeriv 6 f (x₀ + 3 * h / 4) +
        c * ((h ^ 3 / 96) * iteratedDeriv 5 f (x₀ + 3 * h / 4) -
          (2699 / 1105920) * h ^ 4 * iteratedDeriv 6 f (x₀ + 3 * h / 4)) := by
  unfold evalStencilJet taylorJet; refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, iteratedDeriv_comp_add, Nat.reduceAdd, Nat.factorial,
      dirichletStencilLeftMinus_apply, dirichletStencilLeftPlus_apply] <;>
    field_simp [hh] <;> ring
private lemma poly_iteratedDeriv_eq_taylorJet {p : ℝ[X]} {n : ℕ} (hp : p.natDegree ≤ n)
    (m : ℕ) (x₀ x : ℝ) :
    iteratedDeriv m (p.eval ·) x = taylorJet (iteratedDeriv m (p.eval ·)) (n - m) x₀ x := by
  rw [iteratedDeriv_polynomial_eval]; exact polynomial_eval_eq_taylorJet
    ((Polynomial.natDegree_iterate_derivative p m).trans (Nat.sub_le_sub_right hp m)) x₀ x

/-- Exact truncation error formula (`u'' - Q u` per `\eqref{Intro_30}`) for
`dirichletStencilLeftMinus` on degree-$\le 6$ polynomials. -/
theorem dirichletStencilLeftMinus_truncation_polynomial {p : ℝ[X]} (hp : p.natDegree ≤ 6) (c : ℝ)
    {h : ℝ} (hh : h ≠ 0) :
    iteratedDeriv 2 (p.eval ·) (h / 4) -
        dirichletStencilLeftMinus c h (p.eval 0) (iteratedDeriv 2 (p.eval ·) 0)
          (iteratedDeriv 4 (p.eval ·) 0) (p.eval (h / 4)) (p.eval (3 * h / 4))
          (p.eval (5 * h / 4)) (p.eval (7 * h / 4)) =
      (2359 / 4423680) * h ^ 4 * iteratedDeriv 6 (p.eval ·) (h / 4) +
        c * ((h ^ 3 / 96) * iteratedDeriv 5 (p.eval ·) (h / 4) +
          (3061 / 1105920) * h ^ 4 * iteratedDeriv 6 (p.eval ·) (h / 4)) := by
  have key := (jet_stencilLeft_at (p.eval ·) 0 c hh).2.2.1; unfold evalStencilJet at key
  simp only [zero_add, ← polynomial_eval_eq_taylorJet hp (h / 4),
    ← poly_iteratedDeriv_eq_taylorJet hp 2 (h / 4),
    ← poly_iteratedDeriv_eq_taylorJet hp 4 (h / 4)] at key
  linear_combination -key
/-- Exact truncation error formula (`u'' - Q u` per `\eqref{Intro_30}`) for
`dirichletStencilLeftPlus` on degree-$\le 6$ polynomials. -/
theorem dirichletStencilLeftPlus_truncation_polynomial {p : ℝ[X]} (hp : p.natDegree ≤ 6) (c : ℝ)
    {h : ℝ} (hh : h ≠ 0) :
    iteratedDeriv 2 (p.eval ·) (3 * h / 4) -
        dirichletStencilLeftPlus c h (p.eval 0) (iteratedDeriv 2 (p.eval ·) 0)
          (iteratedDeriv 4 (p.eval ·) 0) (p.eval (h / 4)) (p.eval (3 * h / 4))
          (p.eval (5 * h / 4)) (p.eval (7 * h / 4)) =
      (3071 / 4423680) * h ^ 4 * iteratedDeriv 6 (p.eval ·) (3 * h / 4) +
        c * (-(h ^ 3 / 96) * iteratedDeriv 5 (p.eval ·) (3 * h / 4) +
          (2699 / 1105920) * h ^ 4 * iteratedDeriv 6 (p.eval ·) (3 * h / 4)) := by
  have key := (jet_stencilLeft_at (p.eval ·) 0 c hh).2.2.2; unfold evalStencilJet at key
  simp only [zero_add, ← polynomial_eval_eq_taylorJet hp (3 * h / 4),
    ← poly_iteratedDeriv_eq_taylorJet hp 2 (3 * h / 4),
    ← poly_iteratedDeriv_eq_taylorJet hp 4 (3 * h / 4)] at key
  linear_combination -key
/-- Exact truncation formula (`u'' - Q u` per `\eqref{Intro_30}`) for
`dirichletStencilRightMinus` on degree-$\le 6$ polynomials. -/
theorem dirichletStencilRightMinus_truncation_polynomial {p : ℝ[X]} (hp : p.natDegree ≤ 6) (c : ℝ)
    {h : ℝ} (hh : h ≠ 0) :
    iteratedDeriv 2 (p.eval ·) (Real.pi - 3 * h / 4) -
        dirichletStencilRightMinus c h (p.eval Real.pi) (iteratedDeriv 2 (p.eval ·) Real.pi)
          (iteratedDeriv 4 (p.eval ·) Real.pi) (p.eval (Real.pi - 7 * h / 4))
          (p.eval (Real.pi - 5 * h / 4)) (p.eval (Real.pi - 3 * h / 4))
          (p.eval (Real.pi - h / 4)) =
      (3071 / 4423680) * h ^ 4 * iteratedDeriv 6 (p.eval ·) (Real.pi - 3 * h / 4) +
        c * ((h ^ 3 / 96) * iteratedDeriv 5 (p.eval ·) (Real.pi - 3 * h / 4) +
          (2699 / 1105920) * h ^ 4 * iteratedDeriv 6 (p.eval ·) (Real.pi - 3 * h / 4)) := by
  obtain ⟨p1, p3, p5, p7⟩ := pi_neg_nodes h; rw [(right_stencil_eq_left_neg c h _ _ _ _ _ _ _).1]
  have key := (jet_stencilLeft_at (p.eval ·) Real.pi c (neg_ne_zero.mpr hh)).2.2.2
  unfold evalStencilJet at key; rw [p3] at key
  simp only [p1, p5, p7, ← polynomial_eval_eq_taylorJet hp (Real.pi - 3 * h / 4),
    ← poly_iteratedDeriv_eq_taylorJet hp 2 (Real.pi - 3 * h / 4),
    ← poly_iteratedDeriv_eq_taylorJet hp 4 (Real.pi - 3 * h / 4)] at key
  linear_combination -key
/-- Exact truncation formula (`u'' - Q u` per `\eqref{Intro_30}`) for
`dirichletStencilRightPlus` on degree-$\le 6$ polynomials. -/
theorem dirichletStencilRightPlus_truncation_polynomial {p : ℝ[X]} (hp : p.natDegree ≤ 6) (c : ℝ)
    {h : ℝ} (hh : h ≠ 0) :
    iteratedDeriv 2 (p.eval ·) (Real.pi - h / 4) -
        dirichletStencilRightPlus c h (p.eval Real.pi) (iteratedDeriv 2 (p.eval ·) Real.pi)
          (iteratedDeriv 4 (p.eval ·) Real.pi) (p.eval (Real.pi - 7 * h / 4))
          (p.eval (Real.pi - 5 * h / 4)) (p.eval (Real.pi - 3 * h / 4))
          (p.eval (Real.pi - h / 4)) =
      (2359 / 4423680) * h ^ 4 * iteratedDeriv 6 (p.eval ·) (Real.pi - h / 4) +
        c * (-(h ^ 3 / 96) * iteratedDeriv 5 (p.eval ·) (Real.pi - h / 4) +
          (3061 / 1105920) * h ^ 4 * iteratedDeriv 6 (p.eval ·) (Real.pi - h / 4)) := by
  obtain ⟨p1, p3, p5, p7⟩ := pi_neg_nodes h; rw [(right_stencil_eq_left_neg c h _ _ _ _ _ _ _).2]
  have key := (jet_stencilLeft_at (p.eval ·) Real.pi c (neg_ne_zero.mpr hh)).2.2.1
  unfold evalStencilJet at key; rw [p1] at key
  simp only [p3, p5, p7, ← polynomial_eval_eq_taylorJet hp (Real.pi - h / 4),
    ← poly_iteratedDeriv_eq_taylorJet hp 2 (Real.pi - h / 4),
    ← poly_iteratedDeriv_eq_taylorJet hp 4 (Real.pi - h / 4)] at key
  linear_combination -key
/-- Counterexample on $p(x) = x^5$, $c = 1$, $h = 1$: under `T_e := u'' - Q u`, the left
boundary truncation error at $x_{1-1/4} = 1/4$ equals $+5/4$, whereas the printed leading term
$-(h^3 / 96) c \, u^{(5)}(1/4)$ equals $-5/4$. -/
theorem dirichletStencilLeftMinus_literal_sign_counterexample :
    let p : ℝ[X] := Polynomial.X ^ 5
    let h : ℝ := 1
    let c : ℝ := 1
    iteratedDeriv 2 (p.eval ·) (h / 4) -
        dirichletStencilLeftMinus c h (p.eval 0) (iteratedDeriv 2 (p.eval ·) 0)
          (iteratedDeriv 4 (p.eval ·) 0) (p.eval (h / 4)) (p.eval (3 * h / 4))
          (p.eval (5 * h / 4)) (p.eval (7 * h / 4)) = 5 / 4 ∧
      -(2359 / 4423680 : ℝ) * h ^ 4 * iteratedDeriv 6 (p.eval ·) (h / 4) +
        c * (-(h ^ 3 / 96) * iteratedDeriv 5 (p.eval ·) (h / 4) -
          (3061 / 1105920) * h ^ 4 * iteratedDeriv 6 (p.eval ·) (h / 4)) = -(5 / 4) ∧
      iteratedDeriv 2 (p.eval ·) (h / 4) -
        dirichletStencilLeftMinus c h (p.eval 0) (iteratedDeriv 2 (p.eval ·) 0)
          (iteratedDeriv 4 (p.eval ·) 0) (p.eval (h / 4)) (p.eval (3 * h / 4))
          (p.eval (5 * h / 4)) (p.eval (7 * h / 4)) ≠
      -(2359 / 4423680) * h ^ 4 * iteratedDeriv 6 (p.eval ·) (h / 4) +
        c * (-(h ^ 3 / 96) * iteratedDeriv 5 (p.eval ·) (h / 4) -
          (3061 / 1105920) * h ^ 4 * iteratedDeriv 6 (p.eval ·) (h / 4)) := by
  intro p h c
  have hp6 : p.natDegree ≤ 6 := by simp [p]
  have htr := dirichletStencilLeftMinus_truncation_polynomial hp6 c (one_ne_zero : h ≠ 0)
  have hd5 : iteratedDeriv 5 (p.eval ·) (h / 4) = 120 := by
    rw [congr_fun (iteratedDeriv_polynomial_eval p 5) (h / 4)]; simp [p]; norm_num
  have hd6 : iteratedDeriv 6 (p.eval ·) (h / 4) = 0 := by
    rw [congr_fun (iteratedDeriv_polynomial_eval p 6) (h / 4)]
    rw [Polynomial.iterate_derivative_eq_zero (by simp [p] : p.natDegree < 6)]; simp
  rw [hd5, hd6] at htr ⊢
  have hlhs : iteratedDeriv 2 (p.eval ·) (h / 4) -
      dirichletStencilLeftMinus c h (p.eval 0) (iteratedDeriv 2 (p.eval ·) 0)
        (iteratedDeriv 4 (p.eval ·) 0) (p.eval (h / 4)) (p.eval (3 * h / 4))
        (p.eval (5 * h / 4)) (p.eval (7 * h / 4)) = 5 / 4 := by
    rw [htr]; dsimp [h, c]; norm_num
  have hrhs : -(2359 / 4423680 : ℝ) * h ^ 4 * 0 +
      c * (-(h ^ 3 / 96) * 120 - (3061 / 1105920) * h ^ 4 * 0) = -(5 / 4) := by
    dsimp [h, c]; norm_num
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩
/-- All four boundary stencils reproduce $p''$ exactly on polynomials of degree $\le 4$. -/
theorem dirichletStencils_exact_polynomial_deg4 {p : ℝ[X]} (hp : p.natDegree ≤ 4) (c : ℝ)
    {h : ℝ} (hh : h ≠ 0) :
    dirichletStencilLeftMinus c h (p.eval 0) (iteratedDeriv 2 (p.eval ·) 0)
        (iteratedDeriv 4 (p.eval ·) 0) (p.eval (h / 4)) (p.eval (3 * h / 4)) (p.eval (5 * h / 4))
        (p.eval (7 * h / 4)) = iteratedDeriv 2 (p.eval ·) (h / 4) ∧
    dirichletStencilLeftPlus c h (p.eval 0) (iteratedDeriv 2 (p.eval ·) 0)
        (iteratedDeriv 4 (p.eval ·) 0) (p.eval (h / 4)) (p.eval (3 * h / 4)) (p.eval (5 * h / 4))
        (p.eval (7 * h / 4)) = iteratedDeriv 2 (p.eval ·) (3 * h / 4) ∧
    dirichletStencilRightMinus c h (p.eval Real.pi) (iteratedDeriv 2 (p.eval ·) Real.pi)
        (iteratedDeriv 4 (p.eval ·) Real.pi) (p.eval (Real.pi - 7 * h / 4))
        (p.eval (Real.pi - 5 * h / 4)) (p.eval (Real.pi - 3 * h / 4)) (p.eval (Real.pi - h / 4)) =
      iteratedDeriv 2 (p.eval ·) (Real.pi - 3 * h / 4) ∧
    dirichletStencilRightPlus c h (p.eval Real.pi) (iteratedDeriv 2 (p.eval ·) Real.pi)
        (iteratedDeriv 4 (p.eval ·) Real.pi) (p.eval (Real.pi - 7 * h / 4))
        (p.eval (Real.pi - 5 * h / 4)) (p.eval (Real.pi - 3 * h / 4)) (p.eval (Real.pi - h / 4)) =
      iteratedDeriv 2 (p.eval ·) (Real.pi - h / 4) := by
  have hp6 : p.natDegree ≤ 6 := hp.trans (by decide)
  have hd : ∀ m ≥ 5, ∀ z, iteratedDeriv m (p.eval ·) z = 0 := fun m hm z ↦ by
    rw [congr_fun (iteratedDeriv_polynomial_eval p m) z,
      Polynomial.iterate_derivative_eq_zero (by omega), Polynomial.eval_zero]
  have e1 := dirichletStencilLeftMinus_truncation_polynomial hp6 c hh
  have e2 := dirichletStencilLeftPlus_truncation_polynomial hp6 c hh
  have e3 := dirichletStencilRightMinus_truncation_polynomial hp6 c hh
  have e4 := dirichletStencilRightPlus_truncation_polynomial hp6 c hh
  rw [hd 5 le_rfl _, hd 6 (by decide) _] at e1 e2 e3 e4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### 5. Explicit $C^5$ Lagrange $O(h^3)$ Bounds and $C^7$ Leading $O(h^5)$ Asymptotics -/

private lemma offset_deriv_rem {u : ℝ → ℝ} (m k : ℕ) (hm : m ≤ 4)
    (hu : ContDiff ℝ (k + 5 : ℕ) u) {x₀ h α M y β : ℝ} (hy : y = x₀ + β * h)
    (hα : 0 ≤ α ∧ α ≤ 7 / 4) (hβ : 0 ≤ β ∧ β ≤ 7 / 4)
    (hM : ∀ z ∈ uIcc x₀ (x₀ + 7 * h / 4), |iteratedDeriv (k + 5) u z| ≤ M) :
    ∃ d : ℝ, |d| ≤ M ∧ iteratedDeriv m u y =
      taylorJet (iteratedDeriv m u) (k + 4 - m) (x₀ + α * h) y +
        (d * (β - α) ^ (k + 5 - m) / (k + 5 - m)!) * h ^ (k + 5 - m) := by
  have hu' : ContDiff ℝ ((k + 4 - m + 1) + m : ℕ) u := by
    rwa [show k + 4 - m + 1 + m = k + 5 by omega]
  obtain ⟨ξ, hξ, hr⟩ := exists_taylor_lagrange_uIcc
    (contDiff_iteratedDeriv m (k + 4 - m + 1) hu') (x₀ + α * h) y
  rw [show k + 4 - m + 1 = k + 5 - m by omega, iteratedDeriv_comp_add] at hr
  refine ⟨iteratedDeriv (k + 5) u ξ, hM ξ ?_, ?_⟩
  · subst hy; rw [mem_uIcc] at hξ ⊢; rcases le_or_gt 0 h with hh | hh
    · left; rcases hξ with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by nlinarith, by nlinarith⟩
    · right; rcases hξ with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by nlinarith, by nlinarith⟩
  · subst hy; rw [hr, show k + 5 - m + m = k + 5 by omega,
      show x₀ + β * h - (x₀ + α * h) = (β - α) * h by ring, mul_pow]; ring
private lemma abs_affine_comb_le {A B c M h : ℝ} (k : ℕ) (hA : |A| ≤ M) (hB : |B| ≤ M) :
    |h ^ k * (A + c * B)| ≤ (1 + |c|) * M * |h| ^ k := by
  have hcB : |c * B| ≤ |c| * M := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hB (abs_nonneg c)
  rw [abs_mul, abs_pow, mul_comm (|h| ^ k)]
  exact mul_le_mul_of_nonneg_right (by linarith [abs_add_le A (c * B)])
    (pow_nonneg (abs_nonneg h) k)
private lemma abs_stencilLeft_sub_jet_le {u : ℝ → ℝ} (k : ℕ) (hk : k = 0 ∨ k = 2)
    (hu : ContDiff ℝ (k + 5 : ℕ) u) {x₀ c h M : ℝ} (hh : h ≠ 0)
    (hM : ∀ y ∈ uIcc x₀ (x₀ + 7 * h / 4), |iteratedDeriv (k + 5) u y| ≤ M) :
    |evalStencilLeft dirichletStencilLeftMinus u x₀ c h -
        evalStencilJet dirichletStencilLeftMinus u k x₀ (x₀ + h / 4) c h| ≤
      (1 + |c|) * M * |h| ^ (k + 3) ∧
    |evalStencilLeft dirichletStencilLeftPlus u x₀ c h -
        evalStencilJet dirichletStencilLeftPlus u k x₀ (x₀ + 3 * h / 4) c h| ≤
      (1 + |c|) * M * |h| ^ (k + 3) := by
  suffices ∀ (S) (z α : ℝ), (S = dirichletStencilLeftMinus ∧ α = 1 / 4 ∨
      S = dirichletStencilLeftPlus ∧ α = 3 / 4) → z = x₀ + α * h →
      |evalStencilLeft S u x₀ c h - evalStencilJet S u k x₀ z c h| ≤
        (1 + |c|) * M * |h| ^ (k + 3) from
    ⟨this _ _ (1 / 4) (Or.inl ⟨rfl, rfl⟩) (by ring),
      this _ _ (3 / 4) (Or.inr ⟨rfl, rfl⟩) (by ring)⟩
  intro S z α hSα hz
  have hα : 0 ≤ α ∧ α ≤ 7 / 4 := by rcases hSα with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> constructor <;> norm_num
  have h0 : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 7 / 4 := ⟨le_rfl, by norm_num⟩
  obtain ⟨d0, hd0, r0⟩ := offset_deriv_rem 0 k (by decide) hu (y := x₀) (by ring) hα h0 hM
  obtain ⟨d1, hd1, r1⟩ := offset_deriv_rem 2 k (by decide) hu (y := x₀) (by ring) hα h0 hM
  obtain ⟨d2, hd2, r2⟩ := offset_deriv_rem 4 k le_rfl hu (y := x₀) (by ring) hα h0 hM
  obtain ⟨d3, hd3, r3⟩ := offset_deriv_rem 0 k (by decide) hu (y := x₀ + h / 4) (β := 1 / 4)
    (by ring) hα ⟨by norm_num, by norm_num⟩ hM
  obtain ⟨d4, hd4, r4⟩ := offset_deriv_rem 0 k (by decide) hu (y := x₀ + 3 * h / 4) (β := 3 / 4)
    (by ring) hα ⟨by norm_num, by norm_num⟩ hM
  obtain ⟨d5, hd5, r5⟩ := offset_deriv_rem 0 k (by decide) hu (y := x₀ + 5 * h / 4) (β := 5 / 4)
    (by ring) hα ⟨by norm_num, by norm_num⟩ hM
  obtain ⟨d6, hd6, r6⟩ := offset_deriv_rem 0 k (by decide) hu (y := x₀ + 7 * h / 4) (β := 7 / 4)
    (by ring) hα ⟨by norm_num, le_rfl⟩ hM
  simp only [iteratedDeriv_zero, Nat.sub_zero, Nat.add_sub_cancel, show k + 4 - 2 = k + 2 by omega,
    show k + 5 - 2 = k + 3 by omega, show k + 5 - 4 = k + 1 by omega] at r0 r1 r2 r3 r4 r5 r6
  let q0 := d0 * (0 - α) ^ (k + 5) / (k + 5)!; let q1 := d1 * (0 - α) ^ (k + 3) / (k + 3)!
  let q2 := d2 * (0 - α) ^ (k + 1) / (k + 1)!; let q3 := d3 * (1 / 4 - α) ^ (k + 5) / (k + 5)!
  let q4 := d4 * (3 / 4 - α) ^ (k + 5) / (k + 5)!; let q5 := d5 * (5 / 4 - α) ^ (k + 5) / (k + 5)!
  let q6 := d6 * (7 / 4 - α) ^ (k + 5) / (k + 5)!
  have heq : evalStencilLeft S u x₀ c h - evalStencilJet S u k x₀ z c h =
      h ^ (k + 3) * (S 0 1 q0 q1 q2 q3 q4 q5 q6 +
        c * (S 1 1 q0 q1 q2 q3 q4 q5 q6 - S 0 1 q0 q1 q2 q3 q4 q5 q6)) := by
    subst hz; unfold evalStencilLeft evalStencilJet; rw [r0, r1, r2, r3, r4, r5, r6]
    dsimp only [q0, q1, q2, q3, q4, q5, q6]; rcases hSα with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [dirichletStencilLeftMinus_apply, dirichletStencilLeftPlus_apply, pow_add] <;>
      field_simp [hh] <;> ring
  rw [heq]; refine abs_affine_comb_le _ ?_ ?_ <;>
    { dsimp only [q0, q1, q2, q3, q4, q5, q6]; rcases hk with rfl | rfl <;>
        rcases hSα with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        { rw [abs_le]; simp only [dirichletStencilLeftMinus_apply, dirichletStencilLeftPlus_apply,
            zero_add, Nat.reduceAdd, Nat.factorial]; norm_num
          constructor <;> linarith [abs_le.mp hd0, abs_le.mp hd1, abs_le.mp hd2,
            abs_le.mp hd3, abs_le.mp hd4, abs_le.mp hd5, abs_le.mp hd6] } }
private lemma abs_stencilLeft_c5_at {u : ℝ → ℝ} {x₀ c h M₅ : ℝ} (hu : ContDiff ℝ 5 u) (hh : h ≠ 0)
    (hM₅ : ∀ y ∈ uIcc x₀ (x₀ + 7 * h / 4), |iteratedDeriv 5 u y| ≤ M₅) :
    |evalStencilLeft dirichletStencilLeftMinus u x₀ c h - iteratedDeriv 2 u (x₀ + h / 4)| ≤
      (1 + |c|) * M₅ * |h| ^ 3 ∧
    |evalStencilLeft dirichletStencilLeftPlus u x₀ c h - iteratedDeriv 2 u (x₀ + 3 * h / 4)| ≤
      (1 + |c|) * M₅ * |h| ^ 3 := by
  rw [← (jet_stencilLeft_at u x₀ c hh).1, ← (jet_stencilLeft_at u x₀ c hh).2.1]
  exact abs_stencilLeft_sub_jet_le 0 (Or.inl rfl) hu hh hM₅

section C5Bounds
variable {u : ℝ → ℝ} {c h M₅ : ℝ}
/-- Explicit $O(h^3)$ Lagrange truncation bound for `dirichletStencilLeftMinus` on $C^5$ $u$. -/
theorem abs_dirichletStencilLeftMinus_truncation_le (hu : ContDiff ℝ 5 u) (hh : 0 < h)
    (hM₅ : ∀ y ∈ Icc 0 (7 * h / 4), |iteratedDeriv 5 u y| ≤ M₅) :
    |dirichletStencilLeftMinus c h (u 0) (iteratedDeriv 2 u 0) (iteratedDeriv 4 u 0) (u (h / 4))
        (u (3 * h / 4)) (u (5 * h / 4)) (u (7 * h / 4)) - iteratedDeriv 2 u (h / 4)| ≤
      (1 + |c|) * M₅ * h ^ 3 := by
  have key := (abs_stencilLeft_c5_at hu hh.ne' (x₀ := 0) (c := c) (M₅ := M₅) (fun y hy ↦ by
    rw [zero_add, uIcc_of_le (by positivity)] at hy; exact hM₅ y hy)).1
  simpa only [evalStencilLeft, zero_add, abs_of_pos hh] using key
/-- Explicit $O(h^3)$ Lagrange truncation bound for `dirichletStencilLeftPlus` on $C^5$ $u$. -/
theorem abs_dirichletStencilLeftPlus_truncation_le (hu : ContDiff ℝ 5 u) (hh : 0 < h)
    (hM₅ : ∀ y ∈ Icc 0 (7 * h / 4), |iteratedDeriv 5 u y| ≤ M₅) :
    |dirichletStencilLeftPlus c h (u 0) (iteratedDeriv 2 u 0) (iteratedDeriv 4 u 0) (u (h / 4))
        (u (3 * h / 4)) (u (5 * h / 4)) (u (7 * h / 4)) - iteratedDeriv 2 u (3 * h / 4)| ≤
      (1 + |c|) * M₅ * h ^ 3 := by
  have key := (abs_stencilLeft_c5_at hu hh.ne' (x₀ := 0) (c := c) (M₅ := M₅) (fun y hy ↦ by
    rw [zero_add, uIcc_of_le (by positivity)] at hy; exact hM₅ y hy)).2
  simpa only [evalStencilLeft, zero_add, abs_of_pos hh] using key
/-- Explicit $O(h^3)$ Lagrange truncation bound for `dirichletStencilRightMinus` on $C^5$ $u$. -/
theorem abs_dirichletStencilRightMinus_truncation_le (hu : ContDiff ℝ 5 u) (hh : 0 < h)
    (hM₅ : ∀ y ∈ Icc (Real.pi - 7 * h / 4) Real.pi, |iteratedDeriv 5 u y| ≤ M₅) :
    |dirichletStencilRightMinus c h (u Real.pi) (iteratedDeriv 2 u Real.pi)
        (iteratedDeriv 4 u Real.pi) (u (Real.pi - 7 * h / 4)) (u (Real.pi - 5 * h / 4))
        (u (Real.pi - 3 * h / 4)) (u (Real.pi - h / 4)) -
      iteratedDeriv 2 u (Real.pi - 3 * h / 4)| ≤ (1 + |c|) * M₅ * h ^ 3 := by
  obtain ⟨p1, p3, p5, p7⟩ := pi_neg_nodes h; rw [(right_stencil_eq_left_neg c h _ _ _ _ _ _ _).1]
  have key := (abs_stencilLeft_c5_at hu (neg_ne_zero.mpr hh.ne') (x₀ := Real.pi) (c := c)
    (M₅ := M₅) fun y hy ↦ hM₅ y (by
      rw [show Real.pi + 7 * (-h) / 4 = Real.pi - 7 * h / 4 by ring,
        uIcc_of_ge (by linarith)] at hy; exact hy)).2
  unfold evalStencilLeft at key; rwa [p1, p3, p5, p7, abs_neg, abs_of_pos hh] at key
/-- Explicit $O(h^3)$ Lagrange truncation bound for `dirichletStencilRightPlus` on $C^5$ $u$. -/
theorem abs_dirichletStencilRightPlus_truncation_le (hu : ContDiff ℝ 5 u) (hh : 0 < h)
    (hM₅ : ∀ y ∈ Icc (Real.pi - 7 * h / 4) Real.pi, |iteratedDeriv 5 u y| ≤ M₅) :
    |dirichletStencilRightPlus c h (u Real.pi) (iteratedDeriv 2 u Real.pi)
        (iteratedDeriv 4 u Real.pi) (u (Real.pi - 7 * h / 4)) (u (Real.pi - 5 * h / 4))
        (u (Real.pi - 3 * h / 4)) (u (Real.pi - h / 4)) -
      iteratedDeriv 2 u (Real.pi - h / 4)| ≤ (1 + |c|) * M₅ * h ^ 3 := by
  obtain ⟨p1, p3, p5, p7⟩ := pi_neg_nodes h; rw [(right_stencil_eq_left_neg c h _ _ _ _ _ _ _).2]
  have key := (abs_stencilLeft_c5_at hu (neg_ne_zero.mpr hh.ne') (x₀ := Real.pi) (c := c)
    (M₅ := M₅) fun y hy ↦ hM₅ y (by
      rw [show Real.pi + 7 * (-h) / 4 = Real.pi - 7 * h / 4 by ring,
        uIcc_of_ge (by linarith)] at hy; exact hy)).1
  unfold evalStencilLeft at key; rwa [p1, p3, p5, p7, abs_neg, abs_of_pos hh] at key
end C5Bounds

private lemma stencilLeft_sub_jet_isBigO {u : ℝ → ℝ} (k : ℕ) (hk : k = 0 ∨ k = 2)
    (hu : ContDiff ℝ (k + 5 : ℕ) u) (x₀ c : ℝ) :
    (fun h : ℝ ↦ evalStencilLeft dirichletStencilLeftMinus u x₀ c h -
      evalStencilJet dirichletStencilLeftMinus u k x₀ (x₀ + h / 4) c h) =O[𝓝[≠] 0]
      (fun h : ℝ ↦ h ^ (k + 3)) ∧
    (fun h : ℝ ↦ evalStencilLeft dirichletStencilLeftPlus u x₀ c h -
      evalStencilJet dirichletStencilLeftPlus u k x₀ (x₀ + 3 * h / 4) c h) =O[𝓝[≠] 0]
      (fun h : ℝ ↦ h ^ (k + 3)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (x₀ - 2) (x₀ + 2))
    (hu.continuous_iteratedDeriv (k + 5) le_rfl).continuousOn
  have hmem : ∀ᶠ h : ℝ in 𝓝[≠] 0, h ≠ 0 ∧ ∀ y ∈ uIcc x₀ (x₀ + 7 * h / 4),
      |iteratedDeriv (k + 5) u y| ≤ M := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))]
      with h hh hh1; refine ⟨hh, fun y hy ↦ ?_⟩
    have habs : |7 * h / 4| ≤ 2 := by
      rw [show 7 * h / 4 = (7 / 4 : ℝ) * h by ring, abs_mul]; nlinarith [abs_le.mpr hh1]
    simpa [Real.norm_eq_abs] using hM y (uIcc_offset_subset_Icc x₀ 0 (7 * h / 4) 2
      (by simp) habs (by simpa using hy))
  exact ⟨Asymptotics.IsBigO.of_bound ((1 + |c|) * M) (hmem.mono fun h ⟨hh, hb⟩ ↦ by
      simpa [Real.norm_eq_abs, abs_pow] using (abs_stencilLeft_sub_jet_le k hk hu hh hb).1),
    Asymptotics.IsBigO.of_bound ((1 + |c|) * M) (hmem.mono fun h ⟨hh, hb⟩ ↦ by
      simpa [Real.norm_eq_abs, abs_pow] using (abs_stencilLeft_sub_jet_le k hk hu hh hb).2)⟩
private lemma isBigO_comp_neg_odd {f : ℝ → ℝ} {k : ℕ} (hk : Odd k)
    (hf : f =O[𝓝[≠] 0] fun h ↦ h ^ k) : (fun h ↦ f (-h)) =O[𝓝[≠] 0] fun h ↦ h ^ k :=
  (hf.comp_tendsto (tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ hh ↦ neg_ne_zero.mpr hh⟩)).trans
    (((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ k) (𝓝[≠] 0)).neg_left).congr_left
      fun h ↦ (hk.neg_pow h).symm)

/-- Leading-order $O(h^5)$ asymptotic truncation expansion (`u'' - Q u` per `\eqref{Intro_30}`) for
`dirichletStencilLeftMinus`. -/
theorem dirichletStencilLeftMinus_truncation_leading_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 7 u)
    (c : ℝ) : (fun h : ℝ ↦
      iteratedDeriv 2 u (h / 4) -
        dirichletStencilLeftMinus c h (u 0) (iteratedDeriv 2 u 0) (iteratedDeriv 4 u 0) (u (h / 4))
          (u (3 * h / 4)) (u (5 * h / 4)) (u (7 * h / 4)) -
      ((2359 / 4423680) * h ^ 4 * iteratedDeriv 6 u (h / 4) +
        c * ((h ^ 3 / 96) * iteratedDeriv 5 u (h / 4) +
          (3061 / 1105920) * h ^ 4 * iteratedDeriv 6 u (h / 4)))) =O[𝓝[≠] 0] (fun h ↦ h ^ 5) :=
  ((stencilLeft_sub_jet_isBigO 2 (Or.inr rfl) hu 0 c).1.neg_left).congr'
    (eventually_mem_nhdsWithin.mono fun h hh ↦ by
      dsimp only; have hj := (jet_stencilLeft_at u 0 c hh).2.2.1
      simp only [evalStencilLeft, zero_add] at hj ⊢; linarith) EventuallyEq.rfl
/-- Leading-order $O(h^5)$ asymptotic truncation expansion (`u'' - Q u` per `\eqref{Intro_30}`) for
`dirichletStencilLeftPlus`. -/
theorem dirichletStencilLeftPlus_truncation_leading_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 7 u)
    (c : ℝ) : (fun h : ℝ ↦
      iteratedDeriv 2 u (3 * h / 4) -
        dirichletStencilLeftPlus c h (u 0) (iteratedDeriv 2 u 0) (iteratedDeriv 4 u 0) (u (h / 4))
          (u (3 * h / 4)) (u (5 * h / 4)) (u (7 * h / 4)) -
      ((3071 / 4423680) * h ^ 4 * iteratedDeriv 6 u (3 * h / 4) +
        c * (-(h ^ 3 / 96) * iteratedDeriv 5 u (3 * h / 4) +
          (2699 / 1105920) * h ^ 4 * iteratedDeriv 6 u (3 * h / 4))))
      =O[𝓝[≠] 0] (fun h ↦ h ^ 5) :=
  ((stencilLeft_sub_jet_isBigO 2 (Or.inr rfl) hu 0 c).2.neg_left).congr'
    (eventually_mem_nhdsWithin.mono fun h hh ↦ by
      dsimp only; have hj := (jet_stencilLeft_at u 0 c hh).2.2.2
      simp only [evalStencilLeft, zero_add] at hj ⊢; linarith) EventuallyEq.rfl
/-- Leading-order $O(h^5)$ asymptotic truncation expansion (`u'' - Q u` per `\eqref{Intro_30}`) for
`dirichletStencilRightMinus`. -/
theorem dirichletStencilRightMinus_truncation_leading_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 7 u)
    (c : ℝ) : (fun h : ℝ ↦
      iteratedDeriv 2 u (Real.pi - 3 * h / 4) -
        dirichletStencilRightMinus c h (u Real.pi) (iteratedDeriv 2 u Real.pi)
          (iteratedDeriv 4 u Real.pi) (u (Real.pi - 7 * h / 4)) (u (Real.pi - 5 * h / 4))
          (u (Real.pi - 3 * h / 4)) (u (Real.pi - h / 4)) -
      ((3071 / 4423680) * h ^ 4 * iteratedDeriv 6 u (Real.pi - 3 * h / 4) +
        c * ((h ^ 3 / 96) * iteratedDeriv 5 u (Real.pi - 3 * h / 4) +
          (2699 / 1105920) * h ^ 4 * iteratedDeriv 6 u (Real.pi - 3 * h / 4))))
      =O[𝓝[≠] 0] (fun h ↦ h ^ 5) :=
  (isBigO_comp_neg_odd (by decide)
      (stencilLeft_sub_jet_isBigO 2 (Or.inr rfl) hu Real.pi c).2).neg_left.congr'
    (eventually_mem_nhdsWithin.mono fun h hh ↦ by
      dsimp only; obtain ⟨p1, p3, p5, p7⟩ := pi_neg_nodes h
      have hj := (jet_stencilLeft_at u Real.pi c (neg_ne_zero.mpr hh)).2.2.2
      simp only [evalStencilLeft, (right_stencil_eq_left_neg c h _ _ _ _ _ _ _).1, p1, p3, p5, p7]
      rw [p3] at hj; linear_combination hj) EventuallyEq.rfl
/-- Leading-order $O(h^5)$ asymptotic truncation expansion (`u'' - Q u` per `\eqref{Intro_30}`) for
`dirichletStencilRightPlus`. -/
theorem dirichletStencilRightPlus_truncation_leading_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 7 u)
    (c : ℝ) : (fun h : ℝ ↦
      iteratedDeriv 2 u (Real.pi - h / 4) -
        dirichletStencilRightPlus c h (u Real.pi) (iteratedDeriv 2 u Real.pi)
          (iteratedDeriv 4 u Real.pi) (u (Real.pi - 7 * h / 4)) (u (Real.pi - 5 * h / 4))
          (u (Real.pi - 3 * h / 4)) (u (Real.pi - h / 4)) -
      ((2359 / 4423680) * h ^ 4 * iteratedDeriv 6 u (Real.pi - h / 4) +
        c * (-(h ^ 3 / 96) * iteratedDeriv 5 u (Real.pi - h / 4) +
          (3061 / 1105920) * h ^ 4 * iteratedDeriv 6 u (Real.pi - h / 4))))
      =O[𝓝[≠] 0] (fun h ↦ h ^ 5) :=
  (isBigO_comp_neg_odd (by decide)
      (stencilLeft_sub_jet_isBigO 2 (Or.inr rfl) hu Real.pi c).1).neg_left.congr'
    (eventually_mem_nhdsWithin.mono fun h hh ↦ by
      dsimp only; obtain ⟨p1, p3, p5, p7⟩ := pi_neg_nodes h
      have hj := (jet_stencilLeft_at u Real.pi c (neg_ne_zero.mpr hh)).2.2.1
      simp only [evalStencilLeft, (right_stencil_eq_left_neg c h _ _ _ _ _ _ _).2, p1, p3, p5, p7]
      rw [p1] at hj; linear_combination hj) EventuallyEq.rfl
/-- Asymptotic $O(h^3)$ truncation accuracy (`u'' - Q u`) of `dirichletStencilLeftMinus` on $C^5$
$u$. -/
theorem dirichletStencilLeftMinus_truncation_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 5 u) (c : ℝ) :
    (fun h : ℝ ↦ iteratedDeriv 2 u (h / 4) -
      dirichletStencilLeftMinus c h (u 0) (iteratedDeriv 2 u 0) (iteratedDeriv 4 u 0) (u (h / 4))
        (u (3 * h / 4)) (u (5 * h / 4)) (u (7 * h / 4))) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 3) :=
  ((stencilLeft_sub_jet_isBigO 0 (Or.inl rfl) hu 0 c).1.neg_left).congr'
    (eventually_mem_nhdsWithin.mono fun h hh ↦ by
      dsimp only; rw [(jet_stencilLeft_at u 0 c hh).1]; simp [evalStencilLeft]) EventuallyEq.rfl
/-- Asymptotic $O(h^3)$ truncation accuracy (`u'' - Q u`) of `dirichletStencilLeftPlus` on $C^5$
$u$. -/
theorem dirichletStencilLeftPlus_truncation_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 5 u) (c : ℝ) :
    (fun h : ℝ ↦ iteratedDeriv 2 u (3 * h / 4) -
      dirichletStencilLeftPlus c h (u 0) (iteratedDeriv 2 u 0) (iteratedDeriv 4 u 0) (u (h / 4))
        (u (3 * h / 4)) (u (5 * h / 4)) (u (7 * h / 4))) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 3) :=
  ((stencilLeft_sub_jet_isBigO 0 (Or.inl rfl) hu 0 c).2.neg_left).congr'
    (eventually_mem_nhdsWithin.mono fun h hh ↦ by
      dsimp only; rw [(jet_stencilLeft_at u 0 c hh).2.1]; simp [evalStencilLeft]) EventuallyEq.rfl
/-- Asymptotic $O(h^3)$ truncation accuracy (`u'' - Q u`) of `dirichletStencilRightMinus` on $C^5$
$u$. -/
theorem dirichletStencilRightMinus_truncation_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 5 u) (c : ℝ) :
    (fun h : ℝ ↦ iteratedDeriv 2 u (Real.pi - 3 * h / 4) -
      dirichletStencilRightMinus c h (u Real.pi) (iteratedDeriv 2 u Real.pi)
        (iteratedDeriv 4 u Real.pi) (u (Real.pi - 7 * h / 4)) (u (Real.pi - 5 * h / 4))
        (u (Real.pi - 3 * h / 4)) (u (Real.pi - h / 4))) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 3) :=
  ((isBigO_comp_neg_odd (by decide)
      (stencilLeft_sub_jet_isBigO 0 (Or.inl rfl) hu Real.pi c).2).neg_left).congr'
    (eventually_mem_nhdsWithin.mono fun h hh ↦ by
      dsimp only; obtain ⟨p1, p3, p5, p7⟩ := pi_neg_nodes h
      rw [(jet_stencilLeft_at u Real.pi c (neg_ne_zero.mpr hh)).2.1]
      simp only [evalStencilLeft, (right_stencil_eq_left_neg c h _ _ _ _ _ _ _).1, p1, p3, p5, p7]
      ring)
    EventuallyEq.rfl
/-- Asymptotic $O(h^3)$ truncation accuracy (`u'' - Q u`) of `dirichletStencilRightPlus` on $C^5$
$u$. -/
theorem dirichletStencilRightPlus_truncation_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 5 u) (c : ℝ) :
    (fun h : ℝ ↦ iteratedDeriv 2 u (Real.pi - h / 4) -
      dirichletStencilRightPlus c h (u Real.pi) (iteratedDeriv 2 u Real.pi)
        (iteratedDeriv 4 u Real.pi) (u (Real.pi - 7 * h / 4)) (u (Real.pi - 5 * h / 4))
        (u (Real.pi - 3 * h / 4)) (u (Real.pi - h / 4))) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 3) :=
  ((isBigO_comp_neg_odd (by decide)
      (stencilLeft_sub_jet_isBigO 0 (Or.inl rfl) hu Real.pi c).1).neg_left).congr'
    (eventually_mem_nhdsWithin.mono fun h hh ↦ by
      dsimp only; obtain ⟨p1, p3, p5, p7⟩ := pi_neg_nodes h
      rw [(jet_stencilLeft_at u Real.pi c (neg_ne_zero.mpr hh)).1]
      simp only [evalStencilLeft, (right_stencil_eq_left_neg c h _ _ _ _ _ _ _).2, p1, p3, p5, p7]
      ring)
    EventuallyEq.rfl

end Papers.arxiv_2407_03338
