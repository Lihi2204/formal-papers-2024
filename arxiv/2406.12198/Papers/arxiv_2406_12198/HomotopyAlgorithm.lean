module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Maurice Rojas, "On the BCSS Proof of the
   Fundamental Theorem of Algebra", arXiv:2406.12198, https://arxiv.org/abs/2406.12198. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12198.IntersectionAndResultants

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Homotopy Continuation Root Approximation Algorithm and Smale Convergence

This module formalizes Section 4 of J. Maurice Rojas, *On the BCSS Proof of the Fundamental Theorem
of Algebra* (`arXiv:2406.12198`), under standard Lean axioms and without importing
`Complex.isAlgClosed`.

## Main declarations

* **Linear homotopy and incidence variety**:
  - `linearHomotopyCoeffs`, `linearHomotopyPoly`, `linearHomotopy`, `linearHomotopyDeriv`:
    the straight-line homotopy `H(t, x) = (1 - t)(x^d - 1) + t f(x)` and its `x`-derivative.
  - `incidenceVariety`: the algebraic incidence variety
    `{(c_0, ..., c_d, ζ) ∈ ℂ^{d+1} × ℂ | c_0 + ... + c_d ζ^d = 0}`, together with
    `isClosed_incidenceVariety`.
* **Euler--Newton homotopy continuation and Smale approximate roots**:
  - `homotopyNewtonStep`, `homotopyNewtonIter`: the predictor--corrector iteration starting at the
    `d`-th roots of unity `z_0^(j) = rootOfUnity d j` and applying Newton steps to
    `H((n + 1)/N, ·)`.
  - `newtonStep`, `newtonIter`, `IsSmaleApproxRoot`, `tendsto_newtonIter_of_isSmaleApproxRoot`:
    Newton's method on a polynomial `f : ℂ[X]` and Smale's quadratic-convergence approximate-root
    criterion.
* **Quantitative Newton contraction and predictor--corrector Smale convergence**:
  - `exists_smaleApproxRoot_ball_of_isNonDegenerateRoot`: every non-degenerate root of `f` has a
    positive Smale approximate-root basin.
  - `homotopyNewtonIter_wellDefined_and_smaleApproxRoot`: when the straight-line segment
    `L = {linearHomotopyCoeffs d f t | t ∈ [0, 1]}` avoids `Σ_d`, for all sufficiently large `N`
    every Euler--Newton iterate `z_n^(j)` (`0 ≤ n < N`, `j : Fin d`) has nonvanishing derivative
    and the terminal iterates `z_N^(j)` are Smale approximate roots of all `d` distinct roots of
    `f`.
* **Concrete non-degenerate and degenerate witnesses**:
  - `example_X_sq_sub_four_line_avoids_sigmaSet`: `f(x) = x^2 - 4` satisfies `f.natDegree = 2` and
    its entire linear homotopy `L` avoids `Σ_2`, witnessing joint non-vacuity of the convergence
    hypotheses.
  - `example_X_sub_one_sq_mem_sigmaSet`: `(x - 1)^2` lies in `Σ_2` and has root multiplicity `2` at
    `1`.

## Source correspondence

* `main.tex` (Section 4, lines 595--659):
  - Linear homotopy `H(t, x) = (1 - t)(x^d - 1) + t f(x)`: `linearHomotopyCoeffs`,
    `linearHomotopyPoly`, `linearHomotopy`, `linearHomotopyDeriv`.
  - Incidence variety `J`: `incidenceVariety`, `isClosed_incidenceVariety`.
  - Homotopy continuation iteration `z_n^(j)`: `homotopyNewtonStep`, `homotopyNewtonIter`.
  - Smale approximate roots and convergence guarantee when `L ∩ Σ_d = ∅`:
    `newtonStep`, `newtonIter`, `IsSmaleApproxRoot`,
    `tendsto_newtonIter_of_isSmaleApproxRoot`, `homotopyNewtonIter_wellDefined_and_smaleApproxRoot`.
-/

public section

assert_not_exists Complex.isAlgClosed

open Filter Metric Polynomial Set Topology
open scoped Polynomial

namespace Papers.arxiv_2406_12198

/-! ### Linear Homotopy and the Incidence Variety -/

section LinearHomotopy

/-- Coefficient-space straight-line homotopy joining `X ^ d - 1` (at `t = 0`) to `f`
(at `t = 1`). -/
noncomputable def linearHomotopyCoeffs (d : ℕ) (f : ℂ[X]) (t : ℝ) : Fin (d + 1) → ℂ :=
  (1 - (t : ℂ)) • coeffsOfPoly d (X ^ d - 1) + (t : ℂ) • coeffsOfPoly d f

/-- Definitional unfolding of `linearHomotopyCoeffs`. -/
lemma linearHomotopyCoeffs_def (d : ℕ) (f : ℂ[X]) (t : ℝ) :
    linearHomotopyCoeffs d f t =
      (1 - (t : ℂ)) • coeffsOfPoly d (X ^ d - 1) + (t : ℂ) • coeffsOfPoly d f := by
  rw [linearHomotopyCoeffs]

/-- The polynomial `H(t, ·) = polyOfCoeffs d (linearHomotopyCoeffs d f t)`. -/
noncomputable def linearHomotopyPoly (d : ℕ) (f : ℂ[X]) (t : ℝ) : ℂ[X] :=
  polyOfCoeffs d (linearHomotopyCoeffs d f t)

/-- Definitional unfolding of `linearHomotopyPoly`. -/
lemma linearHomotopyPoly_def (d : ℕ) (f : ℂ[X]) (t : ℝ) :
    linearHomotopyPoly d f t = polyOfCoeffs d (linearHomotopyCoeffs d f t) := by
  rw [linearHomotopyPoly]

/-- Evaluation map `H(t, z) = (1 - t)(z^d - 1) + t f(z)` for the linear homotopy. -/
noncomputable def linearHomotopy (d : ℕ) (f : ℂ[X]) (p : ℝ × ℂ) : ℂ :=
  homotopyEval d (linearHomotopyCoeffs d f) p

/-- Definitional unfolding of `linearHomotopy`. -/
lemma linearHomotopy_def (d : ℕ) (f : ℂ[X]) (p : ℝ × ℂ) :
    linearHomotopy d f p = homotopyEval d (linearHomotopyCoeffs d f) p := by
  rw [linearHomotopy]

/-- Partial derivative `∂H/∂x(t, z)` of the linear homotopy with respect to the complex variable. -/
noncomputable def linearHomotopyDeriv (d : ℕ) (f : ℂ[X]) (p : ℝ × ℂ) : ℂ :=
  (linearHomotopyPoly d f p.1).derivative.eval p.2

/-- Definitional unfolding of `linearHomotopyDeriv`. -/
lemma linearHomotopyDeriv_def (d : ℕ) (f : ℂ[X]) (p : ℝ × ℂ) :
    linearHomotopyDeriv d f p = (linearHomotopyPoly d f p.1).derivative.eval p.2 := by
  rw [linearHomotopyDeriv]

/-- Algebraic formula for `linearHomotopyPoly d f t` when `f.natDegree ≤ d`. -/
theorem linearHomotopyPoly_eq {d : ℕ} {f : ℂ[X]} (hdeg : f.natDegree ≤ d) (t : ℝ) :
    linearHomotopyPoly d f t = C (1 - (t : ℂ)) * (X ^ d - 1) + C (t : ℂ) * f := by
  have hdeg0 : (X ^ d - 1 : ℂ[X]).natDegree ≤ d :=
    (natDegree_sub_le _ _).trans (by simp)
  calc
    linearHomotopyPoly d f t
      = C (1 - (t : ℂ)) * polyOfCoeffs d (coeffsOfPoly d (X ^ d - 1)) +
          C (t : ℂ) * polyOfCoeffs d (coeffsOfPoly d f) := by
          simp only [linearHomotopyPoly_def, linearHomotopyCoeffs_def, polyOfCoeffs_def,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, add_mul,
            Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    _ = C (1 - (t : ℂ)) * (X ^ d - 1) + C (t : ℂ) * f := by
          rw [polyOfCoeffs_coeffsOfPoly hdeg0, polyOfCoeffs_coeffsOfPoly hdeg]

/-- Explicit evaluation formula `H(t, z) = (1 - t)(z^d - 1) + t f(z)` when `f.natDegree ≤ d`. -/
theorem linearHomotopy_apply {d : ℕ} {f : ℂ[X]} (hdeg : f.natDegree ≤ d) (t : ℝ) (z : ℂ) :
    linearHomotopy d f (t, z) = (1 - (t : ℂ)) * (z ^ d - 1) + (t : ℂ) * f.eval z := by
  rw [linearHomotopy_def, homotopyEval_def, ← linearHomotopyPoly_def, linearHomotopyPoly_eq hdeg]
  simp

/-- Analytic derivative identity `HasDerivAt (fun x ↦ linearHomotopy d f (t, x)) ... z`. -/
theorem hasDerivAt_linearHomotopy (d : ℕ) (f : ℂ[X]) (t : ℝ) (z : ℂ) :
    HasDerivAt (fun x : ℂ ↦ linearHomotopy d f (t, x)) (linearHomotopyDeriv d f (t, z)) z := by
  simpa [linearHomotopy_def, homotopyEval_def, linearHomotopyDeriv_def, linearHomotopyPoly_def]
    using (linearHomotopyPoly d f t).hasDerivAt z

/-- The linear homotopy path `t ↦ linearHomotopyCoeffs d f t` is real-analytic everywhere on `ℝ`. -/
theorem analyticAt_linearHomotopyCoeffs (d : ℕ) (f : ℂ[X]) (t : ℝ) :
    AnalyticAt ℝ (linearHomotopyCoeffs d f) t := by
  let p : Fin (d + 1) → ℂ := coeffsOfPoly d (X ^ d - 1)
  let q : Fin (d + 1) → ℂ := coeffsOfPoly d f
  have hofReal : AnalyticAt ℝ (fun u : ℝ ↦ (u : ℂ)) t := Complex.ofRealCLM.analyticAt t
  have h1sub : AnalyticAt ℝ (fun u : ℝ ↦ 1 - (u : ℂ)) t := analyticAt_const.sub hofReal
  have hLp : AnalyticAt ℝ (fun z : ℂ ↦ z • p) (1 - (t : ℂ)) :=
    ((ContinuousLinearMap.toSpanSingleton ℂ p).restrictScalars ℝ).analyticAt _
  have hLq : AnalyticAt ℝ (fun z : ℂ ↦ z • q) (t : ℂ) :=
    ((ContinuousLinearMap.toSpanSingleton ℂ q).restrictScalars ℝ).analyticAt _
  have hsum := (hLp.comp_of_eq h1sub rfl).add (hLq.comp_of_eq hofReal rfl)
  exact hsum.congr (Eventually.of_forall fun u ↦ by rw [linearHomotopyCoeffs_def]; rfl)

/-- Endpoint value of `linearHomotopyCoeffs` at `t = 0`. -/
@[simp]
theorem linearHomotopyCoeffs_zero (d : ℕ) (f : ℂ[X]) :
    linearHomotopyCoeffs d f 0 = coeffsOfPoly d (X ^ d - 1) := by
  simp [linearHomotopyCoeffs_def]

/-- Endpoint value of `linearHomotopyCoeffs` at `t = 1`. -/
@[simp]
theorem linearHomotopyCoeffs_one (d : ℕ) (f : ℂ[X]) :
    linearHomotopyCoeffs d f 1 = coeffsOfPoly d f := by
  simp [linearHomotopyCoeffs_def]

/-- The incidence variety `{(c_0, ..., c_d, ζ) ∈ ℂ^{d+1} × ℂ | c_0 + ... + c_d ζ^d = 0}`. -/
def incidenceVariety (d : ℕ) : Set ((Fin (d + 1) → ℂ) × ℂ) :=
  {p | (polyOfCoeffs d p.1).eval p.2 = 0}

/-- Definitional unfolding of `incidenceVariety`. -/
lemma incidenceVariety_def (d : ℕ) :
    incidenceVariety d = {p | (polyOfCoeffs d p.1).eval p.2 = 0} := by
  rw [incidenceVariety]

/-- Membership in `incidenceVariety d`. -/
@[simp, grind =]
lemma mem_incidenceVariety_iff (d : ℕ) (c : Fin (d + 1) → ℂ) (ζ : ℂ) :
    (c, ζ) ∈ incidenceVariety d ↔ (polyOfCoeffs d c).IsRoot ζ := by
  rw [incidenceVariety_def, Set.mem_ofPred_eq, IsRoot.def]

/-- The incidence variety `incidenceVariety d` is closed in `(Fin (d + 1) → ℂ) × ℂ`. -/
theorem isClosed_incidenceVariety (d : ℕ) : IsClosed (incidenceVariety d) := by
  have hcont : Continuous (fun p : (Fin (d + 1) → ℂ) × ℂ ↦ (polyOfCoeffs d p.1).eval p.2) := by
    have hsum : Continuous (fun p : (Fin (d + 1) → ℂ) × ℂ ↦
        ∑ i : Fin (d + 1), p.1 i * p.2 ^ (i : ℕ)) :=
      continuous_finsetSum _ fun i _ ↦
        ((continuous_apply i).comp continuous_fst).mul (continuous_snd.pow (i : ℕ))
    exact hsum.congr fun p ↦ (eval_polyOfCoeffs d p.1 p.2).symm
  rw [incidenceVariety_def]
  exact isClosed_singleton.preimage hcont

end LinearHomotopy

/-! ### Euler--Newton Homotopy Iteration and Smale Approximate Roots -/

section HomotopyNewton

/-- One Newton step applied to a polynomial `f : ℂ[X]` at `z : ℂ`. -/
noncomputable def newtonStep (f : ℂ[X]) (z : ℂ) : ℂ :=
  z - (f.derivative.eval z)⁻¹ * f.eval z

/-- Definitional unfolding of `newtonStep`. -/
lemma newtonStep_def (f : ℂ[X]) (z : ℂ) :
    newtonStep f z = z - (f.derivative.eval z)⁻¹ * f.eval z := by
  rw [newtonStep]

/-- Iterated Newton method starting at `z₀ : ℂ` for a polynomial `f : ℂ[X]`. -/
noncomputable def newtonIter (f : ℂ[X]) (z₀ : ℂ) : ℕ → ℂ
  | 0 => z₀
  | k + 1 => newtonStep f (newtonIter f z₀ k)

/-- Base step of `newtonIter`. -/
@[simp]
lemma newtonIter_zero (f : ℂ[X]) (z₀ : ℂ) : newtonIter f z₀ 0 = z₀ := by
  rw [newtonIter]

/-- Recursive step of `newtonIter`. -/
@[simp]
lemma newtonIter_succ (f : ℂ[X]) (z₀ : ℂ) (k : ℕ) :
    newtonIter f z₀ (k + 1) = newtonStep f (newtonIter f z₀ k) := by
  rw [newtonIter]

/-- Smale's approximate-root predicate: `z₀` is an approximate root of `f` associated to a root `ζ`
if every Newton iterate `z_k = newtonIter f z₀ k` has nonvanishing derivative `f'(z_k) ≠ 0` and
satisfies `‖z_k - ζ‖ ≤ (1 / 2) ^ (2 ^ k - 1) * ‖z₀ - ζ‖`. -/
def IsSmaleApproxRoot (f : ℂ[X]) (z₀ ζ : ℂ) : Prop :=
  f.IsRoot ζ ∧
    ∀ k : ℕ, f.derivative.eval (newtonIter f z₀ k) ≠ 0 ∧
      ‖newtonIter f z₀ k - ζ‖ ≤ ((1 : ℝ) / 2) ^ (2 ^ k - 1) * ‖z₀ - ζ‖

/-- Definitional unfolding of `IsSmaleApproxRoot`. -/
lemma isSmaleApproxRoot_def (f : ℂ[X]) (z₀ ζ : ℂ) :
    IsSmaleApproxRoot f z₀ ζ ↔
      f.IsRoot ζ ∧
        ∀ k : ℕ, f.derivative.eval (newtonIter f z₀ k) ≠ 0 ∧
          ‖newtonIter f z₀ k - ζ‖ ≤ ((1 : ℝ) / 2) ^ (2 ^ k - 1) * ‖z₀ - ζ‖ := by
  rw [IsSmaleApproxRoot]

/-- Any Smale approximate root `z₀` of `f` associated to `ζ` converges to `ζ` under Newton's
method. -/
theorem tendsto_newtonIter_of_isSmaleApproxRoot {f : ℂ[X]} {z₀ ζ : ℂ}
    (h : IsSmaleApproxRoot f z₀ ζ) :
    Tendsto (newtonIter f z₀) atTop (𝓝 ζ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hpow_lim : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / 2) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmono : ∀ k : ℕ, k ≤ 2 ^ k - 1 := by
    intro k
    induction k with
    | zero => norm_num
    | succ m ih =>
        have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
        omega
  have hbound : ∀ k : ℕ, ‖newtonIter f z₀ k - ζ‖ ≤ ((1 : ℝ) / 2) ^ k * ‖z₀ - ζ‖ := fun k ↦ by
    have h1 := ((isSmaleApproxRoot_def f z₀ ζ).mp h).2 k |>.2
    have hpow_le : ((1 : ℝ) / 2) ^ (2 ^ k - 1) ≤ ((1 : ℝ) / 2) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (hmono k)
    exact h1.trans (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _))
  have hrhs_lim : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / 2) ^ k * ‖z₀ - ζ‖) atTop (𝓝 0) := by
    simpa using hpow_lim.mul tendsto_const_nhds
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hrhs_lim

/-- One Euler--Newton homotopy continuation step at parameter `t : ℝ`. -/
noncomputable def homotopyNewtonStep (d : ℕ) (f : ℂ[X]) (t : ℝ) (z : ℂ) : ℂ :=
  z - (linearHomotopyDeriv d f (t, z))⁻¹ * linearHomotopy d f (t, z)

/-- Definitional unfolding of `homotopyNewtonStep`. -/
lemma homotopyNewtonStep_def (d : ℕ) (f : ℂ[X]) (t : ℝ) (z : ℂ) :
    homotopyNewtonStep d f t z =
      z - (linearHomotopyDeriv d f (t, z))⁻¹ * linearHomotopy d f (t, z) := by
  rw [homotopyNewtonStep]

/-- `homotopyNewtonStep d f t z` equals `newtonStep (linearHomotopyPoly d f t) z`. -/
lemma homotopyNewtonStep_eq_newtonStep (d : ℕ) (f : ℂ[X]) (t : ℝ) (z : ℂ) :
    homotopyNewtonStep d f t z = newtonStep (linearHomotopyPoly d f t) z := by
  rw [homotopyNewtonStep_def, newtonStep_def, linearHomotopyDeriv_def, linearHomotopy_def,
    homotopyEval_def, linearHomotopyPoly_def]

/-- The `n`-th iterate `z_n^(j)` of the `N`-step Euler--Newton homotopy continuation algorithm
starting from the `j`-th `d`-th root of unity. -/
noncomputable def homotopyNewtonIter (d : ℕ) (f : ℂ[X]) (N : ℕ) (j : Fin d) : ℕ → ℂ
  | 0 => rootOfUnity d j
  | n + 1 =>
      homotopyNewtonStep d f (((n + 1 : ℕ) : ℝ) / (N : ℝ)) (homotopyNewtonIter d f N j n)

/-- Base step of `homotopyNewtonIter`. -/
@[simp]
lemma homotopyNewtonIter_zero (d : ℕ) (f : ℂ[X]) (N : ℕ) (j : Fin d) :
    homotopyNewtonIter d f N j 0 = rootOfUnity d j := by
  rw [homotopyNewtonIter]

/-- Recursive step of `homotopyNewtonIter`. -/
@[simp]
lemma homotopyNewtonIter_succ (d : ℕ) (f : ℂ[X]) (N : ℕ) (j : Fin d) (n : ℕ) :
    homotopyNewtonIter d f N j (n + 1) =
      homotopyNewtonStep d f (((n + 1 : ℕ) : ℝ) / (N : ℝ)) (homotopyNewtonIter d f N j n) := by
  rw [homotopyNewtonIter]

end HomotopyNewton

/-! ### Quantitative Quadratic Contraction and Predictor--Corrector Convergence -/

section SmaleConvergence

/-- The `k`-th binomial Taylor coefficient of `polyOfCoeffs d γ` centered at `ζ`. -/
private noncomputable def taylorCoeff (d : ℕ) (γ : Fin (d + 1) → ℂ) (ζ : ℂ) (k : ℕ) : ℂ :=
  ∑ i : Fin (d + 1), γ i * (Nat.choose (i : ℕ) k : ℂ) * ζ ^ ((i : ℕ) - k)

private lemma taylorCoeff_zero (d : ℕ) (γ : Fin (d + 1) → ℂ) (ζ : ℂ) :
    taylorCoeff d γ ζ 0 = (polyOfCoeffs d γ).eval ζ := by
  simp [taylorCoeff, eval_polyOfCoeffs]

private lemma taylorCoeff_one (d : ℕ) (γ : Fin (d + 1) → ℂ) (ζ : ℂ) :
    taylorCoeff d γ ζ 1 = (polyOfCoeffs d γ).derivative.eval ζ := by
  simp [taylorCoeff, eval_derivative_polyOfCoeffs]

private lemma eval_polyOfCoeffs_taylor (d : ℕ) (γ : Fin (d + 1) → ℂ) (ζ z : ℂ) :
    (polyOfCoeffs d γ).eval z =
      ∑ k ∈ Finset.range (d + 1), taylorCoeff d γ ζ k * (z - ζ) ^ k := by
  rw [eval_polyOfCoeffs]
  have h1 : ∀ i : Fin (d + 1),
      γ i * z ^ (i : ℕ) =
        ∑ k ∈ Finset.range (d + 1),
          γ i * (Nat.choose (i : ℕ) k : ℂ) * ζ ^ ((i : ℕ) - k) * (z - ζ) ^ k := by
    intro i
    have hz : z = (z - ζ) + ζ := by ring
    conv_lhs => rw [hz, add_pow]
    rw [Finset.mul_sum]
    have hsub : Finset.range ((i : ℕ) + 1) ⊆ Finset.range (d + 1) :=
      Finset.range_mono (Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt))
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    · intro k _ hk_not
      have hgt : (i : ℕ) < k := by
        rw [Finset.mem_range] at hk_not
        omega
      rw [Nat.choose_eq_zero_of_lt hgt]
      simp
  calc
    ∑ i : Fin (d + 1), γ i * z ^ (i : ℕ)
      = ∑ i : Fin (d + 1), ∑ k ∈ Finset.range (d + 1),
          γ i * (Nat.choose (i : ℕ) k : ℂ) * ζ ^ ((i : ℕ) - k) * (z - ζ) ^ k :=
        Finset.sum_congr rfl fun i _ ↦ h1 i
    _ = ∑ k ∈ Finset.range (d + 1), ∑ i : Fin (d + 1),
          γ i * (Nat.choose (i : ℕ) k : ℂ) * ζ ^ ((i : ℕ) - k) * (z - ζ) ^ k :=
        Finset.sum_comm
    _ = ∑ k ∈ Finset.range (d + 1), taylorCoeff d γ ζ k * (z - ζ) ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [taylorCoeff, Finset.sum_mul]

private lemma eval_derivative_polyOfCoeffs_taylor (d : ℕ) (γ : Fin (d + 1) → ℂ) (ζ z : ℂ) :
    (polyOfCoeffs d γ).derivative.eval z =
      ∑ k ∈ Finset.range (d + 1), (k : ℂ) * taylorCoeff d γ ζ k * (z - ζ) ^ (k - 1) := by
  rw [eval_derivative_polyOfCoeffs]
  have h1 : ∀ i : Fin (d + 1),
      γ i * (i : ℂ) * z ^ ((i : ℕ) - 1) =
        ∑ k ∈ Finset.range (d + 1),
          (k : ℂ) * (γ i * (Nat.choose (i : ℕ) k : ℂ) * ζ ^ ((i : ℕ) - k)) * (z - ζ) ^ (k - 1) := by
    intro i
    cases hi : (i : ℕ) with
    | zero =>
        simp only [Nat.cast_zero, mul_zero, zero_mul]
        symm
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        cases k with
        | zero => simp
        | succ m =>
            rw [Nat.choose_eq_zero_of_lt (Nat.succ_pos m)]
            simp
    | succ m =>
        have hz : z = (z - ζ) + ζ := by ring
        have hsub1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
        rw [hsub1]
        conv_lhs => rw [hz, add_pow]
        rw [Finset.mul_sum]
        have hshift :
            ∑ k ∈ Finset.range (d + 1),
              (k : ℂ) * (γ i * (Nat.choose (m + 1) k : ℂ) * ζ ^ (m + 1 - k)) * (z - ζ) ^ (k - 1) =
            ∑ j ∈ Finset.range d,
              ((j + 1 : ℕ) : ℂ) * (γ i * (Nat.choose (m + 1) (j + 1) : ℂ) * ζ ^ (m - j)) *
                (z - ζ) ^ j := by
          rw [Finset.sum_range_succ']
          simp
        rw [hshift]
        have hsub : Finset.range (m + 1) ⊆ Finset.range d :=
          Finset.range_mono (by have := i.isLt; omega)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hchoose : (m + 1) * Nat.choose m j = (j + 1) * Nat.choose (m + 1) (j + 1) := by
            have := Nat.add_one_mul_choose_eq m j
            linarith
          have hchooseC : ((m + 1 : ℕ) : ℂ) * (Nat.choose m j : ℂ) =
              ((j + 1 : ℕ) : ℂ) * (Nat.choose (m + 1) (j + 1) : ℂ) := by
            exact_mod_cast hchoose
          calc
            γ i * ((m + 1 : ℕ) : ℂ) * ((z - ζ) ^ j * ζ ^ (m - j) * (Nat.choose m j : ℂ))
              = γ i * (((m + 1 : ℕ) : ℂ) * (Nat.choose m j : ℂ)) * ζ ^ (m - j) * (z - ζ) ^ j := by
                  ring
            _ = γ i * (((j + 1 : ℕ) : ℂ) * (Nat.choose (m + 1) (j + 1) : ℂ)) * ζ ^ (m - j) *
                  (z - ζ) ^ j := by rw [hchooseC]
            _ = ((j + 1 : ℕ) : ℂ) * (γ i * (Nat.choose (m + 1) (j + 1) : ℂ) * ζ ^ (m - j)) *
                  (z - ζ) ^ j := by ring
        · intro j _ hj_not
          have hgt : m + 1 < j + 1 := by
            rw [Finset.mem_range] at hj_not
            omega
          rw [Nat.choose_eq_zero_of_lt hgt]
          simp
  calc
    ∑ i : Fin (d + 1), γ i * (i : ℂ) * z ^ ((i : ℕ) - 1)
      = ∑ i : Fin (d + 1), ∑ k ∈ Finset.range (d + 1),
          (k : ℂ) * (γ i * (Nat.choose (i : ℕ) k : ℂ) * ζ ^ ((i : ℕ) - k)) * (z - ζ) ^ (k - 1) :=
        Finset.sum_congr rfl fun i _ ↦ h1 i
    _ = ∑ k ∈ Finset.range (d + 1), ∑ i : Fin (d + 1),
          (k : ℂ) * (γ i * (Nat.choose (i : ℕ) k : ℂ) * ζ ^ ((i : ℕ) - k)) * (z - ζ) ^ (k - 1) :=
        Finset.sum_comm
    _ = ∑ k ∈ Finset.range (d + 1), (k : ℂ) * taylorCoeff d γ ζ k * (z - ζ) ^ (k - 1) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [taylorCoeff, Finset.mul_sum, Finset.sum_mul]

/-- Explicit quantitative Taylor-tail bound constant
`1 + ∑_{k=2}^d k * ‖taylorCoeff d γ ζ k‖` controlling both `f'` variation and Newton quadratic
error on the unit ball around `ζ`. -/
private noncomputable def taylorTailBound (d : ℕ) (γ : Fin (d + 1) → ℂ) (ζ : ℂ) : ℝ :=
  1 + ∑ k ∈ Finset.Ico 2 (d + 1), (k : ℝ) * ‖taylorCoeff d γ ζ k‖

private lemma one_le_taylorTailBound (d : ℕ) (γ : Fin (d + 1) → ℂ) (ζ : ℂ) :
    1 ≤ taylorTailBound d γ ζ := by
  unfold taylorTailBound
  have hnonneg : 0 ≤ ∑ k ∈ Finset.Ico 2 (d + 1), (k : ℝ) * ‖taylorCoeff d γ ζ k‖ :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg k) (norm_nonneg _)
  linarith

private lemma continuousOn_taylorTailBound_comp (d : ℕ) {ϕ : ℝ → (Fin (d + 1) → ℂ)} {γ : ℝ → ℂ}
    {S : Set ℝ} (hϕ : ContinuousOn ϕ S) (hγ : ContinuousOn γ S) :
    ContinuousOn (fun t : ℝ ↦ taylorTailBound d (ϕ t) (γ t)) S := by
  unfold taylorTailBound taylorCoeff
  refine continuousOn_const.add (continuousOn_finsetSum _ fun k _ ↦ ?_)
  refine continuousOn_const.mul (continuous_norm.comp_continuousOn
    (continuousOn_finsetSum _ fun i _ ↦ ?_))
  exact (((continuous_apply i).comp_continuousOn hϕ).mul continuousOn_const).mul
    (hγ.pow ((i : ℕ) - k))

/-- Quantitative one-step quadratic Newton contraction at a simple root `ζ` of `polyOfCoeffs d γ`:
whenever `0 < m ≤ ‖f'(ζ)‖`, `taylorTailBound d γ ζ ≤ M`, `ρ = min 1 (m / (4 * M))`, and
`‖z - ζ‖ ≤ ρ`, we have `f'(z) ≠ 0` and `‖newtonStep f z - ζ‖ ≤ (1 / (2 * ρ)) * ‖z - ζ‖ ^ 2`. -/
private lemma newtonStep_quadratic_bound {d : ℕ} (hd : 1 ≤ d) {γ : Fin (d + 1) → ℂ} {ζ : ℂ}
    (hroot : (polyOfCoeffs d γ).IsRoot ζ) {m M : ℝ} (hm : 0 < m) (hM : 1 ≤ M)
    (hderiv_ge : m ≤ ‖(polyOfCoeffs d γ).derivative.eval ζ‖)
    (htail_le : taylorTailBound d γ ζ ≤ M) {z : ℂ}
    (hz : ‖z - ζ‖ ≤ min 1 (m / (4 * M))) :
    let f := polyOfCoeffs d γ
    let ρ := min 1 (m / (4 * M))
    f.derivative.eval z ≠ 0 ∧
      ‖newtonStep f z - ζ‖ ≤ (1 / (2 * ρ)) * ‖z - ζ‖ ^ 2 := by
  let f : ℂ[X] := polyOfCoeffs d γ
  let ρ : ℝ := min 1 (m / (4 * M))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (by positivity)
  have hz_le_one : ‖z - ζ‖ ≤ 1 := hz.trans (min_le_left _ _)
  have hz_le_ratio : ‖z - ζ‖ ≤ m / (4 * M) := hz.trans (min_le_right _ _)
  -- Split the Taylor expansions at `k = 0, 1` and `k ≥ 2`.
  have hsplit : ∀ g : ℕ → ℂ,
      ∑ k ∈ Finset.range (d + 1), g k =
        g 0 + g 1 + ∑ k ∈ Finset.Ico 2 (d + 1), g k := by
    intro g
    rcases eq_or_ne d 1 with rfl | hd2
    · simp [Finset.sum_range_succ]
    · have h2 : 2 ≤ d + 1 := by omega
      have hunion : Finset.range (d + 1) = Finset.range 2 ∪ Finset.Ico 2 (d + 1) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range 2) (Finset.Ico 2 (d + 1)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        rw [Finset.mem_range] at hk1
        rw [Finset.mem_Ico] at hk2
        omega
      rw [hunion, Finset.sum_union hdisj, Finset.sum_range_succ, Finset.sum_range_one]
  let R₁ : ℂ := ∑ k ∈ Finset.Ico 2 (d + 1), taylorCoeff d γ ζ k * (z - ζ) ^ (k - 2)
  let R₂ : ℂ := ∑ k ∈ Finset.Ico 2 (d + 1), (k : ℂ) * taylorCoeff d γ ζ k * (z - ζ) ^ (k - 2)
  have hf_exp : f.eval z = f.derivative.eval ζ * (z - ζ) + (z - ζ) ^ 2 * R₁ := by
    change (polyOfCoeffs d γ).eval z = _
    rw [eval_polyOfCoeffs_taylor, hsplit, taylorCoeff_zero, taylorCoeff_one,
      show (polyOfCoeffs d γ).eval ζ = 0 from hroot, zero_mul, zero_add, pow_one,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
    have hpow : (z - ζ) ^ k = (z - ζ) ^ 2 * (z - ζ) ^ (k - 2) := by
      rw [← pow_add, Nat.add_sub_of_le hk2]
    rw [hpow]
    ring
  have hf'_exp : f.derivative.eval z = f.derivative.eval ζ + (z - ζ) * R₂ := by
    change (polyOfCoeffs d γ).derivative.eval z = _
    rw [eval_derivative_polyOfCoeffs_taylor, hsplit, Nat.cast_zero, zero_mul, zero_mul, zero_add,
      Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one, taylorCoeff_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
    have hpow : (z - ζ) ^ (k - 1) = (z - ζ) * (z - ζ) ^ (k - 2) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [hpow]
    ring
  have hR2_le : ‖R₂‖ ≤ M := by
    have h1 : ‖R₂‖ ≤ ∑ k ∈ Finset.Ico 2 (d + 1), (k : ℝ) * ‖taylorCoeff d γ ζ k‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      have hpow_le : ‖z - ζ‖ ^ (k - 2) ≤ 1 := pow_le_one₀ (norm_nonneg _) hz_le_one
      calc
        (k : ℝ) * ‖taylorCoeff d γ ζ k‖ * ‖z - ζ‖ ^ (k - 2)
          ≤ (k : ℝ) * ‖taylorCoeff d γ ζ k‖ * 1 :=
            mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (Nat.cast_nonneg k) (norm_nonneg _))
        _ = (k : ℝ) * ‖taylorCoeff d γ ζ k‖ := mul_one _
    have h2 : ∑ k ∈ Finset.Ico 2 (d + 1), (k : ℝ) * ‖taylorCoeff d γ ζ k‖ ≤
        taylorTailBound d γ ζ := by
      unfold taylorTailBound
      linarith
    exact h1.trans (h2.trans htail_le)
  have hR21_le : ‖R₂ - R₁‖ ≤ M := by
    have hdiff : R₂ - R₁ = ∑ k ∈ Finset.Ico 2 (d + 1),
        ((k - 1 : ℕ) : ℂ) * taylorCoeff d γ ζ k * (z - ζ) ^ (k - 2) := by
      dsimp [R₁, R₂]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
      rw [Nat.cast_sub hk1, Nat.cast_one]
      ring
    rw [hdiff]
    have h1 : ‖∑ k ∈ Finset.Ico 2 (d + 1),
        ((k - 1 : ℕ) : ℂ) * taylorCoeff d γ ζ k * (z - ζ) ^ (k - 2)‖ ≤
        ∑ k ∈ Finset.Ico 2 (d + 1), (k : ℝ) * ‖taylorCoeff d γ ζ k‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      have hpow_le : ‖z - ζ‖ ^ (k - 2) ≤ 1 := pow_le_one₀ (norm_nonneg _) hz_le_one
      have hk_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k 1)
      calc
        ((k - 1 : ℕ) : ℝ) * ‖taylorCoeff d γ ζ k‖ * ‖z - ζ‖ ^ (k - 2)
          ≤ ((k - 1 : ℕ) : ℝ) * ‖taylorCoeff d γ ζ k‖ * 1 :=
            mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
        _ = ((k - 1 : ℕ) : ℝ) * ‖taylorCoeff d γ ζ k‖ := mul_one _
        _ ≤ (k : ℝ) * ‖taylorCoeff d γ ζ k‖ :=
            mul_le_mul_of_nonneg_right hk_le (norm_nonneg _)
    have h2 : ∑ k ∈ Finset.Ico 2 (d + 1), (k : ℝ) * ‖taylorCoeff d γ ζ k‖ ≤
        taylorTailBound d γ ζ := by
      unfold taylorTailBound
      linarith
    exact h1.trans (h2.trans htail_le)
  have hf'_lower : m / 2 ≤ ‖f.derivative.eval z‖ := by
    have hsub : ‖f.derivative.eval z - f.derivative.eval ζ‖ ≤ m / 4 := by
      rw [hf'_exp, add_sub_cancel_left, norm_mul]
      calc
        ‖z - ζ‖ * ‖R₂‖ ≤ (m / (4 * M)) * M :=
          mul_le_mul hz_le_ratio hR2_le (norm_nonneg _) (by positivity)
        _ = m / 4 := by field_simp [hM_pos.ne']
    have htri := norm_sub_norm_le (f.derivative.eval ζ) (f.derivative.eval z)
    rw [norm_sub_rev] at htri
    linarith
  have hf'_ne : f.derivative.eval z ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨hf'_ne, ?_⟩
  have herr_id : newtonStep f z - ζ = (f.derivative.eval z)⁻¹ * ((z - ζ) ^ 2 * (R₂ - R₁)) := by
    rw [newtonStep_def]
    have hnum : f.derivative.eval z * (z - ζ) - f.eval z = (z - ζ) ^ 2 * (R₂ - R₁) := by
      rw [hf'_exp, hf_exp]
      ring
    apply mul_left_cancel₀ hf'_ne
    calc
      f.derivative.eval z * (z - (f.derivative.eval z)⁻¹ * f.eval z - ζ)
        = f.derivative.eval z * (z - ζ) - (f.derivative.eval z * (f.derivative.eval z)⁻¹) *
            f.eval z := by ring
      _ = f.derivative.eval z * (z - ζ) - f.eval z := by rw [mul_inv_cancel₀ hf'_ne, one_mul]
      _ = (z - ζ) ^ 2 * (R₂ - R₁) := hnum
      _ = f.derivative.eval z * ((f.derivative.eval z)⁻¹ * ((z - ζ) ^ 2 * (R₂ - R₁))) := by
            rw [← mul_assoc, mul_inv_cancel₀ hf'_ne, one_mul]
  rw [herr_id, norm_mul, norm_inv, norm_mul, norm_pow]
  have hinv_le : ‖f.derivative.eval z‖⁻¹ ≤ 2 / m := by
    have : (m / 2)⁻¹ = 2 / m := by field_simp [hm.ne']
    rw [← this]
    exact inv_anti₀ (by linarith) hf'_lower
  have hcoeff_le : (2 / m) * M ≤ 1 / (2 * ρ) := by
    have hρ_le : ρ ≤ m / (4 * M) := min_le_right _ _
    have h1 : 2 * ρ ≤ m / (2 * M) := by
      calc
        2 * ρ ≤ 2 * (m / (4 * M)) := by linarith
        _ = m / (2 * M) := by field_simp [hM_pos.ne']; ring
    have h2 : (m / (2 * M))⁻¹ ≤ (2 * ρ)⁻¹ := inv_anti₀ (by positivity) h1
    have h3 : (m / (2 * M))⁻¹ = (2 / m) * M := by field_simp [hm.ne', hM_pos.ne']
    have h4 : (2 * ρ)⁻¹ = 1 / (2 * ρ) := (one_div (2 * ρ)).symm
    linarith
  calc
    ‖f.derivative.eval z‖⁻¹ * (‖z - ζ‖ ^ 2 * ‖R₂ - R₁‖)
      = (‖f.derivative.eval z‖⁻¹ * ‖R₂ - R₁‖) * ‖z - ζ‖ ^ 2 := by ring
    _ ≤ ((2 / m) * M) * ‖z - ζ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hinv_le hR21_le (norm_nonneg _) (by positivity))
          (sq_nonneg _)
    _ ≤ (1 / (2 * ρ)) * ‖z - ζ‖ ^ 2 := mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg _)

/-- Any point inside the quantitative contraction ball `closedBall ζ ρ` is a Smale approximate root
of `polyOfCoeffs d γ` associated to `ζ`. -/
private lemma isSmaleApproxRoot_of_quadratic_ball {d : ℕ} (hd : 1 ≤ d) {γ : Fin (d + 1) → ℂ}
    {ζ : ℂ} (hroot : (polyOfCoeffs d γ).IsRoot ζ) {m M : ℝ} (hm : 0 < m) (hM : 1 ≤ M)
    (hderiv_ge : m ≤ ‖(polyOfCoeffs d γ).derivative.eval ζ‖)
    (htail_le : taylorTailBound d γ ζ ≤ M) {z₀ : ℂ}
    (hz₀ : ‖z₀ - ζ‖ ≤ min 1 (m / (4 * M))) :
    IsSmaleApproxRoot (polyOfCoeffs d γ) z₀ ζ := by
  let f : ℂ[X] := polyOfCoeffs d γ
  let ρ : ℝ := min 1 (m / (4 * M))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (by positivity)
  have hiter : ∀ k : ℕ, ‖newtonIter f z₀ k - ζ‖ ≤ ((1 : ℝ) / 2) ^ (2 ^ k - 1) * ‖z₀ - ζ‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hpow_le_one : ((1 : ℝ) / 2) ^ (2 ^ k - 1) ≤ 1 :=
          pow_le_one₀ (by norm_num) (by norm_num)
        have hzk_le : ‖newtonIter f z₀ k - ζ‖ ≤ ρ := by
          calc
            ‖newtonIter f z₀ k - ζ‖ ≤ ((1 : ℝ) / 2) ^ (2 ^ k - 1) * ‖z₀ - ζ‖ := ih
            _ ≤ 1 * ‖z₀ - ζ‖ := mul_le_mul_of_nonneg_right hpow_le_one (norm_nonneg _)
            _ = ‖z₀ - ζ‖ := one_mul _
            _ ≤ ρ := hz₀
        have hstep := (newtonStep_quadratic_bound hd hroot hm hM hderiv_ge htail_le hzk_le).2
        rw [newtonIter_succ]
        have hsq : ‖newtonIter f z₀ k - ζ‖ ^ 2 ≤
            (((1 : ℝ) / 2) ^ (2 ^ k - 1) * ‖z₀ - ζ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ih 2
        have hexp : 1 + 2 * (2 ^ k - 1) = 2 ^ (k + 1) - 1 := by
          have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          omega
        calc
          ‖newtonStep f (newtonIter f z₀ k) - ζ‖
            ≤ (1 / (2 * ρ)) * ‖newtonIter f z₀ k - ζ‖ ^ 2 := hstep
          _ ≤ (1 / (2 * ρ)) * (((1 : ℝ) / 2) ^ (2 ^ k - 1) * ‖z₀ - ζ‖) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = ((1 : ℝ) / 2) ^ (1 + 2 * (2 ^ k - 1)) * (‖z₀ - ζ‖ / ρ) * ‖z₀ - ζ‖ := by
              rw [mul_pow, pow_add, pow_one, ← pow_mul, mul_comm (2 ^ k - 1) 2]
              field_simp [hρ_pos.ne']
          _ ≤ ((1 : ℝ) / 2) ^ (1 + 2 * (2 ^ k - 1)) * 1 * ‖z₀ - ζ‖ := by
              have hdiv : ‖z₀ - ζ‖ / ρ ≤ 1 := (div_le_one hρ_pos).mpr hz₀
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hdiv (by positivity)) (norm_nonneg _)
          _ = ((1 : ℝ) / 2) ^ (2 ^ (k + 1) - 1) * ‖z₀ - ζ‖ := by rw [hexp, mul_one]
  rw [isSmaleApproxRoot_def]
  refine ⟨hroot, fun k ↦ ?_⟩
  have hpow_le_one : ((1 : ℝ) / 2) ^ (2 ^ k - 1) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hzk_le : ‖newtonIter f z₀ k - ζ‖ ≤ ρ := by
    calc
      ‖newtonIter f z₀ k - ζ‖ ≤ ((1 : ℝ) / 2) ^ (2 ^ k - 1) * ‖z₀ - ζ‖ := hiter k
      _ ≤ 1 * ‖z₀ - ζ‖ := mul_le_mul_of_nonneg_right hpow_le_one (norm_nonneg _)
      _ = ‖z₀ - ζ‖ := one_mul _
      _ ≤ ρ := hz₀
  exact ⟨(newtonStep_quadratic_bound hd hroot hm hM hderiv_ge htail_le hzk_le).1, hiter k⟩

/-- Every non-degenerate root `ζ` of a polynomial `f : ℂ[X]` of degree `d ≥ 1` has an explicit
positive radius `ρ > 0` such that every `z₀` with `‖z₀ - ζ‖ ≤ ρ` is a Smale approximate root of
`f` associated to `ζ`. -/
theorem exists_smaleApproxRoot_ball_of_isNonDegenerateRoot {d : ℕ} (hd : 1 ≤ d) {f : ℂ[X]}
    (hdeg : f.natDegree = d) {ζ : ℂ} (hnd : IsNonDegenerateRoot f ζ) :
    ∃ ρ > (0 : ℝ), ∀ z₀ : ℂ, ‖z₀ - ζ‖ ≤ ρ → IsSmaleApproxRoot f z₀ ζ := by
  have hpair := isNonDegenerateRoot_iff.mp hnd
  let γ : Fin (d + 1) → ℂ := coeffsOfPoly d f
  have hf_eq : polyOfCoeffs d γ = f := polyOfCoeffs_coeffsOfPoly hdeg.le
  let m : ℝ := ‖f.derivative.eval ζ‖
  have hm : 0 < m := norm_pos_iff.mpr hpair.2
  let M : ℝ := taylorTailBound d γ ζ
  have hM : 1 ≤ M := one_le_taylorTailBound d γ ζ
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  refine ⟨min 1 (m / (4 * M)), lt_min zero_lt_one (by positivity), fun z₀ hz₀ ↦ ?_⟩
  rw [← hf_eq]
  exact isSmaleApproxRoot_of_quadratic_ball hd (hf_eq.symm ▸ hpair.1) hm hM
    (hf_eq.symm ▸ le_rfl) le_rfl hz₀

/-- **Main convergence theorem for the Euler--Newton homotopy continuation algorithm**:
if `f : ℂ[X]` has degree `d ≥ 1` and the straight-line homotopy
`L = {linearHomotopyCoeffs d f t | t ∈ [0, 1]}` avoids the discriminant locus `Σ_d`, then there
exist `d` pairwise-disjoint real-analytic root curves `χ : Fin d → ℝ → ℂ` on `[0, 1]` tracing
points of `incidenceVariety d` from the `d`-th roots of unity to all `d` distinct roots of `f`,
and a threshold `N₀ ≥ 1` such that for every `N ≥ N₀`:
1. Every Euler--Newton step `0 ≤ n < N` and every branch `j : Fin d` has nonvanishing derivative
   `∂H/∂x((n + 1)/N, z_n^(j)) ≠ 0` (so the iteration is well-defined).
2. Each terminal iterate `z_N^(j) = homotopyNewtonIter d f N j N` is a Smale approximate root of
   `f` associated to `χ j 1` (and hence converges quadratically to `χ j 1` under Newton's
   method). -/
theorem homotopyNewtonIter_wellDefined_and_smaleApproxRoot {d : ℕ} (hd : 1 ≤ d) {f : ℂ[X]}
    (hdeg : f.natDegree = d)
    (hL : ∀ t ∈ Icc (0 : ℝ) 1, linearHomotopyCoeffs d f t ∉ sigmaSet d) :
    ∃ χ : Fin d → ℝ → ℂ, ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      (∀ j : Fin d, AnalyticOnNhd ℝ (χ j) (Icc 0 1)) ∧
      (∀ j : Fin d, χ j 0 = rootOfUnity d j) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ j : Fin d,
        (linearHomotopyCoeffs d f t, χ j t) ∈ incidenceVariety d) ∧
      Function.Injective (fun j : Fin d ↦ χ j 1) ∧
      {ζ : ℂ | f.IsRoot ζ} = Set.range (fun j : Fin d ↦ χ j 1) ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ j : Fin d,
        (∀ n : ℕ, n < N →
          linearHomotopyDeriv d f ((((n + 1 : ℕ) : ℝ) / (N : ℝ)),
            homotopyNewtonIter d f N j n) ≠ 0) ∧
        IsSmaleApproxRoot f (homotopyNewtonIter d f N j N) (χ j 1) := by
  let ϕ : ℝ → (Fin (d + 1) → ℂ) := linearHomotopyCoeffs d f
  have hϕ_an : AnalyticOnNhd ℝ ϕ (Icc 0 1) := fun t _ ↦ analyticAt_linearHomotopyCoeffs d f t
  have hroot0 : ∀ j : Fin d, (polyOfCoeffs d (ϕ 0)).IsRoot (rootOfUnity d j) := fun j ↦ by
    have hp0 : polyOfCoeffs d (ϕ 0) = (X ^ d - 1 : ℂ[X]) := by
      dsimp [ϕ]
      rw [linearHomotopyCoeffs_zero]
      exact polyOfCoeffs_coeffsOfPoly ((natDegree_sub_le _ _).trans (by simp))
    rw [hp0]
    exact rootOfUnity_isRoot_X_pow_sub_one (by omega) j
  obtain ⟨χ, hχ_an, hχ_0, hχ_sol, hχ_inj, -⟩ :=
    exists_global_analytic_root_curves_Icc hd zero_le_one hϕ_an hL (rootOfUnity_injective d) hroot0
  -- Uniform lower bound `m > 0` on `‖∂H/∂x(t, χ j t)‖` and upper bound `M ≥ 1` on
  -- `taylorTailBound`.
  have hne_Icc : (Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hderiv_min : ∀ j : Fin d,
      ∃ m_j > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
        m_j ≤ ‖(polyOfCoeffs d (ϕ t)).derivative.eval (χ j t)‖ := by
    intro j
    have hcont : ContinuousOn (fun t : ℝ ↦ ‖(polyOfCoeffs d (ϕ t)).derivative.eval (χ j t)‖)
        (Icc 0 1) := by
      have h1 : ContinuousOn (fun t : ℝ ↦ ∑ i : Fin (d + 1),
          ϕ t i * (i : ℂ) * (χ j t) ^ ((i : ℕ) - 1)) (Icc 0 1) :=
        continuousOn_finsetSum _ fun i _ ↦
          (((continuous_apply i).comp_continuousOn hϕ_an.continuousOn).mul continuousOn_const).mul
            ((hχ_an j).continuousOn.pow ((i : ℕ) - 1))
      exact continuous_norm.comp_continuousOn (h1.congr fun t _ ↦
        eval_derivative_polyOfCoeffs d (ϕ t) (χ j t))
    obtain ⟨t_min, ht_min, _, _, _, _, hbounds, _⟩ :=
      extreme_value_theorem_on_proper hne_Icc isClosed_Icc (Metric.isBounded_Icc 0 1) hcont
    have hnd := (notMem_sigmaSet_all_roots_nonDegenerate hd (hL t_min ht_min)).2
      (χ j t_min) (hχ_sol t_min ht_min j)
    have hpos : 0 < ‖(polyOfCoeffs d (ϕ t_min)).derivative.eval (χ j t_min)‖ :=
      norm_pos_iff.mpr (isNonDegenerateRoot_iff.mp hnd).2
    exact ⟨‖(polyOfCoeffs d (ϕ t_min)).derivative.eval (χ j t_min)‖, hpos,
      fun t ht ↦ (hbounds t ht).1⟩
  choose m_fn hm_pos hm_le using hderiv_min
  have htail_max : ∀ j : Fin d,
      ∃ M_j : ℝ, 1 ≤ M_j ∧ ∀ t ∈ Icc (0 : ℝ) 1, taylorTailBound d (ϕ t) (χ j t) ≤ M_j := by
    intro j
    have hcont : ContinuousOn (fun t : ℝ ↦ taylorTailBound d (ϕ t) (χ j t)) (Icc 0 1) :=
      continuousOn_taylorTailBound_comp d hϕ_an.continuousOn (hχ_an j).continuousOn
    obtain ⟨_, _, t_max, ht_max, _, _, hbounds, _⟩ :=
      extreme_value_theorem_on_proper hne_Icc isClosed_Icc (Metric.isBounded_Icc 0 1) hcont
    exact ⟨taylorTailBound d (ϕ t_max) (χ j t_max), one_le_taylorTailBound _ _ _,
      fun t ht ↦ (hbounds t ht).2⟩
  choose M_fn hM_ge1 hM_le using htail_max
  have hfin_ne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
  let m : ℝ := Finset.univ.inf' hfin_ne m_fn
  have hm : 0 < m := (Finset.lt_inf'_iff hfin_ne).mpr fun j _ ↦ hm_pos j
  let M : ℝ := Finset.univ.sup' hfin_ne M_fn
  have hM : 1 ≤ M := (hM_ge1 ⟨0, hd⟩).trans (Finset.le_sup' M_fn (Finset.mem_univ ⟨0, hd⟩))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let ρ : ℝ := min 1 (m / (4 * M))
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (by positivity)
  -- Uniform continuity of each root curve `χ j` on compact `[0, 1]`.
  have huc : ∀ j : Fin d, ∃ δ > (0 : ℝ),
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist s t < δ → ‖χ j s - χ j t‖ ≤ ρ / 2 := by
    intro j
    have huni := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
      (hχ_an j).continuousOn
    rw [Metric.uniformContinuousOn_iff] at huni
    obtain ⟨δ, hδ, hδ_prop⟩ := huni (ρ / 2) (by linarith)
    exact ⟨δ, hδ, fun s hs t ht hdist ↦ by
      have := hδ_prop s hs t ht hdist
      rw [Complex.dist_eq] at this
      exact this.le⟩
  choose δ_fn hδ_pos hδ_prop using huc
  let δ : ℝ := Finset.univ.inf' hfin_ne δ_fn
  have hδ : 0 < δ := (Finset.lt_inf'_iff hfin_ne).mpr fun j _ ↦ hδ_pos j
  obtain ⟨N₀, hN₀_gt⟩ := exists_nat_gt (max 1 (1 / δ))
  have hN₀_ge1 : 1 ≤ N₀ := by
    have : (1 : ℝ) < (N₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN₀_gt
    exact_mod_cast this.le
  have hinv_N₀ : 1 / (N₀ : ℝ) < δ := by
    have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hgt : 1 / δ < (N₀ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN₀_gt
    rw [div_lt_iff₀ hN₀_pos]
    rw [div_lt_iff₀ hδ] at hgt
    linarith
  have hp1 : polyOfCoeffs d (ϕ 1) = f := by
    dsimp [ϕ]
    rw [linearHomotopyCoeffs_one]
    exact polyOfCoeffs_coeffsOfPoly hdeg.le
  have hroots1 : ∀ j : Fin d, f.IsRoot (χ j 1) := fun j ↦ by
    rw [← hp1]
    exact hχ_sol 1 (right_mem_Icc.mpr zero_le_one) j
  have hrange1 : {ζ : ℂ | f.IsRoot ζ} = Set.range (fun j : Fin d ↦ χ j 1) :=
    (roots_eq_range_of_injective hd hdeg (hχ_inj 1 (right_mem_Icc.mpr zero_le_one)) hroots1).1
  refine ⟨χ, N₀, hN₀_ge1, hχ_an, hχ_0, fun t ht j ↦ ?_,
    hχ_inj 1 (right_mem_Icc.mpr zero_le_one), hrange1, fun N hN j ↦ ?_⟩
  · rw [mem_incidenceVariety_iff]
    exact hχ_sol t ht j
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hinv_N : 1 / (N : ℝ) < δ := by
      have hle : 1 / (N : ℝ) ≤ 1 / (N₀ : ℝ) :=
        one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hN)
      exact hle.trans_lt hinv_N₀
    have hm_j : ∀ t ∈ Icc (0 : ℝ) 1, m ≤ ‖(polyOfCoeffs d (ϕ t)).derivative.eval (χ j t)‖ :=
      fun t ht ↦ (Finset.inf'_le m_fn (Finset.mem_univ j)).trans (hm_le j t ht)
    have hM_j : ∀ t ∈ Icc (0 : ℝ) 1, taylorTailBound d (ϕ t) (χ j t) ≤ M :=
      fun t ht ↦ (hM_le j t ht).trans (Finset.le_sup' M_fn (Finset.mem_univ j))
    -- Track the invariant `‖z_n^(j) - χ j (n / N)‖ ≤ ρ / 2` for all `n ≤ N`.
    have htrack : ∀ n : ℕ, n ≤ N →
        ‖homotopyNewtonIter d f N j n - χ j ((n : ℝ) / (N : ℝ))‖ ≤ ρ / 2 := by
      intro n
      induction n with
      | zero =>
          intro _
          simp only [homotopyNewtonIter_zero, Nat.cast_zero, zero_div, hχ_0 j, sub_self, norm_zero]
          linarith
      | succ n ih =>
          intro hn1
          have hn_le : n ≤ N := Nat.le_of_succ_le hn1
          have hprev := ih hn_le
          let t₀ : ℝ := (n : ℝ) / (N : ℝ)
          let t₁ : ℝ := ((n + 1 : ℕ) : ℝ) / (N : ℝ)
          have ht₀_Icc : t₀ ∈ Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one hN_pos).mpr (Nat.cast_le.mpr hn_le)⟩
          have ht₁_Icc : t₁ ∈ Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one hN_pos).mpr (Nat.cast_le.mpr hn1)⟩
          have hdist_t : dist t₀ t₁ < δ := by
            rw [Real.dist_eq]
            have hsub : t₀ - t₁ = -(1 / (N : ℝ)) := by
              dsimp [t₀, t₁]
              push_cast
              field_simp [hN_pos.ne']
              ring
            rw [hsub, abs_neg, abs_of_pos (by positivity)]
            exact hinv_N
          have hshift : ‖χ j t₀ - χ j t₁‖ ≤ ρ / 2 :=
            hδ_prop j t₀ ht₀_Icc t₁ ht₁_Icc
              (lt_of_lt_of_le hdist_t (Finset.inf'_le δ_fn (Finset.mem_univ j)))
          have htri : ‖homotopyNewtonIter d f N j n - χ j t₁‖ ≤ ρ := by
            calc
              ‖homotopyNewtonIter d f N j n - χ j t₁‖
                = ‖(homotopyNewtonIter d f N j n - χ j t₀) + (χ j t₀ - χ j t₁)‖ := by ring_nf
              _ ≤ ‖homotopyNewtonIter d f N j n - χ j t₀‖ + ‖χ j t₀ - χ j t₁‖ :=
                  norm_add_le _ _
              _ ≤ ρ / 2 + ρ / 2 := add_le_add hprev hshift
              _ = ρ := by ring
          have hquad := (newtonStep_quadratic_bound hd (hχ_sol t₁ ht₁_Icc j) hm hM
            (hm_j t₁ ht₁_Icc) (hM_j t₁ ht₁_Icc) htri).2
          rw [homotopyNewtonIter_succ, homotopyNewtonStep_eq_newtonStep, linearHomotopyPoly_def]
          calc
            ‖newtonStep (polyOfCoeffs d (ϕ t₁)) (homotopyNewtonIter d f N j n) - χ j t₁‖
              ≤ (1 / (2 * ρ)) * ‖homotopyNewtonIter d f N j n - χ j t₁‖ ^ 2 := hquad
            _ ≤ (1 / (2 * ρ)) * ρ ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) htri 2) (by positivity)
            _ = ρ / 2 := by field_simp [hρ_pos.ne']
    refine ⟨fun n hn ↦ ?_, ?_⟩
    · let t₀ : ℝ := (n : ℝ) / (N : ℝ)
      let t₁ : ℝ := ((n + 1 : ℕ) : ℝ) / (N : ℝ)
      have ht₀_Icc : t₀ ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN_pos).mpr (Nat.cast_le.mpr hn.le)⟩
      have ht₁_Icc : t₁ ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN_pos).mpr (Nat.cast_le.mpr (Nat.succ_le_of_lt hn))⟩
      have hdist_t : dist t₀ t₁ < δ := by
        rw [Real.dist_eq]
        have hsub : t₀ - t₁ = -(1 / (N : ℝ)) := by
          dsimp [t₀, t₁]
          push_cast
          field_simp [hN_pos.ne']
          ring
        rw [hsub, abs_neg, abs_of_pos (by positivity)]
        exact hinv_N
      have hshift : ‖χ j t₀ - χ j t₁‖ ≤ ρ / 2 :=
        hδ_prop j t₀ ht₀_Icc t₁ ht₁_Icc
          (lt_of_lt_of_le hdist_t (Finset.inf'_le δ_fn (Finset.mem_univ j)))
      have htri : ‖homotopyNewtonIter d f N j n - χ j t₁‖ ≤ ρ := by
        calc
          ‖homotopyNewtonIter d f N j n - χ j t₁‖
            = ‖(homotopyNewtonIter d f N j n - χ j t₀) + (χ j t₀ - χ j t₁)‖ := by ring_nf
          _ ≤ ‖homotopyNewtonIter d f N j n - χ j t₀‖ + ‖χ j t₀ - χ j t₁‖ :=
              norm_add_le _ _
          _ ≤ ρ / 2 + ρ / 2 := add_le_add (htrack n hn.le) hshift
          _ = ρ := by ring
      rw [linearHomotopyDeriv_def, linearHomotopyPoly_def]
      exact (newtonStep_quadratic_bound hd (hχ_sol t₁ ht₁_Icc j) hm hM
        (hm_j t₁ ht₁_Icc) (hM_j t₁ ht₁_Icc) htri).1
    · have hN_div : (N : ℝ) / (N : ℝ) = 1 := div_self hN_pos.ne'
      have hlast : ‖homotopyNewtonIter d f N j N - χ j 1‖ ≤ ρ := by
        have h1 := htrack N le_rfl
        rw [hN_div] at h1
        linarith
      have hsmale :=
        isSmaleApproxRoot_of_quadratic_ball hd (hχ_sol 1 (right_mem_Icc.mpr zero_le_one) j)
          hm hM (hm_j 1 (right_mem_Icc.mpr zero_le_one)) (hM_j 1 (right_mem_Icc.mpr zero_le_one))
          hlast
      rwa [hp1] at hsmale

end SmaleConvergence

/-! ### Concrete Non-Degenerate and Degenerate Domain Witnesses -/

section ConcreteWitnesses

/-- Non-vacuity witness for the straight-line homotopy convergence theorem: `f(x) = x^2 - 4` has
degree `2` and its linear homotopy `H(t, x) = x^2 - (1 + 3 t)` avoids `Σ_2` on all of `[0, 1]`,
so `homotopyNewtonIter_wellDefined_and_smaleApproxRoot` applies directly to `f`. -/
theorem example_X_sq_sub_four_line_avoids_sigmaSet :
    let f : ℂ[X] := X ^ 2 - C 4
    f.natDegree = 2 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, linearHomotopyCoeffs 2 f t ∉ sigmaSet 2 := by
  let f : ℂ[X] := X ^ 2 - C 4
  have hdeg : f.natDegree = 2 := by
    have hlt : (C (4 : ℂ)).natDegree < (X ^ 2 : ℂ[X]).natDegree := by simp
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  refine ⟨hdeg, fun t ht hmem ↦ ?_⟩
  rw [mem_sigmaSet_iff_leading_zero_or_degenerate (by omega)] at hmem
  have hpoly : polyOfCoeffs 2 (linearHomotopyCoeffs 2 f t) = X ^ 2 - C (1 + 3 * (t : ℂ)) := by
    rw [← linearHomotopyPoly_def, linearHomotopyPoly_eq hdeg.le]
    dsimp [f]
    simp only [map_sub, map_add, map_mul, map_one, map_ofNat]
    ring
  have hlast : linearHomotopyCoeffs 2 f t (Fin.last 2) = 1 := by
    have hc := congrArg (fun p : ℂ[X] ↦ p.coeff 2) hpoly
    rw [coeff_polyOfCoeffs, dite_eq_left le_rfl, coeff_sub, coeff_X_pow, ite_eq_left rfl,
      coeff_C, ite_eq_right (by norm_num : (2 : ℕ) ≠ 0), sub_zero] at hc
    exact hc
  rcases hmem with h0 | ⟨ζ, hdeg_root⟩
  · exact one_ne_zero (hlast.symm.trans h0)
  · have hp_ne : polyOfCoeffs 2 (linearHomotopyCoeffs 2 f t) ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun p : ℂ[X] ↦ p.coeff 2) h0
      rw [coeff_polyOfCoeffs, dite_eq_left le_rfl] at hc
      exact one_ne_zero (hlast.symm.trans (by simpa using hc))
    rw [isDegenerateRoot_iff hp_ne, hpoly] at hdeg_root
    have hderiv : (X ^ 2 - C (1 + 3 * (t : ℂ))).derivative = 2 * X := by
      rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero]
      simp [map_ofNat]
    rw [hderiv, eval_mul, eval_ofNat, eval_X, mul_eq_zero] at hdeg_root
    have hζ0 : ζ = 0 := hdeg_root.2.resolve_left (by norm_num)
    subst hζ0
    have hval := hdeg_root.1
    simp only [eval_sub, eval_pow, eval_X, eval_C, zero_pow (by norm_num : 2 ≠ 0), zero_sub,
      neg_eq_zero] at hval
    have hre := congrArg Complex.re hval
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
      Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.zero_re] at hre
    linarith [ht.1]

/-- Degenerate witness on `Σ_2`: `f(x) = (x - 1)^2` has degree `2`, lies in `Σ_2`, and has
root multiplicity `2` at `1`. -/
theorem example_X_sub_one_sq_mem_sigmaSet :
    let f : ℂ[X] := (X - 1) ^ 2
    f.natDegree = 2 ∧
      coeffsOfPoly 2 f ∈ sigmaSet 2 ∧
      IsDegenerateRoot f 1 ∧
      f.rootMultiplicity 1 = 2 := by
  let f : ℂ[X] := (X - 1) ^ 2
  have hdeg : f.natDegree = 2 := by
    dsimp [f]
    rw [natDegree_pow, show (X - 1 : ℂ[X]) = X - C 1 by simp, natDegree_X_sub_C]
  have hmult : f.rootMultiplicity 1 = 2 := by
    dsimp [f]
    rw [show (X - 1 : ℂ[X]) = X - C 1 by simp, rootMultiplicity_X_sub_C_pow]
  have hroot : f.IsRoot 1 := by simp [f, IsRoot.def]
  have hdeg_root : IsDegenerateRoot f 1 := by
    rw [isDegenerateRoot_def]
    exact ⟨hroot, by rw [hmult]⟩
  have hmem : coeffsOfPoly 2 f ∈ sigmaSet 2 := by
    rw [mem_sigmaSet_iff_leading_zero_or_degenerate (by omega)]
    exact Or.inr ⟨1, by rwa [polyOfCoeffs_coeffsOfPoly hdeg.le]⟩
  exact ⟨hdeg, hmem, hdeg_root, hmult⟩

end ConcreteWitnesses

end Papers.arxiv_2406_12198
