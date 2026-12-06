module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai Ivan, "Dynamical behaviors of the
   special fractional-order Chen-Lee system", arXiv:2408.08140,
   https://arxiv.org/abs/2408.08140v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08140.Preliminaries

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# The Special Fractional-Order Chen–Lee System

Formalizes Section 3 ("The special fractional-order Chen-Lee system", lines 159–302 of
`Mihai_Ivan-special_fract_Chen-Lee_system-aug_2024.tex`) for Mihai
Ivan, *"Dynamical behaviors of the special fractional-order Chen-Lee system"*, `arXiv:2408.08140`:

1. **Vector fields**: defines the classical and fractional Chen–Lee vector field `chenLeeVec`
   and its specialization `specialChenLeeVec` at $b = 0$.
2. **Matrix representations**: formalizes the printed matrices `specialChenLeeMatA` and
   `specialChenLeeMatB`, records a counterexample `specialChenLeeVec_ne_paper_matrix_form` to the
   printed matrix identity, and establishes the exact bilinear-plus-linear decomposition
   `specialChenLeeVec_eq_matrix_form` using `specialChenLeeMatA3` and `specialChenLeeMatB0`.
3. **Local existence and uniqueness**: defines the closed coordinate box `closedBox3`, proves
   uniform boundedness and Lipschitz continuity of `specialChenLeeVec` on `closedBox3`, and
   proves local existence and uniqueness of classical differentiable Caputo solutions (and
   Caputo–Volterra solutions) in `exists_unique_specialChenLee_sol`.
4. **Equilibrium family and Matignon instability**: characterizes the equilibrium family
   $E_2 = \{e_2^m = (0, m, 0) \mid m \in \mathbb{R}\}$ for $ac \ne 0$
   (`isEquilibriumPoint_specialChenLeeVec_iff`), computes the Jacobian matrix
   (`jacobianMatrix_specialChenLeeVec_eq`) and its characteristic polynomial at $e_2^m$
   (`charpoly_specialChenLeeJacobian_equilibrium`), proves Matignon instability for all $q > 0$
   (`specialChenLee_equilibrium_unstable`) and non-asymptotic-stability for all $q \in (0, 1)$
   (`not_isCaputoLocallyAsymptoticallyStable_specialChenLeeEquilibrium`), and records a
   weighted-Lyapunov witness showing that $e_2^0$ is trajectory-level Lyapunov stable at
   $a = -1, c = 1$ (`isCaputoLyapunovStable_specialChenLee_neg_one_one_zero`).

## Main declarations

- `Papers.arxiv_2408_08140.chenLeeVec`,
  `Papers.arxiv_2408_08140.specialChenLeeVec`: Chen–Lee and special Chen–Lee vector fields on
  $\mathbb{R}^3$.
- `Papers.arxiv_2408_08140.specialChenLeeMatA`,
  `Papers.arxiv_2408_08140.specialChenLeeMatB`,
  `Papers.arxiv_2408_08140.specialChenLeeVec_ne_paper_matrix_form`,
  `Papers.arxiv_2408_08140.specialChenLeeMatA3`,
  `Papers.arxiv_2408_08140.specialChenLeeMatB0`,
  `Papers.arxiv_2408_08140.specialChenLeeVec_eq_matrix_form`: matrix representations of the
  special Chen–Lee vector field.
- `Papers.arxiv_2408_08140.closedBox3`,
  `Papers.arxiv_2408_08140.exists_bound_specialChenLeeVec_on_closedBox3`,
  `Papers.arxiv_2408_08140.exists_lipschitz_specialChenLeeVec_on_closedBox3`,
  `Papers.arxiv_2408_08140.exists_unique_specialChenLee_sol`: local existence and uniqueness of
  classical Caputo and Caputo–Volterra solutions to the initial value problem on $[0, T]$.
- `Papers.arxiv_2408_08140.specialChenLeeEquilibrium`,
  `Papers.arxiv_2408_08140.isEquilibriumPoint_specialChenLeeVec_iff`,
  `Papers.arxiv_2408_08140.specialChenLeeJacobian`,
  `Papers.arxiv_2408_08140.jacobianMatrix_specialChenLeeVec_eq`,
  `Papers.arxiv_2408_08140.charpoly_specialChenLeeJacobian_equilibrium`,
  `Papers.arxiv_2408_08140.specialChenLee_equilibrium_unstable`,
  `Papers.arxiv_2408_08140.not_isCaputoLocallyAsymptoticallyStable_specialChenLeeEquilibrium`,
  `Papers.arxiv_2408_08140.isCaputoLyapunovStable_specialChenLee_neg_one_one_zero`: equilibrium
  classification, Jacobian spectrum, Matignon instability, and trajectory-level stability notes
  at $e_2^m$.

## Source correspondence

* `Mihai_Ivan-special_fract_Chen-Lee_system-aug_2024.tex`
  (Section 3):
  - Equations `(1)`, `(11)`, `(12)`, `(14)`: `Papers.arxiv_2408_08140.chenLeeVec`,
    `Papers.arxiv_2408_08140.specialChenLeeVec`.
  - Equation `(13)`: `Papers.arxiv_2408_08140.specialChenLeeMatA`,
    `Papers.arxiv_2408_08140.specialChenLeeMatB`,
    `Papers.arxiv_2408_08140.specialChenLeeVec_ne_paper_matrix_form`,
    `Papers.arxiv_2408_08140.specialChenLeeMatA3`,
    `Papers.arxiv_2408_08140.specialChenLeeMatB0`,
    `Papers.arxiv_2408_08140.specialChenLeeVec_eq_matrix_form`.
  - Theorem 2: `Papers.arxiv_2408_08140.closedBox3`,
    `Papers.arxiv_2408_08140.exists_bound_specialChenLeeVec_on_closedBox3`,
    `Papers.arxiv_2408_08140.exists_lipschitz_specialChenLeeVec_on_closedBox3`,
    `Papers.arxiv_2408_08140.exists_unique_specialChenLee_sol`.
  - Proposition 2: `Papers.arxiv_2408_08140.specialChenLeeEquilibrium`,
    `Papers.arxiv_2408_08140.specialChenLeeEquilibrium_isEquilibriumPoint`,
    `Papers.arxiv_2408_08140.isEquilibriumPoint_specialChenLeeVec_iff`.
  - Proposition 3: `Papers.arxiv_2408_08140.specialChenLeeJacobian`,
    `Papers.arxiv_2408_08140.jacobianMatrix_specialChenLeeVec_eq`,
    `Papers.arxiv_2408_08140.charpoly_specialChenLeeJacobian_equilibrium`,
    `Papers.arxiv_2408_08140.specialChenLee_equilibrium_unstable`,
    `Papers.arxiv_2408_08140.not_isCaputoLocallyAsymptoticallyStable_specialChenLeeEquilibrium`.

## Formalization Notes

* Equation `(13)` in `arXiv:2408.08140v1` writes the vector field of `(12)` as
  $x^1(t) A x(t) + B x(t)$ with $A = \mathrm{antidiag}_{2,3}(1, 1/3)$ and
  $B = \begin{pmatrix} a & 0 & 0 \\ 1 & 0 & 0 \\ 0 & 0 & -c \end{pmatrix}$. Expanding this
  expression yields $(a x^1, x^1 x^3 + x^1, \frac{1}{3} x^1 x^2 - c x^3)^T$, which omits
  $-x^2 x^3$ from the first component and introduces an extraneous $+x^1$ in the second component.
  Disproved at $a = c = 1$, $x = (1, 1, 1)$ in `specialChenLeeVec_ne_paper_matrix_form` and
  repaired in `specialChenLeeVec_eq_matrix_form`.
* In Proposition 3, the Jacobian $J(e_2^m)$ has eigenvalue $\lambda_1 = 0$, so every $e_2^m$ is
  Matignon-unstable (`specialChenLee_equilibrium_unstable`) and never locally asymptotically stable
  (`not_isCaputoLocallyAsymptoticallyStable_specialChenLeeEquilibrium`). However, because
  $\lambda_1 = 0$ is non-hyperbolic, it does not entail nonlinear Lyapunov instability in general:
  at $a = -1, c = 1, m = 0$, $e_2^0$ is trajectory-level Lyapunov stable
  (`isCaputoLyapunovStable_specialChenLee_neg_one_one_zero`).
-/

public section

open Filter Set
open scoped NNReal Topology

namespace Papers.arxiv_2408_08140

/-! ### 1. Chen–Lee and Special Chen–Lee Vector Fields -/

section VectorFields

/-- Vector field of the classical and fractional-order Chen–Lee system on $\mathbb{R}^3$
with parameters $(a, b, c) \in \mathbb{R}^3$:
$f(x^1, x^2, x^3) = (-x^2 x^3 + a x^1,\, x^1 x^3 - b x^2,\, \frac{1}{3} x^1 x^2 - c x^3)$. -/
@[expose] noncomputable def chenLeeVec (a b c : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-x 1 * x 2 + a * x 0, x 0 * x 2 - b * x 1, (1 / 3) * x 0 * x 1 - c * x 2]

/-- Vector field of the special fractional-order Chen–Lee system ($b = 0$) on $\mathbb{R}^3$
with parameters $(a, c) \in \mathbb{R}^2$:
$f(x^1, x^2, x^3) = (-x^2 x^3 + a x^1,\, x^1 x^3,\, \frac{1}{3} x^1 x^2 - c x^3)$. -/
@[expose] noncomputable def specialChenLeeVec (a c : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-x 1 * x 2 + a * x 0, x 0 * x 2, (1 / 3) * x 0 * x 1 - c * x 2]

/-- First component of `chenLeeVec`. -/
@[simp, grind =] theorem chenLeeVec_zero (a b c : ℝ) (x : Fin 3 → ℝ) :
    chenLeeVec a b c x 0 = -x 1 * x 2 + a * x 0 := rfl

/-- Second component of `chenLeeVec`. -/
@[simp, grind =] theorem chenLeeVec_one (a b c : ℝ) (x : Fin 3 → ℝ) :
    chenLeeVec a b c x 1 = x 0 * x 2 - b * x 1 := rfl

/-- Third component of `chenLeeVec`. -/
@[simp, grind =] theorem chenLeeVec_two (a b c : ℝ) (x : Fin 3 → ℝ) :
    chenLeeVec a b c x 2 = (1 / 3) * x 0 * x 1 - c * x 2 := rfl

/-- First component of `specialChenLeeVec`. -/
@[simp, grind =] theorem specialChenLeeVec_zero (a c : ℝ) (x : Fin 3 → ℝ) :
    specialChenLeeVec a c x 0 = -x 1 * x 2 + a * x 0 := rfl

/-- Second component of `specialChenLeeVec`. -/
@[simp, grind =] theorem specialChenLeeVec_one (a c : ℝ) (x : Fin 3 → ℝ) :
    specialChenLeeVec a c x 1 = x 0 * x 2 := rfl

/-- Third component of `specialChenLeeVec`. -/
@[simp, grind =] theorem specialChenLeeVec_two (a c : ℝ) (x : Fin 3 → ℝ) :
    specialChenLeeVec a c x 2 = (1 / 3) * x 0 * x 1 - c * x 2 := rfl

/-- Specialization of the Chen–Lee vector field at $b = 0$ to `specialChenLeeVec`. -/
@[simp, grind =] theorem specialChenLeeVec_eq_chenLeeVec (a c : ℝ) (x : Fin 3 → ℝ) :
    specialChenLeeVec a c x = chenLeeVec a 0 c x := by
  ext i
  rcases i with ⟨_ | _ | _ | _, hi⟩
  · simp
  · simp
  · simp
  · omega

end VectorFields

/-! ### 2. Matrix Representations of the Special Chen–Lee System -/

section MatrixRepresentation

/-- Quadratic matrix $A$ in the bilinear representation of the special Chen–Lee system,
having entries $A_{1,2} = 1$, $A_{2,1} = 1/3$, and $0$ elsewhere (0-indexed). -/
noncomputable def specialChenLeeMatA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 1, 2 => 1
    | 2, 1 => 1 / 3
    | _, _ => 0

/-- Linear matrix $B(a, c)$ printed in the matrix representation of the special Chen–Lee
system, having entries $(0,0) \mapsto a$, $(1,0) \mapsto 1$, $(2,2) \mapsto -c$, and $0$
elsewhere. -/
def specialChenLeeMatB (a c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => a
    | 1, 0 => 1
    | 2, 2 => -c
    | _, _ => 0

/-- Counterexample showing that $x^1 A x + B x$ with the printed matrices $A$ and $B$ does not
reproduce `specialChenLeeVec a c x` (evaluated at $a = c = 1$ and $x = (1, 1, 1)$). -/
theorem specialChenLeeVec_ne_paper_matrix_form :
    ![(1 : ℝ), 1, 1] 0 • specialChenLeeMatA.mulVec ![1, 1, 1] +
      (specialChenLeeMatB 1 1).mulVec ![1, 1, 1] ≠ specialChenLeeVec 1 1 ![1, 1, 1] := by
  intro h
  have h0 := congrFun h 0
  set v : Fin 3 → ℝ := ![1, 1, 1]
  have hv0 : v 0 = 1 := rfl
  have hv1 : v 1 = 1 := rfl
  have hv2 : v 2 = 1 := rfl
  simp [specialChenLeeMatA, specialChenLeeMatB, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, hv0, hv1, hv2] at h0

/-- Complementary quadratic matrix $A_3$ with entry $(0, 1) \mapsto -1$ and $0$ elsewhere,
supplying the $-x^2 x^3$ term in the first component of `specialChenLeeVec`. -/
def specialChenLeeMatA3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 1 => -1
    | _, _ => 0

/-- Corrected diagonal linear matrix $B_0(a, c) = \mathrm{diag}(a, 0, -c)$. -/
def specialChenLeeMatB0 (a c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![a, 0, -c]

/-- Exact bilinear-plus-linear matrix decomposition of the special Chen–Lee vector field:
$f(x) = x^1 A x + x^3 A_3 x + B_0(a, c) x$. -/
theorem specialChenLeeVec_eq_matrix_form (a c : ℝ) (x : Fin 3 → ℝ) :
    specialChenLeeVec a c x =
      x 0 • specialChenLeeMatA.mulVec x + x 2 • specialChenLeeMatA3.mulVec x +
        (specialChenLeeMatB0 a c).mulVec x := by
  ext i
  rcases i with ⟨_ | _ | _ | _, hi⟩
  · simp [specialChenLeeMatA, specialChenLeeMatA3, specialChenLeeMatB0, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three]
    ring
  · simp [specialChenLeeMatA, specialChenLeeMatA3, specialChenLeeMatB0, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three]
  · simp [specialChenLeeMatA, specialChenLeeMatA3, specialChenLeeMatB0, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three]
    ring
  · omega

end MatrixRepresentation

/-! ### 3. Closed Coordinate Box and Local Existence and Uniqueness -/

section ExistenceUniqueness

/-- Closed coordinate box $D(x_0, \delta) = \{x \in \mathbb{R}^3 \mid \forall i,\ |x^i - x_0^i|
\le \delta\}$. -/
def closedBox3 (x₀ : Fin 3 → ℝ) (δ : ℝ) : Set (Fin 3 → ℝ) :=
  {x | ∀ i : Fin 3, |x i - x₀ i| ≤ δ}

/-- The closed coordinate box $D(x_0, \delta)$ is closed in $\mathbb{R}^3$. -/
theorem isClosed_closedBox3 (x₀ : Fin 3 → ℝ) (δ : ℝ) : IsClosed (closedBox3 x₀ δ) := by
  have heq : closedBox3 x₀ δ = ⋂ i : Fin 3, {x : Fin 3 → ℝ | |x i - x₀ i| ≤ δ} := by
    ext x
    simp [closedBox3]
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
  exact ((continuous_apply i).sub continuous_const).abs

/-- The closed ball $\overline{B}(x_0, \delta)$ in the sup norm on $\mathbb{R}^3$ is contained
in the closed coordinate box $D(x_0, \delta)$. -/
theorem closedBall_subset_closedBox3 (x₀ : Fin 3 → ℝ) (δ : ℝ) :
    Metric.closedBall x₀ δ ⊆ closedBox3 x₀ δ := by
  intro x hx i
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (x - x₀) i).trans hx

private lemma abs_coord_le_norm_add_of_mem_closedBox3 {x₀ x : Fin 3 → ℝ} {δ : ℝ}
    (hx : x ∈ closedBox3 x₀ δ) (i : Fin 3) :
    |x i| ≤ ‖x₀‖ + δ := by
  have h1 : |x i - x₀ i| ≤ δ := hx i
  have h2 : |x₀ i| ≤ ‖x₀‖ := Real.norm_eq_abs _ ▸ norm_le_pi_norm x₀ i
  calc |x i| = |(x i - x₀ i) + x₀ i| := by ring_nf
    _ ≤ |x i - x₀ i| + |x₀ i| := abs_add_le _ _
    _ ≤ δ + ‖x₀‖ := add_le_add h1 h2
    _ = ‖x₀‖ + δ := add_comm _ _

/-- On any closed coordinate box $D(x_0, \delta)$ with $\delta \ge 0$, the special Chen–Lee
vector field is uniformly bounded by a strictly positive constant $M > 0$. -/
theorem exists_bound_specialChenLeeVec_on_closedBox3 (a c : ℝ) (x₀ : Fin 3 → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    ∃ M > 0, ∀ x ∈ closedBox3 x₀ δ, ‖specialChenLeeVec a c x‖ ≤ M := by
  let R := ‖x₀‖ + δ
  have hR : 0 ≤ R := add_nonneg (norm_nonneg x₀) hδ
  refine ⟨R ^ 2 + (|a| + |c|) * R + 1, by positivity, fun x hx ↦ ?_⟩
  have h0 : |x 0| ≤ R := abs_coord_le_norm_add_of_mem_closedBox3 hx 0
  have h1 : |x 1| ≤ R := abs_coord_le_norm_add_of_mem_closedBox3 hx 1
  have h2 : |x 2| ≤ R := abs_coord_le_norm_add_of_mem_closedBox3 hx 2
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  rcases i with ⟨_ | _ | _ | _, hi⟩
  · change |-x 1 * x 2 + a * x 0| ≤ R ^ 2 + (|a| + |c|) * R + 1
    calc |-x 1 * x 2 + a * x 0| ≤ |-x 1 * x 2| + |a * x 0| := abs_add_le _ _
      _ = |x 1| * |x 2| + |a| * |x 0| := by simp [abs_mul]
      _ ≤ R * R + |a| * R := by gcongr
      _ ≤ R ^ 2 + (|a| + |c|) * R + 1 := by
          have : 0 ≤ |c| * R := mul_nonneg (abs_nonneg c) hR
          nlinarith
  · change |x 0 * x 2| ≤ R ^ 2 + (|a| + |c|) * R + 1
    calc |x 0 * x 2| = |x 0| * |x 2| := abs_mul _ _
      _ ≤ R * R := by gcongr
      _ ≤ R ^ 2 + (|a| + |c|) * R + 1 := by
          have : 0 ≤ (|a| + |c|) * R := mul_nonneg (by positivity) hR
          nlinarith
  · change |(1 / 3) * x 0 * x 1 - c * x 2| ≤ R ^ 2 + (|a| + |c|) * R + 1
    have hthird : |(1 / 3 : ℝ)| = 1 / 3 := abs_of_pos (by norm_num)
    calc |(1 / 3) * x 0 * x 1 - c * x 2|
        ≤ |(1 / 3) * x 0 * x 1| + |c * x 2| := abs_sub _ _
      _ = (1 / 3) * |x 0| * |x 1| + |c| * |x 2| := by
          rw [abs_mul, abs_mul, abs_mul, hthird]
      _ ≤ (1 / 3) * R * R + |c| * R := by gcongr
      _ ≤ R ^ 2 + (|a| + |c|) * R + 1 := by
          have : 0 ≤ |a| * R := mul_nonneg (abs_nonneg a) hR
          have : 0 ≤ R ^ 2 := sq_nonneg R
          nlinarith
  · omega

/-- On any closed coordinate box $D(x_0, \delta)$ with $\delta \ge 0$, the special Chen–Lee
vector field satisfies a global Lipschitz condition with some constant $L \ge 0$. -/
theorem exists_lipschitz_specialChenLeeVec_on_closedBox3 (a c : ℝ) (x₀ : Fin 3 → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    ∃ L ≥ 0, ∀ u ∈ closedBox3 x₀ δ, ∀ v ∈ closedBox3 x₀ δ,
      ‖specialChenLeeVec a c u - specialChenLeeVec a c v‖ ≤ L * ‖u - v‖ := by
  let R := ‖x₀‖ + δ
  have hR : 0 ≤ R := add_nonneg (norm_nonneg x₀) hδ
  refine ⟨2 * R + |a| + |c|, by positivity, fun u hu v hv ↦ ?_⟩
  have hu0 : |u 0| ≤ R := abs_coord_le_norm_add_of_mem_closedBox3 hu 0
  have hu1 : |u 1| ≤ R := abs_coord_le_norm_add_of_mem_closedBox3 hu 1
  have hu2 : |u 2| ≤ R := abs_coord_le_norm_add_of_mem_closedBox3 hu 2
  have hv0 : |v 0| ≤ R := abs_coord_le_norm_add_of_mem_closedBox3 hv 0
  have hv1 : |v 1| ≤ R := abs_coord_le_norm_add_of_mem_closedBox3 hv 1
  have hd0 : |u 0 - v 0| ≤ ‖u - v‖ := Real.norm_eq_abs _ ▸ norm_le_pi_norm (u - v) 0
  have hd1 : |u 1 - v 1| ≤ ‖u - v‖ := Real.norm_eq_abs _ ▸ norm_le_pi_norm (u - v) 1
  have hd2 : |u 2 - v 2| ≤ ‖u - v‖ := Real.norm_eq_abs _ ▸ norm_le_pi_norm (u - v) 2
  have hnorm : 0 ≤ ‖u - v‖ := norm_nonneg _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  rcases i with ⟨_ | _ | _ | _, hi⟩
  · change |(-u 1 * u 2 + a * u 0) - (-v 1 * v 2 + a * v 0)| ≤ (2 * R + |a| + |c|) * ‖u - v‖
    have hsplit : (-u 1 * u 2 + a * u 0) - (-v 1 * v 2 + a * v 0) =
        -(u 1 - v 1) * u 2 - v 1 * (u 2 - v 2) + a * (u 0 - v 0) := by ring
    rw [hsplit]
    calc |-(u 1 - v 1) * u 2 - v 1 * (u 2 - v 2) + a * (u 0 - v 0)|
        ≤ |-(u 1 - v 1) * u 2 - v 1 * (u 2 - v 2)| + |a * (u 0 - v 0)| := abs_add_le _ _
      _ ≤ |-(u 1 - v 1) * u 2| + |v 1 * (u 2 - v 2)| + |a * (u 0 - v 0)| := by
          linarith [abs_sub (-(u 1 - v 1) * u 2) (v 1 * (u 2 - v 2))]
      _ = |u 1 - v 1| * |u 2| + |v 1| * |u 2 - v 2| + |a| * |u 0 - v 0| := by
          simp [abs_mul, abs_sub_comm]
      _ ≤ ‖u - v‖ * R + R * ‖u - v‖ + |a| * ‖u - v‖ := by gcongr
      _ ≤ (2 * R + |a| + |c|) * ‖u - v‖ := by
          have : 0 ≤ |c| * ‖u - v‖ := mul_nonneg (abs_nonneg c) hnorm
          linarith
  · change |u 0 * u 2 - v 0 * v 2| ≤ (2 * R + |a| + |c|) * ‖u - v‖
    have hsplit : u 0 * u 2 - v 0 * v 2 = (u 0 - v 0) * u 2 + v 0 * (u 2 - v 2) := by ring
    rw [hsplit]
    calc |(u 0 - v 0) * u 2 + v 0 * (u 2 - v 2)|
        ≤ |(u 0 - v 0) * u 2| + |v 0 * (u 2 - v 2)| := abs_add_le _ _
      _ = |u 0 - v 0| * |u 2| + |v 0| * |u 2 - v 2| := by simp [abs_mul]
      _ ≤ ‖u - v‖ * R + R * ‖u - v‖ := by gcongr
      _ ≤ (2 * R + |a| + |c|) * ‖u - v‖ := by
          have : 0 ≤ (|a| + |c|) * ‖u - v‖ := mul_nonneg (by positivity) hnorm
          linarith
  · change |((1 / 3) * u 0 * u 1 - c * u 2) - ((1 / 3) * v 0 * v 1 - c * v 2)| ≤
      (2 * R + |a| + |c|) * ‖u - v‖
    have hthird : |(1 / 3 : ℝ)| = 1 / 3 := abs_of_pos (by norm_num)
    have hsplit : ((1 / 3) * u 0 * u 1 - c * u 2) - ((1 / 3) * v 0 * v 1 - c * v 2) =
        (1 / 3) * (u 0 - v 0) * u 1 + (1 / 3) * v 0 * (u 1 - v 1) - c * (u 2 - v 2) := by ring
    rw [hsplit]
    calc |(1 / 3) * (u 0 - v 0) * u 1 + (1 / 3) * v 0 * (u 1 - v 1) - c * (u 2 - v 2)|
        ≤ |(1 / 3) * (u 0 - v 0) * u 1 + (1 / 3) * v 0 * (u 1 - v 1)| + |c * (u 2 - v 2)| :=
          abs_sub _ _
      _ ≤ |(1 / 3) * (u 0 - v 0) * u 1| + |(1 / 3) * v 0 * (u 1 - v 1)| + |c * (u 2 - v 2)| := by
          linarith [abs_add_le ((1 / 3) * (u 0 - v 0) * u 1) ((1 / 3) * v 0 * (u 1 - v 1))]
      _ = (1 / 3) * |u 0 - v 0| * |u 1| + (1 / 3) * |v 0| * |u 1 - v 1| + |c| * |u 2 - v 2| := by
          simp only [abs_mul, hthird]
      _ ≤ (1 / 3) * ‖u - v‖ * R + (1 / 3) * R * ‖u - v‖ + |c| * ‖u - v‖ := by gcongr
      _ ≤ (2 * R + |a| + |c|) * ‖u - v‖ := by
          have : 0 ≤ R * ‖u - v‖ := mul_nonneg hR hnorm
          have : 0 ≤ |a| * ‖u - v‖ := mul_nonneg (abs_nonneg a) hnorm
          linarith
  · omega

/-- Local existence and uniqueness of solutions to the initial value problem for the special
fractional-order Chen–Lee system (Theorem 2): for every $q \in (0, 1)$, $a, c \in \mathbb{R}$,
$x_0 \in \mathbb{R}^3$, and $\delta > 0$, there exists $T > 0$ and a unique classical
differentiable Caputo solution (`IsCaputoClassicalSolOn`, which is also the unique
Caputo–Volterra solution `IsCaputoVolterraSolOn`) on $[0, T]$ remaining inside the closed box
$D(x_0, \delta)$. -/
theorem exists_unique_specialChenLee_sol {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a c : ℝ)
    (x₀ : Fin 3 → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T > 0, ∃ x : ℝ → (Fin 3 → ℝ),
      IsCaputoClassicalSolOn q (specialChenLeeVec a c) x₀ T x ∧
      IsCaputoVolterraSolOn q (specialChenLeeVec a c) x₀ T x ∧
      (∀ t ∈ Set.Icc 0 T, x t ∈ closedBox3 x₀ δ) ∧
      (∀ y : ℝ → (Fin 3 → ℝ), IsCaputoClassicalSolOn q (specialChenLeeVec a c) x₀ T y →
        (∀ t ∈ Set.Icc 0 T, y t ∈ closedBox3 x₀ δ) → Set.EqOn y x (Set.Icc 0 T)) ∧
      (∀ y : ℝ → (Fin 3 → ℝ), IsCaputoVolterraSolOn q (specialChenLeeVec a c) x₀ T y →
        (∀ t ∈ Set.Icc 0 T, y t ∈ closedBox3 x₀ δ) → Set.EqOn y x (Set.Icc 0 T)) := by
  obtain ⟨M, hM, hfM⟩ := exists_bound_specialChenLeeVec_on_closedBox3 a c x₀ hδ.le
  obtain ⟨L, hL, hfLip⟩ := exists_lipschitz_specialChenLeeVec_on_closedBox3 a c x₀ hδ.le
  let G := Real.Gamma (q + 1)
  have hG : 0 < G := Real.Gamma_pos_of_pos (by linarith)
  let B := min (δ * G / M) (G / (L + 1))
  have hB : 0 < B := lt_min (by positivity) (by positivity)
  let T := B ^ (1 / q)
  have hT : 0 < T := Real.rpow_pos_of_pos hB _
  have hTq : T ^ q = B := by
    dsimp only [T]
    rw [← Real.rpow_mul hB.le, one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hM_bd : M * T ^ q / G ≤ δ := by
    rw [hTq]
    calc M * B / G ≤ M * (δ * G / M) / G := by gcongr; exact min_le_left _ _
      _ = δ := by field_simp
  have hL_lt : L * T ^ q / G < 1 := by
    rw [hTq]
    calc L * B / G ≤ L * (G / (L + 1)) / G := by gcongr; exact min_le_right _ _
      _ = L / (L + 1) := by field_simp
      _ < 1 := (div_lt_one (by linarith)).mpr (lt_add_one L)
  obtain ⟨x, hx_class, hx_box, hx_uniq_class, hx_uniq_vol⟩ :=
    exists_unique_caputoClassicalSolOn hq0 hq1 (isClosed_closedBox3 x₀ δ)
      (closedBall_subset_closedBox3 x₀ δ) hδ hM hL hfM hfLip hT hM_bd hL_lt
  have hf_cont : ContinuousOn (specialChenLeeVec a c) (closedBox3 x₀ δ) := by
    rw [Metric.continuousOn_iff]
    intro u hu ε hε
    refine ⟨ε / (L + 1), div_pos hε (by positivity), fun v hv hvu ↦ ?_⟩
    rw [dist_eq_norm] at hvu ⊢
    calc ‖specialChenLeeVec a c v - specialChenLeeVec a c u‖
        ≤ L * ‖v - u‖ := hfLip v hv u hu
      _ ≤ (L + 1) * ‖v - u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hvu (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hx_vol : IsCaputoVolterraSolOn q (specialChenLeeVec a c) x₀ T x :=
    hx_class.isCaputoVolterraSolOn hq0 hq1
      (hf_cont.comp (isCaputoClassicalSolOn_iff.mp hx_class).1 hx_box)
  exact ⟨T, hT, x, hx_class, hx_vol, hx_box, hx_uniq_class, hx_uniq_vol⟩

end ExistenceUniqueness

/-! ### 4. Equilibrium Family and Matignon Instability -/

section EquilibriumAndStability

/-- Equilibrium point $e_2^m = (0, m, 0) \in \mathbb{R}^3$ of the special fractional-order
Chen–Lee system. -/
@[expose] def specialChenLeeEquilibrium (m : ℝ) : Fin 3 → ℝ :=
  ![0, m, 0]

/-- Every point $e_2^m = (0, m, 0)$ is an equilibrium point of `specialChenLeeVec a c`. -/
theorem specialChenLeeEquilibrium_isEquilibriumPoint (a c m : ℝ) :
    IsEquilibriumPoint (specialChenLeeVec a c) (specialChenLeeEquilibrium m) := by
  rw [isEquilibriumPoint_iff]
  ext i
  rcases i with ⟨_ | _ | _ | _, hi⟩
  · simp [specialChenLeeEquilibrium]
  · simp [specialChenLeeEquilibrium]
  · simp [specialChenLeeEquilibrium]
  · omega

/-- Classification of equilibrium states of the special fractional-order Chen–Lee system:
when $a c \ne 0$, the equilibrium points of `specialChenLeeVec a c` are precisely the family
$E_2 = \{e_2^m = (0, m, 0) \mid m \in \mathbb{R}\}$. -/
theorem isEquilibriumPoint_specialChenLeeVec_iff {a c : ℝ} (hac : a * c ≠ 0) (x : Fin 3 → ℝ) :
    IsEquilibriumPoint (specialChenLeeVec a c) x ↔ ∃ m : ℝ, x = specialChenLeeEquilibrium m := by
  refine ⟨fun hx ↦ ?_, fun ⟨m, hm⟩ ↦ hm ▸ specialChenLeeEquilibrium_isEquilibriumPoint a c m⟩
  rw [isEquilibriumPoint_iff] at hx
  have h0 : -x 1 * x 2 + a * x 0 = 0 := by simpa using congrFun hx 0
  have h1 : x 0 * x 2 = 0 := by simpa using congrFun hx 1
  have h2 : (1 / 3) * x 0 * x 1 - c * x 2 = 0 := by simpa using congrFun hx 2
  have ha : a ≠ 0 := left_ne_zero_of_mul hac
  have hc : c ≠ 0 := right_ne_zero_of_mul hac
  have hx0_x2 : x 0 = 0 ∧ x 2 = 0 := by
    rcases mul_eq_zero.mp h1 with hx0 | hx2
    · have hcx2 : c * x 2 = 0 := by linear_combination -h2 + (1 / 3) * x 1 * hx0
      exact ⟨hx0, (mul_eq_zero.mp hcx2).resolve_left hc⟩
    · have hax0 : a * x 0 = 0 := by linear_combination h0 + x 1 * hx2
      exact ⟨(mul_eq_zero.mp hax0).resolve_left ha, hx2⟩
  refine ⟨x 1, ?_⟩
  ext i
  rcases i with ⟨_ | _ | _ | _, hi⟩
  · simp [specialChenLeeEquilibrium, hx0_x2.1]
  · simp [specialChenLeeEquilibrium]
  · simp [specialChenLeeEquilibrium, hx0_x2.2]
  · omega

/-- Jacobian matrix $J(x)$ of the special fractional-order Chen–Lee system at $x \in \mathbb{R}^3$:
$$J(x) = \begin{pmatrix} a & -x^3 & -x^2 \\ x^3 & 0 & x^1 \\ \frac{1}{3} x^2 & \frac{1}{3} x^1
& -c \end{pmatrix}.$$ -/
noncomputable def specialChenLeeJacobian (a c : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => a
    | 0, 1 => -x 2
    | 0, 2 => -x 1
    | 1, 0 => x 2
    | 1, 1 => 0
    | 1, 2 => x 0
    | 2, 0 => (1 / 3) * x 1
    | 2, 1 => (1 / 3) * x 0
    | 2, 2 => -c
    | _, _ => 0

/-- The Fréchet-derivative Jacobian matrix of `specialChenLeeVec a c` at $x$ equals
`specialChenLeeJacobian a c x`. -/
theorem jacobianMatrix_specialChenLeeVec_eq (a c : ℝ) (x : Fin 3 → ℝ) :
    jacobianMatrix (specialChenLeeVec a c) x = specialChenLeeJacobian a c x := by
  have hd0 : ∃ L₀ : (Fin 3 → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun y : Fin 3 → ℝ ↦ specialChenLeeVec a c y 0) L₀ x ∧
      ∀ v : Fin 3 → ℝ, L₀ v = (-x 1) * v 2 + (-x 2) * v 1 + a * v 0 := by
    have h12 := (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) x).neg.mul
      (hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) x)
    have ha0 := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x).const_mul a
    refine ⟨_, (h12.add ha0).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [specialChenLeeVec_zero]), fun v ↦ ?_⟩
    simp [ContinuousLinearMap.proj_apply]
  have hd1 : ∃ L₁ : (Fin 3 → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun y : Fin 3 → ℝ ↦ specialChenLeeVec a c y 1) L₁ x ∧
      ∀ v : Fin 3 → ℝ, L₁ v = x 0 * v 2 + x 2 * v 0 := by
    have h02 := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x).mul
      (hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) x)
    refine ⟨_, h02.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [specialChenLeeVec_one]), fun v ↦ ?_⟩
    simp [ContinuousLinearMap.proj_apply]
  have hd2 : ∃ L₂ : (Fin 3 → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun y : Fin 3 → ℝ ↦ specialChenLeeVec a c y 2) L₂ x ∧
      ∀ v : Fin 3 → ℝ, L₂ v = ((1 / 3) * x 0) * v 1 + ((1 / 3) * x 1) * v 0 - c * v 2 := by
    have h01 := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x).const_mul ((1 : ℝ) / 3)).mul
      (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) x)
    have hc2 := (hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) x).const_mul c
    refine ⟨_, (h01.sub hc2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [specialChenLeeVec_two]), fun v ↦ ?_⟩
    simp [ContinuousLinearMap.proj_apply]
    ring
  obtain ⟨L₀, hL₀_deriv, hL₀⟩ := hd0
  obtain ⟨L₁, hL₁_deriv, hL₁⟩ := hd1
  obtain ⟨L₂, hL₂_deriv, hL₂⟩ := hd2
  have hderiv : HasFDerivAt (specialChenLeeVec a c) (ContinuousLinearMap.pi ![L₀, L₁, L₂]) x := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hL₀_deriv
    · exact hL₁_deriv
    · exact hL₂_deriv
  ext i j
  rw [jacobianMatrix_apply, hderiv.fderiv, ContinuousLinearMap.pi_apply]
  fin_cases i <;> fin_cases j <;>
    simp [specialChenLeeJacobian, hL₀, hL₁, hL₂]

/-- Characteristic polynomial of the Jacobian matrix of the special fractional-order Chen–Lee
system at $e_2^m = (0, m, 0)$:
$p_{J(e_2^m)}(X) = X \bigl((X - a)(X + c) + \frac{m^2}{3}\bigr)$. -/
theorem charpoly_specialChenLeeJacobian_equilibrium (a c m : ℝ) :
    (specialChenLeeJacobian a c (specialChenLeeEquilibrium m)).charpoly =
      Polynomial.X * ((Polynomial.X - Polynomial.C a) * (Polynomial.X + Polynomial.C c) +
        Polynomial.C (m ^ 2 / 3)) := by
  have hdet : (specialChenLeeJacobian a c (specialChenLeeEquilibrium m)).charpoly =
      (Polynomial.X - Polynomial.C a) * (Polynomial.X - 0) * (Polynomial.X - Polynomial.C (-c)) -
        Polynomial.C (-m) * (Polynomial.X - 0) * Polynomial.C ((1 / 3) * m) := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp [specialChenLeeJacobian, specialChenLeeEquilibrium]
  rw [hdet]
  simp only [map_one, map_neg, div_eq_mul_inv, map_mul, map_pow]
  ring

/-- Every equilibrium point $e_2^m = (0, m, 0)$ of the special fractional-order Chen–Lee system
is Matignon unstable for any fractional order $q > 0$ (in particular, for all $q \in (0, 1)$). -/
theorem specialChenLee_equilibrium_unstable {q : ℝ} (hq : 0 < q) (a c m : ℝ) :
    IsMatignonUnstable q (specialChenLeeJacobian a c (specialChenLeeEquilibrium m)) := by
  refine isMatignonUnstable_of_nonneg_real_root (r := 0) hq le_rfl ?_
  rw [charpoly_specialChenLeeJacobian_equilibrium]
  simp

/-- Because every $e_2^{m'} = (0, m', 0)$ is an equilibrium of `specialChenLeeVec a c`, no
equilibrium $e_2^m$ is trajectory-level locally asymptotically stable for any order $q$
(in particular, for all $q \in (0, 1)$). -/
theorem not_isCaputoLocallyAsymptoticallyStable_specialChenLeeEquilibrium
    (q a c m : ℝ) :
    ¬ ODE.IsCaputoLocallyAsymptoticallyStable q (specialChenLeeVec a c)
        (specialChenLeeEquilibrium m) := by
  intro h
  rw [ODE.isCaputoLocallyAsymptoticallyStable_iff] at h
  obtain ⟨_, δ, hδ, hattr⟩ := h
  let m' : ℝ := m + δ / 2
  let y : ℝ → (Fin 3 → ℝ) := fun _ ↦ specialChenLeeEquilibrium m'
  have hy_sol : ODE.IsCaputoGlobalSol q (specialChenLeeVec a c) y :=
    ODE.isCaputoGlobalSol_const
      (isEquilibriumPoint_iff.mp (specialChenLeeEquilibrium_isEquilibriumPoint a c m'))
  have hy0 : ‖y 0 - specialChenLeeEquilibrium m‖ < δ := by
    have hle : ‖y 0 - specialChenLeeEquilibrium m‖ ≤ δ / 2 := by
      refine (pi_norm_le_iff_of_nonneg (half_pos hδ).le).mpr fun i ↦ ?_
      fin_cases i
      · simp [y, specialChenLeeEquilibrium, (half_pos hδ).le]
      · simp [y, specialChenLeeEquilibrium, m', abs_of_pos hδ]
      · simp [y, specialChenLeeEquilibrium, (half_pos hδ).le]
    linarith
  have htend : Filter.Tendsto y Filter.atTop (𝓝 (specialChenLeeEquilibrium m)) :=
    hattr y hy_sol hy0
  have heq : specialChenLeeEquilibrium m' = specialChenLeeEquilibrium m :=
    tendsto_nhds_unique tendsto_const_nhds htend
  have h1 : m' = m := congrFun heq 1
  dsimp only [m'] at h1
  linarith

/-- Sharpness of the zero-eigenvalue case in Proposition 3: at $a = -1, c = 1, m = 0$, although
$J(e_2^0) = \mathrm{diag}(-1, 0, -1)$ has eigenvalue $\lambda_1 = 0$ (so $e_2^0$ is
Matignon-unstable and not asymptotically stable), the equilibrium $e_2^0 = (0, 0, 0)$ is
trajectory-level Lyapunov stable for every $q \in (0, 1)$ via the weighted energy
$V(x) = 2(x^1)^2 + (x^2)^2 + 3(x^3)^2$. -/
theorem isCaputoLyapunovStable_specialChenLee_neg_one_one_zero
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ODE.IsCaputoLyapunovStable q (specialChenLeeVec (-1) 1)
      (specialChenLeeEquilibrium 0) := by
  let e : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  rw [← ODE.isCaputoLyapunovStable_conj_iff e]
  let w : Fin 3 → ℝ := fun i ↦ if i = 0 then 2 else if i = 1 then 1 else 3
  have hw : ∀ i : Fin 3, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hx0 : e (specialChenLeeVec (-1) 1 (e.symm (e (specialChenLeeEquilibrium 0)))) = 0 := by
    rw [e.symm_apply_apply,
      isEquilibriumPoint_iff.mp (specialChenLeeEquilibrium_isEquilibriumPoint (-1) 1 0),
      map_zero]
  refine ODE.isCaputoLyapunovStable_of_weighted_sq_lyapunov hw hq0 hq1 hx0 zero_lt_one ?_
  intro x _
  have hxeq : e (specialChenLeeEquilibrium 0) = 0 := by
    ext i; fin_cases i <;> simp [e, specialChenLeeEquilibrium]
  rw [Fin.sum_univ_three, hxeq]
  have hw0 : w 0 = 2 := by simp [w]
  have hw1 : w 1 = 1 := by simp [w]
  have hw2 : w 2 = 3 := by simp [w]
  have hz0 : ((0 : EuclideanSpace ℝ (Fin 3)) 0) = 0 := rfl
  have hz1 : ((0 : EuclideanSpace ℝ (Fin 3)) 1) = 0 := rfl
  have hz2 : ((0 : EuclideanSpace ℝ (Fin 3)) 2) = 0 := rfl
  have h0 : (e (specialChenLeeVec (-1) 1 (e.symm x))) 0 =
      -(x 1) * (x 2) + (-1) * (x 0) := rfl
  have h1 : (e (specialChenLeeVec (-1) 1 (e.symm x))) 1 = (x 0) * (x 2) := rfl
  have h2 : (e (specialChenLeeVec (-1) 1 (e.symm x))) 2 =
      (1 / 3) * (x 0) * (x 1) - 1 * (x 2) := rfl
  change w 0 * (x 0 - (0 : EuclideanSpace ℝ (Fin 3)) 0) *
        (e (specialChenLeeVec (-1) 1 (e.symm x))) 0 +
      w 1 * (x 1 - (0 : EuclideanSpace ℝ (Fin 3)) 1) *
        (e (specialChenLeeVec (-1) 1 (e.symm x))) 1 +
      w 2 * (x 2 - (0 : EuclideanSpace ℝ (Fin 3)) 2) *
        (e (specialChenLeeVec (-1) 1 (e.symm x))) 2 ≤ 0
  rw [hw0, hw1, hw2, hz0, hz1, hz2, h0, h1, h2]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]

end EquilibriumAndStability

end Papers.arxiv_2408_08140
