module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyao Lyu, Huan Lei, "On the generalization
   ability of coarse-grained molecular dynamics models for non-equilibrium processes",
   arXiv:2409.11519 (v1), https://arxiv.org/abs/2409.11519. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Coarse-Graining Maps and Symmetry Properties

Formalizes the linear coarse-grained (CG) coordinate and momentum maps, stochastic weight
constraints, translational and $\mathrm{SO}(3)$-rotational equivariance, and center-of-mass
conservation from Section 2.2 of Lyu and Lei (`arXiv:2409.11519v1`).

## Main declarations

- `Papers.arxiv_2409_11519.cgMassMatrix`: the $m \times m$ CG mass matrix
  $M_{ji} = \sum_{n} w_{nj} w_{ni}$.
- `Papers.arxiv_2409_11519.HasNonzeroColSums`: non-vanishing column sums $\sum_n w_{nj} \neq 0$.
- `Papers.arxiv_2409_11519.IsStrictStochasticWeight`: strict row-stochastic constraints
  $0 < w_{ni} < 1$ and $\sum_i w_{ni} = 1$.
- `Papers.arxiv_2409_11519.cgPosMap`, `Papers.arxiv_2409_11519.cgMomMap`,
  `Papers.arxiv_2409_11519.cgMap`: linear CG position, momentum, and phase-space maps.
- `Papers.arxiv_2409_11519.cgMap_translate`, `Papers.arxiv_2409_11519.cgMap_rotate_so3`:
  translational and $\mathrm{SO}(3)$-rotational equivariance of $\phi_W$.
- `Papers.arxiv_2409_11519.cgPosMap_com_conservation`: exact preservation of molecular center of
  mass under row-stochastic weights.

## Source correspondence

- `main.tex`, Section 2.2 (`sec:auxiliary_CG`), Eqs. (7)–(8)
  (`eq:CG_linear`, `eq:W_constraint`), and center-of-mass identity (line 171).
-/

public section

namespace Papers.arxiv_2409_11519

open Matrix
open scoped BigOperators

section Definitions

variable {N_m m d : ℕ}

/-- The $m \times m$ coarse-grained mass matrix $M = W^T W$ with entries
$M_{ji} = \sum_{n=1}^{N_m} w_{nj} w_{ni}$ associated to a weight matrix
$W \in \mathbb{R}^{N_m \times m}$. -/
@[nolint defsWithUnderscore]
def cgMassMatrix (W : Matrix (Fin N_m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Wᵀ * W

theorem cgMassMatrix_def (W : Matrix (Fin N_m) (Fin m) ℝ) :
    cgMassMatrix W = Wᵀ * W := by
  rfl

@[simp]
theorem cgMassMatrix_apply (W : Matrix (Fin N_m) (Fin m) ℝ) (j i : Fin m) :
    cgMassMatrix W j i = ∑ n : Fin N_m, W n j * W n i := by
  simp [cgMassMatrix, Matrix.mul_apply]

/-- Predicate asserting that every column sum $\sum_{n=1}^{N_m} w_{nj}$ of a weight matrix
$W \in \mathbb{R}^{N_m \times m}$ is nonzero, ensuring the normalized linear coarse-graining
operators are well-defined without division by zero. -/
@[nolint defsWithUnderscore]
def HasNonzeroColSums (W : Matrix (Fin N_m) (Fin m) ℝ) : Prop :=
  ∀ j : Fin m, (∑ n : Fin N_m, W n j) ≠ 0

theorem hasNonzeroColSums_iff (W : Matrix (Fin N_m) (Fin m) ℝ) :
    HasNonzeroColSums W ↔ ∀ j : Fin m, (∑ n : Fin N_m, W n j) ≠ 0 := by
  exact Iff.rfl

/-- Strict row-stochastic weight constraints $0 < w_{ni} < 1$ and $\sum_{i=1}^m w_{ni} = 1$ for
all atoms $n \in \{1, \dots, N_m\}$ and coarse-grained coordinates $i \in \{1, \dots, m\}$. -/
@[nolint defsWithUnderscore]
def IsStrictStochasticWeight (W : Matrix (Fin N_m) (Fin m) ℝ) : Prop :=
  (∀ (n : Fin N_m) (i : Fin m), 0 < W n i ∧ W n i < 1) ∧
    (∀ n : Fin N_m, (∑ i : Fin m, W n i) = 1)

theorem isStrictStochasticWeight_iff (W : Matrix (Fin N_m) (Fin m) ℝ) :
    IsStrictStochasticWeight W ↔
      (∀ (n : Fin N_m) (i : Fin m), 0 < W n i ∧ W n i < 1) ∧
        (∀ n : Fin N_m, (∑ i : Fin m, W n i) = 1) := by
  exact Iff.rfl

/-- Any strict stochastic weight matrix on a nonempty atom set ($N_m > 0$) has strictly positive
(hence nonzero) column sums. -/
theorem HasNonzeroColSums.of_isStrictStochasticWeight [NeZero N_m]
    {W : Matrix (Fin N_m) (Fin m) ℝ} (hW : IsStrictStochasticWeight W) :
    HasNonzeroColSums W := by
  intro j
  have hpos : 0 < ∑ n : Fin N_m, W n j :=
    Finset.sum_pos (fun n _ ↦ (hW.1 n j).1) Finset.univ_nonempty
  exact ne_of_gt hpos

/-- Linear coarse-grained position map
$\phi^Q_W : \mathbb{R}^{N_m \times d} \to \mathbb{R}^{m \times d}$ defined by
$\phi^Q_W(\mathbf{q})_{j,\alpha} =
\frac{\sum_{n=1}^{N_m} w_{nj} \mathbf{q}_{n,\alpha}}{\sum_{n=1}^{N_m} w_{nj}}$. -/
@[nolint defsWithUnderscore]
noncomputable def cgPosMap (W : Matrix (Fin N_m) (Fin m) ℝ)
    (q : Matrix (Fin N_m) (Fin d) ℝ) : Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun j α ↦ (∑ n : Fin N_m, W n j * q n α) / (∑ n : Fin N_m, W n j)

theorem cgPosMap_def (W : Matrix (Fin N_m) (Fin m) ℝ)
    (q : Matrix (Fin N_m) (Fin d) ℝ) :
    cgPosMap W q = Matrix.of fun j α ↦ (∑ n : Fin N_m, W n j * q n α) / (∑ n : Fin N_m, W n j) := by
  rfl

@[simp]
theorem cgPosMap_apply (W : Matrix (Fin N_m) (Fin m) ℝ)
    (q : Matrix (Fin N_m) (Fin d) ℝ) (j : Fin m) (α : Fin d) :
    cgPosMap W q j α = (∑ n : Fin N_m, W n j * q n α) / (∑ n : Fin N_m, W n j) := by
  rfl

/-- Linear coarse-grained momentum map
$\phi^P_W : \mathbb{R}^{N_m \times d} \to \mathbb{R}^{m \times d}$ defined by
$\phi^P_W(\mathbf{p})_{j,\alpha} =
\sum_{i=1}^m M_{ji}
\frac{\sum_{n=1}^{N_m} w_{ni} \mathbf{p}_{n,\alpha}}{\sum_{n=1}^{N_m} w_{ni}}$. -/
@[nolint defsWithUnderscore]
noncomputable def cgMomMap (W : Matrix (Fin N_m) (Fin m) ℝ)
    (p : Matrix (Fin N_m) (Fin d) ℝ) : Matrix (Fin m) (Fin d) ℝ :=
  cgMassMatrix W * cgPosMap W p

theorem cgMomMap_def (W : Matrix (Fin N_m) (Fin m) ℝ)
    (p : Matrix (Fin N_m) (Fin d) ℝ) :
    cgMomMap W p = cgMassMatrix W * cgPosMap W p := by
  rfl

@[simp]
theorem cgMomMap_apply (W : Matrix (Fin N_m) (Fin m) ℝ)
    (p : Matrix (Fin N_m) (Fin d) ℝ) (j : Fin m) (α : Fin d) :
    cgMomMap W p j α =
      ∑ i : Fin m, cgMassMatrix W j i *
        ((∑ n : Fin N_m, W n i * p n α) / (∑ n : Fin N_m, W n i)) := by
  simp [cgMomMap, Matrix.mul_apply]

/-- Combined linear coarse-grained phase-space map $\phi_W(\mathbf{q}, \mathbf{p}) =
(\phi^Q_W(\mathbf{q}), \phi^P_W(\mathbf{p}))$. -/
@[nolint defsWithUnderscore]
noncomputable def cgMap (W : Matrix (Fin N_m) (Fin m) ℝ)
    (q p : Matrix (Fin N_m) (Fin d) ℝ) :
    Matrix (Fin m) (Fin d) ℝ × Matrix (Fin m) (Fin d) ℝ :=
  (cgPosMap W q, cgMomMap W p)

theorem cgMap_def (W : Matrix (Fin N_m) (Fin m) ℝ)
    (q p : Matrix (Fin N_m) (Fin d) ℝ) :
    cgMap W q p = (cgPosMap W q, cgMomMap W p) := by
  rfl

end Definitions

section SymmetriesAndConservation

variable {N_m m d : ℕ}

/-- Uniform spatial shift of a $k \times d$ configuration matrix by a vector $c \in \mathbb{R}^d$,
adding $c_\alpha$ to every particle's $\alpha$-th coordinate. -/
@[nolint defsWithUnderscore]
def translateConfig {k : ℕ} (x : Matrix (Fin k) (Fin d) ℝ) (c : Fin d → ℝ) :
    Matrix (Fin k) (Fin d) ℝ :=
  Matrix.of fun n α ↦ x n α + c α

@[simp]
theorem translateConfig_apply {k : ℕ} (x : Matrix (Fin k) (Fin d) ℝ)
    (c : Fin d → ℝ) (n : Fin k) (α : Fin d) :
    translateConfig x c n α = x n α + c α := by
  rfl

/-- Translational equivariance of the linear CG position map:
$\phi^Q_W(\mathbf{q} + \mathbf{c}) = \phi^Q_W(\mathbf{q}) + \mathbf{c}$ whenever every column
sum of $W$ is nonzero. -/
theorem cgPosMap_translate {W : Matrix (Fin N_m) (Fin m) ℝ}
    (hW : HasNonzeroColSums W) (q : Matrix (Fin N_m) (Fin d) ℝ) (c : Fin d → ℝ) :
    cgPosMap W (translateConfig q c) = translateConfig (cgPosMap W q) c := by
  ext j α
  simp only [cgPosMap_apply, translateConfig_apply]
  have hsum : ∑ n : Fin N_m, W n j * (q n α + c α) =
      (∑ n : Fin N_m, W n j * q n α) + (∑ n : Fin N_m, W n j) * c α := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [hsum, add_div, mul_div_cancel_left₀ _ (hW j)]

/-- Right-multiplication equivariance of the linear CG position map:
$\phi^Q_W(\mathbf{q} U) = \phi^Q_W(\mathbf{q}) U$ for any matrix
$U \in \mathbb{R}^{d \times d'}$. -/
theorem cgPosMap_mul_right {d' : ℕ} (W : Matrix (Fin N_m) (Fin m) ℝ)
    (q : Matrix (Fin N_m) (Fin d) ℝ) (U : Matrix (Fin d) (Fin d') ℝ) :
    cgPosMap W (q * U) = cgPosMap W q * U := by
  ext j β
  simp only [cgPosMap_apply, Matrix.mul_apply]
  have hsum : ∑ n : Fin N_m, W n j * ∑ α : Fin d, q n α * U α β =
      ∑ α : Fin d, (∑ n : Fin N_m, W n j * q n α) * U α β := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [hsum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← div_eq_mul_inv]
  ring

/-- Right-multiplication equivariance of the linear CG momentum map:
$\phi^P_W(\mathbf{p} U) = \phi^P_W(\mathbf{p}) U$ for any matrix
$U \in \mathbb{R}^{d \times d'}$. -/
theorem cgMomMap_mul_right {d' : ℕ} (W : Matrix (Fin N_m) (Fin m) ℝ)
    (p : Matrix (Fin N_m) (Fin d) ℝ) (U : Matrix (Fin d) (Fin d') ℝ) :
    cgMomMap W (p * U) = cgMomMap W p * U := by
  simp only [cgMomMap, cgPosMap_mul_right, Matrix.mul_assoc]

/-- Combined translational equivariance of the linear CG phase-space map $\phi_W$:
$\phi_W(\mathbf{q} + \mathbf{c}, \mathbf{p}) =
(\phi^Q_W(\mathbf{q}) + \mathbf{c}, \phi^P_W(\mathbf{p}))$. -/
theorem cgMap_translate {W : Matrix (Fin N_m) (Fin m) ℝ}
    (hW : HasNonzeroColSums W) (q p : Matrix (Fin N_m) (Fin d) ℝ) (c : Fin d → ℝ) :
    cgMap W (translateConfig q c) p =
      (translateConfig (cgPosMap W q) c, cgMomMap W p) := by
  simp [cgMap, cgPosMap_translate hW]

/-- $\mathrm{SO}(3)$-rotational equivariance of the linear CG phase-space map $\phi_W$:
for every rotation matrix $\mathcal{U} \in \mathrm{SO}(3)$,
$\phi_W(\mathbf{q}\mathcal{U}, \mathbf{p}\mathcal{U}) =
(\phi^Q_W(\mathbf{q})\mathcal{U}, \phi^P_W(\mathbf{p})\mathcal{U})$. -/
theorem cgMap_rotate_so3 (W : Matrix (Fin N_m) (Fin m) ℝ)
    (q p : Matrix (Fin N_m) (Fin 3) ℝ)
    (U : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    cgMap W (q * (U : Matrix (Fin 3) (Fin 3) ℝ)) (p * (U : Matrix (Fin 3) (Fin 3) ℝ)) =
      (cgPosMap W q * (U : Matrix (Fin 3) (Fin 3) ℝ),
        cgMomMap W p * (U : Matrix (Fin 3) (Fin 3) ℝ)) := by
  simp [cgMap, cgPosMap_mul_right, cgMomMap_mul_right]

/-- Exact center-of-mass conservation for row-stochastic CG weights:
when $\sum_{j=1}^m w_{nj} = 1$ for every atom $n$ and column sums are nonzero,
$\sum_{j=1}^m \left(\sum_{n=1}^{N_m} w_{nj}\right) \phi^Q_W(\mathbf{q})_{j,\alpha} =
\sum_{n=1}^{N_m} \mathbf{q}_{n,\alpha}$. -/
theorem cgPosMap_com_conservation {W : Matrix (Fin N_m) (Fin m) ℝ}
    (hW : HasNonzeroColSums W) (hrow : ∀ n : Fin N_m, (∑ j : Fin m, W n j) = 1)
    (q : Matrix (Fin N_m) (Fin d) ℝ) (α : Fin d) :
    ∑ j : Fin m, (∑ n : Fin N_m, W n j) * cgPosMap W q j α =
      ∑ n : Fin N_m, q n α := by
  calc
    ∑ j : Fin m, (∑ n : Fin N_m, W n j) * cgPosMap W q j α
      = ∑ j : Fin m, ∑ n : Fin N_m, W n j * q n α := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [cgPosMap_apply, mul_div_cancel₀ _ (hW j)]
    _ = ∑ n : Fin N_m, (∑ j : Fin m, W n j) * q n α := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.sum_mul]
    _ = ∑ n : Fin N_m, q n α := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [hrow n, one_mul]

end SymmetriesAndConservation

section NonVacuity

/-- Concrete non-degenerate example ($N_m = 4$ atoms, $m = 3$ CG coordinates) showing that
`IsStrictStochasticWeight` and `HasNonzeroColSums` are jointly inhabited by a non-uniform
weight matrix. -/
@[nolint defsWithUnderscore]
noncomputable def exampleNonuniformWeight : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun n i ↦
    match n.val, i.val with
    | 0, 0 => 1 / 2
    | 0, 1 => 1 / 3
    | 0, 2 => 1 / 6
    | 1, 0 => 1 / 4
    | 1, 1 => 1 / 2
    | 1, 2 => 1 / 4
    | 2, 0 => 1 / 5
    | 2, 1 => 3 / 10
    | 2, 2 => 1 / 2
    | _, 0 => 1 / 3
    | _, 1 => 1 / 3
    | _, _ => 1 / 3

theorem exampleNonuniformWeight_strictStochastic :
    IsStrictStochasticWeight exampleNonuniformWeight := by
  refine ⟨?_, ?_⟩
  · intro n i
    fin_cases n <;> fin_cases i <;> norm_num [exampleNonuniformWeight]
  · intro n
    fin_cases n <;> norm_num [exampleNonuniformWeight, Fin.sum_univ_three]

theorem exampleNonuniformWeight_nonzeroColSums :
    HasNonzeroColSums exampleNonuniformWeight :=
  HasNonzeroColSums.of_isStrictStochasticWeight exampleNonuniformWeight_strictStochastic

end NonVacuity

end Papers.arxiv_2409_11519
