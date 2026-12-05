module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Ferdinand Thein, "On the
   relation between approaches for boundary feedback control of hyperbolic systems",
   arXiv:2401.14137, https://arxiv.org/abs/2401.14137, DOI:
   https://doi.org/10.1016/j.ejcon.2025.101182. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_14137.SSCComparison
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Diagonal Two-Dimensional Hyperbolic Example, Erratum Repair, and Boundary Control

Formalizes Section 5.2 (`\label{sec:diag_sys}`) and Section 6 (`\label{sec:num_res}`) of Herty and
Thein (arXiv:2401.14137):
1. Infeasibility of the Section 2 LMI predicates (`IsHomogeneousLMIFeasible`,
   `IsModifiedLMIFeasible`, `IsFeasibleLyapunovPotential`) and failure of the Section 3
   structural stability condition (SSC) for the 2D diagonal system with indefinite coupling
   $\mathbf{B}$.
2. The diagonal weight matrix $\mathcal{E}(\mu(\mathbf{x}))$ and continuous Lyapunov functional
   $L(t)$ (`\eqref{eq:lyapunov_gen_diag}`), characteristic transport identity, exact necessary and
   sufficient threshold $e_2/e_3 + e_3/e_2 \le 22$ for the uniform factor-$2$ coupling bound,
   counterexamples, and sharp repaired bound with constant $\max(2, e_2/e_3 + e_3/e_2)$.
3. Exact boundary-integral equivalence `diagTotalBoundaryIntegral_eq_diagBoundaryFlux` on
   $[0, 1]^2$, boundary feedback law $u = \sqrt{\mathcal{I}/C(C_L)}$, Section 6 cell averages
   `cellAverage2D`, and discrete quadrature Lyapunov functionals.

## Main declarations

- `Papers.«arxiv-2401.14137».diagA1`, `Papers.«arxiv-2401.14137».diagA2`,
  `Papers.«arxiv-2401.14137».diagB`: system matrices of the 2D diagonal hyperbolic system.
- `Papers.«arxiv-2401.14137».diag_not_isHomogeneousLMIFeasible`,
  `Papers.«arxiv-2401.14137».diag_not_isModifiedLMIFeasible`,
  `Papers.«arxiv-2401.14137».diag_not_isFeasibleLyapunovPotential`,
  `Papers.«arxiv-2401.14137».diag_not_ssc`: LMI infeasibility and SSC failure.
- `Papers.«arxiv-2401.14137».diagWeightMatrix`, `Papers.«arxiv-2401.14137».lyapunovDiag`,
  `Papers.«arxiv-2401.14137».diagB_quadForm_le_two_iff`,
  `Papers.«arxiv-2401.14137».diagB_quadForm_sharp_bound`: diagonal Lyapunov functional, exact
  coupling threshold $e_2/e_3 + e_3/e_2 \le 22$, and sharp repaired bound.
- `Papers.«arxiv-2401.14137».diagTotalBoundaryIntegral_eq_diagBoundaryFlux`,
  `Papers.«arxiv-2401.14137».cellAverage2D`, `Papers.«arxiv-2401.14137».discreteLyapunovSV`,
  `Papers.«arxiv-2401.14137».discreteLyapunovDiag`: boundary-integral feedback equivalence, cell
  averages, and discrete quadrature Lyapunov functionals.

## Source correspondence

- `main.tex` (`\label{sec:diag_sys}`, `\label{eq:diag_sys_ex}`,
  `\label{eq:lyapunov_gen_diag}`, `\label{ray_vecs}`, `\label{normal_products}`,
  `\label{domain_split}`, `\label{weight_fun}`, `\label{ineq:u_bc}`, `\label{eq:u_bc}`,
  lines 632–815; `\label{sec:num_res}`, lines 819–912).

## Formalization notes

- `main.tex` (line 756, `\label{sec:diag_sys}`): the inequality
  $-\mathbf{w}^T(\mathbf{B}^T\mathcal{E} + \mathcal{E}\mathbf{B})\mathbf{w} \le
  2\mathbf{w}^T\mathcal{E}\mathbf{w}$ fails for positive diagonal matrices
  $\mathcal{E} = \mathrm{diag}(e_1, e_2, e_3)$ if and only if $e_2/e_3 + e_3/e_2 > 22$
  ($e_3/e_2 > 11 + \sqrt{120}$ or $e_2/e_3 > 11 + \sqrt{120}$), including at $(x, y) = (1, 0)$ for
  the paper's own exponential weights at $C_L = 4$. The sharp constant is
  $\max(2, e_2/e_3 + e_3/e_2)$.
-/

public section

namespace Papers.arxiv_2401_14137

open Matrix Polynomial MeasureTheory

section MatricesAndInapplicability

/-- First diagonal spatial Jacobian $\mathbf{A}^{(1)} = \mathrm{diag}(1, 1, -1)$ of the
two-dimensional diagonal hyperbolic system. -/
def diagA1 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => -1 | _, _ => 0

@[simp]
theorem diagA1_apply (i j : Fin 3) :
    diagA1 i j = match i, j with
      | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => -1 | _, _ => 0 := by
  simp only [diagA1, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> rfl

/-- Symmetry of $\mathbf{A}^{(1)}$. -/
theorem diagA1_isSymm : diagA1.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Second diagonal spatial Jacobian $\mathbf{A}^{(2)} = \mathrm{diag}(1, -1, -1)$ of the
two-dimensional diagonal hyperbolic system. -/
def diagA2 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 1, 1 => -1 | 2, 2 => -1 | _, _ => 0

@[simp]
theorem diagA2_apply (i j : Fin 3) :
    diagA2 i j = match i, j with
      | 0, 0 => 1 | 1, 1 => -1 | 2, 2 => -1 | _, _ => 0 := by
  simp only [diagA2, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> rfl

/-- Symmetry of $\mathbf{A}^{(2)}$. -/
theorem diagA2_isSymm : diagA2.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Symmetric indefinite source-coupling matrix $\mathbf{B}$ of the two-dimensional diagonal
hyperbolic system. -/
def diagB : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -1 | 1, 1 => 2 | 1, 2 => -1 | 2, 1 => -1 | 2, 2 => 1 | _, _ => 0

@[simp]
theorem diagB_apply (i j : Fin 3) :
    diagB i j = match i, j with
      | 0, 0 => -1 | 1, 1 => 2 | 1, 2 => -1 | 2, 1 => -1 | 2, 2 => 1 | _, _ => 0 := by
  simp only [diagB, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> rfl

/-- Symmetry of the coupling matrix $\mathbf{B}$. -/
theorem diagB_isSymm : diagB.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Indefiniteness of $\mathbf{B}$: $\mathbf{B}$ is not positive semidefinite. -/
theorem diagB_not_posSemidef : ¬ diagB.PosSemidef := by
  intro hB
  have h0 := hB.dotProduct_mulVec_nonneg (Pi.single 0 1)
  simp [dotProduct, mulVec, Fin.sum_univ_three, diagB_apply] at h0
  linarith

/-- Indefiniteness of $\mathbf{B}$: $-\mathbf{B}$ is not positive semidefinite. -/
theorem diagB_neg_not_posSemidef : ¬ (-diagB).PosSemidef := by
  intro hB
  have h1 := hB.dotProduct_mulVec_nonneg (Pi.single 1 1)
  simp [dotProduct, mulVec, Fin.sum_univ_three, diagB_apply] at h1
  linarith

/-- Matrix-level infeasibility of the homogeneous LMI: for every $C > 0$ and
$m_1, m_2 \in \mathbb{R}$, $-(C\mathbf{I} + m_1\mathbf{A}^{(1)} + m_2\mathbf{A}^{(2)})$ is not
positive semidefinite. -/
theorem diag_homogeneousLMI_infeasible {C : ℝ} (hC : 0 < C) (m₁ m₂ : ℝ) :
    ¬ (-(C • (1 : Matrix (Fin 3) (Fin 3) ℝ) + m₁ • diagA1 + m₂ • diagA2)).PosSemidef := by
  intro hM
  have h0 := hM.dotProduct_mulVec_nonneg (Pi.single 0 1)
  have h2 := hM.dotProduct_mulVec_nonneg (Pi.single 2 1)
  simp [dotProduct, mulVec, Fin.sum_univ_three, diagA1_apply, diagA2_apply] at h0 h2
  linarith

/-- Inapplicability of the Section 2 homogeneous LMI predicate `IsHomogeneousLMIFeasible` on any
nonempty spatial domain $\Omega$. -/
theorem diag_not_isHomogeneousLMIFeasible {Ω : Set (Fin 2 → ℝ)} (hΩ : Ω.Nonempty)
    (m : (Fin 2 → ℝ) → Fin 2 → ℝ) (C : ℝ) :
    ¬ IsHomogeneousLMIFeasible (fun _ ↦ ![diagA1, diagA2]) m Ω C := by
  intro hfeas
  obtain ⟨hC, hpsd⟩ := (isHomogeneousLMIFeasible_def _ _ _ _).mp hfeas
  obtain ⟨x, hx⟩ := hΩ
  have h := hpsd x hx
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← add_assoc] at h
  exact diag_homogeneousLMI_infeasible hC (m x 0) (m x 1) h

/-- Inapplicability of the Section 2 feasible Lyapunov potential predicate
`IsFeasibleLyapunovPotential` on any nonempty spatial domain $\Omega$. -/
theorem diag_not_isFeasibleLyapunovPotential {Ω : Set (Fin 2 → ℝ)} (hΩ : Ω.Nonempty)
    (mBar : (Fin 2 → ℝ) → Fin 2 → ℝ) :
    ¬ IsFeasibleLyapunovPotential (fun _ ↦ ![diagA1, diagA2]) mBar Ω := by
  intro hfeas
  exact diag_not_isHomogeneousLMIFeasible hΩ _ 1
    (feasiblePotential_implies_homogeneousLMI hfeas zero_lt_one)

/-- Matrix-level infeasibility of the modified LMI incorporating $\mathcal{R} = -2\mathbf{B}$: for
every $C > 0$ and $m_1, m_2 \in \mathbb{R}$,
$-(C\mathbf{I} - 2\mathbf{B} + m_1\mathbf{A}^{(1)} + m_2\mathbf{A}^{(2)})$ is not positive
semidefinite. -/
theorem diag_modifiedLMI_infeasible {C : ℝ} (hC : 0 < C) (m₁ m₂ : ℝ) :
    ¬ (-(C • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (2 : ℝ) • diagB +
      m₁ • diagA1 + m₂ • diagA2)).PosSemidef := by
  intro hM
  have h0 := hM.dotProduct_mulVec_nonneg (Pi.single 0 1)
  have h2 := hM.dotProduct_mulVec_nonneg (Pi.single 2 1)
  simp [dotProduct, mulVec, Fin.sum_univ_three, diagB_apply, diagA1_apply,
    diagA2_apply] at h0 h2
  linarith

/-- Inapplicability of the Section 2 modified LMI predicate `IsModifiedLMIFeasible` with
$\mathcal{R} = -2\mathbf{B}$ on any nonempty spatial domain $\Omega$. -/
theorem diag_not_isModifiedLMIFeasible {Ω : Set (Fin 2 → ℝ)} (hΩ : Ω.Nonempty)
    (m : (Fin 2 → ℝ) → Fin 2 → ℝ) (C : ℝ) :
    ¬ IsModifiedLMIFeasible (fun _ ↦ ![diagA1, diagA2])
      (fun _ ↦ lmiRemainder (fun _ : Fin 2 ↦ 0) diagB) m Ω C := by
  intro hfeas
  obtain ⟨hC, hpsd⟩ := (isModifiedLMIFeasible_def _ _ _ _ _).mp hfeas
  obtain ⟨x, hx⟩ := hΩ
  have h := hpsd x hx
  rw [lmiRemainder_zero_dA, diagB_isSymm.eq] at h
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have heq : -(C • (1 : Matrix (Fin 3) (Fin 3) ℝ) + -(diagB + diagB) +
      (m x 0 • diagA1 + m x 1 • diagA2)) =
      -(C • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (2 : ℝ) • diagB +
        m x 0 • diagA1 + m x 1 • diagA2) := by
    ext i j; simp; ring
  rw [heq] at h
  exact diag_modifiedLMI_infeasible hC (m x 0) (m x 1) h

/-- Determinant of the coupling matrix $\mathbf{B}$: $\det(\mathbf{B}) = -1$. -/
theorem diagB_det_eq : diagB.det = -1 := by
  rw [Matrix.det_fin_three]; simp [diagB_apply]; norm_num

/-- Regularity of the coupling matrix $\mathbf{B}$: $\det(\mathbf{B}) \neq 0$. -/
theorem diagB_det_ne_zero : diagB.det ≠ 0 := by
  rw [diagB_det_eq]; norm_num

/-- Characteristic polynomial of $\mathbf{B}$:
$\chi_{\mathbf{B}}(X) = (X + 1)(X^2 - 3X + 1)$. -/
theorem diagB_charpoly : diagB.charpoly = (X + 1) * (X ^ 2 - 3 * X + 1) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]; simp [charmatrix, diagB_apply, map_ofNat]; ring

/-- The three real eigenvalues $-1$ and $(3 \pm \sqrt{5})/2$ are roots of $\chi_{\mathbf{B}}$. -/
theorem diagB_charpoly_roots :
    diagB.charpoly.eval (-1) = 0 ∧
      diagB.charpoly.eval ((3 + Real.sqrt 5) / 2) = 0 ∧
      diagB.charpoly.eval ((3 - Real.sqrt 5) / 2) = 0 := by
  rw [diagB_charpoly]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hcube : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by
    calc Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 := by ring
      _ = 5 * Real.sqrt 5 := by rw [hsq]
  refine ⟨by norm_num, ?_, ?_⟩ <;>
    · simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_ofNat, eval_one]
      ring_nf; rw [hcube, hsq]; ring

/-- Signs of the eigenvalues of $\mathbf{B}$: $-1 < 0 < (3 - \sqrt{5})/2 < (3 + \sqrt{5})/2$. -/
theorem diagB_eigenvalues_sign :
    (-1 : ℝ) < 0 ∧ 0 < (3 - Real.sqrt 5) / 2 ∧ 0 < (3 + Real.sqrt 5) / 2 := by
  have hlt : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hnonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  exact ⟨by norm_num, by linarith, by linarith⟩

/-- Failure of the structural stability condition (SSC): because $\det(\mathbf{B}) = -1 \neq 0$,
there is no invertible $3 \times 3$ matrix $\mathbf{P}$ conjugating $\mathbf{B}$ to a block
matrix $\mathrm{diag}(\mathbf{0}_{(3-r)\times(3-r)}, \overline{\mathbf{e}})$ with $r < 3$, and
hence no SSC block decomposition `sscTransformedB` with $r < 3$. -/
theorem diag_not_ssc {r : ℕ} (hr3 : r < 3)
    (eBar : Matrix (Fin r) (Fin r) ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ) (hP : IsUnit P) :
    let e := (finSumFinEquiv (m := 3 - r) (n := r)).trans (finCongr (Nat.sub_add_cancel hr3.le))
    P * diagB * P⁻¹ ≠ Matrix.reindex e e (Matrix.fromBlocks 0 0 0 eBar) := by
  intro e heq
  have hdet_eq := congr_arg Matrix.det heq
  have hnonempty : Nonempty (Fin (3 - r)) := ⟨⟨0, Nat.sub_pos_of_lt hr3⟩⟩
  have hdet_rhs : (Matrix.reindex e e (Matrix.fromBlocks 0 0 0 eBar)).det = 0 := by
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_zero, zero_mul]
  have hPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP)
  have hdet_inv : P.det * P⁻¹.det = 1 := by rw [← Matrix.det_mul, hPinv, Matrix.det_one]
  have hdet_lhs : (P * diagB * P⁻¹).det = -1 := by
    rw [Matrix.det_mul, Matrix.det_mul, diagB_det_eq]
    calc P.det * -1 * P⁻¹.det = -(P.det * P⁻¹.det) := by ring
      _ = -1 := by rw [hdet_inv]
  linarith

end MatricesAndInapplicability

section CharacteristicsBoundaryAndErratum

/-- Diagonal exponential weight matrix
$\mathcal{E}(\mu(\mathbf{x})) = \mathrm{diag}(\exp(\mu_1(\mathbf{x})),
\exp(\mu_2(\mathbf{x})), \exp(\mu_3(\mathbf{x})))$ (`\eqref{eq:lyapunov_gen_diag}`). -/
noncomputable def diagWeightMatrix (μ : Fin 3 → (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun i ↦ Real.exp (μ i x)

theorem diagWeightMatrix_def (μ : Fin 3 → (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    diagWeightMatrix μ x = Matrix.diagonal fun i ↦ Real.exp (μ i x) := by
  rw [diagWeightMatrix]

@[simp]
theorem diagWeightMatrix_apply (μ : Fin 3 → (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) (i j : Fin 3) :
    diagWeightMatrix μ x i j = if i = j then Real.exp (μ i x) else 0 := by
  simp [diagWeightMatrix, Matrix.diagonal_apply]

/-- Positive definiteness of $\mathcal{E}(\mu(\mathbf{x}))$ for all $\mu$ and $\mathbf{x}$. -/
theorem diagWeightMatrix_posDef (μ : Fin 3 → (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    (diagWeightMatrix μ x).PosDef := by
  rw [diagWeightMatrix_def]
  exact Matrix.PosDef.diagonal fun i ↦ Real.exp_pos (μ i x)

/-- Continuous diagonal-system weighted $L^2$ Lyapunov functional (`\eqref{eq:lyapunov_gen_diag}`):
$L(t) = \int_\Omega \mathbf{w}(t,\mathbf{x})^T \mathcal{E}(\mu(\mathbf{x}))
\mathbf{w}(t,\mathbf{x})\,\mathrm{d}\mathbf{x}$. -/
noncomputable def lyapunovDiag (Ω : Set (Fin 2 → ℝ)) (μ : Fin 3 → (Fin 2 → ℝ) → ℝ)
    (w : ℝ → (Fin 2 → ℝ) → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ω, w t x ⬝ᵥ (diagWeightMatrix μ x *ᵥ w t x)

theorem lyapunovDiag_def (Ω : Set (Fin 2 → ℝ)) (μ : Fin 3 → (Fin 2 → ℝ) → ℝ)
    (w : ℝ → (Fin 2 → ℝ) → Fin 3 → ℝ) (t : ℝ) :
    lyapunovDiag Ω μ w t = ∫ x in Ω, w t x ⬝ᵥ (diagWeightMatrix μ x *ᵥ w t x) := by
  rw [lyapunovDiag]

/-- Non-negativity of the continuous diagonal Lyapunov functional `lyapunovDiag`. -/
theorem lyapunovDiag_nonneg (Ω : Set (Fin 2 → ℝ)) (μ : Fin 3 → (Fin 2 → ℝ) → ℝ)
    (w : ℝ → (Fin 2 → ℝ) → Fin 3 → ℝ) (t : ℝ) :
    0 ≤ lyapunovDiag Ω μ w t := by
  rw [lyapunovDiag_def]
  refine integral_nonneg fun x ↦ ?_
  simp only [diagWeightMatrix_apply, dotProduct, mulVec, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_nonneg fun i _ ↦ by
    have hsq : w t x i * (Real.exp (μ i x) * w t x i) = Real.exp (μ i x) * (w t x i) ^ 2 := by ring
    rw [hsq]
    positivity

/-- Characteristic propagation vectors $\mathbf{a}_1 = (1,1)$, $\mathbf{a}_2 = (1,-1)$, and
$\mathbf{a}_3 = (-1,-1)$ on $\Omega = [0,1]^2$. -/
def diagRayVec (i : Fin 3) : Fin 2 → ℝ :=
  match i with | 0 => ![1, 1] | 1 => ![1, -1] | 2 => ![-1, -1]

@[simp]
theorem diagRayVec_apply (i : Fin 3) :
    diagRayVec i = match i with | 0 => ![1, 1] | 1 => ![1, -1] | 2 => ![-1, -1] := by
  rw [diagRayVec.eq_def]; fin_cases i <;> rfl

/-- The four sides of the unit square $\Omega = [0, 1] \times [0, 1]$. -/
inductive SquareSide | right | top | left | bottom deriving DecidableEq

/-- Outward unit normal vector $\mathbf{n}$ on each side of $\partial([0,1]^2)$. -/
def diagUnitNormal (s : SquareSide) : Fin 2 → ℝ :=
  match s with | .right => ![1, 0] | .top => ![0, 1] | .left => ![-1, 0] | .bottom => ![0, -1]

@[simp]
theorem diagUnitNormal_apply (s : SquareSide) :
    diagUnitNormal s = match s with
      | .right => ![1, 0] | .top => ![0, 1] | .left => ![-1, 0] | .bottom => ![0, -1] := by
  rw [diagUnitNormal.eq_def]; cases s <;> rfl

/-- Geometric subset of $\mathbb{R} \times \mathbb{R}$ corresponding to each side of
$\partial([0,1]^2)$. -/
def diagSideSet (s : SquareSide) : Set (ℝ × ℝ) :=
  match s with
    | .right => {p | p.1 = 1 ∧ p.2 ∈ Set.Icc 0 1}
    | .top => {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 = 1}
    | .left => {p | p.1 = 0 ∧ p.2 ∈ Set.Icc 0 1}
    | .bottom => {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 = 0}

@[simp]
theorem diagSideSet_apply (s : SquareSide) :
    diagSideSet s = match s with
      | .right => {p | p.1 = 1 ∧ p.2 ∈ Set.Icc 0 1}
      | .top => {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 = 1}
      | .left => {p | p.1 = 0 ∧ p.2 ∈ Set.Icc 0 1}
      | .bottom => {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 = 0} := by
  rw [diagSideSet.eq_def]; cases s <;> rfl

/-- Full boundary $\partial([0,1]^2)$ as the union of its four sides. -/
def diagSquareBoundary : Set (ℝ × ℝ) :=
  diagSideSet .right ∪ diagSideSet .top ∪ diagSideSet .left ∪ diagSideSet .bottom

/-- Normal characteristic speed $\mathbf{a}_i \cdot \mathbf{n}$ on each side of $[0,1]^2$. -/
def diagNormalDot (i : Fin 3) (s : SquareSide) : ℝ :=
  diagRayVec i ⬝ᵥ diagUnitNormal s

/-- Exact normal products $\mathbf{a}_i \cdot \mathbf{n}$ across all three characteristic
directions and all four sides of $[0,1]^2$. -/
theorem diagNormalDot_values :
    (diagNormalDot 0 .right = 1 ∧ diagNormalDot 0 .top = 1 ∧
      diagNormalDot 0 .left = -1 ∧ diagNormalDot 0 .bottom = -1) ∧
    (diagNormalDot 1 .right = 1 ∧ diagNormalDot 1 .top = -1 ∧
      diagNormalDot 1 .left = -1 ∧ diagNormalDot 1 .bottom = 1) ∧
    (diagNormalDot 2 .right = -1 ∧ diagNormalDot 2 .top = -1 ∧
      diagNormalDot 2 .left = 1 ∧ diagNormalDot 2 .bottom = 1) := by
  simp only [diagNormalDot, dotProduct, Fin.sum_univ_two, diagRayVec_apply, diagUnitNormal_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- Outflow boundary $\Gamma_i^+ \subseteq \partial([0,1]^2)$ where
$\mathbf{a}_i \cdot \mathbf{n} > 0$. -/
def diagOutflowBoundary (i : Fin 3) : Set (ℝ × ℝ) :=
  match i with
    | 0 => diagSideSet .right ∪ diagSideSet .top
    | 1 => diagSideSet .right ∪ diagSideSet .bottom
    | 2 => diagSideSet .left ∪ diagSideSet .bottom

/-- Inflow boundary $\Gamma_i^- \subseteq \partial([0,1]^2)$ where
$\mathbf{a}_i \cdot \mathbf{n} < 0$. -/
def diagInflowBoundary (i : Fin 3) : Set (ℝ × ℝ) :=
  match i with
    | 0 => diagSideSet .left ∪ diagSideSet .bottom
    | 1 => diagSideSet .left ∪ diagSideSet .top
    | 2 => diagSideSet .right ∪ diagSideSet .top

/-- Controlled part $\mathcal{C}_i \subseteq \Gamma_i^-$ of the inflow boundary. -/
def diagControlBoundary (i : Fin 3) : Set (ℝ × ℝ) :=
  match i with | 0 => diagSideSet .left | 1 => diagSideSet .left | 2 => diagSideSet .top

/-- Homogeneous (zero-BC) part $\mathcal{Z}_i \subseteq \Gamma_i^-$ of the inflow boundary. -/
def diagZeroBoundary (i : Fin 3) : Set (ℝ × ℝ) :=
  match i with | 0 => diagSideSet .bottom | 1 => diagSideSet .top | 2 => diagSideSet .right

/-- Each component's outflow and inflow sets cover $\partial([0,1]^2)$. -/
theorem diagBoundarySplit_union (i : Fin 3) :
    diagOutflowBoundary i ∪ diagInflowBoundary i = diagSquareBoundary := by
  fin_cases i <;>
    · ext p; simp only [diagOutflowBoundary, diagInflowBoundary, diagSquareBoundary, Set.mem_union]
      tauto

/-- Each component's inflow boundary splits as $\Gamma_i^- = \mathcal{C}_i \cup \mathcal{Z}_i$. -/
theorem diagInflowBoundary_eq_control_union_zero (i : Fin 3) :
    diagInflowBoundary i = diagControlBoundary i ∪ diagZeroBoundary i := by
  fin_cases i <;> simp [diagInflowBoundary, diagControlBoundary, diagZeroBoundary, Set.union_comm]

/-- Exponential Lyapunov weight exponents $\mu_1, \mu_2, \mu_3$ on $\mathbb{R}^2$:
$\mu_1(x,y) = y - (C_L + 3)x$, $\mu_2(x,y) = y - (C_L + 1)x$, and $\mu_3(x,y) = y + (C_L + 1)x$. -/
def diagWeight (cL : ℝ) (i : Fin 3) (x y : ℝ) : ℝ :=
  match i with
    | 0 => y - (cL + 3) * x | 1 => y - (cL + 1) * x | 2 => y + (cL + 1) * x

@[simp]
theorem diagWeight_apply (cL : ℝ) (i : Fin 3) (x y : ℝ) :
    diagWeight cL i x y = match i with
      | 0 => y - (cL + 3) * x | 1 => y - (cL + 1) * x | 2 => y + (cL + 1) * x := by
  rw [diagWeight.eq_def]; fin_cases i <;> rfl

/-- Equivalence between the simplified weight formulas and the expanded forms written in the
paper. -/
theorem diagWeight_eq_paper_form (cL x y : ℝ) :
    diagWeight cL 0 x y = y - x - (cL + 2) * x ∧
      diagWeight cL 1 x y = y + x - (cL + 2) * x ∧
      diagWeight cL 2 x y = y - x + (cL + 2) * x := by
  simp only [diagWeight_apply]; refine ⟨by ring, by ring, by ring⟩

/-- Characteristic transport identity $\mathbf{a}_i \cdot \nabla \mu_i(x,y) + 2 = -C_L$ verified
via the Fréchet derivative of $(x,y) \mapsto \mu_i(x,y)$. -/
theorem diagWeight_transport_eq (cL : ℝ) (i : Fin 3) (x y : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ ↦ diagWeight cL i p.1 p.2) (x, y)
      (diagRayVec i 0, diagRayVec i 1) + 2 = -cL := by
  fin_cases i
  · change (fderiv ℝ (fun p : ℝ × ℝ ↦ diagWeight cL 0 p.1 p.2) (x, y))
        (diagRayVec 0 0, diagRayVec 0 1) + 2 = -cL
    have hf : HasFDerivAt (fun p : ℝ × ℝ ↦ diagWeight cL 0 p.1 p.2)
        (ContinuousLinearMap.snd ℝ ℝ ℝ - (cL + 3) • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) := by
      simpa [diagWeight_apply] using (hasFDerivAt_snd (𝕜 := ℝ) (p := (x, y))).fun_sub
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := (x, y))).const_smul (cL + 3))
    rw [hf.fderiv]; simp [diagRayVec_apply]; ring
  · change (fderiv ℝ (fun p : ℝ × ℝ ↦ diagWeight cL 1 p.1 p.2) (x, y))
        (diagRayVec 1 0, diagRayVec 1 1) + 2 = -cL
    have hf : HasFDerivAt (fun p : ℝ × ℝ ↦ diagWeight cL 1 p.1 p.2)
        (ContinuousLinearMap.snd ℝ ℝ ℝ - (cL + 1) • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) := by
      simpa [diagWeight_apply] using (hasFDerivAt_snd (𝕜 := ℝ) (p := (x, y))).fun_sub
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := (x, y))).const_smul (cL + 1))
    rw [hf.fderiv]; simp [diagRayVec_apply]; ring
  · change (fderiv ℝ (fun p : ℝ × ℝ ↦ diagWeight cL 2 p.1 p.2) (x, y))
        (diagRayVec 2 0, diagRayVec 2 1) + 2 = -cL
    have hf : HasFDerivAt (fun p : ℝ × ℝ ↦ diagWeight cL 2 p.1 p.2)
        (ContinuousLinearMap.snd ℝ ℝ ℝ + (cL + 1) • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) := by
      simpa [diagWeight_apply] using (hasFDerivAt_snd (𝕜 := ℝ) (p := (x, y))).fun_add
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := (x, y))).const_smul (cL + 1))
    rw [hf.fderiv]; simp [diagRayVec_apply]; ring

/-- Explicit coordinate expansion of $-\mathbf{w}^T(\mathbf{B}^T\mathcal{E} +
\mathcal{E}\mathbf{B})\mathbf{w}$ for $\mathcal{E} = \mathrm{diag}(e_1, e_2, e_3)$. -/
private lemma diagB_quadForm_expand (e₁ e₂ e₃ : ℝ) (w : Fin 3 → ℝ) :
    -(w ⬝ᵥ ((diagBᵀ * Matrix.diagonal ![e₁, e₂, e₃] +
        Matrix.diagonal ![e₁, e₂, e₃] * diagB) *ᵥ w)) =
      2 * e₁ * (w 0) ^ 2 - 4 * e₂ * (w 1) ^ 2 +
        2 * (e₂ + e₃) * w 1 * w 2 - 2 * e₃ * (w 2) ^ 2 := by
  simp [dotProduct, mulVec, Fin.sum_univ_three, diagB_apply]; ring

/-- Explicit coordinate expansion of $\mathbf{w}^T\mathcal{E}\mathbf{w}$ for
$\mathcal{E} = \mathrm{diag}(e_1, e_2, e_3)$. -/
private lemma diag_quadForm_expand (e₁ e₂ e₃ : ℝ) (w : Fin 3 → ℝ) :
    w ⬝ᵥ (Matrix.diagonal ![e₁, e₂, e₃] *ᵥ w) =
      e₁ * (w 0) ^ 2 + e₂ * (w 1) ^ 2 + e₃ * (w 2) ^ 2 := by
  simp [dotProduct, mulVec, Fin.sum_univ_three]; ring

/-- Exact necessary and sufficient condition for the uniform factor-$2$ coupling bound
$-\mathbf{w}^T(\mathbf{B}^T\mathcal{E} + \mathcal{E}\mathbf{B})\mathbf{w} \le
2\mathbf{w}^T\mathcal{E}\mathbf{w}$ on positive diagonal weights
$\mathcal{E} = \mathrm{diag}(e_1, e_2, e_3)$: $e_2/e_3 + e_3/e_2 \le 22$. -/
theorem diagB_quadForm_le_two_iff {e₁ e₂ e₃ : ℝ} (_he₁ : 0 < e₁) (he₂ : 0 < e₂) (he₃ : 0 < e₃) :
    (∀ w : Fin 3 → ℝ,
      -(w ⬝ᵥ ((diagBᵀ * Matrix.diagonal ![e₁, e₂, e₃] +
          Matrix.diagonal ![e₁, e₂, e₃] * diagB) *ᵥ w)) ≤
        2 * (w ⬝ᵥ (Matrix.diagonal ![e₁, e₂, e₃] *ᵥ w))) ↔
      e₂ / e₃ + e₃ / e₂ ≤ 22 := by
  have he23 : 0 < e₂ * e₃ := mul_pos he₂ he₃
  have hid_ratio : (e₂ / e₃ + e₃ / e₂) * (e₂ * e₃) = e₂ ^ 2 + e₃ ^ 2 := by
    calc (e₂ / e₃ + e₃ / e₂) * (e₂ * e₃)
        = (e₂ / e₃ * e₃) * e₂ + (e₃ / e₂ * e₂) * e₃ := by ring
      _ = e₂ ^ 2 + e₃ ^ 2 := by
        rw [div_mul_cancel₀ _ he₃.ne', div_mul_cancel₀ _ he₂.ne']; ring
  have hid_sq (w : Fin 3 → ℝ) :
      (6 * e₂) * (6 * e₂ * (w 1) ^ 2 - 2 * (e₂ + e₃) * w 1 * w 2 + 4 * e₃ * (w 2) ^ 2) =
        (6 * e₂ * w 1 - (e₂ + e₃) * w 2) ^ 2 +
          (22 * (e₂ * e₃) - (e₂ ^ 2 + e₃ ^ 2)) * (w 2) ^ 2 := by ring
  constructor
  · intro hall
    let w₀ : Fin 3 → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then e₂ + e₃ else 6 * e₂
    have h := hall w₀
    rw [diagB_quadForm_expand, diag_quadForm_expand] at h
    simp only [w₀, ↓reduceIte, Fin.reduceEq] at h
    have hscaled : 0 ≤ (6 * e₂) *
        (6 * e₂ * (e₂ + e₃) ^ 2 - 2 * (e₂ + e₃) * (e₂ + e₃) * (6 * e₂) +
          4 * e₃ * (6 * e₂) ^ 2) := mul_nonneg (by linarith) (by linarith)
    have hsq0 : (6 * e₂) *
        (6 * e₂ * (e₂ + e₃) ^ 2 - 2 * (e₂ + e₃) * (e₂ + e₃) * (6 * e₂) +
          4 * e₃ * (6 * e₂) ^ 2) =
        (22 * (e₂ * e₃) - (e₂ ^ 2 + e₃ ^ 2)) * (36 * e₂ ^ 2) := by ring
    rw [hsq0] at hscaled
    have hdisc : 0 ≤ 22 * (e₂ * e₃) - (e₂ ^ 2 + e₃ ^ 2) :=
      nonneg_of_mul_nonneg_left hscaled (by positivity : 0 < 36 * e₂ ^ 2)
    have hle_mul : (e₂ / e₃ + e₃ / e₂) * (e₂ * e₃) ≤ 22 * (e₂ * e₃) := by linarith
    exact le_of_mul_le_mul_right hle_mul he23
  · intro h22 w
    rw [diagB_quadForm_expand, diag_quadForm_expand]
    have hdisc : 0 ≤ 22 * (e₂ * e₃) - (e₂ ^ 2 + e₃ ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_right h22 he23.le; linarith
    have hscaled : 0 ≤ (6 * e₂) *
        (6 * e₂ * (w 1) ^ 2 - 2 * (e₂ + e₃) * w 1 * w 2 + 4 * e₃ * (w 2) ^ 2) := by
      rw [hid_sq]; exact add_nonneg (sq_nonneg _) (mul_nonneg hdisc (sq_nonneg _))
    have h23 := nonneg_of_mul_nonneg_right hscaled (by linarith : 0 < 6 * e₂)
    linarith

/-- Counterexample refuting the inequality
$-\mathbf{w}^T(\mathbf{B}^T\mathcal{E}+\mathcal{E}\mathbf{B})\mathbf{w} \le
2\mathbf{w}^T\mathcal{E}\mathbf{w}$ for general positive diagonal matrices
$\mathcal{E} = \mathrm{diag}(e_1, e_2, e_3)$: for $(e_1, e_2, e_3) = (1, 1, 25)$ and
$\mathbf{w} = (0, 26, 6)$, the left-hand side is $3608$ while the right-hand side is $3152$. -/
theorem erratum_diagB_quadForm_counterexample :
    ¬ (∀ (e₁ e₂ e₃ : ℝ) (w : Fin 3 → ℝ), 0 < e₁ → 0 < e₂ → 0 < e₃ →
      -(w ⬝ᵥ ((diagBᵀ * Matrix.diagonal ![e₁, e₂, e₃] +
          Matrix.diagonal ![e₁, e₂, e₃] * diagB) *ᵥ w)) ≤
        2 * (w ⬝ᵥ (Matrix.diagonal ![e₁, e₂, e₃] *ᵥ w))) := by
  intro hall
  have h := hall 1 1 25 ![0, 26, 6] (by norm_num) (by norm_num) (by norm_num)
  rw [diagB_quadForm_expand, diag_quadForm_expand] at h
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h; norm_num at h

/-- Counterexample on the paper's own exponential weight matrix $\mathcal{E}(\mu(1,0))$ at
$C_L = 4$ and $\mathbf{w} = (0, e^5, 1)$, showing the factor-$2$ coupling inequality fails
directly in the paper's stabilization setup. -/
theorem erratum_diagB_quadForm_weight_counterexample :
    let cL : ℝ := 4
    let E := Matrix.diagonal ![Real.exp (diagWeight cL 0 1 0),
      Real.exp (diagWeight cL 1 1 0), Real.exp (diagWeight cL 2 1 0)]
    let w : Fin 3 → ℝ := ![0, Real.exp 5, 1]
    2 * (w ⬝ᵥ (E *ᵥ w)) < -(w ⬝ᵥ ((diagBᵀ * E + E * diagB) *ᵥ w)) := by
  dsimp only
  rw [diagB_quadForm_expand, diag_quadForm_expand]
  simp only [diagWeight_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hexp5 : Real.exp (-5) * Real.exp 5 = 1 := by
    rw [← Real.exp_add, show (-5 : ℝ) + 5 = 0 by norm_num, Real.exp_zero]
  have hexp10 : Real.exp (-5) * Real.exp 5 ^ 2 = Real.exp 5 := by
    calc Real.exp (-5) * Real.exp 5 ^ 2 = (Real.exp (-5) * Real.exp 5) * Real.exp 5 := by ring
      _ = Real.exp 5 := by rw [hexp5, one_mul]
  have hge6 : (6 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp (5 : ℝ)]
  have hpos : 0 < Real.exp 5 := Real.exp_pos 5
  rw [show (0 : ℝ) - (4 + 1) * 1 = -5 by norm_num, show (0 : ℝ) + (4 + 1) * 1 = 5 by norm_num]
  calc
    2 * (Real.exp (0 - (4 + 3) * 1) * 0 ^ 2 + Real.exp (-5) * Real.exp 5 ^ 2 +
        Real.exp 5 * 1 ^ 2)
      = 4 * Real.exp 5 := by rw [hexp10]; ring
    _ < 2 * Real.exp 5 * (Real.exp 5 - 5) + 2 + 4 * Real.exp 5 := by nlinarith
    _ = 2 * Real.exp (0 - (4 + 3) * 1) * 0 ^ 2 - 4 * Real.exp (-5) * Real.exp 5 ^ 2 +
        2 * (Real.exp (-5) + Real.exp 5) * Real.exp 5 * 1 - 2 * Real.exp 5 * 1 ^ 2 := by
          have h4 : 4 * Real.exp (-5) * Real.exp 5 ^ 2 = 4 * Real.exp 5 := by linarith
          have hcross : 2 * (Real.exp (-5) + Real.exp 5) * Real.exp 5 * 1 =
              2 * (Real.exp (-5) * Real.exp 5) + 2 * Real.exp 5 ^ 2 := by ring
          rw [h4, hcross, hexp5]; ring

/-- Sharp repaired quadratic-form bound for $\mathbf{B}$ under arbitrary positive diagonal
weights $\mathcal{E} = \mathrm{diag}(e_1, e_2, e_3)$:
$-\mathbf{w}^T(\mathbf{B}^T\mathcal{E} + \mathcal{E}\mathbf{B})\mathbf{w} \le
\max(2, e_2/e_3 + e_3/e_2)\,\mathbf{w}^T\mathcal{E}\mathbf{w}$. -/
theorem diagB_quadForm_sharp_bound {e₁ e₂ e₃ : ℝ} (he₁ : 0 < e₁) (he₂ : 0 < e₂) (he₃ : 0 < e₃)
    (w : Fin 3 → ℝ) :
    -(w ⬝ᵥ ((diagBᵀ * Matrix.diagonal ![e₁, e₂, e₃] +
        Matrix.diagonal ![e₁, e₂, e₃] * diagB) *ᵥ w)) ≤
      max 2 (e₂ / e₃ + e₃ / e₂) * (w ⬝ᵥ (Matrix.diagonal ![e₁, e₂, e₃] *ᵥ w)) := by
  rw [diagB_quadForm_expand, diag_quadForm_expand]
  set cB : ℝ := max 2 (e₂ / e₃ + e₃ / e₂)
  have hcB2 : 2 ≤ cB := le_max_left _ _
  have hcB_ratio : e₂ / e₃ + e₃ / e₂ ≤ cB := le_max_right _ _
  have he23_pos : 0 < e₂ * e₃ := mul_pos he₂ he₃
  have hratio_mul : e₂ ^ 2 + e₃ ^ 2 ≤ cB * (e₂ * e₃) := by
    have hmul := mul_le_mul_of_nonneg_right hcB_ratio he23_pos.le
    have hid : (e₂ / e₃ + e₃ / e₂) * (e₂ * e₃) = e₂ ^ 2 + e₃ ^ 2 := by
      calc (e₂ / e₃ + e₃ / e₂) * (e₂ * e₃)
          = (e₂ / e₃ * e₃) * e₂ + (e₃ / e₂ * e₂) * e₃ := by ring
        _ = e₂ ^ 2 + e₃ ^ 2 := by
          rw [div_mul_cancel₀ _ he₃.ne', div_mul_cancel₀ _ he₂.ne']; ring
    linarith
  have hdisc : 0 ≤ (cB ^ 2 + 6 * cB + 6) * (e₂ * e₃) - (e₂ ^ 2 + e₃ ^ 2) := by
    have hcB_quad : cB ≤ cB ^ 2 + 6 * cB + 6 := by nlinarith
    nlinarith
  have hcB4_pos : 0 < (cB + 4) * e₂ := mul_pos (by linarith) he₂
  have hscaled : 0 ≤ ((cB + 4) * e₂) *
      ((cB + 4) * e₂ * (w 1) ^ 2 - 2 * (e₂ + e₃) * w 1 * w 2 + (cB + 2) * e₃ * (w 2) ^ 2) := by
    have hid : ((cB + 4) * e₂) *
        ((cB + 4) * e₂ * (w 1) ^ 2 - 2 * (e₂ + e₃) * w 1 * w 2 + (cB + 2) * e₃ * (w 2) ^ 2) =
        ((cB + 4) * e₂ * w 1 - (e₂ + e₃) * w 2) ^ 2 +
          ((cB ^ 2 + 6 * cB + 6) * (e₂ * e₃) - (e₂ ^ 2 + e₃ ^ 2)) * (w 2) ^ 2 := by ring
    rw [hid]; exact add_nonneg (sq_nonneg _) (mul_nonneg hdisc (sq_nonneg _))
  have h23 := nonneg_of_mul_nonneg_right hscaled hcB4_pos
  have h0 : 0 ≤ (cB - 2) * e₁ * (w 0) ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) he₁.le) (sq_nonneg _)
  linarith

/-- On the equal-weight locus $e_2 = e_3 \neq 0$, the sharp constant
$\max(2, e_2/e_3 + e_3/e_2)$ reduces to $2$. -/
private lemma diagB_quadForm_eq_two_of_eq {e : ℝ} (he : e ≠ 0) :
    max 2 (e / e + e / e) = 2 := by
  rw [div_self he]; norm_num

end CharacteristicsBoundaryAndErratum

section BoundaryFeedbackControl

/-- Boundary control normalization constant
$C(C_L) = 2(e - 1) + \frac{e}{C_L + 1}(\exp(C_L + 1) - 1)$. -/
noncomputable def diagControlGain (cL : ℝ) : ℝ :=
  2 * (Real.exp 1 - 1) + (Real.exp 1 / (cL + 1)) * (Real.exp (cL + 1) - 1)

theorem diagControlGain_def (cL : ℝ) :
    diagControlGain cL =
      2 * (Real.exp 1 - 1) + (Real.exp 1 / (cL + 1)) * (Real.exp (cL + 1) - 1) := by
  rw [diagControlGain]

/-- Exact boundary-integral derivation of $C(C_L)$ over $\mathcal{C}_1, \mathcal{C}_2,
\mathcal{C}_3$. -/
theorem diagControlGain_eq_integral {cL : ℝ} (hcL : 0 < cL) :
    diagControlGain cL =
      -(∫ y in (0 : ℝ)..1, diagNormalDot 0 .left * Real.exp (diagWeight cL 0 0 y)) -
        (∫ y in (0 : ℝ)..1, diagNormalDot 1 .left * Real.exp (diagWeight cL 1 0 y)) -
        (∫ x in (0 : ℝ)..1, diagNormalDot 2 .top * Real.exp (diagWeight cL 2 x 1)) := by
  have hv := diagNormalDot_values
  rw [hv.1.2.2.1, hv.2.1.2.2.1, hv.2.2.2.1]
  simp only [diagWeight_apply, mul_zero, sub_zero, neg_one_mul, intervalIntegral.integral_neg]
  have hint_y : (∫ y in (0 : ℝ)..1, Real.exp y) = Real.exp 1 - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ Real.hasDerivAt_exp y)
      (Real.continuous_exp.intervalIntegrable 0 1), Real.exp_zero]
  have hcL1 : cL + 1 ≠ 0 := by linarith
  have hint_x : (∫ x in (0 : ℝ)..1, Real.exp (1 + (cL + 1) * x)) =
      (Real.exp 1 / (cL + 1)) * (Real.exp (cL + 1) - 1) := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Real.exp (1 + (cL + 1) * t) / (cL + 1))
          (Real.exp (1 + (cL + 1) * x)) x := by
      intro x _
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 + (cL + 1) * t) (cL + 1) x := by
        simpa using ((hasDerivAt_id x).const_mul (cL + 1)).const_add 1
      have hexp := (Real.hasDerivAt_exp _).comp x hlin
      simpa [mul_div_cancel_right₀ _ hcL1] using hexp.div_const (cL + 1)
    have hint_cont : IntervalIntegrable (fun x : ℝ ↦ Real.exp (1 + (cL + 1) * x)) volume 0 1 :=
      (Real.continuous_exp.comp
        (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_cont]
    simp only [mul_one, mul_zero, add_zero, Real.exp_add]; ring
  rw [hint_y, hint_x, diagControlGain_def]; ring

/-- Strict positivity of the boundary control gain $C(C_L) > 0$ for every $C_L > 0$. -/
theorem diagControlGain_pos {cL : ℝ} (hcL : 0 < cL) : 0 < diagControlGain cL := by
  rw [diagControlGain_def]
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hec : 1 < Real.exp (cL + 1) := Real.one_lt_exp_iff.mpr (by linarith)
  have h1 : 0 < 2 * (Real.exp 1 - 1) := by linarith
  have h2 : 0 < (Real.exp 1 / (cL + 1)) * (Real.exp (cL + 1) - 1) :=
    mul_pos (div_pos (Real.exp_pos 1) (by linarith)) (by linarith)
  linarith

/-- Outflow boundary weighted $L^2$ flux integral $\mathcal{I}(t)$ across $\Gamma_1^+,
\Gamma_2^+, \Gamma_3^+$. -/
noncomputable def diagOutflowIntegral (cL : ℝ) (w : Fin 3 → ℝ → ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    (w 0 1 s ^ 2 * Real.exp (diagWeight cL 0 1 s) +
      w 0 s 1 ^ 2 * Real.exp (diagWeight cL 0 s 1) +
      w 1 s 0 ^ 2 * Real.exp (diagWeight cL 1 s 0) +
      w 1 1 s ^ 2 * Real.exp (diagWeight cL 1 1 s) +
      w 2 s 0 ^ 2 * Real.exp (diagWeight cL 2 s 0) +
      w 2 0 s ^ 2 * Real.exp (diagWeight cL 2 0 s))

/-- Non-negativity of the outflow boundary flux integral $\mathcal{I}(t) \ge 0$. -/
theorem diagOutflowIntegral_nonneg (cL : ℝ) (w : Fin 3 → ℝ → ℝ → ℝ) :
    0 ≤ diagOutflowIntegral cL w := by
  refine intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1) fun s _ ↦ ?_
  positivity

/-- Weighted boundary integral $\int_{\text{side}} w_i^2 (\mathbf{a}_i\cdot\mathbf{n})
\exp(\mu_i)\,\mathrm{d}s$ along one side of $\partial([0,1]^2)$. -/
noncomputable def diagSideBoundaryIntegral (cL : ℝ) (w : Fin 3 → ℝ → ℝ → ℝ)
    (i : Fin 3) (s : SquareSide) : ℝ :=
  match s with
    | .right => ∫ y in (0 : ℝ)..1,
        w i 1 y ^ 2 * diagNormalDot i .right * Real.exp (diagWeight cL i 1 y)
    | .top => ∫ x in (0 : ℝ)..1,
        w i x 1 ^ 2 * diagNormalDot i .top * Real.exp (diagWeight cL i x 1)
    | .left => ∫ y in (0 : ℝ)..1,
        w i 0 y ^ 2 * diagNormalDot i .left * Real.exp (diagWeight cL i 0 y)
    | .bottom => ∫ x in (0 : ℝ)..1,
        w i x 0 ^ 2 * diagNormalDot i .bottom * Real.exp (diagWeight cL i x 0)

/-- Total inward-minus-outward weighted boundary integral
$-\sum_{i=1}^3 \int_{\partial([0,1]^2)} w_i^2 (\mathbf{a}_i\cdot\mathbf{n})\exp(\mu_i)\,
\mathrm{d}s$ summed over all four sides of $[0,1]^2$. -/
noncomputable def diagTotalBoundaryIntegral (cL : ℝ) (w : Fin 3 → ℝ → ℝ → ℝ) : ℝ :=
  -(∑ i : Fin 3,
      (diagSideBoundaryIntegral cL w i .right + diagSideBoundaryIntegral cL w i .top +
        diagSideBoundaryIntegral cL w i .left + diagSideBoundaryIntegral cL w i .bottom))

theorem diagTotalBoundaryIntegral_def (cL : ℝ) (w : Fin 3 → ℝ → ℝ → ℝ) :
    diagTotalBoundaryIntegral cL w =
      -(∑ i : Fin 3,
          (diagSideBoundaryIntegral cL w i .right + diagSideBoundaryIntegral cL w i .top +
            diagSideBoundaryIntegral cL w i .left + diagSideBoundaryIntegral cL w i .bottom)) := by
  rw [diagTotalBoundaryIntegral]

/-- Net boundary energy flux $C(C_L) u^2 - \mathcal{I}$ when control $u$ is applied uniformly on
$\mathcal{C}_1, \mathcal{C}_2, \mathcal{C}_3$ and homogeneous boundary data are imposed on
$\mathcal{Z}_1, \mathcal{Z}_2, \mathcal{Z}_3$. -/
noncomputable def diagBoundaryFlux (cL u fluxOut : ℝ) : ℝ :=
  diagControlGain cL * u ^ 2 - fluxOut

theorem diagBoundaryFlux_def (cL u fluxOut : ℝ) :
    diagBoundaryFlux cL u fluxOut = diagControlGain cL * u ^ 2 - fluxOut := by
  rw [diagBoundaryFlux]

private lemma intervalIntegral_congr_Icc {f g : ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = g x) :
    (∫ x in (0 : ℝ)..1, f x) = ∫ x in (0 : ℝ)..1, g x :=
  intervalIntegral.integral_congr fun x hx ↦
    h x (by rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hx; exact hx)

/-- Exact boundary-flux identity (`\eqref{ineq:boundary_control2}`–`\eqref{eq:u_bc}`, lines
787–805): when $w_1, w_2, w_3$ vanish on $\mathcal{Z}_1, \mathcal{Z}_2, \mathcal{Z}_3$ and equal
$u$ on $\mathcal{C}_1, \mathcal{C}_2, \mathcal{C}_3$, the total weighted boundary integral over the
four sides of $[0,1]^2$ equals $C(C_L) u^2 - \mathcal{I}$. -/
theorem diagTotalBoundaryIntegral_eq_diagBoundaryFlux {cL u : ℝ} (hcL : 0 < cL)
    {w : Fin 3 → ℝ → ℝ → ℝ}
    (hz0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, w 0 x 0 = 0)
    (hz1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, w 1 x 1 = 0)
    (hz2 : ∀ y ∈ Set.Icc (0 : ℝ) 1, w 2 1 y = 0)
    (hc0 : ∀ y ∈ Set.Icc (0 : ℝ) 1, w 0 0 y = u)
    (hc1 : ∀ y ∈ Set.Icc (0 : ℝ) 1, w 1 0 y = u)
    (hc2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, w 2 x 1 = u)
    (hint0r : IntervalIntegrable
      (fun s ↦ w 0 1 s ^ 2 * Real.exp (diagWeight cL 0 1 s)) volume 0 1)
    (hint0t : IntervalIntegrable
      (fun s ↦ w 0 s 1 ^ 2 * Real.exp (diagWeight cL 0 s 1)) volume 0 1)
    (hint1b : IntervalIntegrable
      (fun s ↦ w 1 s 0 ^ 2 * Real.exp (diagWeight cL 1 s 0)) volume 0 1)
    (hint1r : IntervalIntegrable
      (fun s ↦ w 1 1 s ^ 2 * Real.exp (diagWeight cL 1 1 s)) volume 0 1)
    (hint2b : IntervalIntegrable
      (fun s ↦ w 2 s 0 ^ 2 * Real.exp (diagWeight cL 2 s 0)) volume 0 1)
    (hint2l : IntervalIntegrable
      (fun s ↦ w 2 0 s ^ 2 * Real.exp (diagWeight cL 2 0 s)) volume 0 1) :
    diagTotalBoundaryIntegral cL w = diagBoundaryFlux cL u (diagOutflowIntegral cL w) := by
  have hv := diagNormalDot_values
  have h0b : diagSideBoundaryIntegral cL w 0 .bottom = 0 := by
    rw [diagSideBoundaryIntegral, intervalIntegral_congr_Icc (g := fun _ ↦ 0)
      (fun x hx ↦ by simp [hz0 x hx]), intervalIntegral.integral_zero]
  have h1t : diagSideBoundaryIntegral cL w 1 .top = 0 := by
    rw [diagSideBoundaryIntegral, intervalIntegral_congr_Icc (g := fun _ ↦ 0)
      (fun x hx ↦ by simp [hz1 x hx]), intervalIntegral.integral_zero]
  have h2r : diagSideBoundaryIntegral cL w 2 .right = 0 := by
    rw [diagSideBoundaryIntegral, intervalIntegral_congr_Icc (g := fun _ ↦ 0)
      (fun y hy ↦ by simp [hz2 y hy]), intervalIntegral.integral_zero]
  have h0l : diagSideBoundaryIntegral cL w 0 .left =
      u ^ 2 * ∫ y in (0 : ℝ)..1, diagNormalDot 0 .left * Real.exp (diagWeight cL 0 0 y) := by
    rw [diagSideBoundaryIntegral, intervalIntegral_congr_Icc
      (fun y hy ↦ by rw [hc0 y hy, mul_assoc]), intervalIntegral.integral_const_mul]
  have h1l : diagSideBoundaryIntegral cL w 1 .left =
      u ^ 2 * ∫ y in (0 : ℝ)..1, diagNormalDot 1 .left * Real.exp (diagWeight cL 1 0 y) := by
    rw [diagSideBoundaryIntegral, intervalIntegral_congr_Icc
      (fun y hy ↦ by rw [hc1 y hy, mul_assoc]), intervalIntegral.integral_const_mul]
  have h2t : diagSideBoundaryIntegral cL w 2 .top =
      u ^ 2 * ∫ x in (0 : ℝ)..1, diagNormalDot 2 .top * Real.exp (diagWeight cL 2 x 1) := by
    rw [diagSideBoundaryIntegral, intervalIntegral_congr_Icc
      (fun x hx ↦ by rw [hc2 x hx, mul_assoc]), intervalIntegral.integral_const_mul]
  have hout : diagOutflowIntegral cL w =
      (∫ s in (0 : ℝ)..1, w 0 1 s ^ 2 * Real.exp (diagWeight cL 0 1 s)) +
      (∫ s in (0 : ℝ)..1, w 0 s 1 ^ 2 * Real.exp (diagWeight cL 0 s 1)) +
      (∫ s in (0 : ℝ)..1, w 1 s 0 ^ 2 * Real.exp (diagWeight cL 1 s 0)) +
      (∫ s in (0 : ℝ)..1, w 1 1 s ^ 2 * Real.exp (diagWeight cL 1 1 s)) +
      (∫ s in (0 : ℝ)..1, w 2 s 0 ^ 2 * Real.exp (diagWeight cL 2 s 0)) +
      (∫ s in (0 : ℝ)..1, w 2 0 s ^ 2 * Real.exp (diagWeight cL 2 0 s)) := by
    unfold diagOutflowIntegral
    rw [intervalIntegral.integral_add ((((hint0r.add hint0t).add hint1b).add hint1r).add hint2b)
        hint2l,
      intervalIntegral.integral_add (((hint0r.add hint0t).add hint1b).add hint1r) hint2b,
      intervalIntegral.integral_add ((hint0r.add hint0t).add hint1b) hint1r,
      intervalIntegral.integral_add (hint0r.add hint0t) hint1b,
      intervalIntegral.integral_add hint0r hint0t]
  rw [diagTotalBoundaryIntegral_def, Fin.sum_univ_three, h0b, h1t, h2r, h0l, h1l, h2t]
  simp only [diagSideBoundaryIntegral, hv.1.1, hv.1.2.1, hv.2.1.1, hv.2.1.2.2.2,
    hv.2.2.2.2.1, hv.2.2.2.2.2, mul_one]
  rw [diagBoundaryFlux_def, diagControlGain_eq_integral hcL, hout]
  ring

/-- Boundary control admissibility condition: if $u^2 \le \mathcal{I} / C(C_L)$ with $C_L > 0$,
then the net boundary energy flux is non-positive. -/
theorem diagBoundaryFlux_nonpos_of_le {cL u fluxOut : ℝ} (hcL : 0 < cL)
    (hu : u ^ 2 ≤ fluxOut / diagControlGain cL) :
    diagBoundaryFlux cL u fluxOut ≤ 0 := by
  rw [diagBoundaryFlux_def]
  have hpos := diagControlGain_pos hcL
  have hmul := mul_le_mul_of_nonneg_left hu hpos.le
  rw [mul_div_cancel₀ _ hpos.ne'] at hmul
  linarith

/-- Explicit stabilizing feedback law $u = \sqrt{\mathcal{I} / C(C_L)}$ attains zero net
boundary energy flux for $C_L > 0$ and $\mathcal{I} \ge 0$. -/
theorem diagBoundaryFlux_eq_zero_of_feedback {cL fluxOut : ℝ} (hcL : 0 < cL) (hflux : 0 ≤ fluxOut) :
    diagBoundaryFlux cL (Real.sqrt (fluxOut / diagControlGain cL)) fluxOut = 0 := by
  rw [diagBoundaryFlux_def]
  have hpos := diagControlGain_pos hcL
  rw [Real.sq_sqrt (div_nonneg hflux hpos.le), mul_div_cancel₀ _ hpos.ne', sub_self]

end BoundaryFeedbackControl

section DiscreteQuadratureLyapunov

/-- Finite-volume cell average
$\mathbf{W}_{i,j,k} = \frac{1}{\Delta x\,\Delta y}
\int_{x_0 - \Delta x/2}^{x_0 + \Delta x/2}\int_{y_0 - \Delta y/2}^{y_0 + \Delta y/2}
W_k(x,y)\,\mathrm{d}y\,\mathrm{d}x$ on the rectangular cell $C_{i,j}$ (Section 6, lines 828,
873). -/
noncomputable def cellAverage2D (x₀ dx y₀ dy : ℝ) (W : ℝ → ℝ → Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  (dx * dy)⁻¹ * ∫ x in (x₀ - dx / 2)..(x₀ + dx / 2),
    ∫ y in (y₀ - dy / 2)..(y₀ + dy / 2), W x y k

theorem cellAverage2D_def (x₀ dx y₀ dy : ℝ) (W : ℝ → ℝ → Fin 3 → ℝ) (k : Fin 3) :
    cellAverage2D x₀ dx y₀ dy W k =
      (dx * dy)⁻¹ * ∫ x in (x₀ - dx / 2)..(x₀ + dx / 2),
        ∫ y in (y₀ - dy / 2)..(y₀ + dy / 2), W x y k := by
  rw [cellAverage2D]

/-- Constant-state preservation of `cellAverage2D` for positive grid spacings
$\Delta x, \Delta y > 0$. -/
theorem cellAverage2D_const {x₀ dx y₀ dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (c : Fin 3 → ℝ) (k : Fin 3) :
    cellAverage2D x₀ dx y₀ dy (fun _ _ ↦ c) k = c k := by
  rw [cellAverage2D_def]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  rw [show (x₀ + dx / 2) - (x₀ - dx / 2) = dx by ring,
    show (y₀ + dy / 2) - (y₀ - dy / 2) = dy by ring]
  have hne : dx * dy ≠ 0 := mul_ne_zero hdx.ne' hdy.ne'
  field_simp [hne]

/-- Discrete midpoint-quadrature Lyapunov functional $L^n$ for the three-component linearized
Saint-Venant discretization on an $(N_x + 1) \times (N_y + 1)$ grid with cell widths
$\Delta x, \Delta y$. -/
noncomputable def discreteLyapunovSV (nx ny : ℕ) (dx dy : ℝ) (μ : ℝ → ℝ → ℝ)
    (w : Fin 3 → ℕ → ℕ → ℝ) : ℝ :=
  dx * dy * ∑ i ∈ Finset.range (nx + 1), ∑ j ∈ Finset.range (ny + 1),
    (∑ k : Fin 3, (w k i j) ^ 2) * Real.exp (μ (i * dx) (j * dy))

theorem discreteLyapunovSV_def (nx ny : ℕ) (dx dy : ℝ) (μ : ℝ → ℝ → ℝ)
    (w : Fin 3 → ℕ → ℕ → ℝ) :
    discreteLyapunovSV nx ny dx dy μ w =
      dx * dy * ∑ i ∈ Finset.range (nx + 1), ∑ j ∈ Finset.range (ny + 1),
        (∑ k : Fin 3, (w k i j) ^ 2) * Real.exp (μ (i * dx) (j * dy)) := by
  rw [discreteLyapunovSV]

/-- Non-negativity of the discrete Saint-Venant quadrature Lyapunov functional for
$\Delta x, \Delta y \ge 0$. -/
theorem discreteLyapunovSV_nonneg {dx dy : ℝ} (hdx : 0 ≤ dx) (hdy : 0 ≤ dy) (nx ny : ℕ)
    (μ : ℝ → ℝ → ℝ) (w : Fin 3 → ℕ → ℕ → ℝ) :
    0 ≤ discreteLyapunovSV nx ny dx dy μ w := by
  rw [discreteLyapunovSV_def]
  refine mul_nonneg (mul_nonneg hdx hdy)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (Finset.sum_nonneg fun k _ ↦ sq_nonneg _) (Real.exp_pos _).le

/-- Discrete midpoint-quadrature Lyapunov functional $L^n$ for the three-component diagonal
hyperbolic system on an equidistant grid with cell size $\Delta x$ and componentwise weights
$\mu_1, \mu_2, \mu_3$. -/
noncomputable def discreteLyapunovDiag (nx ny : ℕ) (dx : ℝ) (μ : Fin 3 → ℝ → ℝ → ℝ)
    (w : Fin 3 → ℕ → ℕ → ℝ) : ℝ :=
  dx ^ 2 * ∑ i ∈ Finset.range (nx + 1), ∑ j ∈ Finset.range (ny + 1),
    ∑ k : Fin 3, (w k i j) ^ 2 * Real.exp (μ k (i * dx) (j * dx))

theorem discreteLyapunovDiag_def (nx ny : ℕ) (dx : ℝ) (μ : Fin 3 → ℝ → ℝ → ℝ)
    (w : Fin 3 → ℕ → ℕ → ℝ) :
    discreteLyapunovDiag nx ny dx μ w =
      dx ^ 2 * ∑ i ∈ Finset.range (nx + 1), ∑ j ∈ Finset.range (ny + 1),
        ∑ k : Fin 3, (w k i j) ^ 2 * Real.exp (μ k (i * dx) (j * dx)) := by
  rw [discreteLyapunovDiag]

/-- Non-negativity of the discrete diagonal-system quadrature Lyapunov functional for any grid
spacing $\Delta x \in \mathbb{R}$. -/
theorem discreteLyapunovDiag_nonneg (nx ny : ℕ) (dx : ℝ) (μ : Fin 3 → ℝ → ℝ → ℝ)
    (w : Fin 3 → ℕ → ℕ → ℝ) :
    0 ≤ discreteLyapunovDiag nx ny dx μ w := by
  rw [discreteLyapunovDiag_def]
  refine mul_nonneg (sq_nonneg dx) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

/-- Sinusoidal initial condition $w_i(0, x, y) = \sin(2\pi x)\sin(2\pi y)$ used in the numerical
simulation of the diagonal system on $\Omega = [0,1]^2$. -/
noncomputable def diagInitialData (x y : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y)

theorem diagInitialData_def (x y : ℝ) :
    diagInitialData x y = Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) := by
  rw [diagInitialData]

/-- Compatibility of the sinusoidal initial datum with homogeneous boundary conditions on all
four sides of $\partial([0,1]^2)$. -/
theorem diagInitialData_eq_zero_on_boundary {p : ℝ × ℝ} (hp : p ∈ diagSquareBoundary) :
    diagInitialData p.1 p.2 = 0 := by
  rw [diagInitialData_def]
  rcases hp with ((hright | htop) | hleft) | hbottom
  · rw [hright.1, mul_one, Real.sin_two_pi, zero_mul]
  · rw [htop.2, mul_one, Real.sin_two_pi, mul_zero]
  · rw [hleft.1, mul_zero, Real.sin_zero, zero_mul]
  · rw [hbottom.2, mul_zero, Real.sin_zero, mul_zero]

end DiscreteQuadratureLyapunov

end Papers.arxiv_2401_14137
