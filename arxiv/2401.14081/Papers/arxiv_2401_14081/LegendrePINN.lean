module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tayebeh Taheri, Alireza Afzal Aghaei,
   Kourosh Parand, "Accelerating Fractional PINNs using Operational Matrices of Derivative",
   arXiv:2401.14081 (v1), https://arxiv.org/abs/2401.14081. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import PaperLib.Optimization.FirstOrder.LBFGS
public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import Papers.arxiv_2401_14081.OperationalMatrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Fractional Physics-Informed Neural Networks with Legendre Blocks and L-BFGS

Formalizes Section 3 (`\label{sec3}`, lines 252–406) and the Chebyshev neural block from
Example 8 (line 844) of Taheri, Afzal Aghaei, and Parand (`arXiv:2401.14081v1`) under
standard Lean axioms, stated directly on canonical `PaperLib` carriers
(`NumericalAnalysis.l2GridNorm`, `Optimization.bfgsInvUpdate`, `Optimization.lbfgsInvMatrix`,
`Optimization.lbfgsTwoLoop`):
1. **Legendre and Chebyshev neural blocks (eq. (13), Fig. 1, lines 322–364 & 844)**: definitions
   of the orthogonal-polynomial activation blocks $y_i = v_i(\tanh(\langle w, x \rangle + b))$ and
   exact backpropagation gradient identities with respect to bias $b$ and weights $w_j$ via the
   Legendre derivative operational matrix $A$.
2. **Fractional delay differential equation (FDDE) residual and loss (eqs. (7)–(9), lines
   258–283)**: operational-matrix residual $\mathcal{R}(\boldsymbol{\tau})$, initial-condition
   residuals $\mathcal{B}_p$, composite PINN loss $\mathrm{loss}(\boldsymbol{\tau})$ using
   `NumericalAnalysis.l2GridNorm`, zero-loss characterization, and quantitative $C^2$ consistency
   bound along exact FDDE solutions.
3. **Fractional differential-algebraic equation (DAE) system residual and loss (eqs. (10)–(12),
   Fig. 2, lines 286–319 & 377–385)**: coupled differential-algebraic residuals
   $\mathcal{R}_j(\boldsymbol{\tau})$, initial residuals $\mathcal{B}_j$, composite DAE loss,
   nonnegativity, and zero-loss characterization.
4. **BFGS and L-BFGS inverse-Hessian updates (Theorem 3, lines 386–406)**: quasi-Newton step
   $\mathbf{x}_{k+1} = \mathbf{x}_k - \alpha_k H_k \nabla f(\mathbf{x}_k)$, equivalence of the
   paper's rank-two inverse-Hessian update to `Optimization.bfgsInvUpdate`, secant equation
   $H_{k+1} y_k = s_k$, symmetry preservation, positive definiteness preservation under
   $y_k^T s_k > 0$, strict descent direction property, and limited-memory L-BFGS updates via
   `Optimization.lbfgsInvMatrix` and `Optimization.lbfgsTwoLoop`.

## Main declarations

- `Papers.arxiv_2401_14081.legendreNeuralBlock`,
  `Papers.arxiv_2401_14081.chebyshevEval`, `Papers.arxiv_2401_14081.chebyshevNeuralBlock`,
  `Papers.arxiv_2401_14081.hasDerivAt_legendreNeuralBlock_bias`,
  `Papers.arxiv_2401_14081.hasDerivAt_legendreNeuralBlock_weight`.
- `Papers.arxiv_2401_14081.fddeOpResidual`, `Papers.arxiv_2401_14081.fddeBoundaryResidual`,
  `Papers.arxiv_2401_14081.l2GridNorm_le_sqrt_mul_sup`, `Papers.arxiv_2401_14081.fddeLoss`,
  `Papers.arxiv_2401_14081.fddeLoss_nonneg`, `Papers.arxiv_2401_14081.fddeLoss_eq_zero_iff`,
  `Papers.arxiv_2401_14081.fddeLoss_exact_solution_le`.
- `Papers.arxiv_2401_14081.daeOpResidual`, `Papers.arxiv_2401_14081.daeBoundaryResidual`,
  `Papers.arxiv_2401_14081.daeLoss`, `Papers.arxiv_2401_14081.daeLoss_nonneg`,
  `Papers.arxiv_2401_14081.daeLoss_eq_zero_iff`.
- `Papers.arxiv_2401_14081.bfgsStep`,
  `Papers.arxiv_2401_14081.bfgsInvUpdate_eq_paper_form`,
  `Papers.arxiv_2401_14081.bfgsInvUpdate_secant`,
  `Papers.arxiv_2401_14081.bfgsInvUpdate_symm`,
  `Papers.arxiv_2401_14081.bfgsInvUpdate_posDef`,
  `Papers.arxiv_2401_14081.bfgsStep_strict_descent`,
  `Papers.arxiv_2401_14081.lbfgsInvMatrix_posDef`,
  `Papers.arxiv_2401_14081.lbfgsTwoLoop_eq_mulVec`,
  `Papers.arxiv_2401_14081.lbfgsTwoLoop_strict_descent`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.14081v1`, Section 3):
- FDDE residual & loss (lines 258–283, eqs. (7)–(9)): `fddeOpResidual`, `fddeBoundaryResidual`,
  `NumericalAnalysis.l2GridNorm`, `fddeLoss`, `fddeLoss_nonneg`, `fddeLoss_eq_zero_iff`,
  `fddeLoss_exact_solution_le`.
- DAE residual & loss (lines 286–319 & 377–385, eqs. (10)–(12), Fig. 2): `daeOpResidual`,
  `daeBoundaryResidual`, `daeLoss`, `daeLoss_nonneg`, `daeLoss_eq_zero_iff`.
- Legendre & Chebyshev neural blocks (lines 322–364 & 844, eq. (13), Fig. 1):
  `legendreNeuralBlock`, `chebyshevEval`, `chebyshevNeuralBlock`,
  `hasDerivAt_legendreNeuralBlock_bias`, `hasDerivAt_legendreNeuralBlock_weight`.
- Theorem 3 — BFGS / L-BFGS update (lines 386–406): `bfgsStep`,
  `Optimization.bfgsInvUpdate`, `Optimization.lbfgsInvMatrix`, `Optimization.lbfgsTwoLoop`,
  `bfgsInvUpdate_eq_paper_form`, `bfgsInvUpdate_secant`, `bfgsInvUpdate_symm`,
  `bfgsInvUpdate_posDef`, `bfgsStep_strict_descent`, `lbfgsInvMatrix_posDef`,
  `lbfgsTwoLoop_eq_mulVec`, `lbfgsTwoLoop_strict_descent`.

## Formalization Notes

1. Fig. 1 (`blocks.png`) labels the first two output activation nodes as $v_k$ instead of $v_1$
   and $v_2$; we formalize the exact mathematical formula $\mathbf{y}_i = v_i(\tanh(\sum_{j=1}^k
   \mathbf{w}_j \mathbf{x}_j + b))$ from line 323.
2. Fig. 2 (`fPINN.png`) prints $\lambda(\mathrm{mean}(\sum_{j=1}^m (\mathcal{R}_j)^2)) +
   \sum_{j=1}^m (\mathcal{B}_j)^2$ in its summary box, whereas eq. (12) (line 316) defines the
   DAE loss using the $L_2$ norm $\lambda \frac{1}{m} \sum_{i=1}^m \|\mathcal{R}_i(\tau)\|_2 +
   \sum_{j=1}^m \mathcal{B}_j^2$; we formalize eq. (12).
-/

@[expose] public section

open Filter MeasureTheory Matrix NumericalAnalysis Optimization Set
open scoped Polynomial Topology

namespace Papers.arxiv_2401_14081

/-! ### Section 3, Eq. (13) & Fig. 1: Legendre and Chebyshev Neural Blocks -/

section NeuralBlocks

/-- Legendre neural block of degree $m$ with weight vector $w \in \mathbb{R}^k$ and bias
$b \in \mathbb{R}$ (Section 3, eq. (13), line 323):
$\mathrm{LNB}_m(w, b, x)_i = v_i(\tanh(\langle w, x \rangle + b))$ for $0 \le i \le m$. -/
noncomputable def legendreNeuralBlock {k : ℕ} (m : ℕ) (w : Fin k → ℝ) (b : ℝ)
    (x : Fin k → ℝ) : Fin (m + 1) → ℝ :=
  legendreVec m (Real.tanh (dotProduct w x + b))

/-- Definitional unfolding of `legendreNeuralBlock`. -/
theorem legendreNeuralBlock_def {k : ℕ} (m : ℕ) (w : Fin k → ℝ) (b : ℝ) (x : Fin k → ℝ) :
    legendreNeuralBlock m w b x = legendreVec m (Real.tanh (dotProduct w x + b)) := rfl

/-- Coordinate evaluation of `legendreNeuralBlock` via `legendreEval`. -/
@[simp]
theorem legendreNeuralBlock_apply {k : ℕ} (m : ℕ) (w : Fin k → ℝ) (b : ℝ) (x : Fin k → ℝ)
    (i : Fin (m + 1)) :
    legendreNeuralBlock m w b x i = legendreEval i.1 (Real.tanh (dotProduct w x + b)) := by
  rw [legendreNeuralBlock_def, legendreVec_def]

/-- Real evaluation $T_n(x)$ of the $n$-th Chebyshev polynomial of the first kind (used in the
Chebyshev block of Example 8, line 844). -/
noncomputable def chebyshevEval (n : ℕ) (x : ℝ) : ℝ :=
  Polynomial.aeval x (Polynomial.Chebyshev.T ℝ (n : ℤ))

/-- Base case $T_0(x) = 1$. -/
@[simp]
theorem chebyshevEval_zero (x : ℝ) : chebyshevEval 0 x = 1 := by
  simp [chebyshevEval]

/-- Base case $T_1(x) = x$. -/
@[simp]
theorem chebyshevEval_one (x : ℝ) : chebyshevEval 1 x = x := by
  simp [chebyshevEval]

/-- Three-term recurrence $T_{n+2}(x) = 2 x T_{n+1}(x) - T_n(x)$ for `chebyshevEval`. -/
theorem chebyshevEval_add_two (n : ℕ) (x : ℝ) :
    chebyshevEval (n + 2) x = 2 * x * chebyshevEval (n + 1) x - chebyshevEval n x := by
  simp only [chebyshevEval, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
    Polynomial.Chebyshev.T_add_two, map_sub, map_mul, map_ofNat, Polynomial.aeval_X]

/-- Chebyshev neural block of degree $m$ with weight vector $w \in \mathbb{R}^k$ and bias
$b \in \mathbb{R}$ (Example 8, line 844):
$\mathrm{CNB}_m(w, b, x)_i = T_i(\tanh(\langle w, x \rangle + b))$ for $0 \le i \le m$. -/
noncomputable def chebyshevNeuralBlock {k : ℕ} (m : ℕ) (w : Fin k → ℝ) (b : ℝ)
    (x : Fin k → ℝ) : Fin (m + 1) → ℝ :=
  fun i ↦ chebyshevEval i.1 (Real.tanh (dotProduct w x + b))

/-- Coordinate evaluation of `chebyshevNeuralBlock`. -/
@[simp]
theorem chebyshevNeuralBlock_apply {k : ℕ} (m : ℕ) (w : Fin k → ℝ) (b : ℝ) (x : Fin k → ℝ)
    (i : Fin (m + 1)) :
    chebyshevNeuralBlock m w b x i = chebyshevEval i.1 (Real.tanh (dotProduct w x + b)) := rfl

private lemma hasDerivAt_dotProduct_add_bias {k : ℕ} (w : Fin k → ℝ) (b : ℝ) (x : Fin k → ℝ) :
    HasDerivAt (fun b' : ℝ ↦ dotProduct w x + b') 1 b := by
  simpa using (hasDerivAt_id' b).const_add (dotProduct w x)

private lemma dotProduct_update_eq {k : ℕ} (w : Fin k → ℝ) (j : Fin k) (wj : ℝ)
    (x : Fin k → ℝ) :
    dotProduct (Function.update w j wj) x =
      (∑ i ∈ Finset.univ.erase j, w i * x i) + wj * x j := by
  simp only [dotProduct]
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ Function.update w j wj i * x i)
    (Finset.mem_univ j), Function.update_self, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private lemma hasDerivAt_dotProduct_update_add_bias {k : ℕ} (w : Fin k → ℝ) (b : ℝ)
    (x : Fin k → ℝ) (j : Fin k) :
    HasDerivAt (fun wj : ℝ ↦ dotProduct (Function.update w j wj) x + b) (x j) (w j) := by
  have hfun : (fun wj : ℝ ↦ dotProduct (Function.update w j wj) x + b) =
      fun wj : ℝ ↦ ((∑ i ∈ Finset.univ.erase j, w i * x i) + b) + x j * wj := by
    ext wj
    rw [dotProduct_update_eq]
    ring
  rw [hfun]
  simpa using ((hasDerivAt_id' (w j)).const_mul (x j)).const_add
    ((∑ i ∈ Finset.univ.erase j, w i * x i) + b)

/-- **Operational-matrix backpropagation bias gradient (Section 3, eqs. (13)–(14), lines
334–338)**:
$$\frac{\partial}{\partial b} \mathrm{LNB}_m(w, b, x) =
  \frac{1}{\cosh^2(\langle w, x \rangle + b)} \, (A \cdot \mathrm{LNB}_m(w, b, x)).$$ -/
theorem hasDerivAt_legendreNeuralBlock_bias {k : ℕ} (m : ℕ) (w : Fin k → ℝ) (b : ℝ)
    (x : Fin k → ℝ) :
    HasDerivAt (fun b' : ℝ ↦ legendreNeuralBlock m w b' x)
      ((1 / Real.cosh (dotProduct w x + b) ^ 2) •
        (legendreDerivMatrix m *ᵥ legendreNeuralBlock m w b x)) b := by
  have hlin := hasDerivAt_dotProduct_add_bias w b x
  have hact : HasDerivAt (fun b' : ℝ ↦ Real.tanh (dotProduct w x + b'))
      (1 / Real.cosh (dotProduct w x + b) ^ 2) b := by
    have h := (Real.hasDerivAt_tanh (dotProduct w x + b)).comp b hlin
    rw [mul_one] at h
    exact h
  have hleg := hasDerivAt_legendreVec m (Real.tanh (dotProduct w x + b))
  have hcomp := HasDerivAt.scomp (𝕜 := ℝ) b hleg hact
  have hfun : legendreVec m ∘ (fun b' : ℝ ↦ Real.tanh (dotProduct w x + b')) =
      fun b' : ℝ ↦ legendreNeuralBlock m w b' x := rfl
  rwa [hfun] at hcomp

/-- Pointwise bias derivative formula for `legendreNeuralBlock`. -/
theorem deriv_legendreNeuralBlock_bias {k : ℕ} (m : ℕ) (w : Fin k → ℝ) (b : ℝ)
    (x : Fin k → ℝ) :
    deriv (fun b' : ℝ ↦ legendreNeuralBlock m w b' x) b =
      (1 / Real.cosh (dotProduct w x + b) ^ 2) •
        (legendreDerivMatrix m *ᵥ legendreNeuralBlock m w b x) :=
  (hasDerivAt_legendreNeuralBlock_bias m w b x).deriv

/-- **Operational-matrix backpropagation weight gradient (Section 3, eqs. (13)–(14), lines
334–338)**:
$$\frac{\partial}{\partial w_j} \mathrm{LNB}_m(w, b, x) =
  \frac{x_j}{\cosh^2(\langle w, x \rangle + b)} \, (A \cdot \mathrm{LNB}_m(w, b, x)).$$ -/
theorem hasDerivAt_legendreNeuralBlock_weight {k : ℕ} (m : ℕ) (w : Fin k → ℝ) (b : ℝ)
    (x : Fin k → ℝ) (j : Fin k) :
    HasDerivAt (fun wj : ℝ ↦ legendreNeuralBlock m (Function.update w j wj) b x)
      ((x j / Real.cosh (dotProduct w x + b) ^ 2) •
        (legendreDerivMatrix m *ᵥ legendreNeuralBlock m w b x)) (w j) := by
  have hlin := hasDerivAt_dotProduct_update_add_bias w b x j
  have hact : HasDerivAt (fun wj : ℝ ↦ Real.tanh (dotProduct (Function.update w j wj) x + b))
      ((1 / Real.cosh (dotProduct w x + b) ^ 2) * x j) (w j) :=
    (Real.hasDerivAt_tanh (dotProduct w x + b)).comp_of_eq (w j) hlin (by simp)
  have hleg := hasDerivAt_legendreVec m (Real.tanh (dotProduct w x + b))
  have hcomp := HasDerivAt.scomp_of_eq (𝕜 := ℝ) (w j) hleg hact (by simp)
  have hfun : legendreVec m ∘
      (fun wj : ℝ ↦ Real.tanh (dotProduct (Function.update w j wj) x + b)) =
      fun wj : ℝ ↦ legendreNeuralBlock m (Function.update w j wj) b x := rfl
  rw [hfun, one_div_mul_eq_div] at hcomp
  exact hcomp

/-- Pointwise weight derivative formula for `legendreNeuralBlock`. -/
theorem deriv_legendreNeuralBlock_weight {k : ℕ} (m : ℕ) (w : Fin k → ℝ) (b : ℝ)
    (x : Fin k → ℝ) (j : Fin k) :
    deriv (fun wj : ℝ ↦ legendreNeuralBlock m (Function.update w j wj) b x) (w j) =
      (x j / Real.cosh (dotProduct w x + b) ^ 2) •
        (legendreDerivMatrix m *ᵥ legendreNeuralBlock m w b x) :=
  (hasDerivAt_legendreNeuralBlock_weight m w b x j).deriv

end NeuralBlocks

/-! ### Section 3, Eqs. (7)–(9): FDDE Operational Residual and Loss Function -/

section FDDELoss

/-- Operational-matrix residual vector $\mathcal{R}(\boldsymbol{\tau})$ for a fractional delay
differential equation (Section 3, eq. (7), line 264):
$\mathcal{R}_i(\boldsymbol{\tau}) = (\mathcal{A}\tilde{\phi}(\boldsymbol{\tau}))_i -
\chi(t_i, (\tilde{\phi}(t_i), \dots, \tilde{\phi}^{(\lfloor\alpha\rfloor)}(t_i)),
\tilde{\phi}(\delta(t_i)))$. -/
noncomputable def fddeOpResidual (α : ℝ) {n : ℕ} (t : Fin n → ℝ) (φ : ℝ → ℝ)
    (δ : ℝ → ℝ) (χ : ℝ → (Fin (⌊α⌋₊ + 1) → ℝ) → ℝ → ℝ) : Fin n → ℝ :=
  fun i ↦
    (caputoOpMatrix α t *ᵥ (fun j ↦ φ (t j))) i -
      χ (t i) (fun r : Fin (⌊α⌋₊ + 1) ↦ iteratedDeriv r.1 φ (t i)) (φ (δ (t i)))

/-- Definitional unfolding of `fddeOpResidual`. -/
theorem fddeOpResidual_def (α : ℝ) {n : ℕ} (t : Fin n → ℝ) (φ : ℝ → ℝ)
    (δ : ℝ → ℝ) (χ : ℝ → (Fin (⌊α⌋₊ + 1) → ℝ) → ℝ → ℝ) :
    fddeOpResidual α t φ δ χ = fun i ↦
      (caputoOpMatrix α t *ᵥ (fun j ↦ φ (t j))) i -
        χ (t i) (fun r : Fin (⌊α⌋₊ + 1) ↦ iteratedDeriv r.1 φ (t i)) (φ (δ (t i))) := rfl

/-- Coordinate formula for `fddeOpResidual`. -/
@[simp]
theorem fddeOpResidual_apply (α : ℝ) {n : ℕ} (t : Fin n → ℝ) (φ : ℝ → ℝ)
    (δ : ℝ → ℝ) (χ : ℝ → (Fin (⌊α⌋₊ + 1) → ℝ) → ℝ → ℝ) (i : Fin n) :
    fddeOpResidual α t φ δ χ i =
      (caputoOpMatrix α t *ᵥ (fun j ↦ φ (t j))) i -
        χ (t i) (fun r : Fin (⌊α⌋₊ + 1) ↦ iteratedDeriv r.1 φ (t i)) (φ (δ (t i))) := rfl

/-- Initial/boundary condition residual $\mathcal{B}_p = \tilde{\phi}^{(p)}(a) - k_p$ for
$0 \le p \le \lceil \alpha \rceil$ (Section 3, eq. (8), line 272). -/
noncomputable def fddeBoundaryResidual (α a : ℝ) (φ : ℝ → ℝ)
    (k : Fin (⌈α⌉₊ + 1) → ℝ) (p : Fin (⌈α⌉₊ + 1)) : ℝ :=
  iteratedDeriv p.1 φ a - k p

/-- Definitional unfolding of `fddeBoundaryResidual`. -/
theorem fddeBoundaryResidual_def (α a : ℝ) (φ : ℝ → ℝ)
    (k : Fin (⌈α⌉₊ + 1) → ℝ) (p : Fin (⌈α⌉₊ + 1)) :
    fddeBoundaryResidual α a φ k p = iteratedDeriv p.1 φ a - k p := rfl

/-- Entrywise supremum bound $\|v\|_2 \le \sqrt{n}\, B$ on `NumericalAnalysis.l2GridNorm`
whenever $|v_i| \le B$ for all $i$. -/
theorem l2GridNorm_le_sqrt_mul_sup {n : ℕ} (v : Fin n → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ i : Fin n, |v i| ≤ B) :
    NumericalAnalysis.l2GridNorm v ≤ Real.sqrt n * B := by
  rw [NumericalAnalysis.l2GridNorm_def]
  have hsum : (∑ i : Fin n, (v i) ^ 2) ≤ (n : ℝ) * B ^ 2 := by
    calc (∑ i : Fin n, (v i) ^ 2) ≤ ∑ _ : Fin n, B ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact sq_le_sq.mpr (by rw [abs_of_nonneg hB]; exact hv i)
      _ = (n : ℝ) * B ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin n, (v i) ^ 2) ≤ Real.sqrt ((n : ℝ) * B ^ 2) :=
        Real.sqrt_le_sqrt hsum
    _ = Real.sqrt n * Real.sqrt (B ^ 2) := Real.sqrt_mul (Nat.cast_nonneg n) _
    _ = Real.sqrt n * B := by rw [Real.sqrt_sq hB]

/-- Physics-informed neural network loss function for a fractional delay differential equation
(Section 3, eq. (9), line 280):
$\mathrm{loss}(\boldsymbol{\tau}) = \lambda \|\mathcal{R}(\boldsymbol{\tau})\|_2 +
\sum_{p=0}^{\lceil \alpha \rceil} \mathcal{B}_p^2$. -/
noncomputable def fddeLoss (α a lam : ℝ) {n : ℕ} (t : Fin n → ℝ) (φ : ℝ → ℝ)
    (δ : ℝ → ℝ) (χ : ℝ → (Fin (⌊α⌋₊ + 1) → ℝ) → ℝ → ℝ)
    (k : Fin (⌈α⌉₊ + 1) → ℝ) : ℝ :=
  lam * NumericalAnalysis.l2GridNorm (fddeOpResidual α t φ δ χ) +
    ∑ p : Fin (⌈α⌉₊ + 1), (fddeBoundaryResidual α a φ k p) ^ 2

/-- Definitional unfolding of `fddeLoss`. -/
theorem fddeLoss_def (α a lam : ℝ) {n : ℕ} (t : Fin n → ℝ) (φ : ℝ → ℝ)
    (δ : ℝ → ℝ) (χ : ℝ → (Fin (⌊α⌋₊ + 1) → ℝ) → ℝ → ℝ)
    (k : Fin (⌈α⌉₊ + 1) → ℝ) :
    fddeLoss α a lam t φ δ χ k =
      lam * NumericalAnalysis.l2GridNorm (fddeOpResidual α t φ δ χ) +
        ∑ p : Fin (⌈α⌉₊ + 1), (fddeBoundaryResidual α a φ k p) ^ 2 := rfl

/-- Nonnegativity of `fddeLoss` for $\lambda \ge 0$. -/
theorem fddeLoss_nonneg {α a lam : ℝ} (hlam : 0 ≤ lam) {n : ℕ} (t : Fin n → ℝ) (φ : ℝ → ℝ)
    (δ : ℝ → ℝ) (χ : ℝ → (Fin (⌊α⌋₊ + 1) → ℝ) → ℝ → ℝ)
    (k : Fin (⌈α⌉₊ + 1) → ℝ) :
    0 ≤ fddeLoss α a lam t φ δ χ k := by
  rw [fddeLoss_def]
  exact add_nonneg (mul_nonneg hlam (NumericalAnalysis.l2GridNorm_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Vanishing characterization of `fddeLoss` for $\lambda > 0$: the loss vanishes if and only if
both the operational-matrix residual and all initial residuals vanish identically. -/
theorem fddeLoss_eq_zero_iff {α a lam : ℝ} (hlam : 0 < lam) {n : ℕ} (t : Fin n → ℝ)
    (φ : ℝ → ℝ) (δ : ℝ → ℝ) (χ : ℝ → (Fin (⌊α⌋₊ + 1) → ℝ) → ℝ → ℝ)
    (k : Fin (⌈α⌉₊ + 1) → ℝ) :
    fddeLoss α a lam t φ δ χ k = 0 ↔
      (∀ i : Fin n, fddeOpResidual α t φ δ χ i = 0) ∧
        (∀ p : Fin (⌈α⌉₊ + 1), fddeBoundaryResidual α a φ k p = 0) := by
  rw [fddeLoss_def,
    add_eq_zero_iff_of_nonneg (mul_nonneg hlam.le (NumericalAnalysis.l2GridNorm_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    mul_eq_zero, or_iff_right hlam.ne', NumericalAnalysis.l2GridNorm_eq_zero_iff,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [funext_iff]

/-- **Consistency bound for `fddeLoss` along an exact $C^2$ FDDE solution**: for $0 < \alpha < 1$,
$\lambda \ge 0$, $n \ge 2$, and $0 = t_0 < t_1 < \dots < t_{n-1}$, if $\phi \in C^2([0, t_{n-1}])$
with $|\phi''| \le M_2$ on $(0, t_{n-1})$ satisfies the exact FDDE on the grid and the exact
initial conditions $\phi^{(p)}(0) = k_p$, then
$$\mathrm{loss}(\boldsymbol{\tau}) \le \lambda \sqrt{n} \cdot
  \frac{M_2 t_{n-1}^{1 - \alpha}}{\Gamma(2 - \alpha)} \max_{0 \le k < n - 1} (t_{k+1} - t_k).$$ -/
theorem fddeLoss_exact_solution_le {α lam M₂ : ℝ} (hα1 : α < 1) (hlam : 0 ≤ lam)
    (hM₂_nn : 0 ≤ M₂) {n : ℕ} (hn : 2 ≤ n) {t : Fin n → ℝ} (ht : StrictMono t)
    (ht0 : t ⟨0, by omega⟩ = 0) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 (t ⟨n - 1, by omega⟩)))
    (hM₂ : ∀ x ∈ Ioo 0 (t ⟨n - 1, by omega⟩), |iteratedDeriv 2 φ x| ≤ M₂)
    {δ : ℝ → ℝ} {χ : ℝ → (Fin (⌊α⌋₊ + 1) → ℝ) → ℝ → ℝ} {k : Fin (⌈α⌉₊ + 1) → ℝ}
    (hsol : ∀ i : Fin n,
      caputoDeriv α 0 φ (t i) =
        χ (t i) (fun r : Fin (⌊α⌋₊ + 1) ↦ iteratedDeriv r.1 φ (t i)) (φ (δ (t i))))
    (hbc : ∀ p : Fin (⌈α⌉₊ + 1), iteratedDeriv p.1 φ 0 = k p) :
    fddeLoss α 0 lam t φ δ χ k ≤
      lam * (Real.sqrt n *
        (M₂ * (t ⟨n - 1, by omega⟩) ^ (1 - α) / Real.Gamma (2 - α) *
          Finset.sup' Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
            (fun j : Fin (n - 1) ↦ t ⟨j.1 + 1, by omega⟩ - t ⟨j.1, by omega⟩))) := by
  set tLast : ℝ := t ⟨n - 1, by omega⟩
  set hmax : ℝ := Finset.sup' Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun j : Fin (n - 1) ↦ t ⟨j.1 + 1, by omega⟩ - t ⟨j.1, by omega⟩)
  set B : ℝ := M₂ * tLast ^ (1 - α) / Real.Gamma (2 - α) * hmax
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have htLast_pos : 0 < tLast := by
    have hlt : (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
    simpa [tLast, ht0] using ht hlt
  have hhmax_nonneg : 0 ≤ hmax := by
    have h0 := Finset.le_sup'
      (fun j : Fin (n - 1) ↦ t ⟨j.1 + 1, by omega⟩ - t ⟨j.1, by omega⟩)
      (Finset.mem_univ (⟨0, by omega⟩ : Fin (n - 1)))
    have hstep : 0 ≤ t ⟨1, by omega⟩ - t ⟨0, by omega⟩ :=
      sub_nonneg.mpr (ht (Fin.mk_lt_mk.mpr (by omega))).le
    exact hstep.trans h0
  have hB_nonneg : 0 ≤ B :=
    mul_nonneg (div_nonneg (mul_nonneg hM₂_nn (Real.rpow_nonneg htLast_pos.le _))
      (Real.Gamma_pos_of_pos (by linarith)).le) hhmax_nonneg
  have hbc_zero :
      (∑ p : Fin (⌈α⌉₊ + 1), (fddeBoundaryResidual α 0 φ k p) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [fddeBoundaryResidual_def, hbc p, sub_self, sq, mul_zero]
  have hres_le : ∀ i : Fin n, |fddeOpResidual α t φ δ χ i| ≤ B := by
    intro i
    rw [fddeOpResidual_apply, ← hsol i, abs_sub_comm]
    rcases eq_or_ne i.1 0 with hi0 | hi0
    · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hieq]
      have hmat0 : (caputoOpMatrix α t *ᵥ (fun j ↦ φ (t j))) ⟨0, by omega⟩ = 0 := by
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [caputoOpMatrix_zero_row α (by omega) t j, zero_mul]
      have hcap0 : caputoDeriv α 0 φ (t ⟨0, by omega⟩) = 0 := by
        rw [ht0, caputoDeriv_eq_integral, Ioo_self, setIntegral_empty, mul_zero]
      rw [hmat0, hcap0, sub_zero, abs_zero]
      exact hB_nonneg
    · have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero hi0
      have hti_le : t i ≤ tLast :=
        ht.monotone (Fin.le_iff_val_le_val.mpr (show i.1 ≤ n - 1 by omega))
      have hti_nonneg : 0 ≤ t i :=
        ht0 ▸ ht.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
      have hbound := abs_caputoDeriv_sub_caputoOpMatrix_mulVec_le hα1 hM₂_nn ht
        (by simpa using ht0) hi1
        (hφ.mono (Icc_subset_Icc_right hti_le))
        (fun x hx ↦ hM₂ x (Ioo_subset_Ioo_right hti_le hx))
      have hrpow_le : (t i) ^ (1 - α) ≤ tLast ^ (1 - α) :=
        Real.rpow_le_rpow hti_nonneg hti_le h1α.le
      have hsup_le :
          Finset.sup' Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
            (fun j : Fin i.1 ↦ (prefixNodes t i) j.succ - (prefixNodes t i) j.castSucc) ≤
            hmax := by
        refine Finset.sup'_le _ _ fun j _ ↦ ?_
        have hstep_eq :
            (prefixNodes t i) j.succ - (prefixNodes t i) j.castSucc =
              t ⟨j.1 + 1, by omega⟩ - t ⟨j.1, by omega⟩ := rfl
        rw [hstep_eq]
        exact Finset.le_sup'
          (fun r : Fin (n - 1) ↦ t ⟨r.1 + 1, by omega⟩ - t ⟨r.1, by omega⟩)
          (Finset.mem_univ ⟨j.1, by omega⟩)
      have hG2_nonneg : 0 ≤ Real.Gamma (2 - α) := (Real.Gamma_pos_of_pos (by linarith)).le
      have hcoef_le :
          M₂ * (t i) ^ (1 - α) / Real.Gamma (2 - α) ≤
            M₂ * tLast ^ (1 - α) / Real.Gamma (2 - α) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le hM₂_nn) hG2_nonneg
      have hstep0_lt : (⟨0, by omega⟩ : Fin i.1).castSucc < (⟨0, by omega⟩ : Fin i.1).succ :=
        Fin.mk_lt_mk.mpr (by simp)
      have hstep0_nn : 0 ≤
          (prefixNodes t i) (⟨0, by omega⟩ : Fin i.1).succ -
            (prefixNodes t i) (⟨0, by omega⟩ : Fin i.1).castSucc :=
        sub_nonneg.mpr (strictMono_prefixNodes ht i hstep0_lt).le
      exact hbound.trans (mul_le_mul hcoef_le hsup_le
        (hstep0_nn.trans
          (Finset.le_sup'
            (fun j : Fin i.1 ↦ (prefixNodes t i) j.succ - (prefixNodes t i) j.castSucc)
            (Finset.mem_univ ⟨0, by omega⟩)))
        (div_nonneg (mul_nonneg hM₂_nn (Real.rpow_nonneg htLast_pos.le _)) hG2_nonneg))
  rw [fddeLoss_def, hbc_zero, add_zero]
  exact mul_le_mul_of_nonneg_left (l2GridNorm_le_sqrt_mul_sup _ hB_nonneg hres_le) hlam

end FDDELoss

/-! ### Section 3, Eqs. (10)–(12) & Fig. 2: DAE System Residual and Loss Function -/

section DAELoss

/-- Operational-matrix residual vector $\mathcal{R}_j(\boldsymbol{\tau})$ for the $j$-th
equation of a fractional differential-algebraic equation (DAE) system (Section 3, eq. (10),
line 303):
$\mathcal{R}_j(\boldsymbol{\tau})_i = \chi_j(t_i, (\tilde{\phi}_s^{(r)}(t_i)),
((\mathcal{A}\tilde{\phi}_s)_i)) - \zeta_j(t_i, \tilde{\phi}(t_i))$. -/
noncomputable def daeOpResidual (α : ℝ) (rMax : ℕ) {m M n : ℕ} (t : Fin n → ℝ)
    (φ : Fin M → ℝ → ℝ)
    (χ : Fin m → ℝ → (Fin M → Fin (rMax + 1) → ℝ) → (Fin M → ℝ) → ℝ)
    (ζ : Fin m → ℝ → (Fin M → ℝ) → ℝ) (j : Fin m) : Fin n → ℝ :=
  fun i ↦
    χ j (t i)
      (fun s : Fin M ↦ fun r : Fin (rMax + 1) ↦ iteratedDeriv r.1 (φ s) (t i))
      (fun s : Fin M ↦ (caputoOpMatrix α t *ᵥ (fun q ↦ φ s (t q))) i) -
    ζ j (t i) (fun s : Fin M ↦ φ s (t i))

/-- Definitional unfolding of `daeOpResidual`. -/
theorem daeOpResidual_def (α : ℝ) (rMax : ℕ) {m M n : ℕ} (t : Fin n → ℝ)
    (φ : Fin M → ℝ → ℝ)
    (χ : Fin m → ℝ → (Fin M → Fin (rMax + 1) → ℝ) → (Fin M → ℝ) → ℝ)
    (ζ : Fin m → ℝ → (Fin M → ℝ) → ℝ) (j : Fin m) :
    daeOpResidual α rMax t φ χ ζ j = fun i ↦
      χ j (t i)
        (fun s : Fin M ↦ fun r : Fin (rMax + 1) ↦ iteratedDeriv r.1 (φ s) (t i))
        (fun s : Fin M ↦ (caputoOpMatrix α t *ᵥ (fun q ↦ φ s (t q))) i) -
      ζ j (t i) (fun s : Fin M ↦ φ s (t i)) := rfl

/-- Coordinate formula for `daeOpResidual`. -/
@[simp]
theorem daeOpResidual_apply (α : ℝ) (rMax : ℕ) {m M n : ℕ} (t : Fin n → ℝ)
    (φ : Fin M → ℝ → ℝ)
    (χ : Fin m → ℝ → (Fin M → Fin (rMax + 1) → ℝ) → (Fin M → ℝ) → ℝ)
    (ζ : Fin m → ℝ → (Fin M → ℝ) → ℝ) (j : Fin m) (i : Fin n) :
    daeOpResidual α rMax t φ χ ζ j i =
      χ j (t i)
        (fun s : Fin M ↦ fun r : Fin (rMax + 1) ↦ iteratedDeriv r.1 (φ s) (t i))
        (fun s : Fin M ↦ (caputoOpMatrix α t *ᵥ (fun q ↦ φ s (t q))) i) -
      ζ j (t i) (fun s : Fin M ↦ φ s (t i)) := rfl

/-- Initial-condition residual $\mathcal{B}_j = \tilde{\phi}_j(a) - k_j$ for the $j$-th state
variable of a DAE system (Section 3, eq. (11), line 310). -/
def daeBoundaryResidual (a : ℝ) {m : ℕ} (φ : Fin m → ℝ → ℝ)
    (k : Fin m → ℝ) (j : Fin m) : ℝ :=
  φ j a - k j

/-- Definitional unfolding of `daeBoundaryResidual`. -/
theorem daeBoundaryResidual_def (a : ℝ) {m : ℕ} (φ : Fin m → ℝ → ℝ)
    (k : Fin m → ℝ) (j : Fin m) :
    daeBoundaryResidual a φ k j = φ j a - k j := rfl

/-- Coordinate formula for `daeBoundaryResidual`. -/
@[simp]
theorem daeBoundaryResidual_apply (a : ℝ) {m : ℕ} (φ : Fin m → ℝ → ℝ)
    (k : Fin m → ℝ) (j : Fin m) :
    daeBoundaryResidual a φ k j = φ j a - k j := rfl

/-- Physics-informed neural network loss function for a fractional DAE system (Section 3,
eq. (12), line 316):
$\mathrm{loss}(\boldsymbol{\tau}) = \lambda \frac{1}{m} \sum_{j=1}^m
\|\mathcal{R}_j(\boldsymbol{\tau})\|_2 + \sum_{j=1}^m \mathcal{B}_j^2$. -/
noncomputable def daeLoss (α lam a : ℝ) (rMax : ℕ) {m n : ℕ} (t : Fin n → ℝ)
    (φ : Fin m → ℝ → ℝ)
    (χ : Fin m → ℝ → (Fin m → Fin (rMax + 1) → ℝ) → (Fin m → ℝ) → ℝ)
    (ζ : Fin m → ℝ → (Fin m → ℝ) → ℝ)
    (k : Fin m → ℝ) : ℝ :=
  lam * (1 / (m : ℝ)) * ∑ j : Fin m, NumericalAnalysis.l2GridNorm (daeOpResidual α rMax t φ χ ζ j) +
    ∑ j : Fin m, (daeBoundaryResidual a φ k j) ^ 2

/-- Definitional unfolding of `daeLoss`. -/
theorem daeLoss_def (α lam a : ℝ) (rMax : ℕ) {m n : ℕ} (t : Fin n → ℝ)
    (φ : Fin m → ℝ → ℝ)
    (χ : Fin m → ℝ → (Fin m → Fin (rMax + 1) → ℝ) → (Fin m → ℝ) → ℝ)
    (ζ : Fin m → ℝ → (Fin m → ℝ) → ℝ)
    (k : Fin m → ℝ) :
    daeLoss α lam a rMax t φ χ ζ k =
      lam * (1 / (m : ℝ)) *
        ∑ j : Fin m, NumericalAnalysis.l2GridNorm (daeOpResidual α rMax t φ χ ζ j) +
        ∑ j : Fin m, (daeBoundaryResidual a φ k j) ^ 2 := rfl

/-- Nonnegativity of `daeLoss` for $\lambda \ge 0$. -/
theorem daeLoss_nonneg {α lam a : ℝ} (hlam : 0 ≤ lam) (rMax : ℕ) {m n : ℕ} (t : Fin n → ℝ)
    (φ : Fin m → ℝ → ℝ)
    (χ : Fin m → ℝ → (Fin m → Fin (rMax + 1) → ℝ) → (Fin m → ℝ) → ℝ)
    (ζ : Fin m → ℝ → (Fin m → ℝ) → ℝ)
    (k : Fin m → ℝ) :
    0 ≤ daeLoss α lam a rMax t φ χ ζ k := by
  rw [daeLoss_def]
  exact add_nonneg
    (mul_nonneg (mul_nonneg hlam (one_div_nonneg.mpr (Nat.cast_nonneg m)))
      (Finset.sum_nonneg fun _ _ ↦ NumericalAnalysis.l2GridNorm_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Vanishing characterization of `daeLoss` for $\lambda > 0$ and $m \ge 1$. -/
theorem daeLoss_eq_zero_iff {α lam a : ℝ} (hlam : 0 < lam) (rMax : ℕ) {m n : ℕ} (hm : 1 ≤ m)
    (t : Fin n → ℝ) (φ : Fin m → ℝ → ℝ)
    (χ : Fin m → ℝ → (Fin m → Fin (rMax + 1) → ℝ) → (Fin m → ℝ) → ℝ)
    (ζ : Fin m → ℝ → (Fin m → ℝ) → ℝ)
    (k : Fin m → ℝ) :
    daeLoss α lam a rMax t φ χ ζ k = 0 ↔
      (∀ j : Fin m, ∀ i : Fin n, daeOpResidual α rMax t φ χ ζ j i = 0) ∧
        (∀ j : Fin m, daeBoundaryResidual a φ k j = 0) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hcoef_pos : 0 < lam * (1 / (m : ℝ)) := mul_pos hlam (one_div_pos.mpr hm_pos)
  rw [daeLoss_def,
    add_eq_zero_iff_of_nonneg
      (mul_nonneg hcoef_pos.le
        (Finset.sum_nonneg fun _ _ ↦ NumericalAnalysis.l2GridNorm_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    mul_eq_zero, or_iff_right hcoef_pos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ NumericalAnalysis.l2GridNorm_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [NumericalAnalysis.l2GridNorm_eq_zero_iff, funext_iff]

end DAELoss

/-! ### Section 3, Theorem 3: BFGS and L-BFGS Inverse-Hessian Updates -/

section BFGSOptimization

/-- Quasi-Newton parameter update $\mathbf{x}_{k+1} = \mathbf{x}_k - \alpha_k H_k
\nabla f(\mathbf{x}_k)$ (Section 3, Theorem 3, line 390). -/
def bfgsStep {d : ℕ} (x : Fin d → ℝ) (stepSize : ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) (grad : Fin d → ℝ) : Fin d → ℝ :=
  x - stepSize • (H *ᵥ grad)

/-- Definitional unfolding of `bfgsStep`. -/
theorem bfgsStep_def {d : ℕ} (x : Fin d → ℝ) (stepSize : ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) (grad : Fin d → ℝ) :
    bfgsStep x stepSize H grad = x - stepSize • (H *ᵥ grad) := rfl

/-- Exact match between the rank-two BFGS inverse-Hessian formula of Theorem 3 (lines 403–405),
$H_{k+1} = (I - \rho_k s_k y_k^T) H_k (I - \rho_k y_k s_k^T) + \rho_k s_k s_k^T$ with
$\rho_k = \frac{1}{y_k^T s_k}$, and the canonical operator `Optimization.bfgsInvUpdate`. -/
theorem bfgsInvUpdate_eq_paper_form {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (s y : Fin d → ℝ) :
    let rho : ℝ := 1 / (dotProduct y s)
    (1 - rho • Matrix.vecMulVec s y) * H * (1 - rho • Matrix.vecMulVec y s) +
      rho • Matrix.vecMulVec s s = Optimization.bfgsInvUpdate H s y := rfl

/-- **Secant equation for the BFGS inverse-Hessian update** (Theorem 3): whenever $y^T s \ne 0$,
$H_{k+1} y = s$. -/
theorem bfgsInvUpdate_secant {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    {s y : Fin d → ℝ} (hys : dotProduct y s ≠ 0) :
    Optimization.bfgsInvUpdate H s y *ᵥ y = s :=
  Optimization.bfgsInvUpdate_mulVec H hys

/-- **Symmetry preservation of the BFGS inverse-Hessian update** (Theorem 3): if $H$ is
symmetric, then $H_{k+1}$ is symmetric. -/
theorem bfgsInvUpdate_symm {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    (s y : Fin d → ℝ) :
    (Optimization.bfgsInvUpdate H s y).IsSymm :=
  Optimization.isSymm_bfgsInvUpdate hH s y

/-- **Positive definiteness preservation of the BFGS inverse-Hessian update** (Theorem 3): if $H$
is symmetric positive definite and the curvature condition $y^T s > 0$ holds, then $H_{k+1}$ is
symmetric positive definite. -/
theorem bfgsInvUpdate_posDef {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    {s y : Fin d → ℝ} (hys : 0 < dotProduct y s) :
    (Optimization.bfgsInvUpdate H s y).PosDef :=
  Optimization.posDef_bfgsInvUpdate hH hys

/-- **Strict descent property of the BFGS search direction** (Theorem 3): for any symmetric
positive definite inverse-Hessian approximation $H$ and nonzero gradient $g \ne 0$, the search
direction $-H g$ satisfies $g^T (-H g) < 0$. -/
theorem bfgsStep_strict_descent {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    {g : Fin d → ℝ} (hg : g ≠ 0) :
    dotProduct g (-(H *ᵥ g)) < 0 := by
  have hpos : 0 < dotProduct g (H *ᵥ g) := by
    simpa [star_trivial] using hH.dotProduct_mulVec_pos hg
  rw [dotProduct_neg]
  exact neg_lt_zero.mpr hpos

/-- **Positive definiteness preservation for L-BFGS** (Theorem 3): if $H_0$ is symmetric positive
definite and every stored curvature pair $(s_i, y_i)$ satisfies $y_i^T s_i > 0$, then the
limited-memory inverse-Hessian matrix `Optimization.lbfgsInvMatrix H₀ pairs` is positive
definite. -/
theorem lbfgsInvMatrix_posDef {d : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℝ} (hH₀ : H₀.PosDef)
    {pairs : List ((Fin d → ℝ) × (Fin d → ℝ))}
    (hcurv : ∀ p ∈ pairs, 0 < dotProduct p.2 p.1) :
    (Optimization.lbfgsInvMatrix H₀ pairs).PosDef :=
  Optimization.posDef_lbfgsInvMatrix hH₀ hcurv

/-- **Matrix-vector equivalence for L-BFGS two-loop recursion** (Theorem 3): applying
`Optimization.lbfgsTwoLoop H₀ pairs g` equals `Optimization.lbfgsInvMatrix H₀ pairs *ᵥ g`. -/
theorem lbfgsTwoLoop_eq_mulVec {d : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (pairs : List ((Fin d → ℝ) × (Fin d → ℝ))) (g : Fin d → ℝ) :
    Optimization.lbfgsTwoLoop H₀ pairs g = Optimization.lbfgsInvMatrix H₀ pairs *ᵥ g :=
  Optimization.lbfgsTwoLoop_eq_lbfgsInvMatrix_mulVec H₀ pairs g

/-- **Strict descent property for L-BFGS** (Theorem 3): if $H_0$ is symmetric positive definite,
every stored curvature pair satisfies $y_i^T s_i > 0$, and $g \ne 0$, then the two-loop search
direction `-(Optimization.lbfgsTwoLoop H₀ pairs g)` is a strict descent direction. -/
theorem lbfgsTwoLoop_strict_descent {d : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℝ} (hH₀ : H₀.PosDef)
    {pairs : List ((Fin d → ℝ) × (Fin d → ℝ))}
    (hcurv : ∀ p ∈ pairs, 0 < dotProduct p.2 p.1) {g : Fin d → ℝ} (hg : g ≠ 0) :
    dotProduct g (-(Optimization.lbfgsTwoLoop H₀ pairs g)) < 0 :=
  Optimization.dotProduct_neg_lbfgsTwoLoop_lt_zero hH₀ hcurv hg

end BFGSOptimization

end Papers.arxiv_2401_14081
