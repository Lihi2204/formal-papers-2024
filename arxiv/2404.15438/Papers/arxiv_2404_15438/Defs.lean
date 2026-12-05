module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Egger, Idoia Cortes Garcia,
   Vsevolod Shashkov, and Michael Wiesheu, "A magnetic oriented approach to the systematic
   coupling of field and circuit equations", arXiv:2404.15438 (2024-04-23),
   https://arxiv.org/abs/2404.15438. Original paper copyright (c) 2024 Herbert Egger,
   Idoia Cortes Garcia, Vsevolod Shashkov, and Michael Wiesheu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Magnetic-Oriented Field-Circuit Coupling Definitions and Energy Calculus

This module develops the foundational linear-algebraic, graph-incidence, and energy-calculus
definitions for the magnetic-oriented nodal analysis (MONA) and magneto-quasistatic field-circuit
coupling studied in Herbert Egger, Idoia Cortes Garcia, Vsevolod Shashkov, and Michael Wiesheu,
"A magnetic oriented approach to the systematic coupling of field and circuit equations"
(`arXiv:2404.15438v1`).

## Main declarations

* `Papers.arxiv_2404_15438.quadForm`: the real matrix quadratic form $x^\top M x = x \cdot (M x)$,
  together with positivity (`Papers.arxiv_2404_15438.quadForm_nonneg_of_posSemidef`), congruence
  identities (`Papers.arxiv_2404_15438.mulVec_transpose_dotProduct_eq_quadForm`,
  `Papers.arxiv_2404_15438.dotProduct_mulVec_transpose_eq_quadForm`), unit-inverse symmetry
  (`Papers.arxiv_2404_15438.isSymm_coe_inv`), continuous time-differentiation rules
  (`Papers.arxiv_2404_15438.hasDerivAt_half_quadForm`,
  `Papers.arxiv_2404_15438.hasDerivAt_half_quadForm_transpose_mulVec`), and discrete midpoint
  difference quotient identities (`Papers.arxiv_2404_15438.half_quadForm_sub_div_eq_midpoint`,
  `Papers.arxiv_2404_15438.half_quadForm_transpose_sub_div_eq_midpoint`).
* `Papers.arxiv_2404_15438.branchIncidenceMatrix` and
  `Papers.arxiv_2404_15438.reducedIncidenceMatrix`: full and reference-node-reduced
  branch-to-node incidence matrices of a directed circuit graph, with column conservation
  (`Papers.arxiv_2404_15438.sum_branchIncidenceMatrix_col`,
  `Papers.arxiv_2404_15438.sum_branchIncidenceMatrix_mulVec_eq_zero`), Kirchhoff voltage
  differences (`Papers.arxiv_2404_15438.branchIncidenceMatrix_transpose_mulVec_apply`,
  `Papers.arxiv_2404_15438.reducedIncidenceMatrix_transpose_mulVec_apply`), and Kirchhoff current
  restriction (`Papers.arxiv_2404_15438.reducedIncidenceMatrix_mulVec_apply`).
* `Papers.arxiv_2404_15438.MagneticDevice`: finite-dimensional magneto-quasistatic device model
  with terminal voltages (`Papers.arxiv_2404_15438.MagneticDevice.terminalVoltage`), magnetic
  stored energy (`Papers.arxiv_2404_15438.MagneticDevice.energy`), and instantaneous field
  equation predicate (`Papers.arxiv_2404_15438.MagneticDevice.IsSolutionAt`).
* `Papers.arxiv_2404_15438.LinearCircuit`: linear MONA electric circuit carrier with graph
  constructor (`Papers.arxiv_2404_15438.LinearCircuit.ofGraph`), inductive-capacitive stored
  energy (`Papers.arxiv_2404_15438.LinearCircuit.energy`), current-source terminal voltages
  (`Papers.arxiv_2404_15438.LinearCircuit.terminalVoltageI`), full DAE solution predicate
  (`Papers.arxiv_2404_15438.LinearCircuit.IsSolutionAt`), and reduced resistive-inductive
  solution predicate (`Papers.arxiv_2404_15438.LinearCircuit.IsRLISolutionAt`).
* `Papers.arxiv_2404_15438.FieldCircuitCoupling`, `Papers.arxiv_2404_15438.CoupledState`, and
  `Papers.arxiv_2404_15438.HasCoupledDerivAt`: coupled field-circuit carrier, composite state
  vector space with Euclidean pairing `Papers.arxiv_2404_15438.CoupledState.dot`, componentwise
  time derivative predicate, total stored energy
  (`Papers.arxiv_2404_15438.FieldCircuitCoupling.energy`), and coupled DAE predicate
  (`Papers.arxiv_2404_15438.FieldCircuitCoupling.IsSolutionAt`).

## Source correspondence

* Section 2, Equations
  `\label{shashkov:eq:2}`–`\label{shashkov:eq:9}`:
  `Papers.arxiv_2404_15438.quadForm`, `Papers.arxiv_2404_15438.branchIncidenceMatrix`,
  `Papers.arxiv_2404_15438.reducedIncidenceMatrix`, `Papers.arxiv_2404_15438.MagneticDevice`,
  and `Papers.arxiv_2404_15438.LinearCircuit`.
* Section 3, Equations
  `\label{shashkov:eq:10}`–`\label{shashkov:eq:14}` and `\label{shashkov:thm:1}`:
  `Papers.arxiv_2404_15438.FieldCircuitCoupling`, `Papers.arxiv_2404_15438.CoupledState`,
  `Papers.arxiv_2404_15438.HasCoupledDerivAt`,
  `Papers.arxiv_2404_15438.FieldCircuitCoupling.energy`, and
  `Papers.arxiv_2404_15438.FieldCircuitCoupling.IsSolutionAt`.
* Section 4: midpoint quadratic difference-quotient identities
  `Papers.arxiv_2404_15438.half_quadForm_sub_div_eq_midpoint` and
  `Papers.arxiv_2404_15438.half_quadForm_transpose_sub_div_eq_midpoint`.

## Formalization Notes

* In Section 2, Remark 1, Equation `\label{shashkov:eq:9}` (`arXiv:2404.15438`, line 237), the
  reduced inductive term is printed as $A_L L^{-1} A_L \psi$, omitting the transpose on the right
  incidence factor present in Equation `\label{shashkov:eq:5}` ($A_L L^{-1} A_L^\top \psi$). Since
  $A_L$ maps inductive branches to non-reference nodes,
  `Papers.arxiv_2404_15438.LinearCircuit.IsRLISolutionAt` uses the dimensionally consistent
  product $(A_L L^{-1} A_L^\top) \psi$.
-/

@[expose] public section

namespace Papers.arxiv_2404_15438

open Matrix

/-! ### Matrix quadratic forms and continuous/discrete energy calculus -/

section QuadForm

/-- The quadratic form $x^\top M x = x \cdot (M x)$ associated with a real square matrix $M$. -/
noncomputable def quadForm {n : Type*} [Fintype n] (M : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  x ⬝ᵥ (M *ᵥ x)

/-- Unfolding identity for `quadForm`. -/
theorem quadForm_def {n : Type*} [Fintype n] (M : Matrix n n ℝ) (x : n → ℝ) :
    quadForm M x = x ⬝ᵥ (M *ᵥ x) :=
  rfl

@[simp, grind =]
theorem quadForm_zero_right {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    quadForm M 0 = 0 := by
  simp [quadForm_def]

@[simp, grind =]
theorem quadForm_zero_left {n : Type*} [Fintype n] (x : n → ℝ) :
    quadForm (0 : Matrix n n ℝ) x = 0 := by
  simp [quadForm_def]

@[simp, grind =]
theorem quadForm_neg {n : Type*} [Fintype n] (M : Matrix n n ℝ) (x : n → ℝ) :
    quadForm M (-x) = quadForm M x := by
  simp [quadForm_def, mulVec_neg]

@[simp, grind =]
theorem quadForm_smul {n : Type*} [Fintype n] (M : Matrix n n ℝ) (c : ℝ) (x : n → ℝ) :
    quadForm M (c • x) = c ^ 2 * quadForm M x := by
  simp only [quadForm_def]
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

@[simp, grind =]
theorem quadForm_one {n : Type*} [Fintype n] [DecidableEq n] (x : n → ℝ) :
    quadForm (1 : Matrix n n ℝ) x = x ⬝ᵥ x := by
  simp [quadForm_def]

/-- A positive semidefinite real matrix induces a nonnegative quadratic form. -/
theorem quadForm_nonneg_of_posSemidef {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) (x : n → ℝ) : 0 ≤ quadForm M x := by
  simpa [quadForm_def] using hM.dotProduct_mulVec_nonneg x

/-- Pairing a congruent matrix product $(A M A^\top) u$ with $v$ transfers $A^\top$ to both
arguments. -/
theorem mulVec_transpose_sandwich_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix n m ℝ) (M : Matrix m m ℝ) (u v : n → ℝ) :
    ((A * M * Aᵀ) *ᵥ u) ⬝ᵥ v = (M *ᵥ (Aᵀ *ᵥ u)) ⬝ᵥ (Aᵀ *ᵥ v) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_comm,
    dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

/-- Pairing $((A G A^\top) x)$ with $x$ on the right equals the quadratic form of $G$ at
$A^\top x$. -/
theorem mulVec_transpose_dotProduct_eq_quadForm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix n m ℝ) (G : Matrix m m ℝ) (x : n → ℝ) :
    ((A * G * Aᵀ) *ᵥ x) ⬝ᵥ x = quadForm G (Aᵀ *ᵥ x) := by
  rw [mulVec_transpose_sandwich_dotProduct, dotProduct_comm, quadForm_def]

/-- Pairing $x$ on the left with $((A G A^\top) x)$ equals the quadratic form of $G$ at
$A^\top x$. -/
theorem dotProduct_mulVec_transpose_eq_quadForm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix n m ℝ) (G : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((A * G * Aᵀ) *ᵥ x) = quadForm G (Aᵀ *ᵥ x) := by
  rw [dotProduct_comm, mulVec_transpose_dotProduct_eq_quadForm]

/-- The inverse of a symmetric invertible real matrix unit is symmetric. -/
theorem isSymm_coe_inv {n : Type*} [Fintype n] [DecidableEq n] {M : (Matrix n n ℝ)ˣ}
    (hM : (M : Matrix n n ℝ).IsSymm) : ((↑M⁻¹ : Matrix n n ℝ)).IsSymm := by
  rw [Matrix.IsSymm]
  have hleft : (↑M⁻¹ : Matrix n n ℝ)ᵀ * (M : Matrix n n ℝ) = 1 := by
    calc
      (↑M⁻¹ : Matrix n n ℝ)ᵀ * (M : Matrix n n ℝ)
          = (↑M⁻¹ : Matrix n n ℝ)ᵀ * (M : Matrix n n ℝ)ᵀ := by rw [hM.eq]
      _ = ((M : Matrix n n ℝ) * (↑M⁻¹ : Matrix n n ℝ))ᵀ := by rw [transpose_mul]
      _ = (1 : Matrix n n ℝ)ᵀ := by rw [Units.mul_inv]
      _ = 1 := transpose_one
  calc
    (↑M⁻¹ : Matrix n n ℝ)ᵀ = ((↑M⁻¹ : Matrix n n ℝ)ᵀ * (M : Matrix n n ℝ)) * ↑M⁻¹ := by
      rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    _ = 1 * (↑M⁻¹ : Matrix n n ℝ) := by rw [hleft]
    _ = (↑M⁻¹ : Matrix n n ℝ) := Matrix.one_mul _

/-- For a symmetric matrix $M$, the bilinear pairing $x \cdot (M y)$ is symmetric in $x$ and $y$. -/
private lemma dotProduct_mulVec_symm {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.IsSymm) (x y : n → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]

/-- Coordinatewise differentiation of matrix-vector multiplication along a differentiable curve. -/
private lemma hasDerivAt_mulVec {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    {x : ℝ → n → ℝ} {x' : n → ℝ} {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ A *ᵥ x s) (A *ᵥ x') t := by
  rw [hasDerivAt_pi] at hx ⊢
  intro i
  simpa only [mulVec_apply_eq_sum] using
    HasDerivAt.fun_sum fun j _ ↦ (hx j).const_mul (A i j)

/-- Time derivative of the half-quadratic form $\frac{1}{2} x(s)^\top M x(s)$ for a symmetric
matrix $M$. -/
theorem hasDerivAt_half_quadForm {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    {x : ℝ → n → ℝ} {x' : n → ℝ} {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * quadForm M (x s)) ((M *ᵥ x t) ⬝ᵥ x') t := by
  have hMx : HasDerivAt (fun s ↦ M *ᵥ x s) (M *ᵥ x') t := hasDerivAt_mulVec M hx
  rw [hasDerivAt_pi] at hx hMx
  have hquad : HasDerivAt (fun s ↦ quadForm M (x s))
      (x' ⬝ᵥ (M *ᵥ x t) + x t ⬝ᵥ (M *ᵥ x')) t := by
    have hsum : HasDerivAt (fun s ↦ ∑ i : n, x s i * (M *ᵥ x s) i)
        (∑ i : n, (x' i * (M *ᵥ x t) i + x t i * (M *ᵥ x') i)) t :=
      HasDerivAt.fun_sum fun i _ ↦ (hx i).fun_mul (hMx i)
    simpa only [quadForm_def, dotProduct, Finset.sum_add_distrib] using hsum
  have hhalf := hquad.const_mul (1 / 2 : ℝ)
  have hderiv_eq : (1 / 2 : ℝ) * (x' ⬝ᵥ (M *ᵥ x t) + x t ⬝ᵥ (M *ᵥ x')) = (M *ᵥ x t) ⬝ᵥ x' := by
    rw [dotProduct_mulVec_symm hM (x t) x', dotProduct_comm x' (M *ᵥ x t)]
    ring
  rwa [hderiv_eq] at hhalf

/-- Time derivative of $\frac{1}{2} (A^\top x(s))^\top M (A^\top x(s))$ for a symmetric matrix
$M$. -/
theorem hasDerivAt_half_quadForm_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix n m ℝ) {M : Matrix m m ℝ} (hM : M.IsSymm)
    {x : ℝ → n → ℝ} {x' : n → ℝ} {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * quadForm M (Aᵀ *ᵥ x s))
      (((A * M * Aᵀ) *ᵥ x t) ⬝ᵥ x') t := by
  have hAx : HasDerivAt (fun s ↦ Aᵀ *ᵥ x s) (Aᵀ *ᵥ x') t := hasDerivAt_mulVec Aᵀ hx
  rw [mulVec_transpose_sandwich_dotProduct]
  exact hasDerivAt_half_quadForm hM hAx

/-- Exact algebraic difference of half-quadratic forms at two states as the midpoint vector paired
with the state increment, for a symmetric matrix $M$. -/
theorem half_quadForm_sub_eq_midpoint {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.IsSymm) (y x : n → ℝ) :
    (1 / 2 : ℝ) * quadForm M y - (1 / 2 : ℝ) * quadForm M x =
      (M *ᵥ ((1 / 2 : ℝ) • (y + x))) ⬝ᵥ (y - x) := by
  rw [mulVec_smul, mulVec_add, smul_dotProduct, smul_eq_mul, dotProduct_sub, add_dotProduct,
    add_dotProduct]
  rw [dotProduct_comm (M *ᵥ y) y, dotProduct_comm (M *ᵥ x) x, dotProduct_comm (M *ᵥ y) x,
    dotProduct_comm (M *ᵥ x) y, dotProduct_mulVec_symm hM x y]
  simp only [quadForm_def]
  ring

/-- Discrete midpoint difference-quotient identity for $\frac{1}{2} x^\top M x$ over a nonzero
step size $\tau \neq 0$, for a symmetric matrix $M$. -/
theorem half_quadForm_sub_div_eq_midpoint {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.IsSymm) {τ : ℝ} (hτ : τ ≠ 0) (y x : n → ℝ) :
    ((1 / 2 : ℝ) * quadForm M y - (1 / 2 : ℝ) * quadForm M x) / τ =
      (M *ᵥ ((1 / 2 : ℝ) • (y + x))) ⬝ᵥ (τ⁻¹ • (y - x)) := by
  rw [div_eq_iff hτ, dotProduct_smul, smul_eq_mul, mul_comm τ⁻¹, mul_assoc,
    inv_mul_cancel₀ hτ, mul_one]
  exact half_quadForm_sub_eq_midpoint hM y x

/-- Discrete midpoint difference-quotient identity for $\frac{1}{2} (A^\top x)^\top M (A^\top x)$
over a nonzero step size $\tau \neq 0$, for a symmetric matrix $M$. -/
theorem half_quadForm_transpose_sub_div_eq_midpoint {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix n m ℝ) {M : Matrix m m ℝ} (hM : M.IsSymm) {τ : ℝ} (hτ : τ ≠ 0) (y x : n → ℝ) :
    ((1 / 2 : ℝ) * quadForm M (Aᵀ *ᵥ y) - (1 / 2 : ℝ) * quadForm M (Aᵀ *ᵥ x)) / τ =
      ((A * M * Aᵀ) *ᵥ ((1 / 2 : ℝ) • (y + x))) ⬝ᵥ (τ⁻¹ • (y - x)) := by
  rw [half_quadForm_sub_div_eq_midpoint hM hτ (Aᵀ *ᵥ y) (Aᵀ *ᵥ x),
    mulVec_transpose_sandwich_dotProduct, ← mulVec_add, ← mulVec_smul, ← mulVec_sub,
    ← mulVec_smul]

end QuadForm

/-! ### Directed circuit graph incidence and reduced incidence matrices -/

section Incidence

/-- Full branch-to-node incidence matrix of a directed graph with endpoint maps `src` and `dst`:
entry `(v, e)` equals `+1` at `src e`, `-1` at `dst e`, and `0` on self-loops or non-endpoints. -/
noncomputable def branchIncidenceMatrix {V E : Type*} [DecidableEq V] (src dst : E → V) :
    Matrix V E ℝ :=
  Matrix.of fun v e ↦ (if v = src e then (1 : ℝ) else 0) - (if v = dst e then 1 else 0)

/-- Unfolding identity for `branchIncidenceMatrix`. -/
theorem branchIncidenceMatrix_def {V E : Type*} [DecidableEq V] (src dst : E → V) :
    branchIncidenceMatrix src dst =
      Matrix.of fun v e ↦ (if v = src e then (1 : ℝ) else 0) - (if v = dst e then 1 else 0) :=
  rfl

@[simp, grind =]
theorem branchIncidenceMatrix_apply {V E : Type*} [DecidableEq V] (src dst : E → V)
    (v : V) (e : E) :
    branchIncidenceMatrix src dst v e =
      (if v = src e then (1 : ℝ) else 0) - (if v = dst e then 1 else 0) :=
  rfl

/-- Every column of the full branch-to-node incidence matrix sums to zero over a finite vertex
set. -/
theorem sum_branchIncidenceMatrix_col {V E : Type*} [Fintype V] [DecidableEq V]
    (src dst : E → V) (e : E) :
    ∑ v : V, branchIncidenceMatrix src dst v e = 0 := by
  simp [branchIncidenceMatrix_apply]

/-- Total net current leaving all nodes of a finite directed graph vanishes identically. -/
theorem sum_branchIncidenceMatrix_mulVec_eq_zero {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (src dst : E → V) (i : E → ℝ) :
    ∑ v : V, (branchIncidenceMatrix src dst *ᵥ i) v = 0 := by
  simp only [mulVec_apply_eq_sum]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul]

/-- Multiplying the transpose of the full incidence matrix by node potentials yields branch
potential drops `u (src e) - u (dst e)`. -/
@[simp, grind =]
theorem branchIncidenceMatrix_transpose_mulVec_apply {V E : Type*} [Fintype V] [DecidableEq V]
    (src dst : E → V) (u : V → ℝ) (e : E) :
    ((branchIncidenceMatrix src dst)ᵀ *ᵥ u) e = u (src e) - u (dst e) := by
  simp [mulVec_apply_eq_sum, branchIncidenceMatrix_apply, sub_mul, Finset.sum_sub_distrib]

/-- Reduced branch-to-node incidence matrix obtained by deleting all rows in the reference node
set `refNodes`. -/
noncomputable def reducedIncidenceMatrix {V E : Type*} [DecidableEq V] (refNodes : Finset V)
    (src dst : E → V) : Matrix {v : V // v ∉ refNodes} E ℝ :=
  Matrix.of fun v e ↦ branchIncidenceMatrix src dst v.1 e

/-- Unfolding identity for `reducedIncidenceMatrix`. -/
theorem reducedIncidenceMatrix_def {V E : Type*} [DecidableEq V] (refNodes : Finset V)
    (src dst : E → V) :
    reducedIncidenceMatrix refNodes src dst =
      Matrix.of fun v e ↦ branchIncidenceMatrix src dst v.1 e :=
  rfl

@[simp, grind =]
theorem reducedIncidenceMatrix_apply {V E : Type*} [DecidableEq V] (refNodes : Finset V)
    (src dst : E → V) (v : {v : V // v ∉ refNodes}) (e : E) :
    reducedIncidenceMatrix refNodes src dst v e = branchIncidenceMatrix src dst v.1 e :=
  rfl

/-- Kirchhoff's voltage law in reduced coordinates: if the full potential vector `ψFull` vanishes
on `refNodes`, then applying `(reducedIncidenceMatrix refNodes src dst)ᵀ` to its restriction
yields the branch potential difference `ψFull (src e) - ψFull (dst e)`. -/
theorem reducedIncidenceMatrix_transpose_mulVec_apply {V E : Type*} [Fintype V] [DecidableEq V]
    (refNodes : Finset V) (src dst : E → V) (ψFull : V → ℝ)
    (href : ∀ v ∈ refNodes, ψFull v = 0) (e : E) :
    ((reducedIncidenceMatrix refNodes src dst)ᵀ *ᵥ
        (fun v : {v : V // v ∉ refNodes} ↦ ψFull v.1)) e =
      ψFull (src e) - ψFull (dst e) := by
  rw [← branchIncidenceMatrix_transpose_mulVec_apply src dst ψFull e]
  simp only [mulVec_apply_eq_sum, transpose_apply, reducedIncidenceMatrix_apply]
  have hsub :
      (∑ v : {v : V // v ∉ refNodes}, branchIncidenceMatrix src dst v.1 e * ψFull v.1) =
        ∑ v ∈ Finset.univ.filter (· ∉ refNodes), branchIncidenceMatrix src dst v e * ψFull v :=
    (Finset.sum_subtype (Finset.univ.filter (· ∉ refNodes))
      (fun _ ↦ Finset.mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩)
      (fun v ↦ branchIncidenceMatrix src dst v e * ψFull v)).symm
  rw [hsub]
  have href_sum :
      ∑ v ∈ Finset.univ.filter (· ∈ refNodes), branchIncidenceMatrix src dst v e * ψFull v = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by
      rw [href v (Finset.mem_filter.mp hv).2, mul_zero]
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := (· ∈ refNodes))
    (f := fun v ↦ branchIncidenceMatrix src dst v e * ψFull v)
  linarith

/-- Kirchhoff's current law in reduced coordinates: at every non-reference node, the reduced
incidence divergence coincides with the full incidence divergence. -/
@[simp, grind =]
theorem reducedIncidenceMatrix_mulVec_apply {V E : Type*} [DecidableEq V] [Fintype E]
    (refNodes : Finset V) (src dst : E → V) (i : E → ℝ) (v : {v : V // v ∉ refNodes}) :
    (reducedIncidenceMatrix refNodes src dst *ᵥ i) v =
      (branchIncidenceMatrix src dst *ᵥ i) v.1 :=
  rfl

end Incidence

/-! ### Magneto-quasistatic device model -/

/-- Finite-dimensional magneto-quasistatic device model with eddy-current conductivity mass matrix
`Mσ`, magnetic reluctance stiffness matrix `Kν`, and stranded-conductor winding matrix `X`. -/
@[ext]
structure MagneticDevice (nA nM : Type*) where
  /-- Eddy-current conductivity mass matrix $M_\sigma$. -/
  Mσ : Matrix nA nA ℝ
  /-- Magnetic reluctance stiffness matrix $K_\nu$. -/
  Kν : Matrix nA nA ℝ
  /-- Stranded-conductor winding matrix $X$. -/
  X : Matrix nA nM ℝ

namespace MagneticDevice

/-- Output terminal voltage vector $v_M = X^\top a'$ induced by magnetic vector potential rate
$a'$. -/
noncomputable def terminalVoltage {nA nM : Type*} [Fintype nA] (dev : MagneticDevice nA nM)
    (a' : nA → ℝ) : nM → ℝ :=
  dev.Xᵀ *ᵥ a'

/-- Unfolding identity for `MagneticDevice.terminalVoltage`. -/
theorem terminalVoltage_def {nA nM : Type*} [Fintype nA] (dev : MagneticDevice nA nM)
    (a' : nA → ℝ) : dev.terminalVoltage a' = dev.Xᵀ *ᵥ a' :=
  rfl

@[simp, grind =]
theorem terminalVoltage_apply {nA nM : Type*} [Fintype nA] (dev : MagneticDevice nA nM)
    (a' : nA → ℝ) (k : nM) :
    dev.terminalVoltage a' k = (dev.Xᵀ *ᵥ a') k :=
  rfl

@[simp, grind =]
theorem terminalVoltage_zero {nA nM : Type*} [Fintype nA] (dev : MagneticDevice nA nM) :
    dev.terminalVoltage 0 = 0 := by
  simp [terminalVoltage_def]

/-- Magnetic energy $H(a) = \frac{1}{2} a^\top K_\nu a$ stored in a magneto-quasistatic device. -/
noncomputable def energy {nA nM : Type*} [Fintype nA] (dev : MagneticDevice nA nM)
    (a : nA → ℝ) : ℝ :=
  (1 / 2 : ℝ) * quadForm dev.Kν a

/-- Unfolding identity for `MagneticDevice.energy`. -/
theorem energy_def {nA nM : Type*} [Fintype nA] (dev : MagneticDevice nA nM) (a : nA → ℝ) :
    dev.energy a = (1 / 2 : ℝ) * quadForm dev.Kν a :=
  rfl

@[simp, grind =]
theorem energy_zero {nA nM : Type*} [Fintype nA] (dev : MagneticDevice nA nM) :
    dev.energy 0 = 0 := by
  simp [energy_def]

@[simp, grind =]
theorem energy_neg {nA nM : Type*} [Fintype nA] (dev : MagneticDevice nA nM) (a : nA → ℝ) :
    dev.energy (-a) = dev.energy a := by
  simp [energy_def]

/-- Instantaneous magneto-quasistatic field equation $M_\sigma a' + K_\nu a = X i_M$ relating
state $a$, rate $a'$, and driving winding current $i_M$. -/
def IsSolutionAt {nA nM : Type*} [Fintype nA] [Fintype nM] (dev : MagneticDevice nA nM)
    (a a' : nA → ℝ) (iM : nM → ℝ) : Prop :=
  dev.Mσ *ᵥ a' + dev.Kν *ᵥ a = dev.X *ᵥ iM

/-- Unfolding identity for `MagneticDevice.IsSolutionAt`. -/
theorem isSolutionAt_def {nA nM : Type*} [Fintype nA] [Fintype nM] (dev : MagneticDevice nA nM)
    (a a' : nA → ℝ) (iM : nM → ℝ) :
    dev.IsSolutionAt a a' iM = (dev.Mσ *ᵥ a' + dev.Kν *ᵥ a = dev.X *ᵥ iM) :=
  rfl

@[simp, grind =]
theorem isSolutionAt_iff {nA nM : Type*} [Fintype nA] [Fintype nM] (dev : MagneticDevice nA nM)
    (a a' : nA → ℝ) (iM : nM → ℝ) :
    dev.IsSolutionAt a a' iM ↔ dev.Mσ *ᵥ a' + dev.Kν *ᵥ a = dev.X *ᵥ iM :=
  Iff.rfl

end MagneticDevice

/-! ### Linear MONA electric circuit model -/

/-- Linear electric circuit in the magnetic-oriented nodal analysis (MONA) formulation, comprising
reduced branch-to-node incidence matrices for resistive, capacitive, inductive, voltage-source, and
current-source branches together with linear conductance, capacitance, and inductance matrices. -/
@[ext]
structure LinearCircuit (nNode nR nC nL nV nI : Type*)
    [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL] where
  /-- Reduced branch-to-node incidence matrix $A_R$ of resistive branches. -/
  AR : Matrix nNode nR ℝ
  /-- Reduced branch-to-node incidence matrix $A_C$ of capacitive branches. -/
  AC : Matrix nNode nC ℝ
  /-- Reduced branch-to-node incidence matrix $A_L$ of inductive branches. -/
  AL : Matrix nNode nL ℝ
  /-- Reduced branch-to-node incidence matrix $A_V$ of voltage-source branches. -/
  AV : Matrix nNode nV ℝ
  /-- Reduced branch-to-node incidence matrix $A_I$ of current-source branches. -/
  AI : Matrix nNode nI ℝ
  /-- Conductance matrix $G$ of resistive branches. -/
  G : Matrix nR nR ℝ
  /-- Invertible capacitance matrix unit $C$ of capacitive branches. -/
  C : (Matrix nC nC ℝ)ˣ
  /-- Invertible inductance matrix unit $L$ of inductive branches. -/
  L : (Matrix nL nL ℝ)ˣ

namespace LinearCircuit

/-- Constructs a `LinearCircuit` on non-reference nodes `{v : V // v ∉ refNodes}` directly from
directed branch endpoint maps and linear constitutive matrices `G`, `C`, and `L`. -/
noncomputable def ofGraph {V nR nC nL nV nI : Type*} [DecidableEq V]
    [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (refNodes : Finset V)
    (srcR dstR : nR → V) (srcC dstC : nC → V) (srcL dstL : nL → V)
    (srcV dstV : nV → V) (srcI dstI : nI → V)
    (G : Matrix nR nR ℝ) (C : (Matrix nC nC ℝ)ˣ) (L : (Matrix nL nL ℝ)ˣ) :
    LinearCircuit {v : V // v ∉ refNodes} nR nC nL nV nI where
  AR := reducedIncidenceMatrix refNodes srcR dstR
  AC := reducedIncidenceMatrix refNodes srcC dstC
  AL := reducedIncidenceMatrix refNodes srcL dstL
  AV := reducedIncidenceMatrix refNodes srcV dstV
  AI := reducedIncidenceMatrix refNodes srcI dstI
  G := G
  C := C
  L := L

/-- Unfolding identity for `LinearCircuit.ofGraph`. -/
theorem ofGraph_def {V nR nC nL nV nI : Type*} [DecidableEq V]
    [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (refNodes : Finset V)
    (srcR dstR : nR → V) (srcC dstC : nC → V) (srcL dstL : nL → V)
    (srcV dstV : nV → V) (srcI dstI : nI → V)
    (G : Matrix nR nR ℝ) (C : (Matrix nC nC ℝ)ˣ) (L : (Matrix nL nL ℝ)ˣ) :
    ofGraph refNodes srcR dstR srcC dstC srcL dstL srcV dstV srcI dstI G C L =
      { AR := reducedIncidenceMatrix refNodes srcR dstR
        AC := reducedIncidenceMatrix refNodes srcC dstC
        AL := reducedIncidenceMatrix refNodes srcL dstL
        AV := reducedIncidenceMatrix refNodes srcV dstV
        AI := reducedIncidenceMatrix refNodes srcI dstI
        G := G
        C := C
        L := L } :=
  rfl

@[simp, grind =]
theorem ofGraph_AR {V nR nC nL nV nI : Type*} [DecidableEq V]
    [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (refNodes : Finset V)
    (srcR dstR : nR → V) (srcC dstC : nC → V) (srcL dstL : nL → V)
    (srcV dstV : nV → V) (srcI dstI : nI → V)
    (G : Matrix nR nR ℝ) (C : (Matrix nC nC ℝ)ˣ) (L : (Matrix nL nL ℝ)ˣ) :
    (ofGraph refNodes srcR dstR srcC dstC srcL dstL srcV dstV srcI dstI G C L).AR =
      reducedIncidenceMatrix refNodes srcR dstR :=
  rfl

@[simp, grind =]
theorem ofGraph_AC {V nR nC nL nV nI : Type*} [DecidableEq V]
    [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (refNodes : Finset V)
    (srcR dstR : nR → V) (srcC dstC : nC → V) (srcL dstL : nL → V)
    (srcV dstV : nV → V) (srcI dstI : nI → V)
    (G : Matrix nR nR ℝ) (C : (Matrix nC nC ℝ)ˣ) (L : (Matrix nL nL ℝ)ˣ) :
    (ofGraph refNodes srcR dstR srcC dstC srcL dstL srcV dstV srcI dstI G C L).AC =
      reducedIncidenceMatrix refNodes srcC dstC :=
  rfl

@[simp, grind =]
theorem ofGraph_AL {V nR nC nL nV nI : Type*} [DecidableEq V]
    [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (refNodes : Finset V)
    (srcR dstR : nR → V) (srcC dstC : nC → V) (srcL dstL : nL → V)
    (srcV dstV : nV → V) (srcI dstI : nI → V)
    (G : Matrix nR nR ℝ) (C : (Matrix nC nC ℝ)ˣ) (L : (Matrix nL nL ℝ)ˣ) :
    (ofGraph refNodes srcR dstR srcC dstC srcL dstL srcV dstV srcI dstI G C L).AL =
      reducedIncidenceMatrix refNodes srcL dstL :=
  rfl

@[simp, grind =]
theorem ofGraph_AV {V nR nC nL nV nI : Type*} [DecidableEq V]
    [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (refNodes : Finset V)
    (srcR dstR : nR → V) (srcC dstC : nC → V) (srcL dstL : nL → V)
    (srcV dstV : nV → V) (srcI dstI : nI → V)
    (G : Matrix nR nR ℝ) (C : (Matrix nC nC ℝ)ˣ) (L : (Matrix nL nL ℝ)ˣ) :
    (ofGraph refNodes srcR dstR srcC dstC srcL dstL srcV dstV srcI dstI G C L).AV =
      reducedIncidenceMatrix refNodes srcV dstV :=
  rfl

@[simp, grind =]
theorem ofGraph_AI {V nR nC nL nV nI : Type*} [DecidableEq V]
    [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (refNodes : Finset V)
    (srcR dstR : nR → V) (srcC dstC : nC → V) (srcL dstL : nL → V)
    (srcV dstV : nV → V) (srcI dstI : nI → V)
    (G : Matrix nR nR ℝ) (C : (Matrix nC nC ℝ)ˣ) (L : (Matrix nL nL ℝ)ˣ) :
    (ofGraph refNodes srcR dstR srcC dstC srcL dstL srcV dstV srcI dstI G C L).AI =
      reducedIncidenceMatrix refNodes srcI dstI :=
  rfl

@[simp, grind =]
theorem ofGraph_G {V nR nC nL nV nI : Type*} [DecidableEq V]
    [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (refNodes : Finset V)
    (srcR dstR : nR → V) (srcC dstC : nC → V) (srcL dstL : nL → V)
    (srcV dstV : nV → V) (srcI dstI : nI → V)
    (G : Matrix nR nR ℝ) (C : (Matrix nC nC ℝ)ˣ) (L : (Matrix nL nL ℝ)ˣ) :
    (ofGraph refNodes srcR dstR srcC dstC srcL dstL srcV dstV srcI dstI G C L).G = G :=
  rfl

@[simp, grind =]
theorem ofGraph_C {V nR nC nL nV nI : Type*} [DecidableEq V]
    [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (refNodes : Finset V)
    (srcR dstR : nR → V) (srcC dstC : nC → V) (srcL dstL : nL → V)
    (srcV dstV : nV → V) (srcI dstI : nI → V)
    (G : Matrix nR nR ℝ) (C : (Matrix nC nC ℝ)ˣ) (L : (Matrix nL nL ℝ)ˣ) :
    (ofGraph refNodes srcR dstR srcC dstC srcL dstL srcV dstV srcI dstI G C L).C = C :=
  rfl

@[simp, grind =]
theorem ofGraph_L {V nR nC nL nV nI : Type*} [DecidableEq V]
    [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (refNodes : Finset V)
    (srcR dstR : nR → V) (srcC dstC : nC → V) (srcL dstL : nL → V)
    (srcV dstV : nV → V) (srcI dstI : nI → V)
    (G : Matrix nR nR ℝ) (C : (Matrix nC nC ℝ)ˣ) (L : (Matrix nL nL ℝ)ˣ) :
    (ofGraph refNodes srcR dstR srcC dstC srcL dstL srcV dstV srcI dstI G C L).L = L :=
  rfl

/-- Total inductive and capacitive energy
$H(\psi, q_C) = \frac{1}{2} (A_L^\top \psi)^\top L^{-1} (A_L^\top \psi) +
\frac{1}{2} q_C^\top C^{-1} q_C$ stored in a linear MONA circuit. -/
noncomputable def energy {nNode nR nC nL nV nI : Type*}
    [Fintype nNode] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (cir : LinearCircuit nNode nR nC nL nV nI) (ψ : nNode → ℝ) (qC : nC → ℝ) : ℝ :=
  (1 / 2 : ℝ) * quadForm (↑cir.L⁻¹ : Matrix nL nL ℝ) (cir.ALᵀ *ᵥ ψ) +
    (1 / 2 : ℝ) * quadForm (↑cir.C⁻¹ : Matrix nC nC ℝ) qC

/-- Unfolding identity for `LinearCircuit.energy`. -/
theorem energy_def {nNode nR nC nL nV nI : Type*}
    [Fintype nNode] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (cir : LinearCircuit nNode nR nC nL nV nI) (ψ : nNode → ℝ) (qC : nC → ℝ) :
    cir.energy ψ qC =
      (1 / 2 : ℝ) * quadForm (↑cir.L⁻¹ : Matrix nL nL ℝ) (cir.ALᵀ *ᵥ ψ) +
        (1 / 2 : ℝ) * quadForm (↑cir.C⁻¹ : Matrix nC nC ℝ) qC :=
  rfl

@[simp, grind =]
theorem energy_zero {nNode nR nC nL nV nI : Type*}
    [Fintype nNode] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (cir : LinearCircuit nNode nR nC nL nV nI) :
    cir.energy 0 0 = 0 := by
  simp [energy_def]

@[simp, grind =]
theorem energy_neg {nNode nR nC nL nV nI : Type*}
    [Fintype nNode] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (cir : LinearCircuit nNode nR nC nL nV nI) (ψ : nNode → ℝ) (qC : nC → ℝ) :
    cir.energy (-ψ) (-qC) = cir.energy ψ qC := by
  simp [energy_def, mulVec_neg]

/-- Voltage vector $v_I = A_I^\top \psi'$ across the independent current-source branches. -/
noncomputable def terminalVoltageI {nNode nR nC nL nV nI : Type*}
    [Fintype nNode] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (cir : LinearCircuit nNode nR nC nL nV nI) (ψ' : nNode → ℝ) : nI → ℝ :=
  cir.AIᵀ *ᵥ ψ'

/-- Unfolding identity for `LinearCircuit.terminalVoltageI`. -/
theorem terminalVoltageI_def {nNode nR nC nL nV nI : Type*}
    [Fintype nNode] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (cir : LinearCircuit nNode nR nC nL nV nI) (ψ' : nNode → ℝ) :
    cir.terminalVoltageI ψ' = cir.AIᵀ *ᵥ ψ' :=
  rfl

@[simp, grind =]
theorem terminalVoltageI_apply {nNode nR nC nL nV nI : Type*}
    [Fintype nNode] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (cir : LinearCircuit nNode nR nC nL nV nI) (ψ' : nNode → ℝ) (k : nI) :
    cir.terminalVoltageI ψ' k = (cir.AIᵀ *ᵥ ψ') k :=
  rfl

@[simp, grind =]
theorem terminalVoltageI_zero {nNode nR nC nL nV nI : Type*}
    [Fintype nNode] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL]
    (cir : LinearCircuit nNode nR nC nL nV nI) :
    cir.terminalVoltageI 0 = 0 := by
  simp [terminalVoltageI_def]

/-- Instantaneous MONA differential-algebraic circuit equations combining Kirchhoff's current law,
the capacitive constitutive equation, and the independent voltage-source constraint. -/
def IsSolutionAt {nNode nR nC nL nV nI : Type*}
    [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC]
    [Fintype nL] [DecidableEq nL] [Fintype nV] [Fintype nI]
    (cir : LinearCircuit nNode nR nC nL nV nI)
    (ψ ψ' : nNode → ℝ) (qC qC' : nC → ℝ) (qV' : nV → ℝ)
    (iSrc : nI → ℝ) (vSrc : nV → ℝ) : Prop :=
  (cir.AR * cir.G * cir.ARᵀ) *ᵥ ψ' + cir.AC *ᵥ qC' + cir.AV *ᵥ qV' +
      (cir.AL * (↑cir.L⁻¹ : Matrix nL nL ℝ) * cir.ALᵀ) *ᵥ ψ = -(cir.AI *ᵥ iSrc) ∧
    -(cir.ACᵀ *ᵥ ψ') + (↑cir.C⁻¹ : Matrix nC nC ℝ) *ᵥ qC = 0 ∧
    -(cir.AVᵀ *ᵥ ψ') = -vSrc

/-- Unfolding identity for `LinearCircuit.IsSolutionAt`. -/
theorem isSolutionAt_def {nNode nR nC nL nV nI : Type*}
    [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC]
    [Fintype nL] [DecidableEq nL] [Fintype nV] [Fintype nI]
    (cir : LinearCircuit nNode nR nC nL nV nI)
    (ψ ψ' : nNode → ℝ) (qC qC' : nC → ℝ) (qV' : nV → ℝ)
    (iSrc : nI → ℝ) (vSrc : nV → ℝ) :
    cir.IsSolutionAt ψ ψ' qC qC' qV' iSrc vSrc =
      ((cir.AR * cir.G * cir.ARᵀ) *ᵥ ψ' + cir.AC *ᵥ qC' + cir.AV *ᵥ qV' +
          (cir.AL * (↑cir.L⁻¹ : Matrix nL nL ℝ) * cir.ALᵀ) *ᵥ ψ = -(cir.AI *ᵥ iSrc) ∧
        -(cir.ACᵀ *ᵥ ψ') + (↑cir.C⁻¹ : Matrix nC nC ℝ) *ᵥ qC = 0 ∧
        -(cir.AVᵀ *ᵥ ψ') = -vSrc) :=
  rfl

@[simp, grind =]
theorem isSolutionAt_iff {nNode nR nC nL nV nI : Type*}
    [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC]
    [Fintype nL] [DecidableEq nL] [Fintype nV] [Fintype nI]
    (cir : LinearCircuit nNode nR nC nL nV nI)
    (ψ ψ' : nNode → ℝ) (qC qC' : nC → ℝ) (qV' : nV → ℝ)
    (iSrc : nI → ℝ) (vSrc : nV → ℝ) :
    cir.IsSolutionAt ψ ψ' qC qC' qV' iSrc vSrc ↔
      (cir.AR * cir.G * cir.ARᵀ) *ᵥ ψ' + cir.AC *ᵥ qC' + cir.AV *ᵥ qV' +
          (cir.AL * (↑cir.L⁻¹ : Matrix nL nL ℝ) * cir.ALᵀ) *ᵥ ψ = -(cir.AI *ᵥ iSrc) ∧
        -(cir.ACᵀ *ᵥ ψ') + (↑cir.C⁻¹ : Matrix nC nC ℝ) *ᵥ qC = 0 ∧
        -(cir.AVᵀ *ᵥ ψ') = -vSrc :=
  Iff.rfl

/-- Instantaneous reduced MONA equation $(A_R G A_R^\top) \psi' + (A_L L^{-1} A_L^\top) \psi =
-A_I i_{\mathrm{src}}$ for a circuit containing only resistors, inductors, and current sources. -/
def IsRLISolutionAt {nNode nR nC nL nV nI : Type*}
    [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC]
    [Fintype nL] [DecidableEq nL] [Fintype nI]
    (cir : LinearCircuit nNode nR nC nL nV nI)
    (ψ ψ' : nNode → ℝ) (iSrc : nI → ℝ) : Prop :=
  (cir.AR * cir.G * cir.ARᵀ) *ᵥ ψ' +
      (cir.AL * (↑cir.L⁻¹ : Matrix nL nL ℝ) * cir.ALᵀ) *ᵥ ψ = -(cir.AI *ᵥ iSrc)

/-- Unfolding identity for `LinearCircuit.IsRLISolutionAt`. -/
theorem isRLISolutionAt_def {nNode nR nC nL nV nI : Type*}
    [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC]
    [Fintype nL] [DecidableEq nL] [Fintype nI]
    (cir : LinearCircuit nNode nR nC nL nV nI)
    (ψ ψ' : nNode → ℝ) (iSrc : nI → ℝ) :
    cir.IsRLISolutionAt ψ ψ' iSrc =
      ((cir.AR * cir.G * cir.ARᵀ) *ᵥ ψ' +
        (cir.AL * (↑cir.L⁻¹ : Matrix nL nL ℝ) * cir.ALᵀ) *ᵥ ψ = -(cir.AI *ᵥ iSrc)) :=
  rfl

@[simp, grind =]
theorem isRLISolutionAt_iff {nNode nR nC nL nV nI : Type*}
    [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC]
    [Fintype nL] [DecidableEq nL] [Fintype nI]
    (cir : LinearCircuit nNode nR nC nL nV nI)
    (ψ ψ' : nNode → ℝ) (iSrc : nI → ℝ) :
    cir.IsRLISolutionAt ψ ψ' iSrc ↔
      (cir.AR * cir.G * cir.ARᵀ) *ᵥ ψ' +
        (cir.AL * (↑cir.L⁻¹ : Matrix nL nL ℝ) * cir.ALᵀ) *ᵥ ψ = -(cir.AI *ᵥ iSrc) :=
  Iff.rfl

end LinearCircuit

/-! ### Coupled field-circuit state space and DAE formulation -/

/-- Composite state vector $y = (\psi, q_C, q_V, q_M, a)$ collecting magnetic node potentials,
capacitor charges, voltage-source charges, magnetic-device terminal charges, and magnetic vector
potential degrees of freedom. -/
@[ext]
structure CoupledState (nNode nC nV nM nA : Type*) where
  /-- Magnetic node potentials $\psi$. -/
  ψ : nNode → ℝ
  /-- Capacitor branch charges $q_C$. -/
  qC : nC → ℝ
  /-- Independent voltage-source branch charges $q_V$. -/
  qV : nV → ℝ
  /-- Magnetic-device terminal branch charges $q_M$. -/
  qM : nM → ℝ
  /-- Magnetic vector potential degrees of freedom $a$. -/
  a : nA → ℝ

namespace CoupledState

section AlgebraicStructure

variable {nNode nC nV nM nA : Type*}

/-- Componentwise zero state vector. -/
instance instZero : Zero (CoupledState nNode nC nV nM nA) where
  zero := ⟨0, 0, 0, 0, 0⟩

/-- Componentwise addition of composite state vectors. -/
noncomputable instance instAdd : Add (CoupledState nNode nC nV nM nA) where
  add x y := ⟨x.ψ + y.ψ, x.qC + y.qC, x.qV + y.qV, x.qM + y.qM, x.a + y.a⟩

/-- Componentwise subtraction of composite state vectors. -/
noncomputable instance instSub : Sub (CoupledState nNode nC nV nM nA) where
  sub x y := ⟨x.ψ - y.ψ, x.qC - y.qC, x.qV - y.qV, x.qM - y.qM, x.a - y.a⟩

/-- Componentwise negation of composite state vectors. -/
noncomputable instance instNeg : Neg (CoupledState nNode nC nV nM nA) where
  neg x := ⟨-x.ψ, -x.qC, -x.qV, -x.qM, -x.a⟩

/-- Componentwise real scalar multiplication of composite state vectors. -/
noncomputable instance instSMul : SMul ℝ (CoupledState nNode nC nV nM nA) where
  smul c x := ⟨c • x.ψ, c • x.qC, c • x.qV, c • x.qM, c • x.a⟩

@[simp, grind =]
theorem zero_ψ : (0 : CoupledState nNode nC nV nM nA).ψ = 0 := rfl

@[simp, grind =]
theorem zero_qC : (0 : CoupledState nNode nC nV nM nA).qC = 0 := rfl

@[simp, grind =]
theorem zero_qV : (0 : CoupledState nNode nC nV nM nA).qV = 0 := rfl

@[simp, grind =]
theorem zero_qM : (0 : CoupledState nNode nC nV nM nA).qM = 0 := rfl

@[simp, grind =]
theorem zero_a : (0 : CoupledState nNode nC nV nM nA).a = 0 := rfl

@[simp, grind =]
theorem add_ψ (x y : CoupledState nNode nC nV nM nA) : (x + y).ψ = x.ψ + y.ψ := rfl

@[simp, grind =]
theorem add_qC (x y : CoupledState nNode nC nV nM nA) : (x + y).qC = x.qC + y.qC := rfl

@[simp, grind =]
theorem add_qV (x y : CoupledState nNode nC nV nM nA) : (x + y).qV = x.qV + y.qV := rfl

@[simp, grind =]
theorem add_qM (x y : CoupledState nNode nC nV nM nA) : (x + y).qM = x.qM + y.qM := rfl

@[simp, grind =]
theorem add_a (x y : CoupledState nNode nC nV nM nA) : (x + y).a = x.a + y.a := rfl

@[simp, grind =]
theorem sub_ψ (x y : CoupledState nNode nC nV nM nA) : (x - y).ψ = x.ψ - y.ψ := rfl

@[simp, grind =]
theorem sub_qC (x y : CoupledState nNode nC nV nM nA) : (x - y).qC = x.qC - y.qC := rfl

@[simp, grind =]
theorem sub_qV (x y : CoupledState nNode nC nV nM nA) : (x - y).qV = x.qV - y.qV := rfl

@[simp, grind =]
theorem sub_qM (x y : CoupledState nNode nC nV nM nA) : (x - y).qM = x.qM - y.qM := rfl

@[simp, grind =]
theorem sub_a (x y : CoupledState nNode nC nV nM nA) : (x - y).a = x.a - y.a := rfl

@[simp, grind =]
theorem neg_ψ (x : CoupledState nNode nC nV nM nA) : (-x).ψ = -x.ψ := rfl

@[simp, grind =]
theorem neg_qC (x : CoupledState nNode nC nV nM nA) : (-x).qC = -x.qC := rfl

@[simp, grind =]
theorem neg_qV (x : CoupledState nNode nC nV nM nA) : (-x).qV = -x.qV := rfl

@[simp, grind =]
theorem neg_qM (x : CoupledState nNode nC nV nM nA) : (-x).qM = -x.qM := rfl

@[simp, grind =]
theorem neg_a (x : CoupledState nNode nC nV nM nA) : (-x).a = -x.a := rfl

@[simp, grind =]
theorem smul_ψ (c : ℝ) (x : CoupledState nNode nC nV nM nA) : (c • x).ψ = c • x.ψ := rfl

@[simp, grind =]
theorem smul_qC (c : ℝ) (x : CoupledState nNode nC nV nM nA) : (c • x).qC = c • x.qC := rfl

@[simp, grind =]
theorem smul_qV (c : ℝ) (x : CoupledState nNode nC nV nM nA) : (c • x).qV = c • x.qV := rfl

@[simp, grind =]
theorem smul_qM (c : ℝ) (x : CoupledState nNode nC nV nM nA) : (c • x).qM = c • x.qM := rfl

@[simp, grind =]
theorem smul_a (c : ℝ) (x : CoupledState nNode nC nV nM nA) : (c • x).a = c • x.a := rfl

/-- Componentwise additive commutative group structure on `CoupledState`. -/
noncomputable instance instAddCommGroup : AddCommGroup (CoupledState nNode nC nV nM nA) where
  nsmul n x := ⟨n • x.ψ, n • x.qC, n • x.qV, n • x.qM, n • x.a⟩
  zsmul z x := ⟨z • x.ψ, z • x.qC, z • x.qV, z • x.qM, z • x.a⟩
  add_assoc x y z := by ext <;> exact add_assoc _ _ _
  zero_add x := by ext <;> exact zero_add _
  add_zero x := by ext <;> exact add_zero _
  nsmul_zero x := by ext <;> exact zero_smul ℕ _
  nsmul_succ n x := by ext <;> exact succ_nsmul _ n
  sub_eq_add_neg x y := by ext <;> exact sub_eq_add_neg _ _
  zsmul_zero' x := by ext <;> exact zero_smul ℤ _
  zsmul_succ' n x := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n x := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel x := by ext <;> exact neg_add_cancel _
  add_comm x y := by ext <;> exact add_comm _ _

/-- Componentwise real vector space structure on `CoupledState`. -/
noncomputable instance instModule : Module ℝ (CoupledState nNode nC nV nM nA) where
  one_smul x := by ext <;> exact one_smul ℝ _
  mul_smul c d x := by ext <;> exact mul_smul c d _
  smul_zero c := by ext <;> exact smul_zero c
  smul_add c x y := by ext <;> exact smul_add c _ _
  add_smul c d x := by ext <;> exact add_smul c d _
  zero_smul x := by ext <;> exact zero_smul ℝ _

end AlgebraicStructure

section Dot

variable {nNode nC nV nM nA : Type*}
  [Fintype nNode] [Fintype nC] [Fintype nV] [Fintype nM] [Fintype nA]

/-- Euclidean scalar product of two composite state vectors across all five state blocks. -/
noncomputable def dot (x y : CoupledState nNode nC nV nM nA) : ℝ :=
  x.ψ ⬝ᵥ y.ψ + x.qC ⬝ᵥ y.qC + x.qV ⬝ᵥ y.qV + x.qM ⬝ᵥ y.qM + x.a ⬝ᵥ y.a

/-- Unfolding identity for `CoupledState.dot`. -/
theorem dot_def (x y : CoupledState nNode nC nV nM nA) :
    x.dot y = x.ψ ⬝ᵥ y.ψ + x.qC ⬝ᵥ y.qC + x.qV ⬝ᵥ y.qV + x.qM ⬝ᵥ y.qM + x.a ⬝ᵥ y.a :=
  rfl

/-- Symmetry of the composite Euclidean scalar product `CoupledState.dot`. -/
theorem dot_comm (x y : CoupledState nNode nC nV nM nA) : x.dot y = y.dot x := by
  simp only [dot_def, dotProduct_comm]

/-- Left additivity of `CoupledState.dot`. -/
theorem dot_add_left (x₁ x₂ y : CoupledState nNode nC nV nM nA) :
    (x₁ + x₂).dot y = x₁.dot y + x₂.dot y := by
  simp only [dot_def, add_ψ, add_qC, add_qV, add_qM, add_a, add_dotProduct]
  ring

/-- Right additivity of `CoupledState.dot`. -/
theorem dot_add_right (x y₁ y₂ : CoupledState nNode nC nV nM nA) :
    x.dot (y₁ + y₂) = x.dot y₁ + x.dot y₂ := by
  rw [dot_comm, dot_add_left, dot_comm y₁, dot_comm y₂]

/-- Left negation law for `CoupledState.dot`. -/
theorem dot_neg_left (x y : CoupledState nNode nC nV nM nA) : (-x).dot y = -x.dot y := by
  simp only [dot_def, neg_ψ, neg_qC, neg_qV, neg_qM, neg_a, neg_dotProduct]
  ring

/-- Right negation law for `CoupledState.dot`. -/
theorem dot_neg_right (x y : CoupledState nNode nC nV nM nA) : x.dot (-y) = -x.dot y := by
  rw [dot_comm, dot_neg_left, dot_comm]

/-- Left scalar linearity of `CoupledState.dot`. -/
theorem dot_smul_left (c : ℝ) (x y : CoupledState nNode nC nV nM nA) :
    (c • x).dot y = c * x.dot y := by
  simp only [dot_def, smul_ψ, smul_qC, smul_qV, smul_qM, smul_a, smul_dotProduct, smul_eq_mul]
  ring

/-- Right scalar linearity of `CoupledState.dot`. -/
theorem dot_smul_right (c : ℝ) (x y : CoupledState nNode nC nV nM nA) :
    x.dot (c • y) = c * x.dot y := by
  rw [dot_comm, dot_smul_left, dot_comm]

@[simp, grind =]
theorem dot_zero_left (y : CoupledState nNode nC nV nM nA) :
    (0 : CoupledState nNode nC nV nM nA).dot y = 0 := by
  simp [dot_def]

@[simp, grind =]
theorem dot_zero_right (x : CoupledState nNode nC nV nM nA) :
    x.dot (0 : CoupledState nNode nC nV nM nA) = 0 := by
  simp [dot_def]

end Dot

end CoupledState

/-- Componentwise time-differentiability predicate for a composite field-circuit trajectory
$y : \mathbb{R} \to \mathrm{CoupledState}$ with derivative $y'$ at time $t$. -/
def HasCoupledDerivAt {nNode nC nV nM nA : Type*}
    (y : ℝ → CoupledState nNode nC nV nM nA)
    (y' : CoupledState nNode nC nV nM nA) (t : ℝ) : Prop :=
  HasDerivAt (fun s ↦ (y s).ψ) y'.ψ t ∧
    HasDerivAt (fun s ↦ (y s).qC) y'.qC t ∧
    HasDerivAt (fun s ↦ (y s).qV) y'.qV t ∧
    HasDerivAt (fun s ↦ (y s).qM) y'.qM t ∧
    HasDerivAt (fun s ↦ (y s).a) y'.a t

/-- Unfolding identity for `HasCoupledDerivAt`. -/
theorem hasCoupledDerivAt_def {nNode nC nV nM nA : Type*}
    (y : ℝ → CoupledState nNode nC nV nM nA)
    (y' : CoupledState nNode nC nV nM nA) (t : ℝ) :
    HasCoupledDerivAt y y' t =
      (HasDerivAt (fun s ↦ (y s).ψ) y'.ψ t ∧
        HasDerivAt (fun s ↦ (y s).qC) y'.qC t ∧
        HasDerivAt (fun s ↦ (y s).qV) y'.qV t ∧
        HasDerivAt (fun s ↦ (y s).qM) y'.qM t ∧
        HasDerivAt (fun s ↦ (y s).a) y'.a t) :=
  rfl

@[simp, grind =]
theorem hasCoupledDerivAt_iff {nNode nC nV nM nA : Type*}
    (y : ℝ → CoupledState nNode nC nV nM nA)
    (y' : CoupledState nNode nC nV nM nA) (t : ℝ) :
    HasCoupledDerivAt y y' t ↔
      HasDerivAt (fun s ↦ (y s).ψ) y'.ψ t ∧
        HasDerivAt (fun s ↦ (y s).qC) y'.qC t ∧
        HasDerivAt (fun s ↦ (y s).qV) y'.qV t ∧
        HasDerivAt (fun s ↦ (y s).qM) y'.qM t ∧
        HasDerivAt (fun s ↦ (y s).a) y'.a t :=
  Iff.rfl

/-- Coupled magneto-quasistatic field and MONA linear electric circuit interconnected via reduced
branch-to-node incidence matrix `AM`. -/
@[ext]
structure FieldCircuitCoupling (nNode nR nC nL nV nI nM nA : Type*)
    [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL] where
  /-- MONA linear electric circuit subsystem. -/
  cir : LinearCircuit nNode nR nC nL nV nI
  /-- Magneto-quasistatic field device subsystem. -/
  dev : MagneticDevice nA nM
  /-- Reduced branch-to-node incidence matrix $A_M$ of the magnetic-device terminals. -/
  AM : Matrix nNode nM ℝ

namespace FieldCircuitCoupling

/-- Total magnetic and electric energy
$H(\psi, q_C, a) = \frac{1}{2}((A_L^\top \psi)^\top L^{-1} (A_L^\top \psi) +
q_C^\top C^{-1} q_C + a^\top K_\nu a)$ stored in the coupled field-circuit model. -/
noncomputable def energy {nNode nR nC nL nV nI nM nA : Type*}
    [Fintype nNode] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL] [Fintype nA]
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (y : CoupledState nNode nC nV nM nA) : ℝ :=
  (1 / 2 : ℝ) *
    (quadForm (↑fc.cir.L⁻¹ : Matrix nL nL ℝ) (fc.cir.ALᵀ *ᵥ y.ψ) +
      quadForm (↑fc.cir.C⁻¹ : Matrix nC nC ℝ) y.qC +
      quadForm fc.dev.Kν y.a)

/-- Unfolding identity for `FieldCircuitCoupling.energy`. -/
theorem energy_def {nNode nR nC nL nV nI nM nA : Type*}
    [Fintype nNode] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL] [Fintype nA]
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (y : CoupledState nNode nC nV nM nA) :
    fc.energy y =
      (1 / 2 : ℝ) *
        (quadForm (↑fc.cir.L⁻¹ : Matrix nL nL ℝ) (fc.cir.ALᵀ *ᵥ y.ψ) +
          quadForm (↑fc.cir.C⁻¹ : Matrix nC nC ℝ) y.qC +
          quadForm fc.dev.Kν y.a) :=
  rfl

/-- The coupled stored energy equals the sum of the circuit energy and the magnetic-device
energy. -/
theorem energy_eq_add_subsystem_energy {nNode nR nC nL nV nI nM nA : Type*}
    [Fintype nNode] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL] [Fintype nA]
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (y : CoupledState nNode nC nV nM nA) :
    fc.energy y = fc.cir.energy y.ψ y.qC + fc.dev.energy y.a := by
  rw [energy_def, LinearCircuit.energy_def, MagneticDevice.energy_def]
  ring

@[simp, grind =]
theorem energy_zero {nNode nR nC nL nV nI nM nA : Type*}
    [Fintype nNode] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL] [Fintype nA]
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA) :
    fc.energy 0 = 0 := by
  simp [energy_def]

@[simp, grind =]
theorem energy_neg {nNode nR nC nL nV nI nM nA : Type*}
    [Fintype nNode] [Fintype nC] [DecidableEq nC] [Fintype nL] [DecidableEq nL] [Fintype nA]
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (y : CoupledState nNode nC nV nM nA) :
    fc.energy (-y) = fc.energy y := by
  simp [energy_def, mulVec_neg]

/-- Instantaneous coupled field-circuit differential-algebraic equations relating composite state
$y$, composite rate $y'$, independent current sources $i_{\mathrm{src}}$, and independent voltage
sources $v_{\mathrm{src}}$. -/
def IsSolutionAt {nNode nR nC nL nV nI nM nA : Type*}
    [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC]
    [Fintype nL] [DecidableEq nL] [Fintype nV] [Fintype nI] [Fintype nM] [Fintype nA]
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (y y' : CoupledState nNode nC nV nM nA) (iSrc : nI → ℝ) (vSrc : nV → ℝ) : Prop :=
  ((fc.cir.AR * fc.cir.G * fc.cir.ARᵀ) *ᵥ y'.ψ + fc.cir.AC *ᵥ y'.qC + fc.cir.AV *ᵥ y'.qV +
      fc.AM *ᵥ y'.qM + (fc.cir.AL * (↑fc.cir.L⁻¹ : Matrix nL nL ℝ) * fc.cir.ALᵀ) *ᵥ y.ψ =
      -(fc.cir.AI *ᵥ iSrc)) ∧
    (-(fc.cir.ACᵀ *ᵥ y'.ψ) + (↑fc.cir.C⁻¹ : Matrix nC nC ℝ) *ᵥ y.qC = 0) ∧
    (-(fc.cir.AVᵀ *ᵥ y'.ψ) = -vSrc) ∧
    (-(fc.AMᵀ *ᵥ y'.ψ) + fc.dev.Xᵀ *ᵥ y'.a = 0) ∧
    (fc.dev.Mσ *ᵥ y'.a + fc.dev.Kν *ᵥ y.a - fc.dev.X *ᵥ y'.qM = 0)

/-- Unfolding identity for `FieldCircuitCoupling.IsSolutionAt`. -/
theorem isSolutionAt_def {nNode nR nC nL nV nI nM nA : Type*}
    [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC]
    [Fintype nL] [DecidableEq nL] [Fintype nV] [Fintype nI] [Fintype nM] [Fintype nA]
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (y y' : CoupledState nNode nC nV nM nA) (iSrc : nI → ℝ) (vSrc : nV → ℝ) :
    fc.IsSolutionAt y y' iSrc vSrc =
      (((fc.cir.AR * fc.cir.G * fc.cir.ARᵀ) *ᵥ y'.ψ + fc.cir.AC *ᵥ y'.qC + fc.cir.AV *ᵥ y'.qV +
          fc.AM *ᵥ y'.qM + (fc.cir.AL * (↑fc.cir.L⁻¹ : Matrix nL nL ℝ) * fc.cir.ALᵀ) *ᵥ y.ψ =
          -(fc.cir.AI *ᵥ iSrc)) ∧
        (-(fc.cir.ACᵀ *ᵥ y'.ψ) + (↑fc.cir.C⁻¹ : Matrix nC nC ℝ) *ᵥ y.qC = 0) ∧
        (-(fc.cir.AVᵀ *ᵥ y'.ψ) = -vSrc) ∧
        (-(fc.AMᵀ *ᵥ y'.ψ) + fc.dev.Xᵀ *ᵥ y'.a = 0) ∧
        (fc.dev.Mσ *ᵥ y'.a + fc.dev.Kν *ᵥ y.a - fc.dev.X *ᵥ y'.qM = 0)) :=
  rfl

@[simp, grind =]
theorem isSolutionAt_iff {nNode nR nC nL nV nI nM nA : Type*}
    [Fintype nNode] [Fintype nR] [Fintype nC] [DecidableEq nC]
    [Fintype nL] [DecidableEq nL] [Fintype nV] [Fintype nI] [Fintype nM] [Fintype nA]
    (fc : FieldCircuitCoupling nNode nR nC nL nV nI nM nA)
    (y y' : CoupledState nNode nC nV nM nA) (iSrc : nI → ℝ) (vSrc : nV → ℝ) :
    fc.IsSolutionAt y y' iSrc vSrc ↔
      ((fc.cir.AR * fc.cir.G * fc.cir.ARᵀ) *ᵥ y'.ψ + fc.cir.AC *ᵥ y'.qC + fc.cir.AV *ᵥ y'.qV +
          fc.AM *ᵥ y'.qM + (fc.cir.AL * (↑fc.cir.L⁻¹ : Matrix nL nL ℝ) * fc.cir.ALᵀ) *ᵥ y.ψ =
          -(fc.cir.AI *ᵥ iSrc)) ∧
        (-(fc.cir.ACᵀ *ᵥ y'.ψ) + (↑fc.cir.C⁻¹ : Matrix nC nC ℝ) *ᵥ y.qC = 0) ∧
        (-(fc.cir.AVᵀ *ᵥ y'.ψ) = -vSrc) ∧
        (-(fc.AMᵀ *ᵥ y'.ψ) + fc.dev.Xᵀ *ᵥ y'.a = 0) ∧
        (fc.dev.Mσ *ᵥ y'.a + fc.dev.Kν *ᵥ y.a - fc.dev.X *ᵥ y'.qM = 0) :=
  Iff.rfl

end FieldCircuitCoupling

end Papers.arxiv_2404_15438
