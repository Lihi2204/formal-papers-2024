module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Afham, Chris Ferrie,
   "Riemannian-geometric generalizations of quantum fidelities and Bures-Wasserstein distance",
   arXiv:2410.04937, https://arxiv.org/abs/2410.04937, DOI: https://doi.org/10.1063/5.0252803.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04937.Defs

import Papers.arxiv_2410_04937.PolarFidelity
import Papers.arxiv_2410_04937.PolarIdentities

/-!
# Block-Matrix SDP Characterization of Total Uhlmann Fidelity

This module formalizes the $3d \times 3d$ block-matrix semidefinite programming (SDP) primal
problem $(\Phi, A, B)$, its optimal objective value $\mathrm{F}^{\mathrm{U}}(P, R) +
\mathrm{F}^{\mathrm{U}}(Q, R)$, and the existence and strict uniqueness of the optimal primal
feasible solution $X_\star$ from Section 6 of A. Afham and Chris Ferrie, *"Riemannian-geometric
generalizations of quantum fidelities and Bures-Wasserstein distance"*, `arXiv:2410.04937`
(*Journal of Mathematical Physics*, 2025, DOI: `10.1063/5.0252803`), under standard Lean axioms on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- **$3 \times 3$ block-matrix SDP carriers and primal problem**:
  `sdpBlock`, `sdpObjectiveA`, `sdpTargetB`, `sdpDiagMap`, `IsSdpPrimalFeasible`,
  `sdpOptimalX`, `sdpPrintedX`.
- **Total-fidelity SDP optimality, uniqueness, and polar-order counterexample**:
  `isHermitian_sdpObjectiveA`, `isHermitian_sdpDiagMap`, `posDef_sdpTargetB`,
  `isSdpPrimalFeasible_sdpOptimalX`, `sdp_objective_eq_ofReal_re`, `sdp_objective_im_eq_zero`,
  `sdp_objective_re_eq`, `sdp_objective_le`, `sdpOptimalX_block_01`, `sdpOptimalX_block_02`,
  `sdpOptimalX_block_12`, `sdp_objective_sdpOptimalX`, `sdp_objective_re_sdpOptimalX`,
  `existsUnique_sdpOptimalX`, `eq_sdpOptimalX_of_isSdpPrimalFeasible_of_inner_eq`,
  `prop_6_1_printed_polar_order_counterexample`.

## Source correspondence

- `main.tex`, Section 6 (`\label{Sec:BlockMatrix}`,
  lines 1111–1243): Equations 94–97 and Proposition 6.1.

## Formalization Notes

- In Proposition 6.1 (`main.tex`, line 1159), the theorem box
  writes $U_P := \mathrm{Pol}(R^{1/2} P^{1/2})$ and $U_Q := \mathrm{Pol}(R^{1/2} Q^{1/2})$,
  whereas the proof (line 1168) and Theorem 6.2 (line 1280) use the reversed polar factors
  $U_P := \mathrm{Pol}(P^{1/2} R^{1/2})$ and $U_Q := \mathrm{Pol}(Q^{1/2} R^{1/2})$. For
  non-commuting positive definite matrices $P, Q, R$, the printed factor order yields a primal
  feasible matrix (`sdpPrintedX`) whose objective value is strictly smaller than
  $\mathrm{F}^{\mathrm{U}}(P, R) + \mathrm{F}^{\mathrm{U}}(Q, R)$
  (`prop_6_1_printed_polar_order_counterexample`), while the proof's factor order (`sdpOptimalX`)
  achieves optimality and uniqueness (`sdp_objective_sdpOptimalX`, `existsUnique_sdpOptimalX`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_04937

open Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix.Norms.Frobenius
open scoped MatrixOrder ComplexOrder

local instance instMatrixNonUnitalCFCBlockSDP {n : Type*} [Fintype n] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n ℂ) IsSelfAdjoint := by
  classical infer_instance

private lemma posDef_cfcSqrt {n : Type*} [Fintype n] {H : Matrix n n ℂ} (hH : H.PosDef) :
    (CFC.sqrt H).PosDef := by
  classical
  rw [← isStrictlyPositive_iff_posDef] at hH ⊢
  exact (CStarAlgebra.isStrictlyPositive_iff_isStrictlyPositive_sqrt_and_eq_sqrt_mul_sqrt.mp hH).1

private lemma isHermitian_cfcSqrt {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    (CFC.sqrt A).IsHermitian := by
  classical exact (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian

private lemma isUnit_cfcSqrt {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℂ}
    (hS : S.PosDef) : IsUnit (CFC.sqrt S) :=
  (posDef_cfcSqrt hS).isUnit

private lemma mul_inv_cancel_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsUnit M) : M * M⁻¹ = 1 := by
  let _ : Invertible M := hM.invertible; exact Matrix.mul_inv_of_invertible M

private lemma inv_mul_cancel_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsUnit M) : M⁻¹ * M = 1 := by
  let _ : Invertible M := hM.invertible; exact Matrix.inv_mul_of_invertible M

private lemma mulVec_injective_of_isUnit_local {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsUnit M) : Function.Injective M.mulVec := fun x y hxy ↦ by
  calc x = (M⁻¹ * M) *ᵥ x := by rw [inv_mul_cancel_of_isUnit hM, Matrix.one_mulVec]
    _ = M⁻¹ *ᵥ (M *ᵥ y) := by rw [← Matrix.mulVec_mulVec, hxy]
    _ = y := by rw [Matrix.mulVec_mulVec, inv_mul_cancel_of_isUnit hM, Matrix.one_mulVec]

/-! ### 1. $3 \times 3$ Block-Matrix SDP Carriers and Primal Problem -/

/-- Extraction of the $(a, b)$ block ($a, b \in \mathrm{Fin}\, 3$) from a $3 \times 3$ block
matrix indexed by $\mathrm{Fin}\, 3 \times n$. -/
def sdpBlock {n : Type*} (a b : Fin 3) (X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) : Matrix n n ℂ :=
  fun i j ↦ X (a, i) (b, j)

theorem sdpBlock_def {n : Type*} (a b : Fin 3) (X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) :
    sdpBlock a b X = fun i j ↦ X (a, i) (b, j) := by rfl

@[simp, grind =]
theorem sdpBlock_apply {n : Type*} (a b : Fin 3) (X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) (i j : n) :
    sdpBlock a b X i j = X (a, i) (b, j) := by rfl

/-- The Hermitian $3 \times 3$ block objective matrix $A$ with $\frac{1}{2} I$ in blocks
$(0, 2), (1, 2), (2, 0), (2, 1)$ and $0$ elsewhere. -/
def sdpObjectiveA (n : Type*) [DecidableEq n] : Matrix (Fin 3 × n) (Fin 3 × n) ℂ :=
  fun p q ↦
    if (p.1 = 0 ∧ q.1 = 2) ∨ (p.1 = 1 ∧ q.1 = 2) ∨
        (p.1 = 2 ∧ q.1 = 0) ∨ (p.1 = 2 ∧ q.1 = 1) then
      if p.2 = q.2 then (1 / 2 : ℂ) else 0
    else 0

theorem sdpObjectiveA_def (n : Type*) [DecidableEq n] :
    sdpObjectiveA n = fun p q ↦
      if (p.1 = 0 ∧ q.1 = 2) ∨ (p.1 = 1 ∧ q.1 = 2) ∨
          (p.1 = 2 ∧ q.1 = 0) ∨ (p.1 = 2 ∧ q.1 = 1) then
        if p.2 = q.2 then (1 / 2 : ℂ) else 0
      else 0 := by rfl

@[simp, grind =]
theorem sdpObjectiveA_apply (n : Type*) [DecidableEq n] (p q : Fin 3 × n) :
    sdpObjectiveA n p q =
      if (p.1 = 0 ∧ q.1 = 2) ∨ (p.1 = 1 ∧ q.1 = 2) ∨
          (p.1 = 2 ∧ q.1 = 0) ∨ (p.1 = 2 ∧ q.1 = 1) then
        if p.2 = q.2 then (1 / 2 : ℂ) else 0
      else 0 := by rfl

/-- The $3 \times 3$ block-diagonal target matrix $B = \mathrm{diag}(P, Q, R)$. -/
def sdpTargetB {n : Type*} (P Q R : Matrix n n ℂ) : Matrix (Fin 3 × n) (Fin 3 × n) ℂ :=
  fun p q ↦ if p.1 = q.1 then ![P, Q, R] p.1 p.2 q.2 else 0

theorem sdpTargetB_def {n : Type*} (P Q R : Matrix n n ℂ) :
    sdpTargetB P Q R = fun p q ↦ if p.1 = q.1 then ![P, Q, R] p.1 p.2 q.2 else 0 := by rfl

@[simp, grind =]
theorem sdpTargetB_apply {n : Type*} (P Q R : Matrix n n ℂ) (p q : Fin 3 × n) :
    sdpTargetB P Q R p q = if p.1 = q.1 then ![P, Q, R] p.1 p.2 q.2 else 0 := by rfl

/-- The Hermitian-preserving block-diagonal projection $\Phi$ zeroing off-diagonal blocks and
preserving the three diagonal blocks $(M_{11}, M_{22}, M_{33})$. -/
def sdpDiagMap {n : Type*} (X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) :
    Matrix (Fin 3 × n) (Fin 3 × n) ℂ :=
  fun p q ↦ if p.1 = q.1 then X p q else 0

theorem sdpDiagMap_def {n : Type*} (X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) :
    sdpDiagMap X = fun p q ↦ if p.1 = q.1 then X p q else 0 := by rfl

@[simp, grind =]
theorem sdpDiagMap_apply {n : Type*} (X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) (p q : Fin 3 × n) :
    sdpDiagMap X p q = if p.1 = q.1 then X p q else 0 := by rfl

/-- Primal feasibility predicate $X \ge 0 \wedge \Phi(X) = B$ for the total-fidelity SDP
$(\Phi, A, B)$. -/
def IsSdpPrimalFeasible {n : Type*} (P Q R : Matrix n n ℂ)
    (X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) : Prop :=
  X.PosSemidef ∧ sdpDiagMap X = sdpTargetB P Q R

theorem isSdpPrimalFeasible_def {n : Type*} (P Q R : Matrix n n ℂ)
    (X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) :
    IsSdpPrimalFeasible P Q R X ↔ X.PosSemidef ∧ sdpDiagMap X = sdpTargetB P Q R := by rfl

@[simp, grind =]
theorem isSdpPrimalFeasible_iff {n : Type*} {P Q R : Matrix n n ℂ}
    {X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ} :
    IsSdpPrimalFeasible P Q R X ↔ X.PosSemidef ∧ sdpDiagMap X = sdpTargetB P Q R := by rfl

private def sdpTallFactor {n : Type*} [Fintype n] [DecidableEq n]
    (U_P U_Q P Q R : Matrix n n ℂ) : Matrix (Fin 3 × n) n ℂ :=
  Matrix.of fun p j ↦ ![CFC.sqrt P * U_P, CFC.sqrt Q * U_Q, CFC.sqrt R] p.1 p.2 j

/-- The unique optimal primal feasible block matrix $X_\star = T T^*$, where $T$ has block rows
$P^{1/2} U_P$, $Q^{1/2} U_Q$, and $R^{1/2}$ with $U_P = \mathrm{Pol}(P^{1/2} R^{1/2})$ and
$U_Q = \mathrm{Pol}(Q^{1/2} R^{1/2})$. -/
def sdpOptimalX {n : Type*} [Fintype n] [DecidableEq n] (P Q R : Matrix n n ℂ) :
    Matrix (Fin 3 × n) (Fin 3 × n) ℂ :=
  let T := sdpTallFactor (polarFactor (CFC.sqrt P * CFC.sqrt R))
    (polarFactor (CFC.sqrt Q * CFC.sqrt R)) P Q R
  T * Tᴴ

theorem sdpOptimalX_def {n : Type*} [Fintype n] [DecidableEq n] (P Q R : Matrix n n ℂ) :
    sdpOptimalX P Q R =
      (Matrix.of fun (p : Fin 3 × n) (j : n) ↦
        ![CFC.sqrt P * polarFactor (CFC.sqrt P * CFC.sqrt R),
          CFC.sqrt Q * polarFactor (CFC.sqrt Q * CFC.sqrt R), CFC.sqrt R] p.1 p.2 j) *
      (Matrix.of fun (p : Fin 3 × n) (j : n) ↦
        ![CFC.sqrt P * polarFactor (CFC.sqrt P * CFC.sqrt R),
          CFC.sqrt Q * polarFactor (CFC.sqrt Q * CFC.sqrt R), CFC.sqrt R] p.1 p.2 j)ᴴ := by rfl

/-- The block matrix formed using the reversed polar factors
$U_P' = \mathrm{Pol}(R^{1/2} P^{1/2})$ and $U_Q' = \mathrm{Pol}(R^{1/2} Q^{1/2})$. -/
def sdpPrintedX {n : Type*} [Fintype n] [DecidableEq n] (P Q R : Matrix n n ℂ) :
    Matrix (Fin 3 × n) (Fin 3 × n) ℂ :=
  let T := sdpTallFactor (polarFactor (CFC.sqrt R * CFC.sqrt P))
    (polarFactor (CFC.sqrt R * CFC.sqrt Q)) P Q R
  T * Tᴴ

theorem sdpPrintedX_def {n : Type*} [Fintype n] [DecidableEq n] (P Q R : Matrix n n ℂ) :
    sdpPrintedX P Q R =
      (Matrix.of fun (p : Fin 3 × n) (j : n) ↦
        ![CFC.sqrt P * polarFactor (CFC.sqrt R * CFC.sqrt P),
          CFC.sqrt Q * polarFactor (CFC.sqrt R * CFC.sqrt Q), CFC.sqrt R] p.1 p.2 j) *
      (Matrix.of fun (p : Fin 3 × n) (j : n) ↦
        ![CFC.sqrt P * polarFactor (CFC.sqrt R * CFC.sqrt P),
          CFC.sqrt Q * polarFactor (CFC.sqrt R * CFC.sqrt Q), CFC.sqrt R] p.1 p.2 j)ᴴ := by rfl

/-- The block objective matrix `sdpObjectiveA n` is Hermitian. -/
theorem isHermitian_sdpObjectiveA {n : Type*} [DecidableEq n] : (sdpObjectiveA n).IsHermitian := by
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b
  all_goals
    by_cases hij : i = j <;> simp [sdpObjectiveA_apply, hij, Ne.symm]

/-- The block-diagonal projection `sdpDiagMap` preserves Hermitianness. -/
theorem isHermitian_sdpDiagMap {n : Type*} {X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ}
    (hX : X.IsHermitian) : (sdpDiagMap X).IsHermitian := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hab : a = b
  · subst hab; simp [sdpDiagMap_apply, hX.apply]
  · simp [sdpDiagMap_apply, hab, Ne.symm hab]

private lemma sdpDiagMap_eq_sdpTargetB_iff {n : Type*} {P Q R : Matrix n n ℂ}
    {X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ} :
    sdpDiagMap X = sdpTargetB P Q R ↔
      sdpBlock 0 0 X = P ∧ sdpBlock 1 1 X = Q ∧ sdpBlock 2 2 X = R := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · ext i j; simpa using congrFun (congrFun h (0, i)) (0, j)
    · ext i j; simpa using congrFun (congrFun h (1, i)) (1, j)
    · ext i j; simpa using congrFun (congrFun h (2, i)) (2, j)
  · rintro ⟨h0, h1, h2⟩
    ext ⟨a, i⟩ ⟨b, j⟩
    by_cases hab : a = b
    · subst hab; fin_cases a
      · simpa using congrFun (congrFun h0 i) j
      · simpa using congrFun (congrFun h1 i) j
      · simpa using congrFun (congrFun h2 i) j
    · simp [hab]

private lemma sdpBlock_conjTranspose {n : Type*} {X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ}
    (hX : X.IsHermitian) (a b : Fin 3) : sdpBlock b a X = (sdpBlock a b X)ᴴ := by
  ext i j; simpa [conjTranspose_apply] using (hX.apply (b, i) (a, j)).symm

private lemma sdpBlock_sdpObjectiveA_scale {n : Type*} [DecidableEq n] (a b : Fin 3)
    (h : (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 1)) :
    sdpBlock a b (sdpObjectiveA n) = (2 : ℂ)⁻¹ • 1 := by
  ext i j; simp [sdpBlock_apply, sdpObjectiveA_apply, h, Matrix.one_apply]

private lemma sdpBlock_sdpObjectiveA_zero {n : Type*} [DecidableEq n] (a b : Fin 3)
    (h : ¬ ((a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 1))) :
    sdpBlock a b (sdpObjectiveA n) = 0 := by
  ext i j; simp [sdpBlock_apply, sdpObjectiveA_apply, h]

/-- For positive definite $P, Q, R$, the block-diagonal target matrix `sdpTargetB P Q R` is
positive definite. -/
theorem posDef_sdpTargetB {n : Type*} [Finite n] {P Q R : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) : (sdpTargetB P Q R).PosDef := by
  cases nonempty_fintype n
  have hBh : (sdpTargetB P Q R).IsHermitian := by
    ext ⟨a, i⟩ ⟨b, j⟩
    fin_cases a <;> fin_cases b <;>
      simp [sdpTargetB_apply, hP.isHermitian.apply, hQ.isHermitian.apply, hR.isHermitian.apply]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hBh fun x hx ↦ ?_
  let xs : Fin 3 → n → ℂ := fun a i ↦ x (a, i)
  have hquad : star x ⬝ᵥ (sdpTargetB P Q R *ᵥ x) =
      ∑ a : Fin 3, star (xs a) ⬝ᵥ (![P, Q, R] a *ᵥ xs a) := by
    simp only [dotProduct, mulVec, sdpTargetB_apply, Fintype.sum_prod_type, Pi.star_apply]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single a]
    · simp [xs]
    · intro b _ hba; simp [Ne.symm hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hex : ∃ a₀ : Fin 3, xs a₀ ≠ 0 := by
    by_contra hall
    exact hx (funext fun ⟨a, i⟩ ↦ not_not.mp fun hne ↦
      hall ⟨a, fun h0 ↦ hne (congrFun h0 i)⟩)
  rcases hex with ⟨a₀, ha₀⟩
  have hpd : ∀ a : Fin 3, (![P, Q, R] a).PosDef := fun a ↦ by
    fin_cases a
    · exact hP
    · exact hQ
    · exact hR
  rw [hquad]
  refine Finset.sum_pos' (fun a _ ↦ (hpd a).posSemidef.dotProduct_mulVec_nonneg (xs a))
    ⟨a₀, Finset.mem_univ a₀, (hpd a₀).dotProduct_mulVec_pos ha₀⟩

/-! ### 2. Total-Fidelity SDP Optimality, Uniqueness, and Polar-Order Counterexample -/

section BlockFintype

variable {n : Type*} [Fintype n]

private lemma inner_eq_sum_sdpBlock (M X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) :
    ⟪M, X⟫_ℂ = ∑ a : Fin 3, ∑ b : Fin 3, ((sdpBlock a b M)ᴴ * sdpBlock a b X).trace := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, sdpBlock_apply]
  simp only [Fintype.sum_prod_type]
  conv_lhs =>
    enter [2, b]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private lemma posSemidef_block_congruence {X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ}
    (hX : X.PosSemidef) (C : Fin 3 → Matrix n n ℂ) :
    (∑ a : Fin 3, ∑ b : Fin 3, (C a)ᴴ * sdpBlock a b X * C b).PosSemidef := by
  let M : Matrix (Fin 3 × n) n ℂ := Matrix.of fun p j ↦ C p.1 p.2 j
  have hM : (Mᴴ * X * M).PosSemidef := hX.conjTranspose_mul_mul_same M
  have heq : Mᴴ * X * M = ∑ a : Fin 3, ∑ b : Fin 3, (C a)ᴴ * sdpBlock a b X * C b := by
    ext i j
    simp only [M, Matrix.of_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.sum_apply,
      sdpBlock_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    conv_lhs =>
      enter [2, p₁]
      rw [Finset.sum_comm]
    conv_lhs =>
      rw [Finset.sum_comm]
      enter [2, q₁, 2, p₁]
      rw [Finset.sum_comm]
  rwa [heq] at hM

private lemma eq_zero_of_self_mul_conjTranspose_trace_re_le_zero {M : Matrix n n ℂ}
    (h : (M * Mᴴ).trace.re ≤ 0) : M = 0 := by
  have hc := (Matrix.frobenius_inner_eq_trace_conjTranspose_mul Mᴴ Mᴴ).symm.trans
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) Mᴴ)
  rw [conjTranspose_conjTranspose] at hc
  have hnorm : ‖Mᴴ‖ ^ 2 = (M * Mᴴ).trace.re := by
    have hre := congrArg Complex.re hc
    simpa [sq] using hre.symm
  exact conjTranspose_eq_zero.mp
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hnorm ▸ h) (sq_nonneg _))))

private lemma posSemidef_subblock_02 {P Q R : Matrix n n ℂ}
    {X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ} (hX : IsSdpPrimalFeasible P Q R X)
    (C₁ C₂ : Matrix n n ℂ) :
    (C₁ᴴ * P * C₁ + C₁ᴴ * sdpBlock 0 2 X * C₂ +
      C₂ᴴ * (sdpBlock 0 2 X)ᴴ * C₁ + C₂ᴴ * R * C₂).PosSemidef := by
  obtain ⟨hP_eq, _, hR_eq⟩ := sdpDiagMap_eq_sdpTargetB_iff.mp hX.2
  have h := posSemidef_block_congruence hX.1 ![C₁, 0, C₂]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, hP_eq, hR_eq, sdpBlock_conjTranspose hX.1.isHermitian 0 2] at h
  simpa only [add_assoc] using h

private lemma posSemidef_subblock_12 {P Q R : Matrix n n ℂ}
    {X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ} (hX : IsSdpPrimalFeasible P Q R X)
    (C₁ C₂ : Matrix n n ℂ) :
    (C₁ᴴ * Q * C₁ + C₁ᴴ * sdpBlock 1 2 X * C₂ +
      C₂ᴴ * (sdpBlock 1 2 X)ᴴ * C₁ + C₂ᴴ * R * C₂).PosSemidef := by
  obtain ⟨_, hQ_eq, hR_eq⟩ := sdpDiagMap_eq_sdpTargetB_iff.mp hX.2
  have h := posSemidef_block_congruence hX.1 ![0, C₁, C₂]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add, hQ_eq, hR_eq, sdpBlock_conjTranspose hX.1.isHermitian 1 2] at h
  simpa only [add_assoc] using h

end BlockFintype

section BlockDecidable

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma sdpBlock_tallFactor_mul_conjTranspose (U_P U_Q P Q R : Matrix n n ℂ)
    (a b : Fin 3) :
    sdpBlock a b (sdpTallFactor U_P U_Q P Q R * (sdpTallFactor U_P U_Q P Q R)ᴴ) =
      (![CFC.sqrt P * U_P, CFC.sqrt Q * U_Q, CFC.sqrt R] a) *
        (![CFC.sqrt P * U_P, CFC.sqrt Q * U_Q, CFC.sqrt R] b)ᴴ := by
  ext i j; simp [sdpBlock_apply, sdpTallFactor, Matrix.mul_apply, conjTranspose_apply]

private lemma isSdpPrimalFeasible_tallFactor {U_P U_Q P Q R : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hR : R.PosDef)
    (hUP : U_P ∈ Matrix.unitaryGroup n ℂ) (hUQ : U_Q ∈ Matrix.unitaryGroup n ℂ) :
    IsSdpPrimalFeasible P Q R
      (sdpTallFactor U_P U_Q P Q R * (sdpTallFactor U_P U_Q P Q R)ᴴ) := by
  refine ⟨Matrix.posSemidef_self_mul_conjTranspose _,
    sdpDiagMap_eq_sdpTargetB_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · have hU : U_P * U_Pᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hUP
    rw [sdpBlock_tallFactor_mul_conjTranspose, Matrix.cons_val_zero, conjTranspose_mul,
      (isHermitian_cfcSqrt P).eq, Matrix.mul_assoc, ← Matrix.mul_assoc U_P, hU, Matrix.one_mul,
      CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
  · have hU : U_Q * U_Qᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hUQ
    rw [sdpBlock_tallFactor_mul_conjTranspose, Matrix.cons_val_one, Matrix.cons_val_zero,
      conjTranspose_mul, (isHermitian_cfcSqrt Q).eq, Matrix.mul_assoc, ← Matrix.mul_assoc U_Q,
      hU, Matrix.one_mul, CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg]
  · rw [sdpBlock_tallFactor_mul_conjTranspose]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, (isHermitian_cfcSqrt R).eq,
      CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg]

/-- For positive definite $P, Q, R$, `sdpOptimalX P Q R` is primal feasible for the total-fidelity
SDP $(\Phi, A, B)$. -/
theorem isSdpPrimalFeasible_sdpOptimalX {P Q R : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) :
    IsSdpPrimalFeasible P Q R (sdpOptimalX P Q R) :=
  isSdpPrimalFeasible_tallFactor hP hQ hR
    (polarFactor_mem_unitaryGroup ((isUnit_cfcSqrt hP).mul (isUnit_cfcSqrt hR)))
    (polarFactor_mem_unitaryGroup ((isUnit_cfcSqrt hQ).mul (isUnit_cfcSqrt hR)))

private lemma inner_sdpObjectiveA_eq {X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ} :
    ⟪sdpObjectiveA n, X⟫_ℂ =
      (2 : ℂ)⁻¹ * ((sdpBlock 0 2 X).trace + (sdpBlock 1 2 X).trace +
        (sdpBlock 2 0 X).trace + (sdpBlock 2 1 X).trace) := by
  rw [inner_eq_sum_sdpBlock, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, Fin.isValue,
    sdpBlock_sdpObjectiveA_zero 0 0 (by decide), sdpBlock_sdpObjectiveA_zero 0 1 (by decide),
    sdpBlock_sdpObjectiveA_zero 1 0 (by decide), sdpBlock_sdpObjectiveA_zero 1 1 (by decide),
    sdpBlock_sdpObjectiveA_zero 2 2 (by decide),
    sdpBlock_sdpObjectiveA_scale 0 2 (by decide), sdpBlock_sdpObjectiveA_scale 1 2 (by decide),
    sdpBlock_sdpObjectiveA_scale 2 0 (by decide), sdpBlock_sdpObjectiveA_scale 2 1 (by decide),
    conjTranspose_zero, conjTranspose_smul, conjTranspose_one, Matrix.zero_mul, Matrix.smul_mul,
    Matrix.one_mul, trace_zero, trace_smul, smul_eq_mul, star_inv₀, star_ofNat]
  ring

/-- For any Hermitian block matrix $X$, the SDP objective pairing $\langle A, X \rangle$ equals
$\mathrm{Re}\,\mathrm{Tr}[X_{02}] + \mathrm{Re}\,\mathrm{Tr}[X_{12}]$ coerced to $\mathbb{C}$. -/
theorem sdp_objective_eq_ofReal_re {X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ} (hX : X.IsHermitian) :
    ⟪sdpObjectiveA n, X⟫_ℂ =
      (((sdpBlock 0 2 X).trace.re + (sdpBlock 1 2 X).trace.re : ℝ) : ℂ) := by
  rw [inner_sdpObjectiveA_eq, sdpBlock_conjTranspose hX 0 2, sdpBlock_conjTranspose hX 1 2,
    trace_conjTranspose, trace_conjTranspose]
  (apply Complex.ext <;> simp); ring

/-- For any Hermitian block matrix $X$, the SDP objective pairing $\langle A, X \rangle$ has
zero imaginary part. -/
theorem sdp_objective_im_eq_zero {X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ} (hX : X.IsHermitian) :
    (⟪sdpObjectiveA n, X⟫_ℂ).im = 0 := by
  rw [sdp_objective_eq_ofReal_re hX, Complex.ofReal_im]

/-- For any Hermitian block matrix $X$, the real SDP objective $\mathrm{Re}\langle A, X \rangle$
equals $\mathrm{Re}\,\mathrm{Tr}[X_{02}] + \mathrm{Re}\,\mathrm{Tr}[X_{12}]$. -/
theorem sdp_objective_re_eq {X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ} (hX : X.IsHermitian) :
    (⟪sdpObjectiveA n, X⟫_ℂ).re = (sdpBlock 0 2 X).trace.re + (sdpBlock 1 2 X).trace.re := by
  rw [sdp_objective_eq_ofReal_re hX, Complex.ofReal_re]

private lemma trace_re_le_uhlmannFidelity_and_eq {P R Y : Matrix n n ℂ}
    (hP : P.PosDef) (hR : R.PosDef)
    (h2x2 : ∀ C₁ C₂ : Matrix n n ℂ,
      (C₁ᴴ * P * C₁ + C₁ᴴ * Y * C₂ + C₂ᴴ * Yᴴ * C₁ + C₂ᴴ * R * C₂).PosSemidef) :
    Y.trace.re ≤ uhlmannFidelity P R ∧
      (Y.trace.re = uhlmannFidelity P R →
        Y = CFC.sqrt P * polarFactor (CFC.sqrt P * CFC.sqrt R) * CFC.sqrt R) := by
  have hSP_unit : IsUnit (CFC.sqrt P) := isUnit_cfcSqrt hP
  have hSR_unit : IsUnit (CFC.sqrt R) := isUnit_cfcSqrt hR
  have hPR_unit : IsUnit (CFC.sqrt P * CFC.sqrt R) := hSP_unit.mul hSR_unit
  have hSchur : (P - Y * R⁻¹ * Yᴴ).PosSemidef := by
    have h0 := h2x2 1 (-(R⁻¹ * Yᴴ))
    have hRR : Y * R⁻¹ * R * (R⁻¹ * Yᴴ) = Y * R⁻¹ * Yᴴ := by
      calc Y * R⁻¹ * R * (R⁻¹ * Yᴴ) = Y * R⁻¹ * (R * R⁻¹) * Yᴴ := by simp only [Matrix.mul_assoc]
        _ = Y * R⁻¹ * Yᴴ := by rw [mul_inv_cancel_of_isUnit hR.isUnit, Matrix.mul_one]
    simpa only [conjTranspose_one, conjTranspose_neg, conjTranspose_mul,
      conjTranspose_conjTranspose, hR.inv.isHermitian.eq, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_neg, Matrix.neg_mul, neg_neg, hRR,
      show P + -(Y * (R⁻¹ * Yᴴ)) + -(Y * R⁻¹ * Yᴴ) + Y * R⁻¹ * Yᴴ = P - Y * R⁻¹ * Yᴴ by
        simp only [Matrix.mul_assoc]; abel] using h0
  set K := (CFC.sqrt P)⁻¹ * Y * (CFC.sqrt R)⁻¹
  have hY : Y = CFC.sqrt P * K * CFC.sqrt R := by
    symm
    calc CFC.sqrt P * ((CFC.sqrt P)⁻¹ * Y * (CFC.sqrt R)⁻¹) * CFC.sqrt R =
          (CFC.sqrt P * (CFC.sqrt P)⁻¹) * Y * ((CFC.sqrt R)⁻¹ * CFC.sqrt R) := by
          simp only [Matrix.mul_assoc]
      _ = Y := by
          rw [mul_inv_cancel_of_isUnit hSP_unit, inv_mul_cancel_of_isUnit hSR_unit,
            Matrix.one_mul, Matrix.mul_one]
  have hRinv : R⁻¹ = (CFC.sqrt R)⁻¹ * (CFC.sqrt R)⁻¹ := by
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg, Matrix.mul_inv_rev]
  have hKK : (1 - K * Kᴴ).PosSemidef := by
    have h1 := hSchur.conjTranspose_mul_mul_same (CFC.sqrt P)⁻¹
    have hSP_inv_herm : ((CFC.sqrt P)⁻¹).IsHermitian := by
      simpa [Matrix.IsHermitian] using (isHermitian_cfcSqrt P).inv
    have hPP := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
    have hP_c : (CFC.sqrt P)⁻¹ * P * (CFC.sqrt P)⁻¹ = 1 := by
      nth_rw 2 [← hPP]
      calc (CFC.sqrt P)⁻¹ * (CFC.sqrt P * CFC.sqrt P) * (CFC.sqrt P)⁻¹ =
            ((CFC.sqrt P)⁻¹ * CFC.sqrt P) * (CFC.sqrt P * (CFC.sqrt P)⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [inv_mul_cancel_of_isUnit hSP_unit, mul_inv_cancel_of_isUnit hSP_unit,
              Matrix.mul_one]
    have hY_c : (CFC.sqrt P)⁻¹ * (Y * R⁻¹ * Yᴴ) * (CFC.sqrt P)⁻¹ = K * Kᴴ := by
      rw [hY, hRinv, conjTranspose_mul, conjTranspose_mul, (isHermitian_cfcSqrt R).eq,
        (isHermitian_cfcSqrt P).eq]
      calc (CFC.sqrt P)⁻¹ * (CFC.sqrt P * K * CFC.sqrt R *
              ((CFC.sqrt R)⁻¹ * (CFC.sqrt R)⁻¹) * (CFC.sqrt R * (Kᴴ * CFC.sqrt P))) *
              (CFC.sqrt P)⁻¹ =
            ((CFC.sqrt P)⁻¹ * CFC.sqrt P) * K *
              (CFC.sqrt R * (CFC.sqrt R)⁻¹) * ((CFC.sqrt R)⁻¹ * CFC.sqrt R) * Kᴴ *
              (CFC.sqrt P * (CFC.sqrt P)⁻¹) := by simp only [Matrix.mul_assoc]
        _ = K * Kᴴ := by
            rw [inv_mul_cancel_of_isUnit hSP_unit, mul_inv_cancel_of_isUnit hSR_unit,
              inv_mul_cancel_of_isUnit hSR_unit, mul_inv_cancel_of_isUnit hSP_unit]
            simp only [Matrix.one_mul, Matrix.mul_one]
    rwa [hSP_inv_herm.eq, Matrix.mul_sub, Matrix.sub_mul, hP_c, hY_c] at h1
  set U_P := polarFactor (CFC.sqrt P * CFC.sqrt R)
  set S₀ := CFC.sqrt (CFC.sqrt P * R * CFC.sqrt P)
  have hS₀_pos : S₀.PosDef := posDef_cfcSqrt (by
    simpa [(isHermitian_cfcSqrt P).eq] using
      hR.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit_local hSP_unit))
  have hUP_star_mul : U_Pᴴ * U_P = 1 := by
    simpa [star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem (polarFactor_mem_unitaryGroup hPR_unit)
  have hSR_SP : CFC.sqrt R * CFC.sqrt P = U_Pᴴ * S₀ := by
    have hmul : (CFC.sqrt P * CFC.sqrt R) * (CFC.sqrt P * CFC.sqrt R)ᴴ =
        CFC.sqrt P * R * CFC.sqrt P := by
      rw [conjTranspose_mul, (isHermitian_cfcSqrt R).eq, (isHermitian_cfcSqrt P).eq,
        Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt R) (CFC.sqrt R),
        CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg, ← Matrix.mul_assoc]
    have hleft : S₀ * U_P = CFC.sqrt P * CFC.sqrt R := by
      simpa only [S₀, U_P, hmul] using sqrt_mul_conjTranspose_mul_polarFactor hPR_unit
    have hadj := congrArg conjTranspose hleft
    rw [conjTranspose_mul, conjTranspose_mul, (isHermitian_cfcSqrt _).eq,
      (isHermitian_cfcSqrt R).eq, (isHermitian_cfcSqrt P).eq] at hadj
    exact hadj.symm
  set G := K * U_Pᴴ
  have hGG : (1 - G * Gᴴ).PosSemidef := by
    have h1 : G * Gᴴ = K * Kᴴ := by
      dsimp only [G]; rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc U_Pᴴ, hUP_star_mul, Matrix.one_mul]
    rwa [h1]
  set SS := CFC.sqrt S₀
  have hSS_herm : SS.IsHermitian := isHermitian_cfcSqrt S₀
  have hSS_sq : SS * SS = S₀ := CFC.sqrt_mul_sqrt_self S₀ hS₀_pos.posSemidef.nonneg
  have hY_tr : Y.trace = (SS * G * SS).trace := by
    calc Y.trace = (CFC.sqrt P * K * CFC.sqrt R).trace := by rw [hY]
      _ = (K * (CFC.sqrt R * CFC.sqrt P)).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = ((G * SS) * SS).trace := by rw [hSR_SP, ← hSS_sq]; simp only [G, Matrix.mul_assoc]
      _ = (SS * G * SS).trace := by
          rw [Matrix.trace_mul_comm]; simp only [G, Matrix.mul_assoc]
  set M := SS * (1 - G)
  set N₁ := M * Mᴴ
  set N₂ := SS * (1 - G * Gᴴ) * SS
  have hN₁_re : 0 ≤ N₁.trace.re :=
    (RCLike.nonneg_iff.mp (Matrix.posSemidef_self_mul_conjTranspose M).trace_nonneg).1
  have hN₂_re : 0 ≤ N₂.trace.re := by
    have hN₂ : N₂.PosSemidef := by simpa [N₂, hSS_herm.eq] using hGG.conjTranspose_mul_mul_same SS
    exact (RCLike.nonneg_iff.mp hN₂.trace_nonneg).1
  have hsum : N₁ + N₂ = (2 : ℂ) • S₀ - SS * G * SS - SS * Gᴴ * SS := by
    have hring : SS * (1 - G) * ((1 - Gᴴ) * SS) + SS * (1 - G * Gᴴ) * SS =
        (2 : ℂ) • (SS * SS) - SS * G * SS - SS * Gᴴ * SS := by rw [two_smul]; noncomm_ring
    dsimp only [N₁, N₂, M]
    rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hSS_herm.eq, hring, hSS_sq]
  have hadj_tr : (SS * Gᴴ * SS).trace = star Y.trace := by
    rw [hY_tr, ← trace_conjTranspose]
    congr 1
    rw [conjTranspose_mul (SS * G) SS, conjTranspose_mul SS G, hSS_herm.eq, Matrix.mul_assoc]
  have hsum_re : N₁.trace.re + N₂.trace.re = 2 * uhlmannFidelity P R - 2 * Y.trace.re := by
    have htr := congrArg (fun Z : Matrix n n ℂ ↦ Z.trace.re) hsum
    simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      Complex.add_re, Complex.sub_re, ← hY_tr, hadj_tr, Complex.star_def, Complex.conj_re] at htr
    have htwo : ((2 : ℂ) * S₀.trace).re = 2 * uhlmannFidelity P R := by
      simp [uhlmannFidelity_def, S₀]
    linarith
  refine ⟨by linarith, fun heq ↦ ?_⟩
  have hM0 : M = 0 := eq_zero_of_self_mul_conjTranspose_trace_re_le_zero (by linarith)
  have h1G : 1 - G = 0 := by
    calc 1 - G = (SS⁻¹ * SS) * (1 - G) := by
          rw [inv_mul_cancel_of_isUnit (isUnit_cfcSqrt hS₀_pos), Matrix.one_mul]
      _ = SS⁻¹ * M := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [hM0, Matrix.mul_zero]
  have hG1 : G = 1 := (sub_eq_zero.mp h1G).symm
  have hK_eq : K = U_P := by
    calc K = K * (U_Pᴴ * U_P) := by rw [hUP_star_mul, Matrix.mul_one]
      _ = G * U_P := (Matrix.mul_assoc K U_Pᴴ U_P).symm
      _ = U_P := by rw [hG1, Matrix.one_mul]
  rw [hY, hK_eq]

/-- Upper bound $\mathrm{Re}\langle A, X \rangle \le \mathrm{F}^{\mathrm{U}}(P, R) +
\mathrm{F}^{\mathrm{U}}(Q, R)$ for every primal feasible point $X$ of the total-fidelity SDP
$(\Phi, A, B)$. -/
theorem sdp_objective_le {P Q R : Matrix n n ℂ} {X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) (hX : IsSdpPrimalFeasible P Q R X) :
    (⟪sdpObjectiveA n, X⟫_ℂ).re ≤ uhlmannFidelity P R + uhlmannFidelity Q R := by
  rw [sdp_objective_re_eq hX.1.isHermitian]
  exact add_le_add
    (trace_re_le_uhlmannFidelity_and_eq hP hR (posSemidef_subblock_02 hX)).1
    (trace_re_le_uhlmannFidelity_and_eq hQ hR (posSemidef_subblock_12 hX)).1

/-- The $(0, 1)$ block of `sdpOptimalX P Q R` equals $P^{1/2} U_P U_Q^* Q^{1/2}$. -/
theorem sdpOptimalX_block_01 (P Q R : Matrix n n ℂ) :
    sdpBlock 0 1 (sdpOptimalX P Q R) =
      CFC.sqrt P * polarFactor (CFC.sqrt P * CFC.sqrt R) *
        (polarFactor (CFC.sqrt Q * CFC.sqrt R))ᴴ * CFC.sqrt Q := by
  rw [sdpOptimalX, sdpBlock_tallFactor_mul_conjTranspose]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, conjTranspose_mul,
    (isHermitian_cfcSqrt Q).eq, Matrix.mul_assoc]

/-- The $(0, 2)$ block of `sdpOptimalX P Q R` equals $P^{1/2} U_P R^{1/2}$. -/
theorem sdpOptimalX_block_02 (P Q R : Matrix n n ℂ) :
    sdpBlock 0 2 (sdpOptimalX P Q R) =
      CFC.sqrt P * polarFactor (CFC.sqrt P * CFC.sqrt R) * CFC.sqrt R := by
  rw [sdpOptimalX, sdpBlock_tallFactor_mul_conjTranspose]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    (isHermitian_cfcSqrt R).eq]

/-- The $(1, 2)$ block of `sdpOptimalX P Q R` equals $Q^{1/2} U_Q R^{1/2}$. -/
theorem sdpOptimalX_block_12 (P Q R : Matrix n n ℂ) :
    sdpBlock 1 2 (sdpOptimalX P Q R) =
      CFC.sqrt Q * polarFactor (CFC.sqrt Q * CFC.sqrt R) * CFC.sqrt R := by
  rw [sdpOptimalX, sdpBlock_tallFactor_mul_conjTranspose]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, (isHermitian_cfcSqrt R).eq]

/-- At `sdpOptimalX P Q R`, the SDP objective $\langle A, X_\star \rangle$ attains the optimal
total Uhlmann fidelity $\mathrm{F}^{\mathrm{U}}(P, R) + \mathrm{F}^{\mathrm{U}}(Q, R)$. -/
theorem sdp_objective_sdpOptimalX {P Q R : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) :
    ⟪sdpObjectiveA n, sdpOptimalX P Q R⟫_ℂ =
      ((uhlmannFidelity P R + uhlmannFidelity Q R : ℝ) : ℂ) := by
  have hfeas := isSdpPrimalFeasible_sdpOptimalX hP hQ hR
  rw [sdp_objective_eq_ofReal_re hfeas.1.isHermitian, sdpOptimalX_block_02, sdpOptimalX_block_12,
    ← uhlmannFidelity_eq_trace_polarFactor hP hR, ← uhlmannFidelity_eq_trace_polarFactor hQ hR,
    Complex.ofReal_re, Complex.ofReal_re]

/-- Real-part formulation $\mathrm{Re}\langle A, X_\star \rangle =
\mathrm{F}^{\mathrm{U}}(P, R) + \mathrm{F}^{\mathrm{U}}(Q, R)$ at `sdpOptimalX P Q R`. -/
theorem sdp_objective_re_sdpOptimalX {P Q R : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) :
    (⟪sdpObjectiveA n, sdpOptimalX P Q R⟫_ℂ).re =
      uhlmannFidelity P R + uhlmannFidelity Q R := by
  rw [sdp_objective_sdpOptimalX hP hQ hR, Complex.ofReal_re]

/-- Existence and strict uniqueness of the optimal primal feasible point `sdpOptimalX P Q R`
attaining $\mathrm{Re}\langle A, X \rangle = \mathrm{F}^{\mathrm{U}}(P, R) +
\mathrm{F}^{\mathrm{U}}(Q, R)$. -/
theorem existsUnique_sdpOptimalX {P Q R : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) :
    ∃! X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ,
      IsSdpPrimalFeasible P Q R X ∧
        (⟪sdpObjectiveA n, X⟫_ℂ).re = uhlmannFidelity P R + uhlmannFidelity Q R := by
  set X₀ := sdpOptimalX P Q R
  have hX₀ : IsSdpPrimalFeasible P Q R X₀ := isSdpPrimalFeasible_sdpOptimalX hP hQ hR
  refine ⟨X₀, ⟨hX₀, sdp_objective_re_sdpOptimalX hP hQ hR⟩, fun X ⟨hX, hopt⟩ ↦ ?_⟩
  obtain ⟨hP_b, hQ_b, hR_b⟩ := sdpDiagMap_eq_sdpTargetB_iff.mp hX.2
  obtain ⟨hP_0, hQ_0, hR_0⟩ := sdpDiagMap_eq_sdpTargetB_iff.mp hX₀.2
  have h02_pair := trace_re_le_uhlmannFidelity_and_eq hP hR (posSemidef_subblock_02 hX)
  have h12_pair := trace_re_le_uhlmannFidelity_and_eq hQ hR (posSemidef_subblock_12 hX)
  rw [sdp_objective_re_eq hX.1.isHermitian] at hopt
  have h02_eq : sdpBlock 0 2 X = sdpBlock 0 2 X₀ :=
    (h02_pair.2 (by linarith [h02_pair.1, h12_pair.1])).trans (sdpOptimalX_block_02 P Q R).symm
  have h12_eq : sdpBlock 1 2 X = sdpBlock 1 2 X₀ :=
    (h12_pair.2 (by linarith [h02_pair.1, h12_pair.1])).trans (sdpOptimalX_block_12 P Q R).symm
  have h20_eq : sdpBlock 2 0 X = sdpBlock 2 0 X₀ := by
    rw [sdpBlock_conjTranspose hX.1.isHermitian 0 2,
      sdpBlock_conjTranspose hX₀.1.isHermitian 0 2, h02_eq]
  have h21_eq : sdpBlock 2 1 X = sdpBlock 2 1 X₀ := by
    rw [sdpBlock_conjTranspose hX.1.isHermitian 1 2,
      sdpBlock_conjTranspose hX₀.1.isHermitian 1 2, h12_eq]
  set U_P := polarFactor (CFC.sqrt P * CFC.sqrt R)
  set U_Q := polarFactor (CFC.sqrt Q * CFC.sqrt R)
  have hSP_unit : IsUnit (CFC.sqrt P) := isUnit_cfcSqrt hP
  have hSQ_unit : IsUnit (CFC.sqrt Q) := isUnit_cfcSqrt hQ
  have hSR_unit : IsUnit (CFC.sqrt R) := isUnit_cfcSqrt hR
  have hUP_mem : U_P ∈ Matrix.unitaryGroup n ℂ :=
    polarFactor_mem_unitaryGroup (hSP_unit.mul hSR_unit)
  have hUQ_mem : U_Q ∈ Matrix.unitaryGroup n ℂ :=
    polarFactor_mem_unitaryGroup (hSQ_unit.mul hSR_unit)
  set C₀ := (CFC.sqrt P)⁻¹ * U_P
  set E := sdpBlock 0 1 X - sdpBlock 0 1 X₀
  set F := C₀ᴴ * E
  set W := -(Q⁻¹ * Fᴴ)
  set C₂ := -(CFC.sqrt R)⁻¹
  have hX_congr := posSemidef_block_congruence hX.1 ![C₀, W, C₂]
  have hSP_inv_herm : ((CFC.sqrt P)⁻¹).IsHermitian := by
    simpa [Matrix.IsHermitian] using (isHermitian_cfcSqrt P).inv
  have hSQ_inv_herm : ((CFC.sqrt Q)⁻¹).IsHermitian := by
    simpa [Matrix.IsHermitian] using (isHermitian_cfcSqrt Q).inv
  have hSR_inv_herm : ((CFC.sqrt R)⁻¹).IsHermitian := by
    simpa [Matrix.IsHermitian] using (isHermitian_cfcSqrt R).inv
  have hX₀_eval :
      (∑ a : Fin 3, ∑ b : Fin 3, (![C₀, W, C₂] a)ᴴ * sdpBlock a b X₀ * ![C₀, W, C₂] b) =
        F * Q⁻¹ * Fᴴ := by
    have hfac :
        (∑ a : Fin 3, ∑ b : Fin 3, (![C₀, W, C₂] a)ᴴ * sdpBlock a b X₀ * ![C₀, W, C₂] b) =
          (∑ a : Fin 3, (![C₀, W, C₂] a)ᴴ * ![CFC.sqrt P * U_P, CFC.sqrt Q * U_Q, CFC.sqrt R] a) *
            (∑ b : Fin 3, (![C₀, W, C₂] b)ᴴ *
              ![CFC.sqrt P * U_P, CFC.sqrt Q * U_Q, CFC.sqrt R] b)ᴴ := by
      simp_rw [X₀, sdpOptimalX, sdpBlock_tallFactor_mul_conjTranspose]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [conjTranspose_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [U_P, U_Q, Matrix.mul_assoc]
    have hterm0 : C₀ᴴ * (CFC.sqrt P * U_P) = 1 := by
      dsimp only [C₀]; rw [conjTranspose_mul, hSP_inv_herm.eq]
      calc U_Pᴴ * (CFC.sqrt P)⁻¹ * (CFC.sqrt P * U_P) =
            U_Pᴴ * ((CFC.sqrt P)⁻¹ * CFC.sqrt P) * U_P := by simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [inv_mul_cancel_of_isUnit hSP_unit, Matrix.mul_one]
            simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hUP_mem
    have hterm2 : C₂ᴴ * CFC.sqrt R = -1 := by
      dsimp only [C₂]
      rw [conjTranspose_neg, hSR_inv_herm.eq, Matrix.neg_mul, inv_mul_cancel_of_isUnit hSR_unit]
    have hsum_row :
        (∑ a : Fin 3, (![C₀, W, C₂] a)ᴴ * ![CFC.sqrt P * U_P, CFC.sqrt Q * U_Q, CFC.sqrt R] a) =
          Wᴴ * (CFC.sqrt Q * U_Q) := by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, hterm0, hterm2]
      abel
    have hUQ_mul : U_Q * U_Qᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hUQ_mem
    rw [hfac, hsum_row, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul,
      (isHermitian_cfcSqrt Q).eq]
    dsimp only [W]
    rw [conjTranspose_neg, conjTranspose_mul, conjTranspose_conjTranspose, hQ.inv.isHermitian.eq]
    calc -(F * Q⁻¹) * (CFC.sqrt Q * U_Q) * (U_Qᴴ * CFC.sqrt Q * -(Q⁻¹ * Fᴴ)) =
          F * Q⁻¹ * (CFC.sqrt Q * (U_Q * U_Qᴴ) * CFC.sqrt Q) * Q⁻¹ * Fᴴ := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = F * Q⁻¹ * Fᴴ := by
          rw [hUQ_mul, Matrix.mul_one, CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg,
            Matrix.mul_assoc (F * Q⁻¹) Q, mul_inv_cancel_of_isUnit hQ.isUnit, Matrix.mul_one]
  have hdiff :
      (∑ a : Fin 3, ∑ b : Fin 3, (![C₀, W, C₂] a)ᴴ * sdpBlock a b X * ![C₀, W, C₂] b) =
        -(F * Q⁻¹ * Fᴴ) := by
    have hsplit :
        (∑ a : Fin 3, ∑ b : Fin 3, (![C₀, W, C₂] a)ᴴ * sdpBlock a b X * ![C₀, W, C₂] b) -
          (∑ a : Fin 3, ∑ b : Fin 3, (![C₀, W, C₂] a)ᴴ * sdpBlock a b X₀ * ![C₀, W, C₂] b) =
          C₀ᴴ * E * W + Wᴴ * Eᴴ * C₀ := by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hP_b, hQ_b, hR_b, hP_0, hQ_0,
        hR_0, h02_eq, h12_eq, h20_eq, h21_eq]
      have h10_sub : Wᴴ * sdpBlock 1 0 X * C₀ - Wᴴ * sdpBlock 1 0 X₀ * C₀ = Wᴴ * Eᴴ * C₀ := by
        rw [sdpBlock_conjTranspose hX.1.isHermitian 0 1,
          sdpBlock_conjTranspose hX₀.1.isHermitian 0 1]
        dsimp only [E]; rw [conjTranspose_sub]; noncomm_ring
      have h01_sub : C₀ᴴ * sdpBlock 0 1 X * W - C₀ᴴ * sdpBlock 0 1 X₀ * W = C₀ᴴ * E * W := by
        dsimp only [E]; noncomm_ring
      rw [← h01_sub, ← h10_sub]; abel
    have h1 : C₀ᴴ * E * W = -(F * Q⁻¹ * Fᴴ) := by
      dsimp only [W, F]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
    have h2 : Wᴴ * Eᴴ * C₀ = -(F * Q⁻¹ * Fᴴ) := by
      have hEC₀ : Eᴴ * C₀ = Fᴴ := by
        dsimp only [F]; rw [conjTranspose_mul, conjTranspose_conjTranspose]
      dsimp only [W]
      rw [conjTranspose_neg, conjTranspose_mul, conjTranspose_conjTranspose,
        hQ.inv.isHermitian.eq, Matrix.mul_assoc, hEC₀]
      simp only [Matrix.neg_mul, Matrix.mul_assoc]
    rw [hX₀_eval, h1, h2] at hsplit
    calc (∑ a : Fin 3, ∑ b : Fin 3, (![C₀, W, C₂] a)ᴴ * sdpBlock a b X * ![C₀, W, C₂] b)
        = (∑ a : Fin 3, ∑ b : Fin 3, (![C₀, W, C₂] a)ᴴ * sdpBlock a b X * ![C₀, W, C₂] b -
            F * Q⁻¹ * Fᴴ) + F * Q⁻¹ * Fᴴ := (sub_add_cancel _ _).symm
      _ = -(F * Q⁻¹ * Fᴴ) := by rw [hsplit]; abel
  have hQinv : Q⁻¹ = (CFC.sqrt Q)⁻¹ * (CFC.sqrt Q)⁻¹ := by
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg, Matrix.mul_inv_rev]
  have hgram : F * Q⁻¹ * Fᴴ = (F * (CFC.sqrt Q)⁻¹) * (F * (CFC.sqrt Q)⁻¹)ᴴ := by
    rw [hQinv]
    conv_rhs => rw [conjTranspose_mul, hSQ_inv_herm.eq]
    simp only [Matrix.mul_assoc]
  rw [hdiff, hgram] at hX_congr
  have hFQ0 : F * (CFC.sqrt Q)⁻¹ = 0 := by
    refine eq_zero_of_self_mul_conjTranspose_trace_re_le_zero ?_
    have hnn := (RCLike.nonneg_iff.mp hX_congr.trace_nonneg).1
    simp only [Matrix.trace_neg, RCLike.re_eq_complex_re, Complex.neg_re] at hnn; linarith
  have hF0 : F = 0 := by
    calc F = (F * (CFC.sqrt Q)⁻¹) * CFC.sqrt Q := by
          rw [Matrix.mul_assoc, inv_mul_cancel_of_isUnit hSQ_unit, Matrix.mul_one]
      _ = 0 := by rw [hFQ0, Matrix.zero_mul]
  have hE0 : E = 0 := by
    have hC₀h_inv : CFC.sqrt P * U_P * C₀ᴴ = 1 := by
      dsimp only [C₀]; rw [conjTranspose_mul, hSP_inv_herm.eq]
      have hUP_mul : U_P * U_Pᴴ = 1 := by
        simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hUP_mem
      calc CFC.sqrt P * U_P * (U_Pᴴ * (CFC.sqrt P)⁻¹) =
            CFC.sqrt P * (U_P * U_Pᴴ) * (CFC.sqrt P)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUP_mul, Matrix.mul_one, mul_inv_cancel_of_isUnit hSP_unit]
    calc E = (CFC.sqrt P * U_P * C₀ᴴ) * E := by rw [hC₀h_inv, Matrix.one_mul]
      _ = CFC.sqrt P * U_P * F := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [hF0, Matrix.mul_zero]
  have h01_eq : sdpBlock 0 1 X = sdpBlock 0 1 X₀ := sub_eq_zero.mp hE0
  have h10_eq : sdpBlock 1 0 X = sdpBlock 1 0 X₀ := by
    rw [sdpBlock_conjTranspose hX.1.isHermitian 0 1,
      sdpBlock_conjTranspose hX₀.1.isHermitian 0 1, h01_eq]
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b
  · exact congrFun (congrFun (hP_b.trans hP_0.symm) i) j
  · exact congrFun (congrFun h01_eq i) j
  · exact congrFun (congrFun h02_eq i) j
  · exact congrFun (congrFun h10_eq i) j
  · exact congrFun (congrFun (hQ_b.trans hQ_0.symm) i) j
  · exact congrFun (congrFun h12_eq i) j
  · exact congrFun (congrFun h20_eq i) j
  · exact congrFun (congrFun h21_eq i) j
  · exact congrFun (congrFun (hR_b.trans hR_0.symm) i) j

/-- Uniqueness of the optimal primal feasible point formulated with the complex inner product
$\langle X, A \rangle = \mathrm{F}^{\mathrm{U}}(P, R) + \mathrm{F}^{\mathrm{U}}(Q, R)$. -/
theorem eq_sdpOptimalX_of_isSdpPrimalFeasible_of_inner_eq {P Q R : Matrix n n ℂ}
    {X : Matrix (Fin 3 × n) (Fin 3 × n) ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) (hX : IsSdpPrimalFeasible P Q R X)
    (hopt : ⟪X, sdpObjectiveA n⟫_ℂ = ((uhlmannFidelity P R + uhlmannFidelity Q R : ℝ) : ℂ)) :
    X = sdpOptimalX P Q R := by
  have hre : (⟪sdpObjectiveA n, X⟫_ℂ).re = uhlmannFidelity P R + uhlmannFidelity Q R := by
    rw [← inner_conj_symm (sdpObjectiveA n) X, hopt, Complex.conj_ofReal, Complex.ofReal_re]
  exact (existsUnique_sdpOptimalX hP hQ hR).unique ⟨hX, hre⟩
    ⟨isSdpPrimalFeasible_sdpOptimalX hP hQ hR, sdp_objective_re_sdpOptimalX hP hQ hR⟩

private lemma eq_real_smul_one_of_isHermitian_mem_su2 {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hSU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (hH : U.IsHermitian) :
    ∃ s : ℝ, U = (s : ℂ) • 1 := by
  rcases Matrix.mem_specialUnitaryGroup_iff.mp hSU with ⟨hU, hdet⟩
  have hUU : U * U = 1 := by
    have hstar : Uᴴ * U = 1 := by
      simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU
    rwa [hH.eq] at hstar
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![U 1 1, -U 0 1], ![-U 1 0, U 0 0]]
  have hUA : U * A = 1 := by
    rw [Matrix.det_fin_two] at hdet
    ext i j; fin_cases i <;> fin_cases j
    · simp [A, Matrix.mul_apply, Fin.sum_univ_two]; linear_combination hdet
    · simp [A, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [A, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [A, Matrix.mul_apply, Fin.sum_univ_two]; linear_combination hdet
  have hUA_eq : U = A := by
    calc U = U * (U * A) := by rw [hUA, Matrix.mul_one]
      _ = (U * U) * A := (Matrix.mul_assoc U U A).symm
      _ = A := by rw [hUU, Matrix.one_mul]
  have h00_11 : U 0 0 = U 1 1 := congrFun (congrFun hUA_eq 0) 0
  have h01 : U 0 1 = 0 := by
    have h : U 0 1 = -U 0 1 := congrFun (congrFun hUA_eq 0) 1; linear_combination h / 2
  have h10 : U 1 0 = 0 := by
    have h : U 1 0 = -U 1 0 := congrFun (congrFun hUA_eq 1) 0; linear_combination h / 2
  have ha : U 0 0 = ((U 0 0).re : ℂ) :=
    (Complex.conj_eq_iff_re.mp (by simpa [Complex.star_def] using hH.apply 0 0)).symm
  refine ⟨(U 0 0).re, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [← ha, ← h00_11, h01, h10]

private lemma commute_of_polarFactor_swap_eq_fin_two {P R : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : P.PosDef) (hR : R.PosDef)
    (heq : polarFactor (CFC.sqrt R * CFC.sqrt P) = polarFactor (CFC.sqrt P * CFC.sqrt R)) :
    Commute P R := by
  set U := polarFactor (CFC.sqrt P * CFC.sqrt R)
  have hSU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    polarFactor_mul_posDef_mem_specialUnitaryGroup (posDef_cfcSqrt hP) (posDef_cfcSqrt hR)
  obtain ⟨s, hs⟩ := eq_real_smul_one_of_isHermitian_mem_su2 hSU
    ((polarFactor_sqrt_swap hP hR).trans heq)
  have hUU : U * Uᴴ = 1 := by
    simpa [star_eq_conjTranspose] using
      Unitary.mul_star_self_of_mem (Matrix.specialUnitaryGroup_le_unitaryGroup hSU)
  have hprod : CFC.sqrt P * CFC.sqrt R = (s : ℂ) • CFC.sqrt (CFC.sqrt R * P * CFC.sqrt R) := by
    calc CFC.sqrt P * CFC.sqrt R = U * (Uᴴ * CFC.sqrt P * CFC.sqrt R) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
      _ = (s : ℂ) • CFC.sqrt (CFC.sqrt R * P * CFC.sqrt R) := by
          rw [polarFactor_sqrt_conjTranspose_mul_left hP hR, hs, Matrix.smul_mul, Matrix.one_mul]
  have hcomm_sqrt : Commute (CFC.sqrt P) (CFC.sqrt R) := by
    rw [commute_iff_eq]
    have hadj := congrArg conjTranspose hprod
    rw [conjTranspose_mul, (isHermitian_cfcSqrt R).eq, (isHermitian_cfcSqrt P).eq,
      conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (isHermitian_cfcSqrt _).eq, ← hprod] at hadj
    exact hadj.symm
  rw [← CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg,
    ← CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg]
  exact (hcomm_sqrt.mul_left hcomm_sqrt).mul_right (hcomm_sqrt.mul_left hcomm_sqrt)

private lemma posDef_fin_two_of_re {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian)
    {t d s : ℝ} (ht : RCLike.re M.trace = t) (hd : RCLike.re M.det = d)
    (hs : 0 ≤ s) (hsq : t ^ 2 - 4 * d = s ^ 2) (hlt : s < t) : M.PosDef := by
  rw [hM.posDef_iff_minEigenvalue_pos, hM.minEigenvalue_fin_two, ht, hd, hsq, Real.sqrt_sq hs]
  linarith

/-- Concrete $2 \times 2$ counterexample showing that the reversed polar factor order
$U_P' = \mathrm{Pol}(R^{1/2} P^{1/2})$, $U_Q' = \mathrm{Pol}(R^{1/2} Q^{1/2})$ yields a primal
feasible point (`sdpPrintedX P Q R`) whose objective value is strictly smaller than the optimal
total Uhlmann fidelity $\mathrm{F}^{\mathrm{U}}(P, R) + \mathrm{F}^{\mathrm{U}}(Q, R)$ for
non-commuting positive definite density matrices $P, Q, R$. -/
theorem prop_6_1_printed_polar_order_counterexample :
    ∃ P Q R : Matrix (Fin 2) (Fin 2) ℂ,
      P.PosDef ∧ Q.PosDef ∧ R.PosDef ∧
      P.IsDensityMatrix ∧ Q.IsDensityMatrix ∧ R.IsDensityMatrix ∧
      IsSdpPrimalFeasible P Q R (sdpPrintedX P Q R) ∧
      sdpPrintedX P Q R ≠ sdpOptimalX P Q R ∧
      (⟪sdpObjectiveA (Fin 2), sdpPrintedX P Q R⟫_ℂ).re <
        uhlmannFidelity P R + uhlmannFidelity Q R := by
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(2 / 3 : ℂ), 0], ![0, (1 / 3 : ℂ)]]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(3 / 4 : ℂ), 0], ![0, (1 / 4 : ℂ)]]
  let R : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![(1 / 2 : ℂ), (1 / 4 : ℂ)], ![(1 / 4 : ℂ), (1 / 2 : ℂ)]]
  have hPh : P.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [P]
  have hQh : Q.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q]
  have hRh : R.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [R]
  have hPpos : P.PosDef := posDef_fin_two_of_re hPh (t := 1) (d := 2 / 9) (s := 1 / 3)
    (by norm_num [P, trace_fin_two]) (by norm_num [P, det_fin_two]) (by norm_num) (by ring)
    (by norm_num)
  have hQpos : Q.PosDef := posDef_fin_two_of_re hQh (t := 1) (d := 3 / 16) (s := 1 / 2)
    (by norm_num [Q, trace_fin_two]) (by norm_num [Q, det_fin_two]) (by norm_num) (by ring)
    (by norm_num)
  have hRpos : R.PosDef := posDef_fin_two_of_re hRh (t := 1) (d := 3 / 16) (s := 1 / 2)
    (by norm_num [R, trace_fin_two]) (by norm_num [R, det_fin_two]) (by norm_num) (by ring)
    (by norm_num)
  have hPdens : P.IsDensityMatrix :=
    Matrix.isDensityMatrix_iff.mpr ⟨hPpos.posSemidef, by norm_num [P, trace_fin_two]⟩
  have hQdens : Q.IsDensityMatrix :=
    Matrix.isDensityMatrix_iff.mpr ⟨hQpos.posSemidef, by norm_num [Q, trace_fin_two]⟩
  have hRdens : R.IsDensityMatrix :=
    Matrix.isDensityMatrix_iff.mpr ⟨hRpos.posSemidef, by norm_num [R, trace_fin_two]⟩
  have hfeas : IsSdpPrimalFeasible P Q R (sdpPrintedX P Q R) :=
    isSdpPrimalFeasible_tallFactor hPpos hQpos hRpos
      (polarFactor_mem_unitaryGroup ((isUnit_cfcSqrt hRpos).mul (isUnit_cfcSqrt hPpos)))
      (polarFactor_mem_unitaryGroup ((isUnit_cfcSqrt hRpos).mul (isUnit_cfcSqrt hQpos)))
  have hncomm : ¬ Commute P R := fun hcomm ↦ by
    have h01 := congrFun (congrFun hcomm.eq 0) 1
    norm_num [P, R, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hne : sdpPrintedX P Q R ≠ sdpOptimalX P Q R := fun heq ↦ by
    have hb := congrArg (sdpBlock 0 2) heq
    have hb_pr : sdpBlock 0 2 (sdpPrintedX P Q R) =
        CFC.sqrt P * polarFactor (CFC.sqrt R * CFC.sqrt P) * CFC.sqrt R := by
      rw [sdpPrintedX, sdpBlock_tallFactor_mul_conjTranspose]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        (isHermitian_cfcSqrt R).eq]
    rw [hb_pr, sdpOptimalX_block_02] at hb
    have hSP := isUnit_cfcSqrt hPpos
    have hSR := isUnit_cfcSqrt hRpos
    have hpol_eq : polarFactor (CFC.sqrt R * CFC.sqrt P) =
        polarFactor (CFC.sqrt P * CFC.sqrt R) := by
      calc polarFactor (CFC.sqrt R * CFC.sqrt P)
          = (CFC.sqrt P)⁻¹ * (CFC.sqrt P * polarFactor (CFC.sqrt R * CFC.sqrt P) * CFC.sqrt R) *
              (CFC.sqrt R)⁻¹ := by
            rw [← Matrix.mul_assoc (CFC.sqrt P)⁻¹, ← Matrix.mul_assoc (CFC.sqrt P)⁻¹,
              inv_mul_cancel_of_isUnit hSP, Matrix.one_mul, Matrix.mul_assoc,
              mul_inv_cancel_of_isUnit hSR, Matrix.mul_one]
        _ = polarFactor (CFC.sqrt P * CFC.sqrt R) := by
            rw [hb, ← Matrix.mul_assoc (CFC.sqrt P)⁻¹, ← Matrix.mul_assoc (CFC.sqrt P)⁻¹,
              inv_mul_cancel_of_isUnit hSP, Matrix.one_mul, Matrix.mul_assoc,
              mul_inv_cancel_of_isUnit hSR, Matrix.mul_one]
    exact hncomm (commute_of_polarFactor_swap_eq_fin_two hPpos hRpos hpol_eq)
  have hne_val : (⟪sdpObjectiveA (Fin 2), sdpPrintedX P Q R⟫_ℂ).re ≠
      uhlmannFidelity P R + uhlmannFidelity Q R := fun hval ↦
    hne ((existsUnique_sdpOptimalX hPpos hQpos hRpos).unique ⟨hfeas, hval⟩
      ⟨isSdpPrimalFeasible_sdpOptimalX hPpos hQpos hRpos,
        sdp_objective_re_sdpOptimalX hPpos hQpos hRpos⟩)
  exact ⟨P, Q, R, hPpos, hQpos, hRpos, hPdens, hQdens, hRdens, hfeas, hne,
    lt_of_le_of_ne (sdp_objective_le hPpos hQpos hRpos hfeas) hne_val⟩

end BlockDecidable

end Papers.arxiv_2410_04937
