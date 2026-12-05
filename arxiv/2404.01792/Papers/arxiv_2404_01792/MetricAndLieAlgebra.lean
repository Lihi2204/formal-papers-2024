module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Martinić-Bilać, S. Meljanac, S. Mignemi,
   "Realizations and star-product of doubly $\kappa$-deformed Yang models", arXiv:2404.01792
   (v1), https://arxiv.org/abs/2404.01792v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Metrics, Congruence Transformations, and $\mathfrak{so}(1,5; g)$ for Doubly $\kappa$-Yang

This module formalizes Section 2 (lines 140–284) of Martinić-Bilać, Meljanac, and Mignemi,
"Realizations and star-product of doubly $\kappa$-deformed Yang models" (`arXiv:2404.01792v1`),
under standard Lean axioms.

## Main definitions and results

- `eta4`, `eta6`, `metricSig6`: Minkowski $4\mathrm{D}$ and $6\mathrm{D}$ metrics and general
  signature family covering $\mathfrak{so}(1,5)$, $\mathfrak{so}(2,4)$, and $\mathfrak{so}(3,3)$.
- `lorentzDot`, `lorentzSq`, `raise4`: $4\mathrm{D}$ Lorentz inner product and index raising.
- `rhoTilde`, `aTilde`, `bTilde`, `deformedMetric`: the deformed $6\mathrm{D}$ metric $g_{\mu\nu}$.
- `lowerTriangularS`, `lowerTriangularSInv`, `det_lowerTriangularS`,
  `lowerTriangularS_mul_eta6_mul_transpose`: lower-triangular factor $S$, explicit inverse,
  determinant $\sigma\tau$, and congruence $S \eta_6 S^{\mathsf{T}} = g$.
- `det_deformedMetric_real`, `deformedMetric_det_paper_counterexample`: determinant
  $\det g = -A^2 B^2 \cos^2(\phi+\theta)$ (correcting the missing minus sign in the source).
- `planeRot45`, `fullTransformT`: $(4,5)$-plane orthogonal rotation $O$ and full matrix $T = SO$.
- `deformedMetric24`, `hyperbolicS`, `hyperbolicS_mul_metricSig6_mul_transpose`: hyperbolic
  $\mathfrak{so}(2,4)$ congruence analogue.
- `so15`, `so15EquivSo'`, `so15Deformed`, `so15EquivDeformed`: Lie algebras via
  `skewAdjointMatricesLieSubalgebra`, `LieAlgebra.Orthogonal.so'`, and
  `skewAdjointMatricesLieSubalgebraEquiv`.
- `basisGen`, `complexGen`: canonical $6\mathrm{D}$ generators $E_{\mu\nu}^{(g)}$ and
  $M_{\mu\nu}^{(g)} = -i E_{\mu\nu}^{(g)}$, their Lie brackets, and transformation under $S$.
-/

public section

namespace Papers.arxiv_2404_01792

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Minkowski 4D & 6D metrics, signature family, and Lorentz inner product -/

section Metrics

/-- The $4\mathrm{D}$ Minkowski metric $\eta_4 = \mathrm{diag}(-1, 1, 1, 1)$. -/
@[expose]
def eta4 (R : Type*) [Ring R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.diagonal ![(-1 : R), 1, 1, 1]

/-- Definitional unfolding of `eta4`. -/
theorem eta4_def (R : Type*) [Ring R] :
    eta4 R = Matrix.diagonal ![(-1 : R), 1, 1, 1] :=
  rfl

@[simp]
theorem eta4_apply (R : Type*) [Ring R] (i j : Fin 4) :
    eta4 R i j = if i = j then (if i = 0 then -1 else 1) else 0 := by
  rw [eta4_def, Matrix.diagonal_apply]
  fin_cases i <;> simp

@[simp]
theorem eta4_transpose (R : Type*) [Ring R] : (eta4 R)ᵀ = eta4 R := by
  rw [eta4_def, Matrix.diagonal_transpose]

@[simp]
theorem eta4_mul_self (R : Type*) [Ring R] : eta4 R * eta4 R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

theorem det_eta4 (R : Type*) [CommRing R] : (eta4 R).det = -1 := by
  rw [eta4_def, Matrix.det_diagonal, Fin.prod_univ_four]
  simp

/-- The $6\mathrm{D}$ Minkowski metric $\eta_6 = \mathrm{diag}(-1, 1, 1, 1, 1, 1)$. -/
@[expose]
def eta6 (R : Type*) [Ring R] : Matrix (Fin 6) (Fin 6) R :=
  Matrix.diagonal ![(-1 : R), 1, 1, 1, 1, 1]

/-- Definitional unfolding of `eta6`. -/
theorem eta6_def (R : Type*) [Ring R] :
    eta6 R = Matrix.diagonal ![(-1 : R), 1, 1, 1, 1, 1] :=
  rfl

@[simp]
theorem eta6_apply (R : Type*) [Ring R] (i j : Fin 6) :
    eta6 R i j = if i = j then (if i = 0 then -1 else 1) else 0 := by
  rw [eta6_def, Matrix.diagonal_apply]
  fin_cases i <;> simp

@[simp]
theorem eta6_transpose (R : Type*) [Ring R] : (eta6 R)ᵀ = eta6 R := by
  rw [eta6_def, Matrix.diagonal_transpose]

@[simp]
theorem eta6_mul_self (R : Type*) [Ring R] : eta6 R * eta6 R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

theorem det_eta6 (R : Type*) [CommRing R] : (eta6 R).det = -1 := by
  rw [eta6_def, Matrix.det_diagonal, Fin.prod_univ_six]
  simp

/-- General $6\mathrm{D}$ diagonal signature metric $\mathrm{diag}(-1, 1, 1, 1, s_4, s_5)$,
covering $\mathfrak{so}(1,5)$, $\mathfrak{so}(2,4)$, and $\mathfrak{so}(3,3)$. -/
@[expose]
def metricSig6 (R : Type*) [Ring R] (s4 s5 : R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.diagonal ![(-1 : R), 1, 1, 1, s4, s5]

/-- Definitional unfolding of `metricSig6`. -/
theorem metricSig6_def (R : Type*) [Ring R] (s4 s5 : R) :
    metricSig6 R s4 s5 = Matrix.diagonal ![(-1 : R), 1, 1, 1, s4, s5] :=
  rfl

@[simp]
theorem metricSig6_apply (R : Type*) [Ring R] (s4 s5 : R) (i j : Fin 6) :
    metricSig6 R s4 s5 i j =
      if i = j then (if i = 0 then -1 else if i = 4 then s4 else if i = 5 then s5 else 1)
      else 0 := by
  rw [metricSig6_def, Matrix.diagonal_apply]
  fin_cases i <;> simp

theorem metricSig6_one_one (R : Type*) [Ring R] : metricSig6 R 1 1 = eta6 R := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem metricSig6_transpose (R : Type*) [Ring R] (s4 s5 : R) :
    (metricSig6 R s4 s5)ᵀ = metricSig6 R s4 s5 := by
  rw [metricSig6_def, Matrix.diagonal_transpose]

theorem det_metricSig6 (R : Type*) [CommRing R] (s4 s5 : R) :
    (metricSig6 R s4 s5).det = -(s4 * s5) := by
  rw [metricSig6_def, Matrix.det_diagonal, Fin.prod_univ_six]
  simp

/-- The $4\mathrm{D}$ Lorentz inner product $a \cdot b = -a_0 b_0 + a_1 b_1 + a_2 b_2 + a_3 b_3$. -/
@[expose]
def lorentzDot {R : Type*} [Ring R] (a b : Fin 4 → R) : R :=
  -(a 0 * b 0) + a 1 * b 1 + a 2 * b 2 + a 3 * b 3

/-- Definitional unfolding of `lorentzDot`. -/
theorem lorentzDot_def {R : Type*} [Ring R] (a b : Fin 4 → R) :
    lorentzDot a b = -(a 0 * b 0) + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 :=
  rfl

theorem lorentzDot_eq_dotProduct {R : Type*} [Ring R] (a b : Fin 4 → R) :
    lorentzDot a b = a ⬝ᵥ (eta4 R *ᵥ b) := by
  simp [lorentzDot_def, dotProduct, mulVec, Fin.sum_univ_four, add_assoc]

theorem lorentzDot_comm {R : Type*} [CommRing R] (a b : Fin 4 → R) :
    lorentzDot a b = lorentzDot b a := by
  simp only [lorentzDot_def]
  ring

/-- The $4\mathrm{D}$ Lorentz norm squared $a^2 = a \cdot a$. -/
@[expose]
def lorentzSq {R : Type*} [Ring R] (a : Fin 4 → R) : R :=
  lorentzDot a a

/-- Definitional unfolding of `lorentzSq`. -/
theorem lorentzSq_def {R : Type*} [Ring R] (a : Fin 4 → R) :
    lorentzSq a = lorentzDot a a :=
  rfl

/-- Index-raised $4\mathrm{D}$ vector $a^i = \eta^{ij} a_j = (-a_0, a_1, a_2, a_3)$. -/
@[expose]
def raise4 {R : Type*} [Ring R] (a : Fin 4 → R) : Fin 4 → R :=
  fun i => if i = 0 then -a 0 else a i

/-- Definitional unfolding of `raise4`. -/
theorem raise4_def {R : Type*} [Ring R] (a : Fin 4 → R) :
    raise4 a = fun i => if i = 0 then -a 0 else a i :=
  rfl

@[simp]
theorem raise4_apply {R : Type*} [Ring R] (a : Fin 4 → R) (i : Fin 4) :
    raise4 a i = if i = 0 then -a 0 else a i :=
  rfl

theorem raise4_eq_eta4_mulVec {R : Type*} [Ring R] (a : Fin 4 → R) :
    raise4 a = eta4 R *ᵥ a := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct]

@[simp]
theorem eta4_mulVec_raise4 {R : Type*} [Ring R] (a : Fin 4 → R) :
    eta4 R *ᵥ raise4 a = a := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four]

theorem raise4_dotProduct {R : Type*} [Ring R] (a b : Fin 4 → R) :
    raise4 a ⬝ᵥ b = lorentzDot a b := by
  simp [dotProduct, Fin.sum_univ_four, lorentzDot_def, add_assoc]

theorem dotProduct_raise4 {R : Type*} [Ring R] (a b : Fin 4 → R) :
    a ⬝ᵥ raise4 b = lorentzDot a b := by
  simp [dotProduct, Fin.sum_univ_four, lorentzDot_def, add_assoc]

/-- Lowering a $4\mathrm{D}$ Lorentz index via $\eta_4 = \mathrm{diag}(-1, 1, 1, 1)$:
$v_0 = -v^0$, $v_1 = v^1$, $v_2 = v^2$, $v_3 = v^3$. -/
def lower4 {A : Type*} [AddCommGroup A] (v : Fin 4 → A) (i : Fin 4) : A :=
  if i = 0 then -v 0 else v i

theorem lower4_def {A : Type*} [AddCommGroup A] (v : Fin 4 → A) :
    lower4 v = fun i => if i = 0 then -v 0 else v i := by
  funext i; rw [lower4]

@[simp]
theorem lower4_apply {A : Type*} [AddCommGroup A] (v : Fin 4 → A) (i : Fin 4) :
    lower4 v i = if i = 0 then -v 0 else v i := by
  rw [lower4]

/-- Compatibility of `lower4` with contraction against `eta4 R`. -/
theorem lower4_eq_sum_eta4 (R : Type*) {A : Type*} [Ring R] [AddCommGroup A] [Module R A]
    (v : Fin 4 → A) (i : Fin 4) : lower4 v i = ∑ k : Fin 4, eta4 R i k • v k := by
  fin_cases i <;> simp

end Metrics

/-! ### 2. Deformed metric, congruence factorization, rotations, and $so(2,4)$ analogue -/

section DeformedMetric

/-- Private $4\oplus 2$ block constructor for $6\times 6$ matrices over `Fin 6`. -/
private def mk6 {R : Type*} (tl : Matrix (Fin 4) (Fin 4) R) (c4 c5 r4 r5 : Fin 4 → R)
    (m44 m45 m54 m55 : R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i j =>
    if hi : i.1 < 4 then
      if hj : j.1 < 4 then tl ⟨i.1, hi⟩ ⟨j.1, hj⟩
      else if j = 4 then c4 ⟨i.1, hi⟩
      else c5 ⟨i.1, hi⟩
    else if i = 4 then
      if hj : j.1 < 4 then r4 ⟨j.1, hj⟩
      else if j = 4 then m44
      else m45
    else
      if hj : j.1 < 4 then r5 ⟨j.1, hj⟩
      else if j = 4 then m54
      else m55

private theorem mk6_transpose {R : Type*} (tl : Matrix (Fin 4) (Fin 4) R) (c4 c5 r4 r5 : Fin 4 → R)
    (m44 m45 m54 m55 : R) :
    (mk6 tl c4 c5 r4 r5 m44 m45 m54 m55)ᵀ = mk6 tlᵀ r4 r5 c4 c5 m44 m54 m45 m55 := by
  ext i j
  rcases Nat.lt_or_ge i.1 4 with hi | hi <;> rcases Nat.lt_or_ge j.1 4 with hj | hj
  · simp [mk6, hi, hj]
  · have hj' : j = 4 ∨ j = 5 := by fin_cases j <;> simp_all
    rcases hj' with rfl | rfl <;> simp [mk6, hi]
  · have hi' : i = 4 ∨ i = 5 := by fin_cases i <;> simp_all
    rcases hi' with rfl | rfl <;> simp [mk6, hj]
  · have hi' : i = 4 ∨ i = 5 := by fin_cases i <;> simp_all
    have hj' : j = 4 ∨ j = 5 := by fin_cases j <;> simp_all
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> simp [mk6]

private theorem mk6_mul {R : Type*} [CommRing R]
    (tl₁ tl₂ : Matrix (Fin 4) (Fin 4) R) (c4₁ c5₁ r4₁ r5₁ c4₂ c5₂ r4₂ r5₂ : Fin 4 → R)
    (m44₁ m45₁ m54₁ m55₁ m44₂ m45₂ m54₂ m55₂ : R) :
    mk6 tl₁ c4₁ c5₁ r4₁ r5₁ m44₁ m45₁ m54₁ m55₁ *
      mk6 tl₂ c4₂ c5₂ r4₂ r5₂ m44₂ m45₂ m54₂ m55₂ =
      mk6 (tl₁ * tl₂ + Matrix.vecMulVec c4₁ r4₂ + Matrix.vecMulVec c5₁ r5₂)
        (tl₁ *ᵥ c4₂ + m44₂ • c4₁ + m54₂ • c5₁)
        (tl₁ *ᵥ c5₂ + m45₂ • c4₁ + m55₂ • c5₁)
        (r4₁ ᵥ* tl₂ + m44₁ • r4₂ + m45₁ • r5₂)
        (r5₁ ᵥ* tl₂ + m54₁ • r4₂ + m55₁ • r5₂)
        (r4₁ ⬝ᵥ c4₂ + m44₁ * m44₂ + m45₁ * m54₂)
        (r4₁ ⬝ᵥ c5₂ + m44₁ * m45₂ + m45₁ * m55₂)
        (r5₁ ⬝ᵥ c4₂ + m54₁ * m44₂ + m55₁ * m54₂)
        (r5₁ ⬝ᵥ c5₂ + m54₁ * m45₂ + m55₁ * m55₂) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_six]
  rcases Nat.lt_or_ge i.1 4 with hi | hi <;> rcases Nat.lt_or_ge j.1 4 with hj | hj
  · simp [mk6, hi, hj, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMulVec_apply]
  · have hj' : j = 4 ∨ j = 5 := by fin_cases j <;> simp_all
    rcases hj' with rfl | rfl <;>
      simp [mk6, hi, mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  · have hi' : i = 4 ∨ i = 5 := by fin_cases i <;> simp_all
    rcases hi' with rfl | rfl <;>
      simp [mk6, hj, vecMul, dotProduct, Fin.sum_univ_four]
  · have hi' : i = 4 ∨ i = 5 := by fin_cases i <;> simp_all
    have hj' : j = 4 ∨ j = 5 := by fin_cases j <;> simp_all
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
      simp [mk6, dotProduct, Fin.sum_univ_four]

private def fin6EquivFin4SumFin2 : Fin 6 ≃ Fin 4 ⊕ Fin 2 where
  toFun := fun i =>
    if h : i.1 < 4 then Sum.inl ⟨i.1, h⟩
    else if i = 4 then Sum.inr 0
    else Sum.inr 1
  invFun := Sum.elim (Fin.castAdd 2) (fun k => if k = 0 then 4 else 5)
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with i | k <;> [fin_cases i; fin_cases k] <;> rfl

private theorem det_mk6_zero_topRight {R : Type*} [CommRing R]
    (tl : Matrix (Fin 4) (Fin 4) R) (r4 r5 : Fin 4 → R) (m44 m45 m54 m55 : R) :
    (mk6 tl 0 0 r4 r5 m44 m45 m54 m55).det = tl.det * (m44 * m55 - m45 * m54) := by
  let B : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) R :=
    Matrix.fromBlocks tl 0 (Matrix.of fun k j => if k = 0 then r4 j else r5 j)
      !![m44, m45; m54, m55]
  have hre : Matrix.reindex fin6EquivFin4SumFin2.symm fin6EquivFin4SumFin2.symm B =
      mk6 tl 0 0 r4 r5 m44 m45 m54 m55 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, mk6, fin6EquivFin4SumFin2]
  rw [← hre, Matrix.det_reindex_self]
  simp [B, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two]

/-- Algebraic invariant $\tilde{\rho} = A B r + a \cdot b$. -/
@[expose]
def rhoTilde {R : Type*} [Ring R] (A B r : R) (a b : Fin 4 → R) : R :=
  A * B * r + lorentzDot a b

/-- Definitional unfolding of `rhoTilde`. -/
theorem rhoTilde_def {R : Type*} [Ring R] (A B r : R) (a b : Fin 4 → R) :
    rhoTilde A B r a b = A * B * r + lorentzDot a b :=
  rfl

/-- Algebraic invariant $\tilde{A} = A^2 + a^2$. -/
@[expose]
def aTilde {R : Type*} [Ring R] (A : R) (a : Fin 4 → R) : R :=
  A ^ 2 + lorentzSq a

/-- Definitional unfolding of `aTilde`. -/
theorem aTilde_def {R : Type*} [Ring R] (A : R) (a : Fin 4 → R) :
    aTilde A a = A ^ 2 + lorentzSq a :=
  rfl

/-- Algebraic invariant $\tilde{B} = B^2 + b^2$. -/
@[expose]
def bTilde {R : Type*} [Ring R] (B : R) (b : Fin 4 → R) : R :=
  B ^ 2 + lorentzSq b

/-- Definitional unfolding of `bTilde`. -/
theorem bTilde_def {R : Type*} [Ring R] (B : R) (b : Fin 4 → R) :
    bTilde B b = B ^ 2 + lorentzSq b :=
  rfl

/-- The deformed $6\mathrm{D}$ metric $g_{\mu\nu}$ (eq. 227). -/
def deformedMetric {R : Type*} [Ring R] (A B r : R) (a b : Fin 4 → R) : Matrix (Fin 6) (Fin 6) R :=
  mk6 (eta4 R) a b a b (aTilde A a) (rhoTilde A B r a b) (rhoTilde A B r a b) (bTilde B b)

@[simp]
theorem deformedMetric_apply_castAdd {R : Type*} [Ring R] (A B r : R) (a b : Fin 4 → R)
    (i j : Fin 4) :
    deformedMetric A B r a b (i.castAdd 2) (j.castAdd 2) = eta4 R i j := by
  simp [deformedMetric, mk6, i.isLt, j.isLt, -eta4_apply]

@[simp]
theorem deformedMetric_apply_castAdd_four {R : Type*} [Ring R] (A B r : R) (a b : Fin 4 → R)
    (i : Fin 4) : deformedMetric A B r a b (i.castAdd 2) 4 = a i := by
  simp [deformedMetric, mk6, i.isLt]

@[simp]
theorem deformedMetric_apply_castAdd_five {R : Type*} [Ring R] (A B r : R) (a b : Fin 4 → R)
    (i : Fin 4) : deformedMetric A B r a b (i.castAdd 2) 5 = b i := by
  simp [deformedMetric, mk6, i.isLt]

@[simp]
theorem deformedMetric_apply_four_castAdd {R : Type*} [Ring R] (A B r : R) (a b : Fin 4 → R)
    (j : Fin 4) : deformedMetric A B r a b 4 (j.castAdd 2) = a j := by
  simp [deformedMetric, mk6, j.isLt]

@[simp]
theorem deformedMetric_apply_five_castAdd {R : Type*} [Ring R] (A B r : R) (a b : Fin 4 → R)
    (j : Fin 4) : deformedMetric A B r a b 5 (j.castAdd 2) = b j := by
  simp [deformedMetric, mk6, j.isLt]

@[simp]
theorem deformedMetric_apply_four_four {R : Type*} [Ring R] (A B r : R) (a b : Fin 4 → R) :
    deformedMetric A B r a b 4 4 = aTilde A a := by
  simp [deformedMetric, mk6]

@[simp]
theorem deformedMetric_apply_four_five {R : Type*} [Ring R] (A B r : R) (a b : Fin 4 → R) :
    deformedMetric A B r a b 4 5 = rhoTilde A B r a b := by
  simp [deformedMetric, mk6]

@[simp]
theorem deformedMetric_apply_five_four {R : Type*} [Ring R] (A B r : R) (a b : Fin 4 → R) :
    deformedMetric A B r a b 5 4 = rhoTilde A B r a b := by
  simp [deformedMetric, mk6]

@[simp]
theorem deformedMetric_apply_five_five {R : Type*} [Ring R] (A B r : R) (a b : Fin 4 → R) :
    deformedMetric A B r a b 5 5 = bTilde B b := by
  simp [deformedMetric, mk6]

@[simp]
theorem deformedMetric_transpose {R : Type*} [Ring R] (A B r : R) (a b : Fin 4 → R) :
    (deformedMetric A B r a b)ᵀ = deformedMetric A B r a b := by
  rw [deformedMetric, mk6_transpose, eta4_transpose]

/-- The lower-triangular congruence matrix $S$ (eq. 244). -/
def lowerTriangularS {R : Type*} [Ring R] (σ υ τ : R) (a b : Fin 4 → R) :
    Matrix (Fin 6) (Fin 6) R :=
  mk6 1 0 0 (raise4 a) (raise4 b) σ 0 υ τ

@[simp]
theorem lowerTriangularS_apply_castAdd {R : Type*} [Ring R] (σ υ τ : R) (a b : Fin 4 → R)
    (i j : Fin 4) :
    lowerTriangularS σ υ τ a b (i.castAdd 2) (j.castAdd 2) = if i = j then 1 else 0 := by
  simp only [lowerTriangularS, mk6, Matrix.of_apply, Fin.val_castAdd, i.isLt, j.isLt,
    ↓reduceDIte, Matrix.one_apply]

@[simp]
theorem lowerTriangularS_apply_castAdd_four {R : Type*} [Ring R] (σ υ τ : R) (a b : Fin 4 → R)
    (i : Fin 4) : lowerTriangularS σ υ τ a b (i.castAdd 2) 4 = 0 := by
  simp [lowerTriangularS, mk6, i.isLt]

@[simp]
theorem lowerTriangularS_apply_castAdd_five {R : Type*} [Ring R] (σ υ τ : R) (a b : Fin 4 → R)
    (i : Fin 4) : lowerTriangularS σ υ τ a b (i.castAdd 2) 5 = 0 := by
  simp [lowerTriangularS, mk6, i.isLt]

@[simp]
theorem lowerTriangularS_apply_four_castAdd {R : Type*} [Ring R] (σ υ τ : R) (a b : Fin 4 → R)
    (j : Fin 4) : lowerTriangularS σ υ τ a b 4 (j.castAdd 2) = raise4 a j := by
  simp [lowerTriangularS, mk6, j.isLt, -raise4_apply]

@[simp]
theorem lowerTriangularS_apply_five_castAdd {R : Type*} [Ring R] (σ υ τ : R) (a b : Fin 4 → R)
    (j : Fin 4) : lowerTriangularS σ υ τ a b 5 (j.castAdd 2) = raise4 b j := by
  simp [lowerTriangularS, mk6, j.isLt, -raise4_apply]

@[simp]
theorem lowerTriangularS_apply_four_four {R : Type*} [Ring R] (σ υ τ : R) (a b : Fin 4 → R) :
    lowerTriangularS σ υ τ a b 4 4 = σ := by
  simp [lowerTriangularS, mk6]

@[simp]
theorem lowerTriangularS_apply_four_five {R : Type*} [Ring R] (σ υ τ : R) (a b : Fin 4 → R) :
    lowerTriangularS σ υ τ a b 4 5 = 0 := by
  simp [lowerTriangularS, mk6]

@[simp]
theorem lowerTriangularS_apply_five_four {R : Type*} [Ring R] (σ υ τ : R) (a b : Fin 4 → R) :
    lowerTriangularS σ υ τ a b 5 4 = υ := by
  simp [lowerTriangularS, mk6]

@[simp]
theorem lowerTriangularS_apply_five_five {R : Type*} [Ring R] (σ υ τ : R) (a b : Fin 4 → R) :
    lowerTriangularS σ υ τ a b 5 5 = τ := by
  simp [lowerTriangularS, mk6]

theorem isLowerTriangular_lowerTriangularS {R : Type*} [Ring R] (σ υ τ : R) (a b : Fin 4 → R) :
    (lowerTriangularS σ υ τ a b).IsLowerTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [lowerTriangularS, mk6, Matrix.one_apply, OrderDual.lt_toDual]

theorem det_lowerTriangularS {R : Type*} [CommRing R] (σ υ τ : R) (a b : Fin 4 → R) :
    (lowerTriangularS σ υ τ a b).det = σ * τ := by
  rw [lowerTriangularS, det_mk6_zero_topRight, Matrix.det_one]
  ring

/-- Explicit inverse of `lowerTriangularS` given reciprocals `σInv` and `τInv`. -/
def lowerTriangularSInv {R : Type*} [Ring R] (σInv υ τInv : R) (a b : Fin 4 → R) :
    Matrix (Fin 6) (Fin 6) R :=
  mk6 1 0 0 ((-σInv) • raise4 a) ((τInv * υ * σInv) • raise4 a - τInv • raise4 b)
    σInv 0 (-(τInv * υ * σInv)) τInv

theorem lowerTriangularS_mul_lowerTriangularSInv {R : Type*} [CommRing R]
    {σ σInv τ τInv : R} (υ : R) (a b : Fin 4 → R)
    (hσ : σ * σInv = 1) (hτ : τ * τInv = 1) :
    lowerTriangularS σ υ τ a b * lowerTriangularSInv σInv υ τInv a b = 1 := by
  rw [lowerTriangularS, lowerTriangularSInv, mk6_mul]
  have h1 : (1 : Matrix (Fin 6) (Fin 6) R) = mk6 1 0 0 0 0 1 0 0 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mk6, Matrix.one_apply]
  rw [h1]
  congr 1
  · simp
  · simp
  · simp
  · ext k
    simp only [Matrix.vecMul_one, Pi.add_apply, Pi.smul_apply, zero_smul, Pi.zero_apply,
      add_zero, smul_eq_mul]
    calc
      raise4 a k + σ * (-σInv * raise4 a k) = raise4 a k * (1 - σ * σInv) := by ring
      _ = 0 := by rw [hσ, sub_self, mul_zero]
  · ext k
    simp only [Matrix.vecMul_one, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    calc
      raise4 b k + υ * (-σInv * raise4 a k) +
          τ * (τInv * υ * σInv * raise4 a k - τInv * raise4 b k)
        = raise4 b k * (1 - τ * τInv) + υ * σInv * raise4 a k * (τ * τInv - 1) := by ring
      _ = 0 := by rw [hτ, sub_self, mul_zero, mul_zero, add_zero]
  · simp only [dotProduct_zero, zero_mul, add_zero, zero_add, hσ]
  · simp
  · simp only [dotProduct_zero, zero_add]
    calc
      υ * σInv + τ * -(τInv * υ * σInv) = υ * σInv * (1 - τ * τInv) := by ring
      _ = 0 := by rw [hτ, sub_self, mul_zero]
  · simp only [dotProduct_zero, mul_zero, zero_add, hτ]

theorem lowerTriangularSInv_mul_lowerTriangularS {R : Type*} [CommRing R]
    {σ σInv τ τInv : R} (υ : R) (a b : Fin 4 → R)
    (hσ : σ * σInv = 1) (hτ : τ * τInv = 1) :
    lowerTriangularSInv σInv υ τInv a b * lowerTriangularS σ υ τ a b = 1 := by
  rw [lowerTriangularSInv, lowerTriangularS, mk6_mul]
  have h1 : (1 : Matrix (Fin 6) (Fin 6) R) = mk6 1 0 0 0 0 1 0 0 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mk6, Matrix.one_apply]
  rw [h1]
  have hσ' : σInv * σ = 1 := mul_comm σ σInv ▸ hσ
  have hτ' : τInv * τ = 1 := mul_comm τ τInv ▸ hτ
  congr 1
  · simp
  · simp
  · simp
  · ext k
    simp only [Matrix.vecMul_one, Pi.add_apply, Pi.smul_apply, zero_smul, Pi.zero_apply,
      add_zero, smul_eq_mul]
    ring
  · ext k
    simp only [Matrix.vecMul_one, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    ring
  · simp only [dotProduct_zero, zero_mul, add_zero, zero_add, hσ']
  · simp
  · simp only [dotProduct_zero, zero_add]
    calc
      -(τInv * υ * σInv) * σ + τInv * υ = -(τInv * υ) * (σInv * σ - 1) := by ring
      _ = 0 := by rw [hσ', sub_self, mul_zero]
  · simp only [dotProduct_zero, mul_zero, zero_add, hτ']

/-- Constructive invertibility of `lowerTriangularS` when `σ` and `τ` are invertible. -/
@[instance_reducible]
def invertibleLowerTriangularS {R : Type*} [CommRing R] (σ υ τ : R) [Invertible σ] [Invertible τ]
    (a b : Fin 4 → R) : Invertible (lowerTriangularS σ υ τ a b) :=
  ⟨lowerTriangularSInv (⅟σ) υ (⅟τ) a b,
    lowerTriangularSInv_mul_lowerTriangularS υ a b (mul_invOf_self σ) (mul_invOf_self τ),
    lowerTriangularS_mul_lowerTriangularSInv υ a b (mul_invOf_self σ) (mul_invOf_self τ)⟩

/-- Constructive invertibility of `(lowerTriangularS σ υ τ a b)ᵀ`. -/
@[instance_reducible]
def invertibleLowerTriangularSTranspose {R : Type*} [CommRing R] (σ υ τ : R)
    [Invertible σ] [Invertible τ] (a b : Fin 4 → R) :
    Invertible (lowerTriangularS σ υ τ a b)ᵀ :=
  ⟨(lowerTriangularSInv (⅟σ) υ (⅟τ) a b)ᵀ,
    by rw [← Matrix.transpose_mul, lowerTriangularS_mul_lowerTriangularSInv υ a b
      (mul_invOf_self σ) (mul_invOf_self τ), Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, lowerTriangularSInv_mul_lowerTriangularS υ a b
      (mul_invOf_self σ) (mul_invOf_self τ), Matrix.transpose_one]⟩

theorem lowerTriangularS_inv_eq {R : Type*} [Field R] {σ τ : R} (υ : R) (a b : Fin 4 → R)
    (hσ : σ ≠ 0) (hτ : τ ≠ 0) :
    (lowerTriangularS σ υ τ a b)⁻¹ = lowerTriangularSInv σ⁻¹ υ τ⁻¹ a b :=
  Matrix.inv_eq_right_inv
    (lowerTriangularS_mul_lowerTriangularSInv υ a b (mul_inv_cancel₀ hσ) (mul_inv_cancel₀ hτ))

private theorem eta6_eq_mk6 (R : Type*) [Ring R] :
    eta6 R = mk6 (eta4 R) 0 0 0 0 1 0 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mk6]

private theorem metricSig6_eq_mk6 (R : Type*) [Ring R] (s4 s5 : R) :
    metricSig6 R s4 s5 = mk6 (eta4 R) 0 0 0 0 s4 0 0 s5 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mk6]

/-- Algebraic congruence $S \eta_6 S^{\mathsf{T}} = g$ (eqs. 227, 240, 244, 257). -/
theorem lowerTriangularS_mul_eta6_mul_transpose {R : Type*} [CommRing R]
    {A B s c : R} (a b : Fin 4 → R) (hs : s ^ 2 + c ^ 2 = 1) :
    lowerTriangularS A (B * s) (B * c) a b * eta6 R *
      (lowerTriangularS A (B * s) (B * c) a b)ᵀ = deformedMetric A B s a b := by
  rw [lowerTriangularS, eta6_eq_mk6, mk6_transpose, Matrix.transpose_one, mk6_mul, mk6_mul,
    deformedMetric]
  have hvec : ∀ u : Fin 4 → R, (raise4 u) ᵥ* eta4 R = u := by
    intro u
    rw [← Matrix.mulVec_transpose, eta4_transpose, eta4_mulVec_raise4]
  congr 1
  · simp
  · simp
  · simp
  · simp [hvec]
  · simp [hvec]
  · simp [hvec, dotProduct_raise4, aTilde_def, lorentzSq_def]; ring
  · simp [hvec, dotProduct_raise4, rhoTilde_def]; ring
  · simp [hvec, dotProduct_raise4, rhoTilde_def, lorentzDot_comm a b]; ring
  · simp only [hvec, dotProduct_raise4, lorentzSq_def, bTilde_def]
    simp only [smul_zero, add_zero, dotProduct_zero, mul_one, mul_zero, zero_add]
    calc
      lorentzDot b b + (B * s) * (B * s) + (B * c) * (B * c)
        = lorentzDot b b + B ^ 2 * (s ^ 2 + c ^ 2) := by ring
      _ = B ^ 2 + lorentzDot b b := by rw [hs]; ring

/-- Real trigonometric specialization of `lowerTriangularS_mul_eta6_mul_transpose`. -/
theorem lowerTriangularS_mul_eta6_mul_transpose_real (A B φ θ : ℝ) (a b : Fin 4 → ℝ) :
    lowerTriangularS A (B * Real.sin (φ + θ)) (B * Real.cos (φ + θ)) a b * eta6 ℝ *
      (lowerTriangularS A (B * Real.sin (φ + θ)) (B * Real.cos (φ + θ)) a b)ᵀ =
      deformedMetric A B (Real.sin (φ + θ)) a b :=
  lowerTriangularS_mul_eta6_mul_transpose a b (Real.sin_sq_add_cos_sq (φ + θ))

/-- Determinant of the deformed metric $g_{\mu\nu}$:
$\det g = -A^2 B^2 c^2$ (note the minus sign from $\det \eta_6 = -1$). -/
theorem det_deformedMetric {R : Type*} [CommRing R] {A B s c : R} (a b : Fin 4 → R)
    (hs : s ^ 2 + c ^ 2 = 1) :
    (deformedMetric A B s a b).det = -(A ^ 2 * B ^ 2 * c ^ 2) := by
  rw [← lowerTriangularS_mul_eta6_mul_transpose a b hs,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_lowerTriangularS, det_eta6]
  ring

/-- Real trigonometric determinant $\det g = -A^2 B^2 \cos^2(\phi + \theta)$. -/
theorem det_deformedMetric_real (A B φ θ : ℝ) (a b : Fin 4 → ℝ) :
    (deformedMetric A B (Real.sin (φ + θ)) a b).det =
      -(A ^ 2 * B ^ 2 * (Real.cos (φ + θ)) ^ 2) :=
  det_deformedMetric a b (Real.sin_sq_add_cos_sq (φ + θ))

/-- Genuine-carrier counterexample to the missing minus sign in eq. (237) of `arXiv:2404.01792v1`:
at $A = B = 1$, $\phi = \theta = 0$, $a = b = 0$, $g = \eta_6$ has $\det g = -1 \ne 1$. -/
theorem deformedMetric_det_paper_counterexample :
    (deformedMetric (1 : ℝ) 1 (Real.sin (0 + 0)) 0 0).det ≠
      (1 : ℝ) ^ 2 * 1 ^ 2 * (Real.cos (0 + 0)) ^ 2 := by
  rw [det_deformedMetric_real]
  norm_num

/-- Orthogonal rotation in the $(4,5)$-plane preserving $\eta_6$. -/
def planeRot45 {R : Type*} [Ring R] (cφ sφ : R) : Matrix (Fin 6) (Fin 6) R :=
  mk6 1 0 0 0 0 cφ sφ (-sφ) cφ

@[simp]
theorem planeRot45_apply_castAdd {R : Type*} [Ring R] (cφ sφ : R) (i j : Fin 4) :
    planeRot45 cφ sφ (i.castAdd 2) (j.castAdd 2) = if i = j then 1 else 0 := by
  simp only [planeRot45, mk6, Matrix.of_apply, Fin.val_castAdd, i.isLt, j.isLt, ↓reduceDIte,
    Matrix.one_apply]

@[simp]
theorem planeRot45_apply_castAdd_four {R : Type*} [Ring R] (cφ sφ : R) (i : Fin 4) :
    planeRot45 cφ sφ (i.castAdd 2) 4 = 0 := by
  simp [planeRot45, mk6, i.isLt]

@[simp]
theorem planeRot45_apply_castAdd_five {R : Type*} [Ring R] (cφ sφ : R) (i : Fin 4) :
    planeRot45 cφ sφ (i.castAdd 2) 5 = 0 := by
  simp [planeRot45, mk6, i.isLt]

@[simp]
theorem planeRot45_apply_four_castAdd {R : Type*} [Ring R] (cφ sφ : R) (j : Fin 4) :
    planeRot45 cφ sφ 4 (j.castAdd 2) = 0 := by
  simp [planeRot45, mk6, j.isLt]

@[simp]
theorem planeRot45_apply_five_castAdd {R : Type*} [Ring R] (cφ sφ : R) (j : Fin 4) :
    planeRot45 cφ sφ 5 (j.castAdd 2) = 0 := by
  simp [planeRot45, mk6, j.isLt]

@[simp]
theorem planeRot45_apply_four_four {R : Type*} [Ring R] (cφ sφ : R) :
    planeRot45 cφ sφ 4 4 = cφ := by
  simp [planeRot45, mk6]

@[simp]
theorem planeRot45_apply_four_five {R : Type*} [Ring R] (cφ sφ : R) :
    planeRot45 cφ sφ 4 5 = sφ := by
  simp [planeRot45, mk6]

@[simp]
theorem planeRot45_apply_five_four {R : Type*} [Ring R] (cφ sφ : R) :
    planeRot45 cφ sφ 5 4 = -sφ := by
  simp [planeRot45, mk6]

@[simp]
theorem planeRot45_apply_five_five {R : Type*} [Ring R] (cφ sφ : R) :
    planeRot45 cφ sφ 5 5 = cφ := by
  simp [planeRot45, mk6]

theorem planeRot45_mul_eta6_mul_transpose {R : Type*} [CommRing R] {cφ sφ : R}
    (hφ : cφ ^ 2 + sφ ^ 2 = 1) :
    planeRot45 cφ sφ * eta6 R * (planeRot45 cφ sφ)ᵀ = eta6 R := by
  rw [planeRot45, eta6_eq_mk6, mk6_transpose, Matrix.transpose_one, mk6_mul, mk6_mul]
  congr 1
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp only [zero_vecMul, smul_zero, add_zero, dotProduct_zero, mul_one, zero_add, mul_zero]
    calc cφ * cφ + sφ * sφ = cφ ^ 2 + sφ ^ 2 := by ring
      _ = 1 := hφ
  · simp only [zero_vecMul, smul_zero, add_zero, dotProduct_zero, mul_one, zero_add, mul_zero]
    ring
  · simp only [zero_vecMul, smul_zero, add_zero, dotProduct_zero, mul_one, zero_add, mul_zero]
    ring
  · simp only [zero_vecMul, smul_zero, add_zero, dotProduct_zero, mul_one, zero_add, mul_zero,
      mul_neg, neg_mul, neg_neg]
    calc sφ * sφ + cφ * cφ = cφ ^ 2 + sφ ^ 2 := by ring
      _ = 1 := hφ

theorem det_planeRot45 {R : Type*} [CommRing R] {cφ sφ : R} (hφ : cφ ^ 2 + sφ ^ 2 = 1) :
    (planeRot45 cφ sφ).det = 1 := by
  rw [planeRot45, det_mk6_zero_topRight, Matrix.det_one, one_mul]
  calc
    cφ * cφ - sφ * -sφ = cφ ^ 2 + sφ ^ 2 := by ring
    _ = 1 := hφ

/-- The full linear-combination matrix $T = S O$ matching eq. (176) directly. -/
def fullTransformT {R : Type*} [Ring R] (A B cφ sφ cθ sθ : R) (a b : Fin 4 → R) :
    Matrix (Fin 6) (Fin 6) R :=
  mk6 1 0 0 (raise4 a) (raise4 b) (A * cφ) (A * sφ) (B * sθ) (B * cθ)

@[simp]
theorem fullTransformT_apply_castAdd {R : Type*} [Ring R] (A B cφ sφ cθ sθ : R)
    (a b : Fin 4 → R) (i j : Fin 4) :
    fullTransformT A B cφ sφ cθ sθ a b (i.castAdd 2) (j.castAdd 2) = if i = j then 1 else 0 := by
  simp only [fullTransformT, mk6, Matrix.of_apply, Fin.val_castAdd, i.isLt, j.isLt, ↓reduceDIte,
    Matrix.one_apply]

@[simp]
theorem fullTransformT_apply_castAdd_four {R : Type*} [Ring R] (A B cφ sφ cθ sθ : R)
    (a b : Fin 4 → R) (i : Fin 4) :
    fullTransformT A B cφ sφ cθ sθ a b (i.castAdd 2) 4 = 0 := by
  simp [fullTransformT, mk6, i.isLt]

@[simp]
theorem fullTransformT_apply_castAdd_five {R : Type*} [Ring R] (A B cφ sφ cθ sθ : R)
    (a b : Fin 4 → R) (i : Fin 4) :
    fullTransformT A B cφ sφ cθ sθ a b (i.castAdd 2) 5 = 0 := by
  simp [fullTransformT, mk6, i.isLt]

@[simp]
theorem fullTransformT_apply_four_castAdd {R : Type*} [Ring R] (A B cφ sφ cθ sθ : R)
    (a b : Fin 4 → R) (j : Fin 4) :
    fullTransformT A B cφ sφ cθ sθ a b 4 (j.castAdd 2) = raise4 a j := by
  simp [fullTransformT, mk6, j.isLt, -raise4_apply]

@[simp]
theorem fullTransformT_apply_five_castAdd {R : Type*} [Ring R] (A B cφ sφ cθ sθ : R)
    (a b : Fin 4 → R) (j : Fin 4) :
    fullTransformT A B cφ sφ cθ sθ a b 5 (j.castAdd 2) = raise4 b j := by
  simp [fullTransformT, mk6, j.isLt, -raise4_apply]

@[simp]
theorem fullTransformT_apply_four_four {R : Type*} [Ring R] (A B cφ sφ cθ sθ : R)
    (a b : Fin 4 → R) : fullTransformT A B cφ sφ cθ sθ a b 4 4 = A * cφ := by
  simp [fullTransformT, mk6]

@[simp]
theorem fullTransformT_apply_four_five {R : Type*} [Ring R] (A B cφ sφ cθ sθ : R)
    (a b : Fin 4 → R) : fullTransformT A B cφ sφ cθ sθ a b 4 5 = A * sφ := by
  simp [fullTransformT, mk6]

@[simp]
theorem fullTransformT_apply_five_four {R : Type*} [Ring R] (A B cφ sφ cθ sθ : R)
    (a b : Fin 4 → R) : fullTransformT A B cφ sφ cθ sθ a b 5 4 = B * sθ := by
  simp [fullTransformT, mk6]

@[simp]
theorem fullTransformT_apply_five_five {R : Type*} [Ring R] (A B cφ sφ cθ sθ : R)
    (a b : Fin 4 → R) : fullTransformT A B cφ sφ cθ sθ a b 5 5 = B * cθ := by
  simp [fullTransformT, mk6]

theorem lowerTriangularS_mul_planeRot45 {R : Type*} [CommRing R]
    (A B cφ sφ cθ sθ : R) (a b : Fin 4 → R) (hφ : cφ ^ 2 + sφ ^ 2 = 1) :
    lowerTriangularS A (B * (sφ * cθ + cφ * sθ)) (B * (cφ * cθ - sφ * sθ)) a b *
      planeRot45 cφ sφ = fullTransformT A B cφ sφ cθ sθ a b := by
  rw [lowerTriangularS, planeRot45, fullTransformT, mk6_mul]
  congr 1
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp only [dotProduct_zero, zero_add, mul_neg]
    calc
      B * (sφ * cθ + cφ * sθ) * cφ + -(B * (cφ * cθ - sφ * sθ) * sφ)
        = B * sθ * (cφ ^ 2 + sφ ^ 2) := by ring
      _ = B * sθ := by rw [hφ, mul_one]
  · simp only [dotProduct_zero, zero_add]
    calc
      B * (sφ * cθ + cφ * sθ) * sφ + B * (cφ * cθ - sφ * sθ) * cφ
        = B * cθ * (cφ ^ 2 + sφ ^ 2) := by ring
      _ = B * cθ := by rw [hφ, mul_one]

theorem fullTransformT_real_eq (A B φ θ : ℝ) (a b : Fin 4 → ℝ) :
    lowerTriangularS A (B * Real.sin (φ + θ)) (B * Real.cos (φ + θ)) a b *
      planeRot45 (Real.cos φ) (Real.sin φ) =
      fullTransformT A B (Real.cos φ) (Real.sin φ) (Real.cos θ) (Real.sin θ) a b := by
  have h := lowerTriangularS_mul_planeRot45 A B (Real.cos φ) (Real.sin φ) (Real.cos θ)
    (Real.sin θ) a b (Real.cos_sq_add_sin_sq φ)
  rwa [← Real.sin_add φ θ, ← Real.cos_add φ θ] at h

theorem fullTransformT_mul_eta6_mul_transpose {R : Type*} [CommRing R]
    {A B cφ sφ cθ sθ : R} (a b : Fin 4 → R)
    (hφ : cφ ^ 2 + sφ ^ 2 = 1) (hθ : cθ ^ 2 + sθ ^ 2 = 1) :
    fullTransformT A B cφ sφ cθ sθ a b * eta6 R * (fullTransformT A B cφ sφ cθ sθ a b)ᵀ =
      deformedMetric A B (sφ * cθ + cφ * sθ) a b := by
  have hsc : (sφ * cθ + cφ * sθ) ^ 2 + (cφ * cθ - sφ * sθ) ^ 2 = 1 := by
    calc
      (sφ * cθ + cφ * sθ) ^ 2 + (cφ * cθ - sφ * sθ) ^ 2
        = (cφ ^ 2 + sφ ^ 2) * (cθ ^ 2 + sθ ^ 2) := by ring
      _ = 1 := by rw [hφ, hθ, mul_one]
  rw [← lowerTriangularS_mul_planeRot45 A B cφ sφ cθ sθ a b hφ, Matrix.transpose_mul]
  calc
    (lowerTriangularS A (B * (sφ * cθ + cφ * sθ)) (B * (cφ * cθ - sφ * sθ)) a b *
        planeRot45 cφ sφ) * eta6 R *
        ((planeRot45 cφ sφ)ᵀ *
          (lowerTriangularS A (B * (sφ * cθ + cφ * sθ)) (B * (cφ * cθ - sφ * sθ)) a b)ᵀ)
      = lowerTriangularS A (B * (sφ * cθ + cφ * sθ)) (B * (cφ * cθ - sφ * sθ)) a b *
          (planeRot45 cφ sφ * eta6 R * (planeRot45 cφ sφ)ᵀ) *
          (lowerTriangularS A (B * (sφ * cθ + cφ * sθ)) (B * (cφ * cθ - sφ * sθ)) a b)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = deformedMetric A B (sφ * cθ + cφ * sθ) a b := by
        rw [planeRot45_mul_eta6_mul_transpose hφ]
        exact lowerTriangularS_mul_eta6_mul_transpose a b hsc

theorem det_fullTransformT {R : Type*} [CommRing R]
    {A B cφ sφ cθ sθ : R} (a b : Fin 4 → R) :
    (fullTransformT A B cφ sφ cθ sθ a b).det = A * B * (cφ * cθ - sφ * sθ) := by
  rw [fullTransformT, det_mk6_zero_topRight, Matrix.det_one, one_mul]
  ring

theorem det_fullTransformT_real (A B φ θ : ℝ) (a b : Fin 4 → ℝ) :
    (fullTransformT A B (Real.cos φ) (Real.sin φ) (Real.cos θ) (Real.sin θ) a b).det =
      A * B * Real.cos (φ + θ) := by
  rw [det_fullTransformT, Real.cos_add]

/-- Deformed $\mathfrak{so}(2,4)$ metric with $(5,5)$-signature entry $-B^2 + b^2$. -/
def deformedMetric24 {R : Type*} [Ring R] (A B r : R) (a b : Fin 4 → R) :
    Matrix (Fin 6) (Fin 6) R :=
  mk6 (eta4 R) a b a b (aTilde A a) (rhoTilde A B r a b) (rhoTilde A B r a b)
    (-B ^ 2 + lorentzSq b)

/-- Algebraic $\mathfrak{so}(2,4)$ congruence for `metricSig6 R 1 (-1)` when $c^2 - s^2 = 1$. -/
theorem lowerTriangularS_mul_metricSig6_mul_transpose {R : Type*} [CommRing R]
    {A B s c : R} (a b : Fin 4 → R) (hc : c ^ 2 - s ^ 2 = 1) :
    lowerTriangularS A (B * s) (B * c) a b * metricSig6 R 1 (-1) *
      (lowerTriangularS A (B * s) (B * c) a b)ᵀ = deformedMetric24 A B s a b := by
  rw [lowerTriangularS, metricSig6_eq_mk6, mk6_transpose, Matrix.transpose_one, mk6_mul, mk6_mul,
    deformedMetric24]
  have hvec : ∀ u : Fin 4 → R, (raise4 u) ᵥ* eta4 R = u := by
    intro u
    rw [← Matrix.mulVec_transpose, eta4_transpose, eta4_mulVec_raise4]
  congr 1
  · simp
  · simp
  · simp
  · simp [hvec]
  · simp [hvec]
  · simp [hvec, dotProduct_raise4, aTilde_def, lorentzSq_def]; ring
  · simp [hvec, dotProduct_raise4, rhoTilde_def]; ring
  · simp only [hvec, dotProduct_raise4, rhoTilde_def, smul_zero, add_zero, dotProduct_zero,
      mul_one, zero_add, mul_zero]
    rw [lorentzDot_comm a b]; ring
  · simp only [hvec, dotProduct_raise4, lorentzSq_def, smul_zero, add_zero, dotProduct_zero,
      mul_one, zero_add, mul_zero, mul_neg, neg_mul]
    calc
      lorentzDot b b + B * s * (B * s) + -(B * c * (B * c))
        = -(B ^ 2 * (c ^ 2 - s ^ 2)) + lorentzDot b b := by ring
      _ = -B ^ 2 + lorentzDot b b := by rw [hc, mul_one]

/-- Hyperbolic congruence matrix $S_{\mathrm{hyp}}$ for $\mathfrak{so}(2,4)$ (lines 280–283). -/
noncomputable def hyperbolicS (A B φ θ : ℝ) (a b : Fin 4 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  lowerTriangularS A (B * Real.sinh (θ - φ)) (B * Real.cosh (θ - φ)) a b

theorem hyperbolicS_mul_metricSig6_mul_transpose (A B φ θ : ℝ) (a b : Fin 4 → ℝ) :
    hyperbolicS A B φ θ a b * metricSig6 ℝ 1 (-1) * (hyperbolicS A B φ θ a b)ᵀ =
      deformedMetric24 A B (Real.sinh (θ - φ)) a b :=
  lowerTriangularS_mul_metricSig6_mul_transpose a b (Real.cosh_sq_sub_sinh_sq (θ - φ))

theorem hyperbolicS_diag_rho_eq_zero (A B φ : ℝ) (a b : Fin 4 → ℝ) :
    rhoTilde A B (Real.sinh (φ - φ)) a b = lorentzDot a b := by
  simp [rhoTilde_def]

/-- Algebraic 2-angle hyperbolic $\mathfrak{so}(2,4)$ congruence for `fullTransformT` when
$c_\varphi^2 - s_\varphi^2 = 1$ and $c_\theta^2 - s_\theta^2 = 1$ (lines 281–283). -/
theorem fullTransformT_so24_mul_metricSig6_mul_transpose {R : Type*} [CommRing R]
    {A B cφ sφ cθ sθ : R} (a b : Fin 4 → R)
    (hφ : cφ ^ 2 - sφ ^ 2 = 1) (hθ : cθ ^ 2 - sθ ^ 2 = 1) :
    fullTransformT A B cφ sφ cθ sθ a b * metricSig6 R 1 (-1) *
      (fullTransformT A B cφ sφ cθ sθ a b)ᵀ =
      deformedMetric24 A B (cφ * sθ - sφ * cθ) a b := by
  rw [fullTransformT, metricSig6_eq_mk6, mk6_transpose, Matrix.transpose_one, mk6_mul, mk6_mul,
    deformedMetric24]
  have hvec : ∀ u : Fin 4 → R, (raise4 u) ᵥ* eta4 R = u := by
    intro u; rw [← Matrix.mulVec_transpose, eta4_transpose, eta4_mulVec_raise4]
  congr 1
  · simp
  · simp
  · simp
  · simp [hvec]
  · simp [hvec]
  · simp only [hvec, dotProduct_raise4, aTilde_def, lorentzSq_def, smul_zero, add_zero,
      dotProduct_zero, mul_one, zero_add, mul_zero, mul_neg]
    calc lorentzDot a a + A * cφ * (A * cφ) + -(A * sφ) * (A * sφ)
        = A ^ 2 * (cφ ^ 2 - sφ ^ 2) + lorentzDot a a := by ring
      _ = A ^ 2 + lorentzDot a a := by rw [hφ, mul_one]
  · simp [hvec, dotProduct_raise4, rhoTilde_def]; ring
  · simp only [hvec, dotProduct_raise4, rhoTilde_def, smul_zero, add_zero, dotProduct_zero,
      mul_one, zero_add, mul_zero]
    rw [lorentzDot_comm a b]; ring
  · simp only [hvec, dotProduct_raise4, lorentzSq_def, smul_zero, add_zero, dotProduct_zero,
      mul_one, zero_add, mul_zero, mul_neg]
    calc lorentzDot b b + B * sθ * (B * sθ) + -(B * cθ) * (B * cθ)
        = -(B ^ 2 * (cθ ^ 2 - sθ ^ 2)) + lorentzDot b b := by ring
      _ = -B ^ 2 + lorentzDot b b := by rw [hθ, mul_one]

/-- Real 2-angle hyperbolic congruence for `fullTransformT` with `Real.cosh` and `Real.sinh`. -/
theorem fullTransformT_so24_real_mul_metricSig6_mul_transpose (A B φ θ : ℝ) (a b : Fin 4 → ℝ) :
    fullTransformT A B (Real.cosh φ) (Real.sinh φ) (Real.cosh θ) (Real.sinh θ) a b *
        metricSig6 ℝ 1 (-1) *
        (fullTransformT A B (Real.cosh φ) (Real.sinh φ) (Real.cosh θ) (Real.sinh θ) a b)ᵀ =
      deformedMetric24 A B (Real.sinh (θ - φ)) a b := by
  have h := fullTransformT_so24_mul_metricSig6_mul_transpose (A := A) (B := B) a b
    (Real.cosh_sq_sub_sinh_sq φ) (Real.cosh_sq_sub_sinh_sq θ)
  rwa [show Real.cosh φ * Real.sinh θ - Real.sinh φ * Real.cosh θ = Real.sinh (θ - φ) by
    rw [Real.sinh_sub]; ring] at h

end DeformedMetric

/-! ### 3. Lie algebras $\mathfrak{so}(1,5)$, $\mathfrak{so}(1,5; g)$, and canonical isomorphisms -/

section LieAlgebras

/-- The $6\mathrm{D}$ Lorentz Lie algebra $\mathfrak{so}(1,5)$ with respect to $\eta_6$. -/
@[expose]
def so15 (R : Type*) [CommRing R] : LieSubalgebra R (Matrix (Fin 6) (Fin 6) R) :=
  skewAdjointMatricesLieSubalgebra (eta6 R)

/-- Definitional unfolding of `so15`. -/
theorem so15_def (R : Type*) [CommRing R] :
    so15 R = skewAdjointMatricesLieSubalgebra (eta6 R) :=
  rfl

theorem mem_so15_iff {R : Type*} [CommRing R] (X : Matrix (Fin 6) (Fin 6) R) :
    X ∈ so15 R ↔ Xᵀ * eta6 R + eta6 R * X = 0 := by
  rw [so15_def, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg, eq_neg_iff_add_eq_zero]

/-- Index equivalence sending `0 ↦ Sum.inr 0` ($-1$ block) and `i + 1 ↦ Sum.inl i` ($+1$ block). -/
@[expose]
def fin6EquivFin5SumFin1 : Fin 6 ≃ Fin 5 ⊕ Fin 1 where
  toFun := Fin.cases (Sum.inr 0) Sum.inl
  invFun := Sum.elim Fin.succ (fun _ => 0)
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with i | u <;> [fin_cases i; fin_cases u] <;> rfl

private theorem reindex_eta6_eq_indefiniteDiagonal (R : Type*) [CommRing R] :
    Matrix.reindexAlgEquiv R R fin6EquivFin5SumFin1 (eta6 R) =
      LieAlgebra.Orthogonal.indefiniteDiagonal (Fin 5) (Fin 1) R := by
  ext x y
  rcases x with i | u <;> rcases y with j | v
  · by_cases hij : i = j <;> simp [fin6EquivFin5SumFin1, LieAlgebra.Orthogonal.indefiniteDiagonal,
      hij]
  · simp [fin6EquivFin5SumFin1, LieAlgebra.Orthogonal.indefiniteDiagonal]
  · fin_cases u; fin_cases j <;>
      simp [fin6EquivFin5SumFin1, LieAlgebra.Orthogonal.indefiniteDiagonal]
  · fin_cases u; fin_cases v
    simp [fin6EquivFin5SumFin1, LieAlgebra.Orthogonal.indefiniteDiagonal]

/-- Canonical Lie algebra isomorphism
$\mathfrak{so}(1,5) \simeq_{\mathrm{Lie}} \mathfrak{so}'(\mathrm{Fin}\,5, \mathrm{Fin}\,1; R)$. -/
@[expose]
def so15EquivSo' (R : Type*) [CommRing R] :
    so15 R ≃ₗ⁅R⁆ LieAlgebra.Orthogonal.so' (Fin 5) (Fin 1) R :=
  (skewAdjointMatricesLieSubalgebraEquivTranspose (eta6 R)
    (Matrix.reindexAlgEquiv R R fin6EquivFin5SumFin1) fun _ => rfl).trans
    (LieEquiv.ofEq _ _ <| by
      rw [reindex_eta6_eq_indefiniteDiagonal]
      rfl)

theorem so15EquivSo'_apply {R : Type*} [CommRing R] (X : so15 R) :
    (so15EquivSo' R X : Matrix (Fin 5 ⊕ Fin 1) (Fin 5 ⊕ Fin 1) R) =
      Matrix.reindexLieEquiv fin6EquivFin5SumFin1 (X : Matrix (Fin 6) (Fin 6) R) :=
  rfl

/-- The deformed Lie algebra $\mathfrak{so}(1,5; g)$ for a $6\times 6$ metric $g$. -/
@[expose]
def so15Deformed {R : Type*} [CommRing R] (g : Matrix (Fin 6) (Fin 6) R) :
    LieSubalgebra R (Matrix (Fin 6) (Fin 6) R) :=
  skewAdjointMatricesLieSubalgebra g

/-- Definitional unfolding of `so15Deformed`. -/
theorem so15Deformed_def {R : Type*} [CommRing R] (g : Matrix (Fin 6) (Fin 6) R) :
    so15Deformed g = skewAdjointMatricesLieSubalgebra g :=
  rfl

theorem mem_so15Deformed_iff {R : Type*} [CommRing R] (g X : Matrix (Fin 6) (Fin 6) R) :
    X ∈ so15Deformed g ↔ Xᵀ * g + g * X = 0 := by
  rw [so15Deformed_def, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg, eq_neg_iff_add_eq_zero]

/-- General congruence isomorphism $\mathfrak{so}(1,5) \simeq_{\mathrm{Lie}} \mathfrak{so}(1,5; g)$
induced by $S$ with $S \eta_6 S^{\mathsf{T}} = g$ and invertible $S^{\mathsf{T}}$. -/
@[expose]
def so15EquivDeformedOfCongruence {R : Type*} [CommRing R]
    {S : Matrix (Fin 6) (Fin 6) R} (hS : Invertible Sᵀ)
    {g : Matrix (Fin 6) (Fin 6) R} (hg : S * eta6 R * Sᵀ = g) :
    so15 R ≃ₗ⁅R⁆ so15Deformed g :=
  (skewAdjointMatricesLieSubalgebraEquiv (eta6 R) Sᵀ hS).trans
    (LieEquiv.ofEq _ _ <| by
      rw [Matrix.transpose_transpose, hg]
      rfl)

theorem so15EquivDeformedOfCongruence_apply {R : Type*} [CommRing R]
    {S : Matrix (Fin 6) (Fin 6) R} (hS : Invertible Sᵀ)
    {g : Matrix (Fin 6) (Fin 6) R} (hg : S * eta6 R * Sᵀ = g) (X : so15 R) :
    (so15EquivDeformedOfCongruence hS hg X : Matrix (Fin 6) (Fin 6) R) =
      (Sᵀ)⁻¹ * (X : Matrix (Fin 6) (Fin 6) R) * Sᵀ :=
  skewAdjointMatricesLieSubalgebraEquiv_apply (eta6 R) Sᵀ hS X

/-- Canonical isomorphism
$\mathfrak{so}(1,5) \simeq_{\mathrm{Lie}} \mathfrak{so}(1,5; g)$ for the deformed metric $g$. -/
def so15EquivDeformed {R : Type*} [CommRing R] (A B s c : R)
    [Invertible A] [Invertible (B * c)] (hs : s ^ 2 + c ^ 2 = 1) (a b : Fin 4 → R) :
    so15 R ≃ₗ⁅R⁆ so15Deformed (deformedMetric A B s a b) :=
  so15EquivDeformedOfCongruence (invertibleLowerTriangularSTranspose A (B * s) (B * c) a b)
    (lowerTriangularS_mul_eta6_mul_transpose a b hs)

theorem so15EquivDeformed_apply {R : Type*} [CommRing R] (A B s c : R)
    [Invertible A] [Invertible (B * c)] (hs : s ^ 2 + c ^ 2 = 1) (a b : Fin 4 → R)
    (X : so15 R) :
    (so15EquivDeformed A B s c hs a b X : Matrix (Fin 6) (Fin 6) R) =
      ((lowerTriangularS A (B * s) (B * c) a b)ᵀ)⁻¹ * (X : Matrix (Fin 6) (Fin 6) R) *
        (lowerTriangularS A (B * s) (B * c) a b)ᵀ :=
  so15EquivDeformedOfCongruence_apply
    (invertibleLowerTriangularSTranspose A (B * s) (B * c) a b)
    (lowerTriangularS_mul_eta6_mul_transpose a b hs) X

end LieAlgebras

/-! ### 4. Canonical 6D generators $E_{\mu\nu}^{(g)}$ and $M_{\mu\nu}^{(g)}$ -/

section Generators

/-- Canonical generator $E_{\mu\nu}^{(g)}$ of $\mathfrak{so}(1,5; g)$, with entries
$(E_{\mu\nu}^{(g)})_{\alpha\beta} = \delta_{\mu\alpha} g_{\nu\beta} -
\delta_{\nu\alpha} g_{\mu\beta}$. -/
@[expose]
def basisGen {R : Type*} [Ring R] (g : Matrix (Fin 6) (Fin 6) R) (μ ν : Fin 6) :
    Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun α β => (if μ = α then g ν β else 0) - (if ν = α then g μ β else 0)

/-- Definitional unfolding of `basisGen`. -/
theorem basisGen_def {R : Type*} [Ring R] (g : Matrix (Fin 6) (Fin 6) R) (μ ν : Fin 6) :
    basisGen g μ ν =
      Matrix.of fun α β => (if μ = α then g ν β else 0) - (if ν = α then g μ β else 0) :=
  rfl

@[simp]
theorem basisGen_apply {R : Type*} [Ring R] (g : Matrix (Fin 6) (Fin 6) R) (μ ν α β : Fin 6) :
    basisGen g μ ν α β = (if μ = α then g ν β else 0) - (if ν = α then g μ β else 0) :=
  rfl

theorem basisGen_antisymm {R : Type*} [Ring R] (g : Matrix (Fin 6) (Fin 6) R) (μ ν : Fin 6) :
    basisGen g μ ν = -basisGen g ν μ := by
  ext α β
  simp [neg_sub]

theorem basisGen_self {R : Type*} [Ring R] (g : Matrix (Fin 6) (Fin 6) R) (μ : Fin 6) :
    basisGen g μ μ = 0 := by
  ext α β
  simp

theorem basisGen_mem_skewAdjoint {R : Type*} [CommRing R] {g : Matrix (Fin 6) (Fin 6) R}
    (hg : gᵀ = g) (μ ν : Fin 6) : basisGen g μ ν ∈ so15Deformed g := by
  rw [mem_so15Deformed_iff]
  ext α β
  have h1 : g α μ = g μ α := congrFun (congrFun hg.symm α) μ
  have h2 : g α ν = g ν α := congrFun (congrFun hg.symm α) ν
  simp [Matrix.mul_apply, sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, mul_ite, h1, h2]

theorem basisGen_bracket {R : Type*} [CommRing R] {g : Matrix (Fin 6) (Fin 6) R}
    (hg : gᵀ = g) (μ ν ρ σ : Fin 6) :
    ⁅basisGen g μ ν, basisGen g ρ σ⁆ =
      -(g μ ρ • basisGen g ν σ - g μ σ • basisGen g ν ρ - g ν ρ • basisGen g μ σ +
        g ν σ • basisGen g μ ρ) := by
  rw [Ring.lie_def]
  ext α β
  have hsym : ∀ x y : Fin 6, g x y = g y x := fun x y => congrFun (congrFun hg y) x
  have hρμ : g ρ μ = g μ ρ := hsym ρ μ
  have hρν : g ρ ν = g ν ρ := hsym ρ ν
  have hσμ : g σ μ = g μ σ := hsym σ μ
  have hσν : g σ ν = g ν σ := hsym σ ν
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, basisGen_apply]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases hμα : μ = α <;> by_cases hνα : ν = α <;>
    by_cases hρα : ρ = α <;> by_cases hσα : σ = α <;>
    simp [hμα, hνα, hρα, hσα, hρμ, hρν, hσμ, hσν, hsym σ α, hsym ρ α] <;> ring

theorem basisGen_congruence_sum {R : Type*} [CommRing R]
    {S : Matrix (Fin 6) (Fin 6) R} (hS : Invertible Sᵀ) (η : Matrix (Fin 6) (Fin 6) R)
    (μ ν : Fin 6) :
    ∑ γ : Fin 6, ∑ δ : Fin 6, (S μ γ * S ν δ) • ((Sᵀ)⁻¹ * basisGen η γ δ * Sᵀ) =
      basisGen (S * η * Sᵀ) μ ν := by
  have hSSinv : S * (Sᵀ)⁻¹ᵀ = 1 := by
    have ht : (Sᵀ)⁻¹ * Sᵀ = 1 := Matrix.inv_mul_of_invertible Sᵀ
    have ht' := congrArg Matrix.transpose ht
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at ht'
  ext α β
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, basisGen_apply]
  have hmul : ∀ γ δ,
      (∑ x : Fin 6, (∑ p : Fin 6, (Sᵀ)⁻¹ α p *
        ((if γ = p then η δ x else 0) - (if δ = p then η γ x else 0))) * S β x) =
      (Sᵀ)⁻¹ α γ * (∑ x : Fin 6, η δ x * S β x) -
        (Sᵀ)⁻¹ α δ * (∑ x : Fin 6, η γ x * S β x) := by
    intro γ δ
    calc
      (∑ x : Fin 6, (∑ p : Fin 6, (Sᵀ)⁻¹ α p *
          ((if γ = p then η δ x else 0) - (if δ = p then η γ x else 0))) * S β x)
        = ∑ x : Fin 6, ∑ p : Fin 6, ((Sᵀ)⁻¹ α p * (if γ = p then η δ x else 0) * S β x -
            (Sᵀ)⁻¹ α p * (if δ = p then η γ x else 0) * S β x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ = ∑ p : Fin 6, ∑ x : Fin 6, ((Sᵀ)⁻¹ α p * (if γ = p then η δ x else 0) * S β x -
            (Sᵀ)⁻¹ α p * (if δ = p then η γ x else 0) * S β x) := Finset.sum_comm
      _ = (∑ p : Fin 6, (Sᵀ)⁻¹ α p * ∑ x : Fin 6, (if γ = p then η δ x else 0) * S β x) -
            (∑ p : Fin 6, (Sᵀ)⁻¹ α p * ∑ x : Fin 6, (if δ = p then η γ x else 0) * S β x) := by
          simp_rw [Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      _ = (Sᵀ)⁻¹ α γ * (∑ x : Fin 6, η δ x * S β x) -
            (Sᵀ)⁻¹ α δ * (∑ x : Fin 6, η γ x * S β x) := by
          simp
  simp_rw [hmul, mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ γ : Fin 6, ∑ δ : Fin 6, S μ γ * S ν δ * ((Sᵀ)⁻¹ α γ * ∑ x, η δ x * S β x)) =
      (∑ γ : Fin 6, S μ γ * (Sᵀ)⁻¹ α γ) * (∑ δ : Fin 6, S ν δ * ∑ x, η δ x * S β x) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ _ => by ring
  have h2 : (∑ γ : Fin 6, ∑ δ : Fin 6, S μ γ * S ν δ * ((Sᵀ)⁻¹ α δ * ∑ x, η γ x * S β x)) =
      (∑ δ : Fin 6, S ν δ * (Sᵀ)⁻¹ α δ) * (∑ γ : Fin 6, S μ γ * ∑ x, η γ x * S β x) := by
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => by ring
  have hinv : ∀ ξ : Fin 6, ∑ γ : Fin 6, S ξ γ * (Sᵀ)⁻¹ α γ = if ξ = α then 1 else 0 := by
    intro ξ
    have h := congrFun (congrFun hSSinv ξ) α
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hmet : ∀ ξ : Fin 6, ∑ γ : Fin 6, S ξ γ * ∑ x : Fin 6, η γ x * S β x =
      (S * η * Sᵀ) ξ β := by
    intro ξ
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum,
      mul_assoc]
    exact Finset.sum_comm
  rw [h1, h2, hinv μ, hinv ν, hmet ν, hmet μ]
  simp [Matrix.mul_apply]

theorem so15EquivDeformed_sum_basisGen {R : Type*} [CommRing R] (A B s c : R)
    [Invertible A] [Invertible (B * c)] (hs : s ^ 2 + c ^ 2 = 1) (a b : Fin 4 → R)
    (μ ν : Fin 6) :
    ∑ γ : Fin 6, ∑ δ : Fin 6,
      (lowerTriangularS A (B * s) (B * c) a b μ γ *
        lowerTriangularS A (B * s) (B * c) a b ν δ) •
      so15EquivDeformed A B s c hs a b
        ⟨basisGen (eta6 R) γ δ, basisGen_mem_skewAdjoint (eta6_transpose R) γ δ⟩ =
      ⟨basisGen (deformedMetric A B s a b) μ ν,
        basisGen_mem_skewAdjoint (deformedMetric_transpose A B s a b) μ ν⟩ := by
  apply Subtype.ext
  push_cast
  simp only [so15EquivDeformed_apply]
  have h := basisGen_congruence_sum
    (invertibleLowerTriangularSTranspose A (B * s) (B * c) a b) (eta6 R) μ ν
  rwa [lowerTriangularS_mul_eta6_mul_transpose a b hs] at h

/-- Complex/$i$-scaled $6\mathrm{D}$ generator $M_{\mu\nu}^{(g)} = -i E_{\mu\nu}^{(g)}$ satisfying
eqs. (170) and (223) when $i^2 = -1$. -/
@[expose]
def complexGen {R : Type*} [CommRing R] (i : R) (g : Matrix (Fin 6) (Fin 6) R) (μ ν : Fin 6) :
    Matrix (Fin 6) (Fin 6) R :=
  (-i) • basisGen g μ ν

/-- Definitional unfolding of `complexGen`. -/
theorem complexGen_def {R : Type*} [CommRing R] (i : R) (g : Matrix (Fin 6) (Fin 6) R)
    (μ ν : Fin 6) :
    complexGen i g μ ν = (-i) • basisGen g μ ν :=
  rfl

@[simp]
theorem complexGen_apply {R : Type*} [CommRing R] (i : R) (g : Matrix (Fin 6) (Fin 6) R)
    (μ ν α β : Fin 6) :
    complexGen i g μ ν α β = -i * basisGen g μ ν α β :=
  rfl

theorem complexGen_antisymm {R : Type*} [CommRing R] (i : R) (g : Matrix (Fin 6) (Fin 6) R)
    (μ ν : Fin 6) : complexGen i g μ ν = -complexGen i g ν μ := by
  rw [complexGen_def, complexGen_def, basisGen_antisymm g μ ν, smul_neg]

theorem complexGen_self {R : Type*} [CommRing R] (i : R) (g : Matrix (Fin 6) (Fin 6) R)
    (μ : Fin 6) : complexGen i g μ μ = 0 := by
  rw [complexGen_def, basisGen_self, smul_zero]

theorem complexGen_mem_skewAdjoint {R : Type*} [CommRing R] (i : R)
    {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g) (μ ν : Fin 6) :
    complexGen i g μ ν ∈ so15Deformed g := by
  rw [complexGen_def]
  exact (so15Deformed g).smul_mem (-i) (basisGen_mem_skewAdjoint hg μ ν)

/-- Commutation relation for $M_{\mu\nu}^{(g)}$ (eqs. 170 and 223). -/
theorem complexGen_bracket {R : Type*} [CommRing R] {i : R} (hi : i * i = -1)
    {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g) (μ ν ρ σ : Fin 6) :
    ⁅complexGen i g μ ν, complexGen i g ρ σ⁆ =
      i • (g μ ρ • complexGen i g ν σ - g μ σ • complexGen i g ν ρ -
        g ν ρ • complexGen i g μ σ + g ν σ • complexGen i g μ ρ) := by
  rw [complexGen_def, complexGen_def, smul_lie, lie_smul, basisGen_bracket hg]
  simp only [complexGen_def, smul_add, smul_sub, smul_neg, smul_smul, neg_mul, mul_neg, neg_neg]
  simp only [mul_comm _ i, ← mul_assoc, hi, neg_one_mul, neg_smul, neg_neg]
  abel

end Generators

end Papers.arxiv_2404_01792
