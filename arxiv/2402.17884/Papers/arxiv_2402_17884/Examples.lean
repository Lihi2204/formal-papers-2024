module

/- Source paper attribution (adapted work):
   Adapted from: Luis Chiner Carrillo, "Generalized Loci on Real Inner Product Vector Spaces",
   arXiv:2402.17884v1, https://arxiv.org/abs/2402.17884v1.
   Copyright (c) 2024 Luis Chiner Carrillo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author or licensor is implied.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Papers.arxiv_2402_17884.BasisIsomorphism
public import Papers.arxiv_2402_17884.LocusBounds

import Mathlib.Topology.Algebra.Polynomial

/-!
# Worked Examples of Generalized Loci in Concrete Real Inner Product Spaces

This module formalizes the concrete real inner product spaces and worked examples developed across
Sections 1, 3.1, 3.1.1, 4, 4.1, and 4.2 of the source paper, using genuine Mathlib carriers:
`EuclideanSpace ℝ (Fin 2)`, the real column-matrix space `M_{2 × 1}(ℝ)` with the Frobenius trace
inner product, and real polynomial spaces `P_d(ℝ)` equipped with weighted `L²([a, b])` inner
products via `intervalIntegral`.

## Main declarations

- **Euclidean plane examples (`EuclideanSpace ℝ (Fin 2)`)**:
  - `Papers.arxiv_2402_17884.mem_generalizedLocus_euclidean_ellipse_vertex` and
    `Papers.arxiv_2402_17884.mem_generalizedLocus_euclidean_ellipse_covertex`: verification that
    `(5, 0)` and `(0, 3)` lie on the ellipse with foci `(-4, 0)`, `(4, 0)` and level `10`.
  - `Papers.arxiv_2402_17884.mem_generalizedLocus_euclidean_hyperbola_point`: verification that
    `(-2, -3)` lies on the hyperbola branch `‖p - (2, 0)‖ - ‖p - (-2, 0)‖ = 2`.
- **Column-matrix space `M_{2 × 1}(ℝ)` with Frobenius trace inner product**:
  - `Papers.arxiv_2402_17884.ColMatrix2`, `Papers.arxiv_2402_17884.colMatrix2Basis`,
    `Papers.arxiv_2402_17884.colMatrix2Basis_orthonormal`,
    `Papers.arxiv_2402_17884.basisGramInner_colMatrix2Basis`,
    `Papers.arxiv_2402_17884.basisGramNorm_colMatrix2Basis`, and
    `Papers.arxiv_2402_17884.image_generalizedLocus_colMatrix2_ellipse`.
- **Weighted `L²([a, b])` inner product space on real polynomials of degree `≤ d`**:
  - `Papers.arxiv_2402_17884.PolyL2Space`, `Papers.arxiv_2402_17884.polyL2EquivFun`,
    `Papers.arxiv_2402_17884.polyL2MonomialBasis`, and
    `Papers.arxiv_2402_17884.inner_polyL2MonomialBasis`.
- **Concrete polynomial inner product space examples**:
  - `P_1(ℝ)` on `[0, 1]` (`w = 1`): `Papers.arxiv_2402_17884.poly1UnitBasis`,
    `Papers.arxiv_2402_17884.basisGramInner_poly1Unit`,
    `Papers.arxiv_2402_17884.basisGramNorm_poly1Unit`,
    `Papers.arxiv_2402_17884.image_generalizedLocus_poly1Unit_ellipse`,
    `Papers.arxiv_2402_17884.image_generalizedLocus_poly1Unit_perpBisector`,
    `Papers.arxiv_2402_17884.image_generalizedLocus_poly1Unit_hyperbola`, and
    `Papers.arxiv_2402_17884.poly1Unit_perpBisector_ne_euclidean`.
  - `P_1(ℝ)` on `[0, 2π]` (`w = (2π)⁻¹`): `Papers.arxiv_2402_17884.poly1TwoPiBasis`,
    `Papers.arxiv_2402_17884.basisGramInner_poly1TwoPi`, and
    `Papers.arxiv_2402_17884.basisGramNorm_poly1TwoPi`.
  - `P_2(ℝ)` on `[0, 1]` (`w = 1`): `Papers.arxiv_2402_17884.poly2UnitPoint`,
    `Papers.arxiv_2402_17884.poly2UnitShift`, `Papers.arxiv_2402_17884.poly2UnitFoci`,
    `Papers.arxiv_2402_17884.poly2UnitPoint_mem_generalizedLocus`,
    `Papers.arxiv_2402_17884.poly2UnitPoint_ne_foci`,
    `Papers.arxiv_2402_17884.poly2UnitPoint_translation_cond_lt`, and
    `Papers.arxiv_2402_17884.poly2UnitPoint_add_shift_ge`.

## Source correspondence

Formalizes all worked examples from Luis Chiner Carrillo, *Generalized Loci on Real Inner Product
Vector Spaces* (`arXiv:2402.17884v1`, `main.tex`):

- Section 1 Example (lines 63–85):
  `mem_generalizedLocus_euclidean_ellipse_vertex`,
  `mem_generalizedLocus_euclidean_ellipse_covertex`.
- Section 3.1 Example (lines 978–1040, `V = P_2(ℝ)` on `[0, 1]` with foci `-x, x`, `c = 1/2`,
  `z = 3x + √65 / 12 - 13 / 6`, `y = x²`):
  `poly2UnitPoint_mem_generalizedLocus`, `poly2UnitPoint_ne_foci`,
  `poly2UnitPoint_translation_cond_lt`, `poly2UnitPoint_add_shift_ge`.
- Section 3.1.1 Example (lines 1112–1151, hyperbola in `ℝ²`):
  `mem_generalizedLocus_euclidean_hyperbola_point`.
- Section 4 Example (lines 1728–1829, `V = P_1(ℝ)` with `(1 / (2π)) ∫_0^{2π}`):
  `basisGramInner_poly1TwoPi`, `basisGramNorm_poly1TwoPi`.
- Section 4.1 Example (lines 2032–2186, `V = M_{2 × 1}(ℝ)` and `U = P_1(ℝ)` on `[0, 1]`):
  `ColMatrix2`, `colMatrix2Basis`, `colMatrix2Basis_orthonormal`,
  `basisGramInner_colMatrix2Basis`, `basisGramNorm_colMatrix2Basis`,
  `image_generalizedLocus_colMatrix2_ellipse`, `basisGramInner_poly1Unit`,
  `basisGramNorm_poly1Unit`, `image_generalizedLocus_poly1Unit_ellipse`.
- Section 4.2 Examples (lines 2239–2316, perpendicular bisector and hyperbola in `U = P_1(ℝ)` and
  non-equivalence with the Euclidean plane):
  `image_generalizedLocus_poly1Unit_perpBisector`, `poly1Unit_perpBisector_ne_euclidean`,
  `image_generalizedLocus_poly1Unit_hyperbola`.
-/

open scoped InnerProductSpace Matrix Polynomial

namespace Papers.arxiv_2402_17884

public section

/-! ### Euclidean Plane Examples -/

private lemma euclideanSpace_fin2_norm_sub (p q : EuclideanSpace ℝ (Fin 2)) :
    ‖p - q‖ = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

/-- The vertex `(5, 0)` lies on the Euclidean ellipse with foci `(-4, 0)` and `(4, 0)` and constant
distance sum `10`. -/
theorem mem_generalizedLocus_euclidean_ellipse_vertex :
    (!₂[(5 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈
      generalizedLocus ![1, 1] ![!₂[(-4 : ℝ), 0], !₂[(4 : ℝ), 0]] 10 := by
  rw [show (10 : ℝ) = 2 * 5 by norm_num, mem_generalizedLocus_ellipse_iff,
    euclideanSpace_fin2_norm_sub, euclideanSpace_fin2_norm_sub]
  have h81 : Real.sqrt 81 = 9 := by
    rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [h81]

/-- The covertex `(0, 3)` lies on the Euclidean ellipse with foci `(-4, 0)` and `(4, 0)` and
constant distance sum `10`. -/
theorem mem_generalizedLocus_euclidean_ellipse_covertex :
    (!₂[(0 : ℝ), 3] : EuclideanSpace ℝ (Fin 2)) ∈
      generalizedLocus ![1, 1] ![!₂[(-4 : ℝ), 0], !₂[(4 : ℝ), 0]] 10 := by
  rw [show (10 : ℝ) = 2 * 5 by norm_num, mem_generalizedLocus_ellipse_iff,
    euclideanSpace_fin2_norm_sub, euclideanSpace_fin2_norm_sub]
  have h25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [h25]

/-- The point `(-2, -3)` lies on the Euclidean hyperbola branch
`‖p - (2, 0)‖ - ‖p - (-2, 0)‖ = 2`. -/
theorem mem_generalizedLocus_euclidean_hyperbola_point :
    (!₂[(-2 : ℝ), -3] : EuclideanSpace ℝ (Fin 2)) ∈
      generalizedLocus ![1, -1] ![!₂[(2 : ℝ), 0], !₂[(-2 : ℝ), 0]] 2 := by
  rw [show (2 : ℝ) = 2 * 1 by norm_num, mem_generalizedLocus_hyperbola_iff,
    euclideanSpace_fin2_norm_sub, euclideanSpace_fin2_norm_sub]
  have h25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [h25, h9]

/-! ### Column-Matrix Space `M_{2 × 1}(ℝ)` with Frobenius Trace Inner Product -/

/-- Wrapper around `2 × 1` real column matrices carrying the Frobenius trace inner product
`⟨A, B⟩ = Matrix.trace (Aᵀ * B)` and its induced Euclidean norm. -/
@[ext]
structure ColMatrix2 where
  /-- Underlying `2 × 1` real matrix. -/
  toMat : Matrix (Fin 2) (Fin 1) ℝ

/-- Construct a `ColMatrix2` from its two real entries `a₀` and `a₁`. -/
def ColMatrix2.ofEntries (a₀ a₁ : ℝ) : ColMatrix2 :=
  ⟨Matrix.of fun i _ ↦ ![a₀, a₁] i⟩

/-- Definitional unfolding of `ColMatrix2.ofEntries`. -/
theorem ColMatrix2.ofEntries_def (a₀ a₁ : ℝ) :
    ColMatrix2.ofEntries a₀ a₁ = ⟨Matrix.of fun i _ ↦ ![a₀, a₁] i⟩ := by
  rfl

@[simp]
theorem ColMatrix2.toMat_ofEntries_zero (a₀ a₁ : ℝ) :
    (ColMatrix2.ofEntries a₀ a₁).toMat 0 0 = a₀ := by
  rfl

@[simp]
theorem ColMatrix2.toMat_ofEntries_one (a₀ a₁ : ℝ) :
    (ColMatrix2.ofEntries a₀ a₁).toMat 1 0 = a₁ := by
  rfl

/-- Entrywise additive commutative group structure on `ColMatrix2`. -/
instance : AddCommGroup ColMatrix2 where
  add A B := ⟨A.toMat + B.toMat⟩
  zero := ⟨0⟩
  neg A := ⟨-A.toMat⟩
  sub A B := ⟨A.toMat - B.toMat⟩
  nsmul n A := ⟨n • A.toMat⟩
  zsmul n A := ⟨n • A.toMat⟩
  add_assoc A B C := ColMatrix2.ext (add_assoc A.toMat B.toMat C.toMat)
  zero_add A := ColMatrix2.ext (zero_add A.toMat)
  add_zero A := ColMatrix2.ext (add_zero A.toMat)
  nsmul_zero A := ColMatrix2.ext (zero_nsmul A.toMat)
  nsmul_succ n A := ColMatrix2.ext (succ_nsmul A.toMat n)
  zsmul_zero' A := ColMatrix2.ext (zero_zsmul A.toMat)
  zsmul_succ' n A := ColMatrix2.ext (by
    change ((n + 1 : ℕ) : ℤ) • A.toMat = (n : ℤ) • A.toMat + A.toMat
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n A := ColMatrix2.ext (by
    change Int.negSucc n • A.toMat = -(((n + 1 : ℕ) : ℤ) • A.toMat)
    exact negSucc_zsmul A.toMat n)
  neg_add_cancel A := ColMatrix2.ext (neg_add_cancel A.toMat)
  sub_eq_add_neg A B := ColMatrix2.ext (sub_eq_add_neg A.toMat B.toMat)
  add_comm A B := ColMatrix2.ext (add_comm A.toMat B.toMat)

/-- Entrywise `ℝ`-module structure on `ColMatrix2`. -/
instance : Module ℝ ColMatrix2 where
  smul c A := ⟨c • A.toMat⟩
  one_smul A := ColMatrix2.ext (one_smul ℝ A.toMat)
  mul_smul c₁ c₂ A := ColMatrix2.ext (mul_smul c₁ c₂ A.toMat)
  smul_zero c := ColMatrix2.ext (smul_zero c)
  smul_add c A B := ColMatrix2.ext (smul_add c A.toMat B.toMat)
  add_smul c₁ c₂ A := ColMatrix2.ext (add_smul c₁ c₂ A.toMat)
  zero_smul A := ColMatrix2.ext (zero_smul ℝ A.toMat)

@[simp]
theorem ColMatrix2.toMat_zero : (0 : ColMatrix2).toMat = 0 := by
  rfl

@[simp]
theorem ColMatrix2.toMat_add (A B : ColMatrix2) : (A + B).toMat = A.toMat + B.toMat := by
  rfl

@[simp]
theorem ColMatrix2.toMat_neg (A : ColMatrix2) : (-A).toMat = -A.toMat := by
  rfl

@[simp]
theorem ColMatrix2.toMat_sub (A B : ColMatrix2) : (A - B).toMat = A.toMat - B.toMat := by
  rfl

@[simp]
theorem ColMatrix2.toMat_smul (c : ℝ) (A : ColMatrix2) : (c • A).toMat = c • A.toMat := by
  rfl

private lemma trace_transpose_mul_eq (A B : Matrix (Fin 2) (Fin 1) ℝ) :
    Matrix.trace (Aᵀ * B) = A 0 0 * B 0 0 + A 1 0 * B 1 0 := by
  rw [Matrix.trace, Fin.sum_univ_one]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Frobenius trace inner-product core on `ColMatrix2`, with inner product
`Matrix.trace (A.toMatᵀ * B.toMat)`. -/
noncomputable instance instColMatrix2Core : InnerProductSpace.Core ℝ ColMatrix2 where
  inner A B := Matrix.trace (A.toMatᵀ * B.toMat)
  conj_inner_symm A B := by
    simp only [conj_trivial, trace_transpose_mul_eq]
    ring
  re_inner_nonneg A := by
    simp only [RCLike.re_to_real, trace_transpose_mul_eq]
    nlinarith
  definite A h := by
    simp only [trace_transpose_mul_eq] at h
    have h0 : A.toMat 0 0 = 0 := by nlinarith
    have h1 : A.toMat 1 0 = 0 := by nlinarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h0, h1]
  add_left A B C := by
    simp only [ColMatrix2.toMat_add, trace_transpose_mul_eq, Matrix.add_apply]
    ring
  smul_left A B c := by
    simp only [ColMatrix2.toMat_smul, trace_transpose_mul_eq, Matrix.smul_apply, smul_eq_mul,
      conj_trivial]
    ring

/-- Normed additive commutative group structure on `ColMatrix2` induced by its Frobenius trace
inner product. -/
noncomputable instance : NormedAddCommGroup ColMatrix2 :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

/-- Real inner product space structure on `ColMatrix2` with inner product
`⟪A, B⟫_ℝ = Matrix.trace (A.toMatᵀ * B.toMat)`. -/
noncomputable instance : InnerProductSpace ℝ ColMatrix2 :=
  InnerProductSpace.ofCore instColMatrix2Core.toCore

/-- Explicit trace formula for the inner product on `ColMatrix2`. -/
theorem inner_colMatrix2_eq_trace (A B : ColMatrix2) :
    ⟪A, B⟫_ℝ = Matrix.trace (A.toMatᵀ * B.toMat) := by
  rfl

/-- Linear equivalence identifying `ColMatrix2` with coordinate pairs `Fin 2 → ℝ`. -/
def colMatrix2EquivFun : ColMatrix2 ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun A i := A.toMat i 0
  invFun a := ColMatrix2.ofEntries (a 0) (a 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  right_inv a := by
    ext i
    fin_cases i <;> rfl

@[simp]
theorem colMatrix2EquivFun_apply (A : ColMatrix2) (i : Fin 2) :
    colMatrix2EquivFun A i = A.toMat i 0 := by
  rfl

@[simp]
theorem colMatrix2EquivFun_symm_apply (a : Fin 2 → ℝ) :
    colMatrix2EquivFun.symm a = ColMatrix2.ofEntries (a 0) (a 1) := by
  rfl

/-- Standard ordered basis `{[1; 0], [0; 1]}` of `ColMatrix2`. -/
noncomputable def colMatrix2Basis : Module.Basis (Fin 2) ℝ ColMatrix2 :=
  Module.Basis.ofEquivFun colMatrix2EquivFun

/-- Definitional unfolding of `colMatrix2Basis`. -/
theorem colMatrix2Basis_def :
    colMatrix2Basis = Module.Basis.ofEquivFun colMatrix2EquivFun := by
  rfl

@[simp]
theorem colMatrix2Basis_zero : colMatrix2Basis 0 = ColMatrix2.ofEntries 1 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [colMatrix2Basis_def]

@[simp]
theorem colMatrix2Basis_one : colMatrix2Basis 1 = ColMatrix2.ofEntries 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [colMatrix2Basis_def]

@[simp]
theorem colMatrix2Basis_equivFun_apply (A : ColMatrix2) (i : Fin 2) :
    colMatrix2Basis.equivFun A i = A.toMat i 0 := by
  simp [colMatrix2Basis_def]

/-- The standard ordered basis `colMatrix2Basis` of `ColMatrix2` is orthonormal for the Frobenius
trace inner product. -/
theorem colMatrix2Basis_orthonormal : Orthonormal ℝ colMatrix2Basis := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    rw [inner_colMatrix2_eq_trace, trace_transpose_mul_eq] <;>
    simp

/-- With respect to `colMatrix2Basis`, the pulled-back Gram-matrix inner product on `Fin 2 → ℝ`
is the standard dot product `a 0 * b 0 + a 1 * b 1`. -/
theorem basisGramInner_colMatrix2Basis (a b : Fin 2 → ℝ) :
    basisGramInner colMatrix2Basis a b = a 0 * b 0 + a 1 * b 1 := by
  rw [basisGramInner_eq_euclidean_of_orthonormal colMatrix2Basis_orthonormal, Fin.sum_univ_two]

/-- With respect to `colMatrix2Basis`, the pulled-back Gram-matrix norm on `Fin 2 → ℝ` is the
standard Euclidean norm `Real.sqrt (a 0 ^ 2 + a 1 ^ 2)`. -/
theorem basisGramNorm_colMatrix2Basis (a : Fin 2 → ℝ) :
    basisGramNorm colMatrix2Basis a = Real.sqrt (a 0 ^ 2 + a 1 ^ 2) := by
  rw [basisGramNorm_def, basisGramInner_colMatrix2Basis, sq, sq]

/-- Under `colMatrix2Basis.equivFun`, the ellipse in `ColMatrix2` with foci `[0; 2]` and `[0; -2]`
and constant `10` maps onto the standard Euclidean ellipse
`{p : Fin 2 → ℝ | √(p 0 ^ 2 + (p 1 - 2) ^ 2) + √(p 0 ^ 2 + (p 1 + 2) ^ 2) = 10}`. -/
theorem image_generalizedLocus_colMatrix2_ellipse :
    colMatrix2Basis.equivFun ''
        generalizedLocus ![1, 1]
          ![ColMatrix2.ofEntries 0 2, ColMatrix2.ofEntries 0 (-2)] 10 =
      {p : Fin 2 → ℝ |
        Real.sqrt (p 0 ^ 2 + (p 1 - 2) ^ 2) + Real.sqrt (p 0 ^ 2 + (p 1 + 2) ^ 2) = 10} := by
  rw [image_generalizedLocus_equivFun]
  ext p
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul, basisGramNorm_colMatrix2Basis, Pi.sub_apply,
    colMatrix2Basis_equivFun_apply, ColMatrix2.toMat_ofEntries_zero,
    ColMatrix2.toMat_ofEntries_one, sub_zero, sub_neg_eq_add]

/-! ### Weighted `L²([a, b])` Inner Product Space on Real Polynomials -/

/-- Wrapper around `Polynomial.degreeLT ℝ (d + 1)` carrying the weighted `L²([a, b])` real inner
product `w * ∫ t in a..b, p(t) * q(t) dt` for `a < b` and `0 < w`. -/
@[ext]
structure PolyL2Space (d : ℕ) {a b w : ℝ} (hab : a < b) (hw : 0 < w) where
  /-- Underlying real polynomial of degree at most `d`. -/
  toPoly : Polynomial.degreeLT ℝ (d + 1)

section PolyL2

variable {d : ℕ} {a b w : ℝ} {hab : a < b} {hw : 0 < w}

/-- Additive commutative group structure on `PolyL2Space d hab hw`. -/
noncomputable instance : AddCommGroup (PolyL2Space d hab hw) where
  add p q := ⟨p.toPoly + q.toPoly⟩
  zero := ⟨0⟩
  neg p := ⟨-p.toPoly⟩
  sub p q := ⟨p.toPoly - q.toPoly⟩
  nsmul n p := ⟨n • p.toPoly⟩
  zsmul n p := ⟨n • p.toPoly⟩
  add_assoc p q r := PolyL2Space.ext (add_assoc p.toPoly q.toPoly r.toPoly)
  zero_add p := PolyL2Space.ext (zero_add p.toPoly)
  add_zero p := PolyL2Space.ext (add_zero p.toPoly)
  nsmul_zero p := PolyL2Space.ext (zero_nsmul p.toPoly)
  nsmul_succ n p := PolyL2Space.ext (succ_nsmul p.toPoly n)
  zsmul_zero' p := PolyL2Space.ext (zero_zsmul p.toPoly)
  zsmul_succ' n p := PolyL2Space.ext (by
    change ((n + 1 : ℕ) : ℤ) • p.toPoly = (n : ℤ) • p.toPoly + p.toPoly
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n p := PolyL2Space.ext (by
    change Int.negSucc n • p.toPoly = -(((n + 1 : ℕ) : ℤ) • p.toPoly)
    exact negSucc_zsmul p.toPoly n)
  neg_add_cancel p := PolyL2Space.ext (neg_add_cancel p.toPoly)
  sub_eq_add_neg p q := PolyL2Space.ext (sub_eq_add_neg p.toPoly q.toPoly)
  add_comm p q := PolyL2Space.ext (add_comm p.toPoly q.toPoly)

/-- Real vector space structure on `PolyL2Space d hab hw`. -/
noncomputable instance : Module ℝ (PolyL2Space d hab hw) where
  smul c p := ⟨c • p.toPoly⟩
  one_smul p := PolyL2Space.ext (one_smul ℝ p.toPoly)
  mul_smul c₁ c₂ p := PolyL2Space.ext (mul_smul c₁ c₂ p.toPoly)
  smul_zero c := PolyL2Space.ext (smul_zero c)
  smul_add c p q := PolyL2Space.ext (smul_add c p.toPoly q.toPoly)
  add_smul c₁ c₂ p := PolyL2Space.ext (add_smul c₁ c₂ p.toPoly)
  zero_smul p := PolyL2Space.ext (zero_smul ℝ p.toPoly)

@[simp]
theorem PolyL2Space.toPoly_zero : (0 : PolyL2Space d hab hw).toPoly = 0 := by
  rfl

@[simp]
theorem PolyL2Space.toPoly_add (p q : PolyL2Space d hab hw) :
    (p + q).toPoly = p.toPoly + q.toPoly := by
  rfl

@[simp]
theorem PolyL2Space.toPoly_neg (p : PolyL2Space d hab hw) :
    (-p).toPoly = -p.toPoly := by
  rfl

@[simp]
theorem PolyL2Space.toPoly_sub (p q : PolyL2Space d hab hw) :
    (p - q).toPoly = p.toPoly - q.toPoly := by
  rfl

@[simp]
theorem PolyL2Space.toPoly_smul (c : ℝ) (p : PolyL2Space d hab hw) :
    (c • p).toPoly = c • p.toPoly := by
  rfl

private lemma poly_eval_mul_intervalIntegrable (p q : ℝ[X]) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ p.eval t * q.eval t) MeasureTheory.volume a b :=
  ((p.continuous).mul (q.continuous)).intervalIntegrable a b

private lemma poly_eq_zero_of_integral_sq_eq_zero {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hint : ∫ t in a..b, p.eval t * p.eval t = 0) : p = 0 := by
  have hzero : ∀ t ∈ Set.Icc a b, p.eval t = 0 := by
    intro t ht
    by_contra hne
    have hpos : 0 < ∫ x in a..b, p.eval x * p.eval x :=
      intervalIntegral.integral_pos hab
        ((p.continuous).mul (p.continuous)).continuousOn
        (fun x _ ↦ mul_self_nonneg (p.eval x))
        ⟨t, ht, mul_self_pos.mpr hne⟩
    linarith
  refine Polynomial.eq_zero_of_infinite_isRoot p ?_
  exact (Set.Icc_infinite hab).mono fun t ht ↦ hzero t ht

/-- Weighted `L²([a, b])` inner-product core on `PolyL2Space d hab hw`. -/
noncomputable instance instPolyL2SpaceCore : InnerProductSpace.Core ℝ (PolyL2Space d hab hw) where
  inner p q := w * ∫ t in a..b, p.toPoly.1.eval t * q.toPoly.1.eval t
  conj_inner_symm p q := by
    simp only [conj_trivial]
    congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
  re_inner_nonneg p := by
    simp only [RCLike.re_to_real]
    refine mul_nonneg hw.le ?_
    exact intervalIntegral.integral_nonneg hab.le fun t _ ↦ mul_self_nonneg _
  definite p h := by
    have hint : ∫ t in a..b, p.toPoly.1.eval t * p.toPoly.1.eval t = 0 :=
      (mul_eq_zero.mp h).resolve_left hw.ne'
    apply PolyL2Space.ext
    apply Subtype.ext
    exact poly_eq_zero_of_integral_sq_eq_zero hab hint
  add_left p q r := by
    have hfun : (fun t ↦ (p.toPoly.1 + q.toPoly.1).eval t * r.toPoly.1.eval t) =
        fun t ↦ p.toPoly.1.eval t * r.toPoly.1.eval t + q.toPoly.1.eval t * r.toPoly.1.eval t := by
      funext t
      simp [Polynomial.eval_add, add_mul]
    change w * ∫ t in a..b, (p.toPoly.1 + q.toPoly.1).eval t * r.toPoly.1.eval t =
      w * (∫ t in a..b, p.toPoly.1.eval t * r.toPoly.1.eval t) +
        w * (∫ t in a..b, q.toPoly.1.eval t * r.toPoly.1.eval t)
    rw [hfun, intervalIntegral.integral_add (poly_eval_mul_intervalIntegrable _ _ a b)
      (poly_eval_mul_intervalIntegrable _ _ a b), mul_add]
  smul_left p q c := by
    simp only [conj_trivial]
    have hfun : (fun t ↦ (c • p.toPoly.1).eval t * q.toPoly.1.eval t) =
        fun t ↦ c * (p.toPoly.1.eval t * q.toPoly.1.eval t) := by
      funext t
      simp [Polynomial.eval_smul, mul_assoc]
    change w * ∫ t in a..b, (c • p.toPoly.1).eval t * q.toPoly.1.eval t =
      c * (w * ∫ t in a..b, p.toPoly.1.eval t * q.toPoly.1.eval t)
    rw [hfun, intervalIntegral.integral_const_mul]
    ring

/-- Normed additive commutative group structure on `PolyL2Space d hab hw` induced by its weighted
`L²([a, b])` inner product. -/
noncomputable instance : NormedAddCommGroup (PolyL2Space d hab hw) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

/-- Real inner product space structure on `PolyL2Space d hab hw` with inner product
`⟪p, q⟫_ℝ = w * ∫ t in a..b, p(t) * q(t) dt`. -/
noncomputable instance : InnerProductSpace ℝ (PolyL2Space d hab hw) :=
  InnerProductSpace.ofCore instPolyL2SpaceCore.toCore

/-- Explicit integral formula for the inner product on `PolyL2Space d hab hw`. -/
theorem inner_polyL2Space_eq (p q : PolyL2Space d hab hw) :
    ⟪p, q⟫_ℝ = w * ∫ t in a..b, p.toPoly.1.eval t * q.toPoly.1.eval t := by
  rfl

/-- Linear equivalence identifying `PolyL2Space d hab hw` with coefficient tuples
`Fin (d + 1) → ℝ`. -/
noncomputable def polyL2EquivFun (d : ℕ) (hab : a < b) (hw : 0 < w) :
    PolyL2Space d hab hw ≃ₗ[ℝ] (Fin (d + 1) → ℝ) where
  toFun p := Polynomial.degreeLTEquiv ℝ (d + 1) p.toPoly
  invFun f := ⟨(Polynomial.degreeLTEquiv ℝ (d + 1)).symm f⟩
  map_add' p q := map_add (Polynomial.degreeLTEquiv ℝ (d + 1)) p.toPoly q.toPoly
  map_smul' c p := map_smul (Polynomial.degreeLTEquiv ℝ (d + 1)) c p.toPoly
  left_inv p := by
    apply PolyL2Space.ext
    exact (Polynomial.degreeLTEquiv ℝ (d + 1)).symm_apply_apply p.toPoly
  right_inv f := (Polynomial.degreeLTEquiv ℝ (d + 1)).apply_symm_apply f

@[simp]
theorem polyL2EquivFun_apply (d : ℕ) (hab : a < b) (hw : 0 < w)
    (p : PolyL2Space d hab hw) (i : Fin (d + 1)) :
    polyL2EquivFun d hab hw p i = p.toPoly.1.coeff i.val := by
  simp [polyL2EquivFun, Polynomial.degreeLTEquiv]

@[simp]
theorem polyL2EquivFun_symm_apply (d : ℕ) (hab : a < b) (hw : 0 < w)
    (f : Fin (d + 1) → ℝ) :
    (polyL2EquivFun d hab hw).symm f = ⟨(Polynomial.degreeLTEquiv ℝ (d + 1)).symm f⟩ := by
  rfl

/-- Standard ordered monomial basis `{1, X, …, X ^ d}` of `PolyL2Space d hab hw`. -/
noncomputable def polyL2MonomialBasis (d : ℕ) (hab : a < b) (hw : 0 < w) :
    Module.Basis (Fin (d + 1)) ℝ (PolyL2Space d hab hw) :=
  Module.Basis.ofEquivFun (polyL2EquivFun d hab hw)

/-- Definitional unfolding of `polyL2MonomialBasis`. -/
theorem polyL2MonomialBasis_def (d : ℕ) (hab : a < b) (hw : 0 < w) :
    polyL2MonomialBasis d hab hw = Module.Basis.ofEquivFun (polyL2EquivFun d hab hw) := by
  rfl

/-- Underlying polynomial of the `i`-th monomial basis element `polyL2MonomialBasis d hab hw i` is
`X ^ i.val`. -/
@[simp]
theorem polyL2MonomialBasis_toPoly (i : Fin (d + 1)) :
    (polyL2MonomialBasis d hab hw i).toPoly.1 = (Polynomial.X : ℝ[X]) ^ i.val := by
  classical
  rw [polyL2MonomialBasis_def, Module.Basis.coe_ofEquivFun]
  change ((Polynomial.degreeLTEquiv ℝ (d + 1)).symm (Pi.single i 1) : ℝ[X]) =
    (Polynomial.X : ℝ[X]) ^ i.val
  simp only [Polynomial.degreeLTEquiv, LinearEquiv.coe_symm_mk]
  rw [Finset.sum_eq_single i]
  · simp [Polynomial.monomial_one_right_eq_X_pow]
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Coordinate extraction with respect to `polyL2MonomialBasis` returns the `i`-th polynomial
coefficient. -/
@[simp]
theorem polyL2MonomialBasis_equivFun_apply (p : PolyL2Space d hab hw) (i : Fin (d + 1)) :
    (polyL2MonomialBasis d hab hw).equivFun p i = p.toPoly.1.coeff i.val := by
  simp [polyL2MonomialBasis_def]

/-- Exact weighted `L²([a, b])` inner product of monomial basis elements `X ^ i` and `X ^ j`:
`⟪X ^ i, X ^ j⟫_ℝ = w * ((b ^ (i + j + 1) - a ^ (i + j + 1)) / (i + j + 1))`. -/
theorem inner_polyL2MonomialBasis (i j : Fin (d + 1)) :
    ⟪polyL2MonomialBasis d hab hw i, polyL2MonomialBasis d hab hw j⟫_ℝ =
      w * ((b ^ (i.val + j.val + 1) - a ^ (i.val + j.val + 1)) / (i.val + j.val + 1 : ℝ)) := by
  rw [inner_polyL2Space_eq, polyL2MonomialBasis_toPoly, polyL2MonomialBasis_toPoly]
  have hfun : (fun t : ℝ ↦ ((Polynomial.X : ℝ[X]) ^ i.val).eval t *
      ((Polynomial.X : ℝ[X]) ^ j.val).eval t) = fun t : ℝ ↦ t ^ (i.val + j.val) := by
    funext t
    simp [pow_add]
  rw [hfun, integral_pow]
  norm_cast

end PolyL2

/-! ### Polynomial Space `P_1(ℝ)` on `[0, 1]` with `∫_0^1` -/

/-- Standard ordered monomial basis `{1, X}` of `P_1(ℝ)` with inner product `∫_0^1 f(t) g(t) dt`. -/
noncomputable def poly1UnitBasis :
    Module.Basis (Fin 2) ℝ (PolyL2Space 1 (zero_lt_one (α := ℝ)) (zero_lt_one (α := ℝ))) :=
  polyL2MonomialBasis 1 (zero_lt_one (α := ℝ)) (zero_lt_one (α := ℝ))

/-- Definitional unfolding of `poly1UnitBasis`. -/
theorem poly1UnitBasis_def :
    poly1UnitBasis = polyL2MonomialBasis 1 (zero_lt_one (α := ℝ)) (zero_lt_one (α := ℝ)) := by
  rfl

/-- Pull-back Gram-matrix inner product on `Fin 2 → ℝ` for `P_1(ℝ)` with `∫_0^1`:
`(6 p₀ q₀ + 3 p₀ q₁ + 3 p₁ q₀ + 2 p₁ q₁) / 6`. -/
theorem basisGramInner_poly1Unit (p q : Fin 2 → ℝ) :
    basisGramInner poly1UnitBasis p q =
      (6 * p 0 * q 0 + 3 * p 0 * q 1 + 3 * p 1 * q 0 + 2 * p 1 * q 1) / 6 := by
  rw [basisGramInner_def, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, poly1UnitBasis_def, inner_polyL2MonomialBasis, Fin.val_zero,
    Fin.val_one]
  norm_num
  ring

/-- Pull-back Gram-matrix norm on `Fin 2 → ℝ` for `P_1(ℝ)` with `∫_0^1`:
`Real.sqrt ((6 p₀ ^ 2 + 6 p₀ p₁ + 2 p₁ ^ 2) / 6)`. -/
theorem basisGramNorm_poly1Unit (p : Fin 2 → ℝ) :
    basisGramNorm poly1UnitBasis p =
      Real.sqrt ((6 * p 0 ^ 2 + 6 * p 0 * p 1 + 2 * p 1 ^ 2) / 6) := by
  rw [basisGramNorm_def, basisGramInner_poly1Unit]
  congr 1
  ring

private lemma poly1UnitBasis_equivFun_zero :
    poly1UnitBasis.equivFun (poly1UnitBasis 0) = ![1, 0] := by
  ext i
  fin_cases i <;> simp

private lemma poly1UnitBasis_equivFun_one :
    poly1UnitBasis.equivFun (poly1UnitBasis 1) = ![0, 1] := by
  ext i
  fin_cases i <;> simp

/-- Coordinate image of the ellipse in `P_1(ℝ)` (with `∫_0^1`) having foci `2X` and `-2X` and
level `10`. -/
theorem image_generalizedLocus_poly1Unit_ellipse :
    poly1UnitBasis.equivFun ''
        generalizedLocus ![1, 1]
          ![(2 : ℝ) • poly1UnitBasis 1, (-2 : ℝ) • poly1UnitBasis 1] 10 =
      {p : Fin 2 → ℝ |
        Real.sqrt ((6 * p 0 ^ 2 + 6 * p 0 * (p 1 - 2) + 2 * (p 1 - 2) ^ 2) / 6) +
          Real.sqrt ((6 * p 0 ^ 2 + 6 * p 0 * (p 1 + 2) + 2 * (p 1 + 2) ^ 2) / 6) = 10} := by
  rw [image_generalizedLocus_equivFun]
  ext p
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul, basisGramNorm_poly1Unit, Pi.sub_apply, map_smul,
    poly1UnitBasis_equivFun_one, Pi.smul_apply, smul_eq_mul, mul_zero, mul_one, sub_zero,
    sub_neg_eq_add]

/-- Coordinate image of the perpendicular bisector in `P_1(ℝ)` (with `∫_0^1`) of the polynomials
`-1 + 3X` and `1 - 2X`. -/
theorem image_generalizedLocus_poly1Unit_perpBisector :
    poly1UnitBasis.equivFun ''
        generalizedLocus ![1, -1]
          ![(-1 : ℝ) • poly1UnitBasis 0 + (3 : ℝ) • poly1UnitBasis 1,
            (1 : ℝ) • poly1UnitBasis 0 + (-2 : ℝ) • poly1UnitBasis 1] 0 =
      {p : Fin 2 → ℝ |
        Real.sqrt ((6 * (p 0 + 1) ^ 2 + 6 * (p 0 + 1) * (p 1 - 3) + 2 * (p 1 - 3) ^ 2) / 6) -
          Real.sqrt ((6 * (p 0 - 1) ^ 2 + 6 * (p 0 - 1) * (p 1 + 2) + 2 * (p 1 + 2) ^ 2) / 6) =
            0} := by
  rw [image_generalizedLocus_equivFun]
  ext p
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul, neg_mul, ← sub_eq_add_neg, basisGramNorm_poly1Unit,
    Pi.sub_apply, map_add, map_smul, poly1UnitBasis_equivFun_zero, poly1UnitBasis_equivFun_one,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add, zero_sub,
    sub_neg_eq_add]

/-- Coordinate image of the hyperbola in `P_1(ℝ)` (with `∫_0^1`) having foci `2X` and `-2X` and
level `1`. -/
theorem image_generalizedLocus_poly1Unit_hyperbola :
    poly1UnitBasis.equivFun ''
        generalizedLocus ![1, -1]
          ![(2 : ℝ) • poly1UnitBasis 1, (-2 : ℝ) • poly1UnitBasis 1] 1 =
      {p : Fin 2 → ℝ |
        Real.sqrt ((6 * p 0 ^ 2 + 6 * p 0 * (p 1 - 2) + 2 * (p 1 - 2) ^ 2) / 6) -
          Real.sqrt ((6 * p 0 ^ 2 + 6 * p 0 * (p 1 + 2) + 2 * (p 1 + 2) ^ 2) / 6) = 1} := by
  rw [image_generalizedLocus_equivFun]
  ext p
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul, neg_mul, ← sub_eq_add_neg, basisGramNorm_poly1Unit,
    Pi.sub_apply, map_smul, poly1UnitBasis_equivFun_one, Pi.smul_apply, smul_eq_mul, mul_zero,
    mul_one, sub_zero, sub_neg_eq_add]

/-- Non-equivalence of the `L²([0, 1])` geometry on `P_1(ℝ)` and the Euclidean geometry on `ℝ²`:
the coordinate image of the perpendicular bisector of `-1 + 3X` and `1 - 2X` in `P_1(ℝ)` does not
equal the Euclidean perpendicular bisector of `(-1, 3)` and `(1, -2)`. -/
theorem poly1Unit_perpBisector_ne_euclidean :
    poly1UnitBasis.equivFun ''
        generalizedLocus ![1, -1]
          ![(-1 : ℝ) • poly1UnitBasis 0 + (3 : ℝ) • poly1UnitBasis 1,
            (1 : ℝ) • poly1UnitBasis 0 + (-2 : ℝ) • poly1UnitBasis 1] 0 ≠
      {p : Fin 2 → ℝ |
        WithLp.toLp 2 p ∈
          generalizedLocus ![1, -1]
            ![(!₂[(-1 : ℝ), 3] : EuclideanSpace ℝ (Fin 2)), !₂[(1 : ℝ), -2]] 0} := by
  rw [image_generalizedLocus_poly1Unit_perpBisector]
  intro heq
  have hmem : ![(5 / 2 : ℝ), 3 / 2] ∈
      {p : Fin 2 → ℝ |
        WithLp.toLp 2 p ∈
          generalizedLocus ![1, -1]
            ![(!₂[(-1 : ℝ), 3] : EuclideanSpace ℝ (Fin 2)), !₂[(1 : ℝ), -2]] 0} := by
    simp only [Set.mem_ofPred_eq, mem_generalizedLocus_perpBisector_iff,
      euclideanSpace_fin2_norm_sub]
    norm_num
  rw [← heq] at hmem
  simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hmem
  have hsq : Real.sqrt (31 / 4 : ℝ) = Real.sqrt (139 / 12 : ℝ) := by
    have hnorm : Real.sqrt ((6 * (5 / 2 + 1) ^ 2 + 6 * (5 / 2 + 1) * (3 / 2 - 3) +
        2 * (3 / 2 - 3) ^ 2) / 6) -
        Real.sqrt ((6 * (5 / 2 - 1) ^ 2 + 6 * (5 / 2 - 1) * (3 / 2 + 2) +
          2 * (3 / 2 + 2) ^ 2) / 6) =
        Real.sqrt (31 / 4) - Real.sqrt (139 / 12) := by
      congr 1 <;> congr 1 <;> norm_num
    linarith
  have hval : (31 / 4 : ℝ) = 139 / 12 := by
    have h := congrArg (fun t ↦ t ^ 2) hsq
    rwa [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at h
  norm_num at hval

/-! ### Polynomial Space `P_1(ℝ)` on `[0, 2π]` with `(1 / (2π)) ∫_0^{2π}` -/

/-- Standard ordered monomial basis `{1, X}` of `P_1(ℝ)` with inner product
`(1 / (2π)) ∫_0^{2π} f(t) g(t) dt`. -/
noncomputable def poly1TwoPiBasis :
    Module.Basis (Fin 2) ℝ
      (PolyL2Space 1 Real.two_pi_pos (inv_pos.mpr Real.two_pi_pos)) :=
  polyL2MonomialBasis 1 Real.two_pi_pos (inv_pos.mpr Real.two_pi_pos)

/-- Definitional unfolding of `poly1TwoPiBasis`. -/
theorem poly1TwoPiBasis_def :
    poly1TwoPiBasis = polyL2MonomialBasis 1 Real.two_pi_pos (inv_pos.mpr Real.two_pi_pos) := by
  rfl

/-- Pull-back Gram-matrix inner product on `Fin 2 → ℝ` for `P_1(ℝ)` with `(1 / (2π)) ∫_0^{2π}`:
`(8 / 3 * π ^ 3 * p₁ q₁ + 2 * π ^ 2 * p₁ q₀ + 2 * π ^ 2 * q₁ p₀ + 2 * π * p₀ q₀) / (2 * π)`. -/
theorem basisGramInner_poly1TwoPi (p q : Fin 2 → ℝ) :
    basisGramInner poly1TwoPiBasis p q =
      (8 / 3 * Real.pi ^ 3 * p 1 * q 1 + 2 * Real.pi ^ 2 * p 1 * q 0 +
        2 * Real.pi ^ 2 * q 1 * p 0 + 2 * Real.pi * p 0 * q 0) / (2 * Real.pi) := by
  rw [basisGramInner_def, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, poly1TwoPiBasis_def, inner_polyL2MonomialBasis, Fin.val_zero,
    Fin.val_one]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Simplified form of `basisGramInner_poly1TwoPi` after cancelling `2 * π`:
`p₀ q₀ + π * (p₀ q₁ + p₁ q₀) + 4 / 3 * π ^ 2 * p₁ q₁`. -/
theorem basisGramInner_poly1TwoPi_eq (p q : Fin 2 → ℝ) :
    basisGramInner poly1TwoPiBasis p q =
      p 0 * q 0 + Real.pi * (p 0 * q 1 + p 1 * q 0) + 4 / 3 * Real.pi ^ 2 * p 1 * q 1 := by
  rw [basisGramInner_poly1TwoPi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Pull-back Gram-matrix norm on `Fin 2 → ℝ` for `P_1(ℝ)` with `(1 / (2π)) ∫_0^{2π}`:
`Real.sqrt ((8 / 3 * π ^ 3 * p₁ ^ 2 + 4 * π ^ 2 * p₁ p₀ + 2 * π * p₀ ^ 2) / (2 * π))`. -/
theorem basisGramNorm_poly1TwoPi (p : Fin 2 → ℝ) :
    basisGramNorm poly1TwoPiBasis p =
      Real.sqrt ((8 / 3 * Real.pi ^ 3 * p 1 ^ 2 + 4 * Real.pi ^ 2 * p 1 * p 0 +
        2 * Real.pi * p 0 ^ 2) / (2 * Real.pi)) := by
  rw [basisGramNorm_def, basisGramInner_poly1TwoPi]
  congr 1
  ring

/-! ### Polynomial Space `P_2(ℝ)` on `[0, 1]` and Translation-Bound Example -/

/-- Standard ordered monomial basis `{1, X, X²}` of `P_2(ℝ)` with inner product
`∫_0^1 f(t) g(t) dt`. -/
noncomputable def poly2UnitBasis :
    Module.Basis (Fin 3) ℝ (PolyL2Space 2 (zero_lt_one (α := ℝ)) (zero_lt_one (α := ℝ))) :=
  polyL2MonomialBasis 2 (zero_lt_one (α := ℝ)) (zero_lt_one (α := ℝ))

/-- Definitional unfolding of `poly2UnitBasis`. -/
theorem poly2UnitBasis_def :
    poly2UnitBasis = polyL2MonomialBasis 2 (zero_lt_one (α := ℝ)) (zero_lt_one (α := ℝ)) := by
  rfl

private lemma inner_poly2Unit_coords (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪a₀ • poly2UnitBasis 0 + a₁ • poly2UnitBasis 1 + a₂ • poly2UnitBasis 2,
      b₀ • poly2UnitBasis 0 + b₁ • poly2UnitBasis 1 + b₂ • poly2UnitBasis 2⟫_ℝ =
      a₀ * b₀ + (a₀ * b₁ + a₁ * b₀) / 2 + (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) / 3 +
        (a₁ * b₂ + a₂ * b₁) / 4 + a₂ * b₂ / 5 := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    poly2UnitBasis_def, inner_polyL2MonomialBasis, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

/-- The worked-example locus polynomial `z = (√65 / 12 - 13 / 6) + 3 X` in `P_2(ℝ)` on `[0, 1]`. -/
noncomputable def poly2UnitPoint :
    PolyL2Space 2 (zero_lt_one (α := ℝ)) (zero_lt_one (α := ℝ)) :=
  (Real.sqrt 65 / 12 - 13 / 6) • poly2UnitBasis 0 + (3 : ℝ) • poly2UnitBasis 1

/-- Definitional unfolding of `poly2UnitPoint`. -/
theorem poly2UnitPoint_def :
    poly2UnitPoint =
      (Real.sqrt 65 / 12 - 13 / 6) • poly2UnitBasis 0 + (3 : ℝ) • poly2UnitBasis 1 := by
  rfl

/-- The translation polynomial `y = X²` in `P_2(ℝ)` on `[0, 1]`. -/
noncomputable def poly2UnitShift :
    PolyL2Space 2 (zero_lt_one (α := ℝ)) (zero_lt_one (α := ℝ)) :=
  poly2UnitBasis 2

/-- Definitional unfolding of `poly2UnitShift`. -/
theorem poly2UnitShift_def : poly2UnitShift = poly2UnitBasis 2 := by
  rfl

/-- The two focal polynomials `![-X, X]` in `P_2(ℝ)` on `[0, 1]`. -/
noncomputable def poly2UnitFoci :
    Fin 2 → PolyL2Space 2 (zero_lt_one (α := ℝ)) (zero_lt_one (α := ℝ)) :=
  ![-poly2UnitBasis 1, poly2UnitBasis 1]

/-- Definitional unfolding of `poly2UnitFoci`. -/
theorem poly2UnitFoci_def : poly2UnitFoci = ![-poly2UnitBasis 1, poly2UnitBasis 1] := by
  rfl

private lemma sqrt65_gt_eight : (8 : ℝ) < Real.sqrt 65 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt65_lt_81_div_10 : Real.sqrt 65 < 81 / 10 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 81 / 10)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma poly2UnitPoint_sub_focus0_eq :
    poly2UnitPoint - poly2UnitFoci 0 =
      (Real.sqrt 65 / 12 - 13 / 6) • poly2UnitBasis 0 + (4 : ℝ) • poly2UnitBasis 1 +
        (0 : ℝ) • poly2UnitBasis 2 := by
  rw [poly2UnitPoint_def, poly2UnitFoci_def]
  simp only [Matrix.cons_val_zero, sub_neg_eq_add, zero_smul, add_zero]
  module

private lemma poly2UnitPoint_sub_focus1_eq :
    poly2UnitPoint - poly2UnitFoci 1 =
      (Real.sqrt 65 / 12 - 13 / 6) • poly2UnitBasis 0 + (2 : ℝ) • poly2UnitBasis 1 +
        (0 : ℝ) • poly2UnitBasis 2 := by
  rw [poly2UnitPoint_def, poly2UnitFoci_def]
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_smul, add_zero]
  module

private lemma poly2UnitShift_eq :
    poly2UnitShift =
      (0 : ℝ) • poly2UnitBasis 0 + (0 : ℝ) • poly2UnitBasis 1 + (1 : ℝ) • poly2UnitBasis 2 := by
  rw [poly2UnitShift_def]
  simp

private lemma norm_poly2UnitPoint_sub_focus0 :
    ‖poly2UnitPoint - poly2UnitFoci 0‖ = (2 * Real.sqrt 65 - 1) / 12 := by
  have hsq : ‖poly2UnitPoint - poly2UnitFoci 0‖ ^ 2 = ((2 * Real.sqrt 65 - 1) / 12) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, poly2UnitPoint_sub_focus0_eq, inner_poly2Unit_coords]
    have h65 : Real.sqrt 65 ^ 2 = 65 := Real.sq_sqrt (by norm_num)
    nlinarith [h65]
  have hpos : 0 ≤ (2 * Real.sqrt 65 - 1) / 12 := by linarith [sqrt65_gt_eight]
  nlinarith [norm_nonneg (poly2UnitPoint - poly2UnitFoci 0), hpos, hsq]

private lemma norm_poly2UnitPoint_sub_focus1 :
    ‖poly2UnitPoint - poly2UnitFoci 1‖ = (2 * Real.sqrt 65 - 7) / 12 := by
  have hsq : ‖poly2UnitPoint - poly2UnitFoci 1‖ ^ 2 = ((2 * Real.sqrt 65 - 7) / 12) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, poly2UnitPoint_sub_focus1_eq, inner_poly2Unit_coords]
    have h65 : Real.sqrt 65 ^ 2 = 65 := Real.sq_sqrt (by norm_num)
    nlinarith [h65]
  have hpos : 0 ≤ (2 * Real.sqrt 65 - 7) / 12 := by linarith [sqrt65_gt_eight]
  nlinarith [norm_nonneg (poly2UnitPoint - poly2UnitFoci 1), hpos, hsq]

private lemma norm_sq_poly2UnitShift : ‖poly2UnitShift‖ ^ 2 = 1 / 5 := by
  rw [← real_inner_self_eq_norm_sq, poly2UnitShift_eq, inner_poly2Unit_coords]
  norm_num

private lemma inner_poly2UnitPoint_sub_focus0_shift :
    ⟪poly2UnitPoint - poly2UnitFoci 0, poly2UnitShift⟫_ℝ = (Real.sqrt 65 + 10) / 36 := by
  rw [poly2UnitPoint_sub_focus0_eq, poly2UnitShift_eq, inner_poly2Unit_coords]
  ring

private lemma inner_poly2UnitPoint_sub_focus1_shift :
    ⟪poly2UnitPoint - poly2UnitFoci 1, poly2UnitShift⟫_ℝ = (Real.sqrt 65 - 8) / 36 := by
  rw [poly2UnitPoint_sub_focus1_eq, poly2UnitShift_eq, inner_poly2Unit_coords]
  ring

/-- The polynomial `z = 3X + √65 / 12 - 13 / 6` belongs to the hyperbola locus
`generalizedLocus ![1, -1] ![-X, X] (1 / 2)` in `P_2(ℝ)` on `[0, 1]`. -/
theorem poly2UnitPoint_mem_generalizedLocus :
    poly2UnitPoint ∈ generalizedLocus ![1, -1] poly2UnitFoci (1 / 2) := by
  rw [show (1 / 2 : ℝ) = 2 * (1 / 4) by norm_num, poly2UnitFoci_def,
    mem_generalizedLocus_hyperbola_iff]
  have h0 : ‖poly2UnitPoint - (-poly2UnitBasis 1)‖ = (2 * Real.sqrt 65 - 1) / 12 := by
    simpa [poly2UnitFoci_def] using norm_poly2UnitPoint_sub_focus0
  have h1 : ‖poly2UnitPoint - poly2UnitBasis 1‖ = (2 * Real.sqrt 65 - 7) / 12 := by
    simpa [poly2UnitFoci_def] using norm_poly2UnitPoint_sub_focus1
  rw [h0, h1]
  ring

/-- The polynomial `z = 3X + √65 / 12 - 13 / 6` is distinct from both focal polynomials `-X` and
`X`. -/
theorem poly2UnitPoint_ne_foci : ∀ i : Fin 2, poly2UnitPoint ≠ poly2UnitFoci i := by
  intro i hi
  have hzero : ‖poly2UnitPoint - poly2UnitFoci i‖ = 0 := by simp [hi]
  fin_cases i
  · change ‖poly2UnitPoint - poly2UnitFoci 0‖ = 0 at hzero
    rw [norm_poly2UnitPoint_sub_focus0] at hzero
    linarith [sqrt65_gt_eight]
  · change ‖poly2UnitPoint - poly2UnitFoci 1‖ = 0 at hzero
    rw [norm_poly2UnitPoint_sub_focus1] at hzero
    linarith [sqrt65_gt_eight]

/-- For `z = 3X + √65 / 12 - 13 / 6` and `y = X²` in `P_2(ℝ)` on `[0, 1]`, the strict projection
criterion for translating a locus point by `y` holds. -/
theorem poly2UnitPoint_translation_cond_lt :
    (1 / 2 : ℝ) + (∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i) * ‖poly2UnitShift‖ -
        posWeightSum ![1, -1] (fun j ↦ normAddLower (poly2UnitPoint - poly2UnitFoci j)
          poly2UnitShift) -
        negWeightSum ![1, -1] (fun k ↦ normAddUpper (poly2UnitPoint - poly2UnitFoci k)
          poly2UnitShift) < 0 := by
  have hsum : (∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i) = 0 := by
    simp [Fin.sum_univ_two]
  have hpos :
      posWeightSum ![1, -1] (fun j ↦ normAddLower (poly2UnitPoint - poly2UnitFoci j)
        poly2UnitShift) =
        normAddLower (poly2UnitPoint - poly2UnitFoci 0) poly2UnitShift := by
    rw [posWeightSum_def, Fin.sum_univ_two]
    norm_num
  have hneg :
      negWeightSum ![1, -1] (fun k ↦ normAddUpper (poly2UnitPoint - poly2UnitFoci k)
        poly2UnitShift) =
        -normAddUpper (poly2UnitPoint - poly2UnitFoci 1) poly2UnitShift := by
    rw [negWeightSum_def, Fin.sum_univ_two]
    norm_num
  rw [hsum, zero_mul, add_zero, hpos, hneg, sub_neg_eq_add]
  have hs_lo : (8 : ℝ) < Real.sqrt 65 := sqrt65_gt_eight
  have hs_hi : Real.sqrt 65 < 81 / 10 := sqrt65_lt_81_div_10
  have hn0_eq := norm_poly2UnitPoint_sub_focus0
  have hn1_eq := norm_poly2UnitPoint_sub_focus1
  have hip0 := inner_poly2UnitPoint_sub_focus0_shift
  have hip1 := inner_poly2UnitPoint_sub_focus1_shift
  have hny := norm_sq_poly2UnitShift
  have hn0_pos : 0 < ‖poly2UnitPoint - poly2UnitFoci 0‖ := by linarith
  have hn1_pos : 0 < ‖poly2UnitPoint - poly2UnitFoci 1‖ := by linarith
  have hlow_gt :
      (16 / 10 : ℝ) < normAddLower (poly2UnitPoint - poly2UnitFoci 0) poly2UnitShift := by
    rw [normAddLower_def, lt_div_iff₀ hn0_pos, hn0_eq, hip0]
    have h65 : Real.sqrt 65 ^ 2 = 65 := Real.sq_sqrt (by norm_num)
    nlinarith [h65, hs_lo, hs_hi]
  have hupp_lt : normAddUpper (poly2UnitPoint - poly2UnitFoci 1) poly2UnitShift < 9 / 10 := by
    rw [normAddUpper_def]
    refine Real.sqrt_lt' (by norm_num) |>.mpr ?_
    rw [hny]
    have hnum_nonneg : 0 ≤ ‖poly2UnitPoint - poly2UnitFoci 1‖ ^ 2 +
        ⟪poly2UnitPoint - poly2UnitFoci 1, poly2UnitShift⟫_ℝ := by
      rw [hn1_eq, hip1]
      nlinarith [hs_lo]
    have hratio : (‖poly2UnitPoint - poly2UnitFoci 1‖ ^ 2 +
        ⟪poly2UnitPoint - poly2UnitFoci 1, poly2UnitShift⟫_ℝ) /
          ‖poly2UnitPoint - poly2UnitFoci 1‖ < 78 / 100 := by
      rw [div_lt_iff₀ hn1_pos, hn1_eq, hip1]
      have h65 : Real.sqrt 65 ^ 2 = 65 := Real.sq_sqrt (by norm_num)
      nlinarith [h65, hs_lo, hs_hi]
    have hsq_lt :
        (‖poly2UnitPoint - poly2UnitFoci 1‖ ^ 2 +
          ⟪poly2UnitPoint - poly2UnitFoci 1, poly2UnitShift⟫_ℝ) ^ 2 /
            ‖poly2UnitPoint - poly2UnitFoci 1‖ ^ 2 < (78 / 100 : ℝ) ^ 2 := by
      rw [← div_pow]
      exact pow_lt_pow_left₀ hratio (div_nonneg hnum_nonneg hn1_pos.le) (by norm_num)
    linarith
  linarith

/-- Applying the translation lower bound to `z = 3X + √65 / 12 - 13 / 6` and `y = X²` in `P_2(ℝ)`
on `[0, 1]` yields `focalNormSum ![1, -1] ![-X, X] (z + X²) ≥ 1 / 2`. -/
theorem poly2UnitPoint_add_shift_ge :
    (1 / 2 : ℝ) ≤ focalNormSum ![1, -1] poly2UnitFoci (poly2UnitPoint + poly2UnitShift) := by
  have hge := focalNormSum_add_ge_add_of_lt poly2UnitPoint_ne_foci poly2UnitShift
    poly2UnitPoint_translation_cond_lt
  have hzero : linearWeight (![1, -1] : Fin 2 → ℝ) (fun _ ↦ ‖poly2UnitShift‖) = 0 := by
    rw [linearWeight_const, Fin.sum_univ_two]
    norm_num
  rwa [hzero, add_zero] at hge

end

end Papers.arxiv_2402_17884
