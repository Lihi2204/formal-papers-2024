module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Shestakov, Zerui Zhang, "An Anick type
   wild automorphism of free Poisson algebras", arXiv:2407.04919,
   https://arxiv.org/abs/2407.04919. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Elementary `2 × 2` Matrices and Cohn's Non-Elementary Matrix

This module states the elementary `2 × 2` matrix predicate `IsElemMatrix2` directly in terms of
the canonical subgroup `TauCeti.elementarySubgroup (Fin 2) A` in `GL₂(A)` over an associative
unital ring `A`, records its closure under diagonal conjugation (`TauCeti.diagGL`) and ring
homomorphisms, and proves Cohn's theorem (`Lemma 4.1` of the source paper) that the matrix
`[[1 + x y, y ^ 2], [-x ^ 2, 1 - x y]]` and its transpose over `k[x, y]` (`k` a field) do not
belong to `E₂(k[x, y])`.

All declarations are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_04919

open scoped Matrix

section Matrix2

/-- Explicit constructor for a `2 × 2` matrix over a type `A`. -/
@[expose] def mat2 {A : Type*} (a b c d : A) : Matrix (Fin 2) (Fin 2) A :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a else b)
    else (if j = 0 then c else d)

@[simp]
theorem mat2_00 {A : Type*} (a b c d : A) : mat2 a b c d 0 0 = a := rfl

@[simp]
theorem mat2_01 {A : Type*} (a b c d : A) : mat2 a b c d 0 1 = b := rfl

@[simp]
theorem mat2_10 {A : Type*} (a b c d : A) : mat2 a b c d 1 0 = c := rfl

@[simp]
theorem mat2_11 {A : Type*} (a b c d : A) : mat2 a b c d 1 1 = d := rfl

@[simp]
theorem mat2_transpose {A : Type*} (a b c d : A) :
    (mat2 a b c d)ᵀ = mat2 a c b d := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

variable {A B : Type*} [Ring A] [Ring B]

@[simp]
theorem mat2_one : mat2 (1 : A) 0 0 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem mat2_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : A) :
    mat2 a₁ b₁ c₁ d₁ * mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem mat2_map (f : A →+* B) (a b c d : A) :
    (mat2 a b c d).map f = mat2 (f a) (f b) (f c) (f d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem coe_transvectionUnit_zero_one {hij : (0 : Fin 2) ≠ 1} (a : A) :
    (TauCeti.transvectionUnit hij a : Matrix (Fin 2) (Fin 2) A) = mat2 1 a 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TauCeti.coe_transvectionUnit_eq_one_add_single]

theorem coe_transvectionUnit_one_zero {hij : (1 : Fin 2) ≠ 0} (a : A) :
    (TauCeti.transvectionUnit hij a : Matrix (Fin 2) (Fin 2) A) = mat2 1 0 a 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TauCeti.coe_transvectionUnit_eq_one_add_single]

/-- Predicate asserting that a `2 × 2` matrix over `A` is the underlying matrix of an element
of `TauCeti.elementarySubgroup (Fin 2) A`. -/
@[expose] def IsElemMatrix2 (M : Matrix (Fin 2) (Fin 2) A) : Prop :=
  ∃ g ∈ TauCeti.elementarySubgroup (Fin 2) A, (g : Matrix (Fin 2) (Fin 2) A) = M

theorem isElemMatrix2_iff (M : Matrix (Fin 2) (Fin 2) A) :
    IsElemMatrix2 M ↔
      ∃ g ∈ TauCeti.elementarySubgroup (Fin 2) A, (g : Matrix (Fin 2) (Fin 2) A) = M :=
  Iff.rfl

end Matrix2

theorem isElemMatrix2_one (A : Type*) [Ring A] :
    IsElemMatrix2 (1 : Matrix (Fin 2) (Fin 2) A) :=
  ⟨1, (TauCeti.elementarySubgroup (Fin 2) A).one_mem, rfl⟩

section Matrix2

variable {A B : Type*} [Ring A] [Ring B]

theorem isElemMatrix2_mul {M N : Matrix (Fin 2) (Fin 2) A}
    (hM : IsElemMatrix2 M) (hN : IsElemMatrix2 N) : IsElemMatrix2 (M * N) := by
  rcases hM with ⟨g₁, hg₁, rfl⟩
  rcases hN with ⟨g₂, hg₂, rfl⟩
  exact ⟨g₁ * g₂, (TauCeti.elementarySubgroup (Fin 2) A).mul_mem hg₁ hg₂, rfl⟩

theorem isElemMatrix2_transvection_zero_one (a : A) : IsElemMatrix2 (mat2 1 a 0 1) :=
  ⟨TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) a,
    TauCeti.transvectionUnit_mem_elementarySubgroup _ a,
    coe_transvectionUnit_zero_one a⟩

theorem isElemMatrix2_transvection_one_zero (a : A) : IsElemMatrix2 (mat2 1 0 a 1) :=
  ⟨TauCeti.transvectionUnit (by decide : (1 : Fin 2) ≠ 0) a,
    TauCeti.transvectionUnit_mem_elementarySubgroup _ a,
    coe_transvectionUnit_one_zero a⟩

theorem conj_diagGL_mem_elementarySubgroup {R : Type*} [CommRing R]
    {g : Matrix.GeneralLinearGroup (Fin 2) R}
    (hg : g ∈ TauCeti.elementarySubgroup (Fin 2) R) (t : Fin 2 → Rˣ) :
    TauCeti.diagGL t * g * (TauCeti.diagGL t)⁻¹ ∈ TauCeti.elementarySubgroup (Fin 2) R := by
  let conjHom :
      Matrix.GeneralLinearGroup (Fin 2) R →* Matrix.GeneralLinearGroup (Fin 2) R :=
    (MulAut.conj (TauCeti.diagGL t)).toMonoidHom
  have hle : TauCeti.elementarySubgroup (Fin 2) R ≤
      (TauCeti.elementarySubgroup (Fin 2) R).comap conjHom := by
    rw [TauCeti.elementarySubgroup_le_iff]
    intro i j hij c
    change TauCeti.diagGL t * TauCeti.transvectionUnit hij c * (TauCeti.diagGL t)⁻¹ ∈
      TauCeti.elementarySubgroup (Fin 2) R
    rw [TauCeti.diagGL_mul_transvectionUnit_mul_inv hij t c]
    exact TauCeti.transvectionUnit_mem_elementarySubgroup hij _
  exact hle hg

theorem isElemMatrix2_conj_diagGL {R : Type*} [CommRing R]
    {M : Matrix (Fin 2) (Fin 2) R} (hM : IsElemMatrix2 M) (t : Fin 2 → Rˣ) :
    IsElemMatrix2
      ((TauCeti.diagGL t : Matrix (Fin 2) (Fin 2) R) * M *
        (((TauCeti.diagGL t)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) :
          Matrix (Fin 2) (Fin 2) R)) := by
  rcases hM with ⟨g, hg, rfl⟩
  exact ⟨TauCeti.diagGL t * g * (TauCeti.diagGL t)⁻¹,
    conj_diagGL_mem_elementarySubgroup hg t, by simp [mul_assoc]⟩

theorem isElemMatrix2_conj_diag_mat2 {R : Type*} [CommRing R]
    {M : Matrix (Fin 2) (Fin 2) R} (hM : IsElemMatrix2 M) (α β : Rˣ) :
    IsElemMatrix2
      (mat2 (α : R) 0 0 (β : R) * M * mat2 ((α⁻¹ : Rˣ) : R) 0 0 ((β⁻¹ : Rˣ) : R)) := by
  have h := isElemMatrix2_conj_diagGL hM ![α, β]
  have h1 : (TauCeti.diagGL ![α, β] : Matrix (Fin 2) (Fin 2) R) = mat2 (α : R) 0 0 (β : R) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h2 :
      (((TauCeti.diagGL ![α, β])⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) :
          Matrix (Fin 2) (Fin 2) R) =
        mat2 ((α⁻¹ : Rˣ) : R) 0 0 ((β⁻¹ : Rˣ) : R) := by
    rw [← map_inv TauCeti.diagGL]
    ext i j
    fin_cases i <;> fin_cases j <;> (rw [TauCeti.diagGL_apply]; simp [mat2])
  rwa [h1, h2] at h

theorem map_mem_elementarySubgroup {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {g : Matrix.GeneralLinearGroup (Fin 2) R}
    (hg : g ∈ TauCeti.elementarySubgroup (Fin 2) R) :
    Matrix.GeneralLinearGroup.map f g ∈ TauCeti.elementarySubgroup (Fin 2) S := by
  have hle : TauCeti.elementarySubgroup (Fin 2) R ≤
      (TauCeti.elementarySubgroup (Fin 2) S).comap (Matrix.GeneralLinearGroup.map f) := by
    rw [TauCeti.elementarySubgroup_le_iff]
    intro i j hij a
    change Matrix.GeneralLinearGroup.map f (TauCeti.transvectionUnit hij a) ∈
      TauCeti.elementarySubgroup (Fin 2) S
    rw [TauCeti.map_transvectionUnit f hij a]
    exact TauCeti.transvectionUnit_mem_elementarySubgroup hij (f a)
  exact hle hg

theorem IsElemMatrix2.map {M : Matrix (Fin 2) (Fin 2) A}
    (hM : IsElemMatrix2 M) (f : A →+* B) : IsElemMatrix2 (M.map f) := by
  rcases hM with ⟨g, hg, rfl⟩
  rw [TauCeti.elementarySubgroup_def] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
      rcases hx with ⟨i, j, hij, a, rfl⟩
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · refine ⟨TauCeti.transvectionUnit hij (f a),
          TauCeti.transvectionUnit_mem_elementarySubgroup _ _, ?_⟩
        rw [coe_transvectionUnit_zero_one, coe_transvectionUnit_zero_one, mat2_map]
        simp
      · refine ⟨TauCeti.transvectionUnit hij (f a),
          TauCeti.transvectionUnit_mem_elementarySubgroup _ _, ?_⟩
        rw [coe_transvectionUnit_one_zero, coe_transvectionUnit_one_zero, mat2_map]
        simp
      · exact absurd rfl hij
  | one =>
      refine ⟨1, (TauCeti.elementarySubgroup (Fin 2) B).one_mem, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp
  | mul x y hx hy ihx ihy =>
      rcases ihx with ⟨gx, hgx, heqx⟩
      rcases ihy with ⟨gy, hgy, heqy⟩
      refine ⟨gx * gy, (TauCeti.elementarySubgroup (Fin 2) B).mul_mem hgx hgy, ?_⟩
      rw [Units.val_mul, heqx, heqy, Units.val_mul, Matrix.map_mul]
  | inv x hx ihx =>
      rcases ihx with ⟨gx, hgx, heqx⟩
      refine ⟨gx⁻¹, (TauCeti.elementarySubgroup (Fin 2) B).inv_mem hgx, ?_⟩
      have hleft :
          (((gx⁻¹ : Matrix.GeneralLinearGroup (Fin 2) B) : Matrix (Fin 2) (Fin 2) B) *
            (gx : Matrix (Fin 2) (Fin 2) B)) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hright :
          ((gx : Matrix (Fin 2) (Fin 2) B) *
            (((x⁻¹ : Matrix.GeneralLinearGroup (Fin 2) A) : Matrix (Fin 2) (Fin 2) A).map f)) =
            1 := by
        rw [heqx, ← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      calc (((gx⁻¹ : Matrix.GeneralLinearGroup (Fin 2) B) : Matrix (Fin 2) (Fin 2) B))
          = (((gx⁻¹ : Matrix.GeneralLinearGroup (Fin 2) B) : Matrix (Fin 2) (Fin 2) B)) * 1 := by
            rw [mul_one]
        _ = (((gx⁻¹ : Matrix.GeneralLinearGroup (Fin 2) B) : Matrix (Fin 2) (Fin 2) B)) *
              ((gx : Matrix (Fin 2) (Fin 2) B) *
                (((x⁻¹ : Matrix.GeneralLinearGroup (Fin 2) A) :
                  Matrix (Fin 2) (Fin 2) A).map f)) := by
            rw [hright]
        _ = ((((gx⁻¹ : Matrix.GeneralLinearGroup (Fin 2) B) : Matrix (Fin 2) (Fin 2) B)) *
              (gx : Matrix (Fin 2) (Fin 2) B)) *
              (((x⁻¹ : Matrix.GeneralLinearGroup (Fin 2) A) :
                Matrix (Fin 2) (Fin 2) A).map f) := by
            rw [mul_assoc]
        _ = (((x⁻¹ : Matrix.GeneralLinearGroup (Fin 2) A) :
              Matrix (Fin 2) (Fin 2) A).map f) := by
            rw [hleft, one_mul]

end Matrix2

section CohnMatrix

open MvPolynomial

/-- Cohn's matrix `[[1 + x y, y ^ 2], [-x ^ 2, 1 - x y]]` over the bivariate polynomial ring
`k[x, y]`. -/
@[expose] noncomputable def cohnMatrix (k : Type*) [Field k] :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k) :=
  mat2 (1 + X 0 * X 1) (X 1 ^ 2) (-X 0 ^ 2) (1 - X 0 * X 1)

@[simp]
theorem cohnMatrix_00 (k : Type*) [Field k] :
    cohnMatrix k 0 0 = 1 + X 0 * X 1 := rfl

@[simp]
theorem cohnMatrix_01 (k : Type*) [Field k] :
    cohnMatrix k 0 1 = X 1 ^ 2 := rfl

@[simp]
theorem cohnMatrix_10 (k : Type*) [Field k] :
    cohnMatrix k 1 0 = -X 0 ^ 2 := rfl

@[simp]
theorem cohnMatrix_11 (k : Type*) [Field k] :
    cohnMatrix k 1 1 = 1 - X 0 * X 1 := rfl

private lemma fin2_01_ne : (0 : Fin 2) ≠ 1 := by decide

private noncomputable def liftGL2 (k : Type*) [Field k]
    (g : Matrix.GeneralLinearGroup (Fin 2) k) :
    Matrix.GeneralLinearGroup (Fin 2) (MvPolynomial (Fin 2) k) :=
  Matrix.GeneralLinearGroup.map C g

private theorem coe_liftGL2 (k : Type*) [Field k]
    (g : Matrix.GeneralLinearGroup (Fin 2) k) :
    (liftGL2 k g : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k)) =
      mat2 (C ((g : Matrix (Fin 2) (Fin 2) k) 0 0)) (C ((g : Matrix (Fin 2) (Fin 2) k) 0 1))
        (C ((g : Matrix (Fin 2) (Fin 2) k) 1 0)) (C ((g : Matrix (Fin 2) (Fin 2) k) 1 1)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [liftGL2, Matrix.GeneralLinearGroup.map_apply]

private inductive BruhatWord (k : Type*) [Field k] : Type _
  | base (g₀ : Matrix.GeneralLinearGroup (Fin 2) k)
  | cons (g₀ : Matrix.GeneralLinearGroup (Fin 2) k)
      (u : MvPolynomial (Fin 2) k) (hu₀ : u ≠ 0) (huc : constantCoeff u = 0)
      (rest : BruhatWord k)

private noncomputable def BruhatWord.eval {k : Type*} [Field k] :
    BruhatWord k → Matrix.GeneralLinearGroup (Fin 2) (MvPolynomial (Fin 2) k)
  | .base g₀ => liftGL2 k g₀
  | .cons g₀ u _ _ rest => liftGL2 k g₀ * TauCeti.transvectionUnit fin2_01_ne u * rest.eval

private def BruhatWord.IsReduced {k : Type*} [Field k] : BruhatWord k → Prop
  | .base _ => True
  | .cons _ _ _ _ rest =>
      (match rest with
       | .base _ => True
       | .cons g₁ _ _ _ _ => (g₁ : Matrix (Fin 2) (Fin 2) k) 1 0 ≠ 0) ∧
      rest.IsReduced

private theorem mul_liftGL2_mem_reduced {k : Type*} [Field k]
    (h : Matrix.GeneralLinearGroup (Fin 2) k) :
    ∀ w : BruhatWord k, w.IsReduced →
      ∃ w' : BruhatWord k, w'.IsReduced ∧ w'.eval = liftGL2 k h * w.eval
  | .base g₀, _ =>
      ⟨.base (h * g₀), trivial, by simp [BruhatWord.eval, liftGL2, map_mul]⟩
  | .cons g₀ u hu₀ huc rest, hred =>
      ⟨.cons (h * g₀) u hu₀ huc rest, hred, by
        simp [BruhatWord.eval, liftGL2, map_mul, mul_assoc]⟩

private theorem mul_transvection01_nonconst_mem_reduced {k : Type*} [Field k] :
    ∀ (w : BruhatWord k), w.IsReduced →
      ∀ (u : MvPolynomial (Fin 2) k), u ≠ 0 → constantCoeff u = 0 →
        ∃ w' : BruhatWord k, w'.IsReduced ∧
          w'.eval = TauCeti.transvectionUnit fin2_01_ne u * w.eval
  | .base g₀, _, u, hu₀, huc =>
      ⟨.cons 1 u hu₀ huc (.base g₀), ⟨trivial, trivial⟩, by simp [BruhatWord.eval, liftGL2]⟩
  | .cons g₀ u₁ hu₁ huc₁ rest, hred, u, hu₀, huc => by
      by_cases hg10 : (g₀ : Matrix (Fin 2) (Fin 2) k) 1 0 = 0
      · have h00 : (g₀ : Matrix (Fin 2) (Fin 2) k) 0 0 ≠ 0 := by
          intro h0
          have hdet := Matrix.GeneralLinearGroup.det_ne_zero g₀
          rw [Matrix.det_fin_two] at hdet
          simp [h0, hg10] at hdet
        have h11 : (g₀ : Matrix (Fin 2) (Fin 2) k) 1 1 ≠ 0 := by
          intro h1
          have hdet := Matrix.GeneralLinearGroup.det_ne_zero g₀
          rw [Matrix.det_fin_two] at hdet
          simp [h1, hg10] at hdet
        let c : k :=
          ((g₀ : Matrix (Fin 2) (Fin 2) k) 0 0)⁻¹ * (g₀ : Matrix (Fin 2) (Fin 2) k) 1 1
        have hcomm : TauCeti.transvectionUnit fin2_01_ne u * liftGL2 k g₀ =
            liftGL2 k g₀ * TauCeti.transvectionUnit fin2_01_ne (C c * u) := by
          apply Units.ext
          rw [Units.val_mul, Units.val_mul, coe_transvectionUnit_zero_one,
            coe_transvectionUnit_zero_one, coe_liftGL2, mat2_mul, mat2_mul, hg10, map_zero]
          simp only [one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add]
          congr 1
          rw [add_comm]
          congr 1
          calc u * C ((g₀ : Matrix (Fin 2) (Fin 2) k) 1 1)
              = (C ((g₀ : Matrix (Fin 2) (Fin 2) k) 0 0) *
                  C ((g₀ : Matrix (Fin 2) (Fin 2) k) 0 0)⁻¹) *
                  (u * C ((g₀ : Matrix (Fin 2) (Fin 2) k) 1 1)) := by
                rw [← C_mul, mul_inv_cancel₀ h00, map_one, one_mul]
            _ = C ((g₀ : Matrix (Fin 2) (Fin 2) k) 0 0) * (C c * u) := by
                rw [map_mul]
                ring
        by_cases hsum : C c * u + u₁ = 0
        · have heval : TauCeti.transvectionUnit fin2_01_ne u *
              (BruhatWord.cons g₀ u₁ hu₁ huc₁ rest).eval = liftGL2 k g₀ * rest.eval := by
            calc TauCeti.transvectionUnit fin2_01_ne u *
                  (liftGL2 k g₀ * TauCeti.transvectionUnit fin2_01_ne u₁ * rest.eval)
                = (TauCeti.transvectionUnit fin2_01_ne u * liftGL2 k g₀) *
                    TauCeti.transvectionUnit fin2_01_ne u₁ * rest.eval := by simp [mul_assoc]
              _ = liftGL2 k g₀ * (TauCeti.transvectionUnit fin2_01_ne (C c * u) *
                    TauCeti.transvectionUnit fin2_01_ne u₁) * rest.eval := by
                  rw [hcomm]; simp [mul_assoc]
              _ = liftGL2 k g₀ * rest.eval := by
                  rw [← TauCeti.transvectionUnit_add, hsum, TauCeti.transvectionUnit_zero, mul_one]
          rcases mul_liftGL2_mem_reduced g₀ rest hred.2 with ⟨w', hw', heq⟩
          exact ⟨w', hw', by rw [heval, heq]⟩
        · have hsumc : constantCoeff (C c * u + u₁) = 0 := by
            simp [huc, huc₁]
          refine ⟨.cons g₀ (C c * u + u₁) hsum hsumc rest, hred, ?_⟩
          calc (BruhatWord.cons g₀ (C c * u + u₁) hsum hsumc rest).eval
              = (liftGL2 k g₀ * TauCeti.transvectionUnit fin2_01_ne (C c * u)) *
                  TauCeti.transvectionUnit fin2_01_ne u₁ * rest.eval := by
                simp [BruhatWord.eval, TauCeti.transvectionUnit_add, mul_assoc]
            _ = (TauCeti.transvectionUnit fin2_01_ne u * liftGL2 k g₀) *
                  TauCeti.transvectionUnit fin2_01_ne u₁ * rest.eval := by
                rw [← hcomm]
            _ = TauCeti.transvectionUnit fin2_01_ne u *
                  (BruhatWord.cons g₀ u₁ hu₁ huc₁ rest).eval := by
                simp [BruhatWord.eval, mul_assoc]
      · exact ⟨.cons 1 u hu₀ huc (.cons g₀ u₁ hu₁ huc₁ rest), ⟨hg10, hred⟩, by
          simp [BruhatWord.eval, liftGL2]⟩

private theorem mul_transvection01_mem_reduced {k : Type*} [Field k]
    (w : BruhatWord k) (hw : w.IsReduced) (a : MvPolynomial (Fin 2) k) :
    ∃ w' : BruhatWord k, w'.IsReduced ∧
      w'.eval = TauCeti.transvectionUnit fin2_01_ne a * w.eval := by
  let c : k := constantCoeff a
  let u : MvPolynomial (Fin 2) k := a - C c
  have ha : a = u + C c := by simp [u]
  have huc : constantCoeff u = 0 := by simp [u, c]
  let g_c : Matrix.GeneralLinearGroup (Fin 2) k := TauCeti.transvectionUnit fin2_01_ne c
  have hgc : liftGL2 k g_c = TauCeti.transvectionUnit fin2_01_ne (C c) := by
    simp [g_c, liftGL2]
  rcases mul_liftGL2_mem_reduced g_c w hw with ⟨w₁, hw₁, heq₁⟩
  by_cases hu₀ : u = 0
  · refine ⟨w₁, hw₁, ?_⟩
    rw [heq₁, hgc, ha, hu₀, zero_add]
  · rcases mul_transvection01_nonconst_mem_reduced w₁ hw₁ u hu₀ huc with ⟨w₂, hw₂, heq₂⟩
    refine ⟨w₂, hw₂, ?_⟩
    calc w₂.eval = TauCeti.transvectionUnit fin2_01_ne u * w₁.eval := heq₂
      _ = TauCeti.transvectionUnit fin2_01_ne u *
            (TauCeti.transvectionUnit fin2_01_ne (C c) * w.eval) := by rw [heq₁, hgc]
      _ = (TauCeti.transvectionUnit fin2_01_ne u *
            TauCeti.transvectionUnit fin2_01_ne (C c)) * w.eval := by rw [mul_assoc]
      _ = TauCeti.transvectionUnit fin2_01_ne a * w.eval := by
            rw [← TauCeti.transvectionUnit_add, ← ha]

private theorem mul_transvection10_mem_reduced {k : Type*} [Field k]
    (w : BruhatWord k) (hw : w.IsReduced) (a : MvPolynomial (Fin 2) k) :
    ∃ w' : BruhatWord k, w'.IsReduced ∧
      w'.eval = TauCeti.transvectionUnit fin2_01_ne.symm a * w.eval := by
  let s : Matrix.GeneralLinearGroup (Fin 2) k := TauCeti.transvectionWeylElement fin2_01_ne
  let sinv : Matrix.GeneralLinearGroup (Fin 2) k :=
    TauCeti.transvectionWeylElement fin2_01_ne.symm
  have hs : liftGL2 k s = TauCeti.transvectionWeylElement fin2_01_ne := by
    simp [s, liftGL2]
  have hsinv : liftGL2 k sinv = TauCeti.transvectionWeylElement fin2_01_ne.symm := by
    simp [sinv, liftGL2]
  rcases mul_liftGL2_mem_reduced sinv w hw with ⟨w₁, hw₁, heq₁⟩
  rcases mul_transvection01_mem_reduced w₁ hw₁ (-a) with ⟨w₂, hw₂, heq₂⟩
  rcases mul_liftGL2_mem_reduced s w₂ hw₂ with ⟨w₃, hw₃, heq₃⟩
  refine ⟨w₃, hw₃, ?_⟩
  have hconj := TauCeti.transvectionWeylElement_mul_transvectionUnit_mul_inv_self
    (A := MvPolynomial (Fin 2) k) fin2_01_ne (-a)
  rw [neg_neg] at hconj
  calc w₃.eval = TauCeti.transvectionWeylElement fin2_01_ne * w₂.eval := by rw [heq₃, hs]
    _ = TauCeti.transvectionWeylElement fin2_01_ne *
          (TauCeti.transvectionUnit fin2_01_ne (-a) *
            (TauCeti.transvectionWeylElement fin2_01_ne.symm * w.eval)) := by
        rw [heq₂, heq₁, hsinv]
    _ = (TauCeti.transvectionWeylElement fin2_01_ne *
          TauCeti.transvectionUnit fin2_01_ne (-a) *
          TauCeti.transvectionWeylElement fin2_01_ne.symm) * w.eval := by
        simp [mul_assoc]
    _ = TauCeti.transvectionUnit fin2_01_ne.symm a * w.eval := by rw [hconj]

private theorem BruhatWord.mul_reduced {k : Type*} [Field k] :
    ∀ (wx wy : BruhatWord k), wx.IsReduced → wy.IsReduced →
      ∃ w : BruhatWord k, w.IsReduced ∧ w.eval = wx.eval * wy.eval
  | .base g₀, wy, _, hwy => by
      rcases mul_liftGL2_mem_reduced g₀ wy hwy with ⟨w', hw', heq⟩
      exact ⟨w', hw', by simp [BruhatWord.eval, heq]⟩
  | .cons g₀ u _ _ rest, wy, hwx, hwy => by
      rcases BruhatWord.mul_reduced rest wy hwx.2 hwy with ⟨w₁, hw₁, heq₁⟩
      rcases mul_transvection01_mem_reduced w₁ hw₁ u with ⟨w₂, hw₂, heq₂⟩
      rcases mul_liftGL2_mem_reduced g₀ w₂ hw₂ with ⟨w₃, hw₃, heq₃⟩
      refine ⟨w₃, hw₃, ?_⟩
      simp [BruhatWord.eval, mul_assoc, heq₁, heq₂, heq₃]

private theorem BruhatWord.inv_reduced {k : Type*} [Field k] :
    ∀ (wx : BruhatWord k), wx.IsReduced →
      ∃ w : BruhatWord k, w.IsReduced ∧ w.eval = wx.eval⁻¹
  | .base g₀, _ =>
      ⟨.base g₀⁻¹, trivial, by simp [BruhatWord.eval, liftGL2, map_inv]⟩
  | .cons g₀ u _ _ rest, hwx => by
      rcases BruhatWord.inv_reduced rest hwx.2 with ⟨w₁, hw₁, heq₁⟩
      rcases mul_liftGL2_mem_reduced g₀⁻¹ (.base 1) trivial with ⟨w₂, hw₂, heq₂⟩
      rcases mul_transvection01_mem_reduced w₂ hw₂ (-u) with ⟨w₃, hw₃, heq₃⟩
      rcases BruhatWord.mul_reduced w₁ w₃ hw₁ hw₃ with ⟨w₄, hw₄, heq₄⟩
      refine ⟨w₄, hw₄, ?_⟩
      calc w₄.eval = rest.eval⁻¹ *
            (TauCeti.transvectionUnit fin2_01_ne (-u) * (liftGL2 k g₀⁻¹ * 1)) := by
            rw [heq₄, heq₁, heq₃, heq₂]
            simp [BruhatWord.eval, liftGL2]
        _ = (liftGL2 k g₀ * TauCeti.transvectionUnit fin2_01_ne u * rest.eval)⁻¹ := by
            simp [liftGL2, map_inv, mul_assoc]

private theorem elementarySubgroup_mem_reduced {k : Type*} [Field k]
    {g : Matrix.GeneralLinearGroup (Fin 2) (MvPolynomial (Fin 2) k)}
    (hg : g ∈ TauCeti.elementarySubgroup (Fin 2) (MvPolynomial (Fin 2) k)) :
    ∃ w : BruhatWord k, w.IsReduced ∧ w.eval = g := by
  rw [TauCeti.elementarySubgroup_def] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
      rcases hx with ⟨i, j, hij, a, rfl⟩
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · rcases mul_transvection01_mem_reduced (.base 1) trivial a with ⟨w, hw, heq⟩
        exact ⟨w, hw, by simpa [BruhatWord.eval, liftGL2] using heq⟩
      · rcases mul_transvection10_mem_reduced (.base 1) trivial a with ⟨w, hw, heq⟩
        exact ⟨w, hw, by simpa [BruhatWord.eval, liftGL2] using heq⟩
      · exact absurd rfl hij
  | one =>
      exact ⟨.base 1, trivial, by simp [BruhatWord.eval, liftGL2]⟩
  | mul x y hx hy ihx ihy =>
      rcases ihx with ⟨wx, hwx, rfl⟩
      rcases ihy with ⟨wy, hwy, rfl⟩
      exact BruhatWord.mul_reduced wx wy hwx hwy
  | inv x hx ihx =>
      rcases ihx with ⟨wx, hwx, rfl⟩
      exact BruhatWord.inv_reduced wx hwx

private theorem homogeneousComponent_C {σ R : Type*} [CommSemiring R] (n : ℕ) (c : R) :
    homogeneousComponent n (C c : MvPolynomial σ R) = if n = 0 then C c else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp [MvPolynomial.homogeneousComponent_zero]
  · rw [MvPolynomial.homogeneousComponent_of_mem (isHomogeneous_C σ c),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]

private theorem homogeneousComponent_add_totalDegree_mul {σ R : Type*} [CommSemiring R]
    (p q : MvPolynomial σ R) :
    homogeneousComponent (p.totalDegree + q.totalDegree) (p * q) =
      homogeneousComponent p.totalDegree p * homogeneousComponent q.totalDegree q := by
  conv_lhs =>
    arg 2
    rw [← MvPolynomial.sum_homogeneousComponent p, ← MvPolynomial.sum_homogeneousComponent q]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, map_sum]
  rw [Finset.sum_eq_single p.totalDegree]
  · rw [Finset.sum_eq_single q.totalDegree]
    · have hhom := (homogeneousComponent_isHomogeneous p.totalDegree p).mul
        (homogeneousComponent_isHomogeneous q.totalDegree q)
      rw [MvPolynomial.homogeneousComponent_of_mem hhom]
      simp
    · intro j hj hne
      rw [Finset.mem_range] at hj
      have hhom := (homogeneousComponent_isHomogeneous p.totalDegree p).mul
        (homogeneousComponent_isHomogeneous j q)
      rw [MvPolynomial.homogeneousComponent_of_mem hhom, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    · intro hmem
      simp at hmem
  · intro i hi hne
    rw [Finset.mem_range] at hi
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    have hhom := (homogeneousComponent_isHomogeneous i p).mul
      (homogeneousComponent_isHomogeneous j q)
    rw [MvPolynomial.homogeneousComponent_of_mem hhom, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  · intro hmem
    simp at hmem

private theorem reduced_col0_invariant {k : Type*} [Field k] :
    ∀ (w : BruhatWord k), w.IsReduced →
      ∃ (D : ℕ) (H : MvPolynomial (Fin 2) k) (α β : k),
        H ≠ 0 ∧ H.IsHomogeneous D ∧ (α ≠ 0 ∨ β ≠ 0) ∧
        ((w.eval : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k)) 0 0).totalDegree ≤ D ∧
        ((w.eval : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k)) 1 0).totalDegree ≤ D ∧
        homogeneousComponent D
          ((w.eval : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k)) 0 0) = C α * H ∧
        homogeneousComponent D
          ((w.eval : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k)) 1 0) = C β * H ∧
        (match w with
         | .base _ => True
         | .cons g₀ _ _ _ _ => (g₀ : Matrix (Fin 2) (Fin 2) k) 1 0 ≠ 0 → β ≠ 0)
  | .base g₀, _ => by
      have h01 : (g₀ : Matrix (Fin 2) (Fin 2) k) 0 0 ≠ 0 ∨
          (g₀ : Matrix (Fin 2) (Fin 2) k) 1 0 ≠ 0 := by
        by_contra h
        push Not at h
        have hdet := Matrix.GeneralLinearGroup.det_ne_zero g₀
        rw [Matrix.det_fin_two] at hdet
        simp [h.1, h.2] at hdet
      refine ⟨0, 1, (g₀ : Matrix (Fin 2) (Fin 2) k) 0 0, (g₀ : Matrix (Fin 2) (Fin 2) k) 1 0,
        one_ne_zero, isHomogeneous_one _ _, h01, ?_, ?_, ?_, ?_, trivial⟩
      · simp [BruhatWord.eval, liftGL2, totalDegree_C]
      · simp [BruhatWord.eval, liftGL2, totalDegree_C]
      · simp [BruhatWord.eval, liftGL2, homogeneousComponent_C]
      · simp [BruhatWord.eval, liftGL2, homogeneousComponent_C]
  | .cons g₀ u hu₀ huc rest, hred => by
      rcases reduced_col0_invariant rest hred.2 with
        ⟨D', H', α', β', hH'0, hH'hom, hαβ', hp'deg, hq'deg, hp'top, hq'top, hcons'⟩
      set p' : MvPolynomial (Fin 2) k :=
        (rest.eval : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k)) 0 0
      set q' : MvPolynomial (Fin 2) k :=
        (rest.eval : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k)) 1 0
      have hg01 : (g₀ : Matrix (Fin 2) (Fin 2) k) 0 0 ≠ 0 ∨
          (g₀ : Matrix (Fin 2) (Fin 2) k) 1 0 ≠ 0 := by
        by_contra h
        push Not at h
        have hdet := Matrix.GeneralLinearGroup.det_ne_zero g₀
        rw [Matrix.det_fin_two] at hdet
        simp [h.1, h.2] at hdet
      have hcol_eq :
          ((BruhatWord.cons g₀ u hu₀ huc rest).eval :
            Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k)) 0 0 =
            C ((g₀ : Matrix (Fin 2) (Fin 2) k) 0 0) * (p' + u * q') +
              C ((g₀ : Matrix (Fin 2) (Fin 2) k) 0 1) * q' ∧
          ((BruhatWord.cons g₀ u hu₀ huc rest).eval :
            Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k)) 1 0 =
            C ((g₀ : Matrix (Fin 2) (Fin 2) k) 1 0) * (p' + u * q') +
              C ((g₀ : Matrix (Fin 2) (Fin 2) k) 1 1) * q' := by
        constructor <;>
          (simp [BruhatWord.eval, liftGL2, Matrix.transvection, p', q',
            Matrix.mul_apply, Fin.sum_univ_two]; ring)
      by_cases hβ' : β' = 0
      · have hrest_base : ∃ g₁ : Matrix.GeneralLinearGroup (Fin 2) k,
            rest = .base g₁ ∧ (g₁ : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := by
          cases rest with
          | base g₁ =>
              refine ⟨g₁, rfl, ?_⟩
              have hq'0 : homogeneousComponent D' q' = 0 := by rw [hq'top, hβ', map_zero, zero_mul]
              by_cases hD' : D' = 0
              · subst hD'
                have hq_eq : q' = C ((g₁ : Matrix (Fin 2) (Fin 2) k) 1 0) := by
                  simp [q', BruhatWord.eval, liftGL2]
                rw [hq_eq, homogeneousComponent_C] at hq'0
                have hq_c : C ((g₁ : Matrix (Fin 2) (Fin 2) k) 1 0) = 0 := hq'0
                have h0 := congrArg constantCoeff hq_c
                rw [constantCoeff_C, map_zero] at h0
                exact h0
              · exfalso
                have hp_eq' : p' = C ((g₁ : Matrix (Fin 2) (Fin 2) k) 0 0) := by
                  simp [p', BruhatWord.eval, liftGL2]
                have hq_eq' : q' = C ((g₁ : Matrix (Fin 2) (Fin 2) k) 1 0) := by
                  simp [q', BruhatWord.eval, liftGL2]
                have hp0 : homogeneousComponent D' p' = 0 := by
                  simp [hp_eq', homogeneousComponent_C, hD']
                have hq0 : homogeneousComponent D' q' = 0 := by
                  simp [hq_eq', homogeneousComponent_C, hD']
                rw [hp'top] at hp0
                rw [hq'top] at hq0
                rcases hαβ' with hα' | hβ'
                · exact mul_ne_zero (C_ne_zero.mpr hα') hH'0 hp0
                · exact mul_ne_zero (C_ne_zero.mpr hβ') hH'0 hq0
          | cons g₁ u₁ hu₁ huc₁ rest₁ =>
              exact absurd hβ' (hcons' hred.1)
        rcases hrest_base with ⟨g₁, rfl, hg₁10⟩
        have hp'eq : p' = C ((g₁ : Matrix (Fin 2) (Fin 2) k) 0 0) := by
          simp [p', BruhatWord.eval, liftGL2]
        have hq'eq : q' = 0 := by
          simp [q', BruhatWord.eval, liftGL2, hg₁10]
        have hg₁00 : (g₁ : Matrix (Fin 2) (Fin 2) k) 0 0 ≠ 0 := by
          intro h0
          have hdet := Matrix.GeneralLinearGroup.det_ne_zero g₁
          rw [Matrix.det_fin_two] at hdet
          simp [h0, hg₁10] at hdet
        let a₁ : k := (g₁ : Matrix (Fin 2) (Fin 2) k) 0 0
        refine ⟨0, 1, (g₀ : Matrix (Fin 2) (Fin 2) k) 0 0 * a₁,
          (g₀ : Matrix (Fin 2) (Fin 2) k) 1 0 * a₁,
          one_ne_zero, MvPolynomial.isHomogeneous_one (Fin 2) k, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rcases hg01 with h0 | h1
          · exact Or.inl (mul_ne_zero h0 hg₁00)
          · exact Or.inr (mul_ne_zero h1 hg₁00)
        · simp only [hcol_eq.1, hp'eq, hq'eq, mul_zero, add_zero, ← C_mul]
          exact le_of_eq (totalDegree_C _)
        · simp only [hcol_eq.2, hp'eq, hq'eq, mul_zero, add_zero, ← C_mul]
          exact le_of_eq (totalDegree_C _)
        · simp only [hcol_eq.1, hp'eq, hq'eq, mul_zero, add_zero, ← C_mul, a₁,
            homogeneousComponent_C]
          simp
        · simp only [hcol_eq.2, hp'eq, hq'eq, mul_zero, add_zero, ← C_mul, a₁,
            homogeneousComponent_C]
          simp
        · dsimp only
          intro hg₀10
          exact mul_ne_zero hg₀10 hg₁00
      · have hq'top_ne : homogeneousComponent D' q' ≠ 0 := by
          rw [hq'top]
          exact mul_ne_zero (C_ne_zero.mpr hβ') hH'0
        have hq'deg_eq : q'.totalDegree = D' := by
          refine le_antisymm hq'deg ?_
          by_contra hlt
          push Not at hlt
          exact hq'top_ne (MvPolynomial.homogeneousComponent_eq_zero D' q' hlt)
        have hdu_pos : 1 ≤ u.totalDegree := by
          by_contra hlt
          have hdu0 : u.totalDegree = 0 := by omega
          have hu_eq : u = C (constantCoeff u) := by
            rw [← MvPolynomial.sum_homogeneousComponent u, hdu0]
            simp [MvPolynomial.homogeneousComponent_zero]
          rw [huc, map_zero] at hu_eq
          exact hu₀ hu_eq
        let d_u : ℕ := u.totalDegree
        let H_u : MvPolynomial (Fin 2) k := homogeneousComponent d_u u
        have hHu0 : H_u ≠ 0 := MvPolynomial.homogeneousComponent_totalDegree_ne_zero u hu₀
        have hHuhom : H_u.IsHomogeneous d_u := homogeneousComponent_isHomogeneous d_u u
        let D : ℕ := d_u + D'
        have hD'_lt_D : D' < D := by omega
        let H : MvPolynomial (Fin 2) k := H_u * H'
        have hH0 : H ≠ 0 := mul_ne_zero hHu0 hH'0
        have hHhom : H.IsHomogeneous D := hHuhom.mul hH'hom
        have huq'_deg : (u * q').totalDegree ≤ D := by
          calc (u * q').totalDegree ≤ u.totalDegree + q'.totalDegree := totalDegree_mul u q'
            _ = D := by simp [d_u, hq'deg_eq, D]
        have hp_tilde_deg : (p' + u * q').totalDegree ≤ D := by
          refine (totalDegree_add p' (u * q')).trans ?_
          exact max_le (le_of_lt (lt_of_le_of_lt hp'deg hD'_lt_D)) huq'_deg
        have hp_tilde_top : homogeneousComponent D (p' + u * q') = C β' * H := by
          rw [map_add,
            MvPolynomial.homogeneousComponent_eq_zero D p' (lt_of_le_of_lt hp'deg hD'_lt_D),
            zero_add]
          have hD_eq : D = u.totalDegree + q'.totalDegree := by simp [D, d_u, hq'deg_eq]
          rw [hD_eq, homogeneousComponent_add_totalDegree_mul, hq'deg_eq, hq'top]
          simp [H, H_u, d_u, mul_left_comm]
        have hq'_top_D : homogeneousComponent D q' = 0 :=
          MvPolynomial.homogeneousComponent_eq_zero D q' (lt_of_le_of_lt hq'deg hD'_lt_D)
        refine ⟨D, H, (g₀ : Matrix (Fin 2) (Fin 2) k) 0 0 * β',
          (g₀ : Matrix (Fin 2) (Fin 2) k) 1 0 * β',
          hH0, hHhom, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rcases hg01 with h0 | h1
          · exact Or.inl (mul_ne_zero h0 hβ')
          · exact Or.inr (mul_ne_zero h1 hβ')
        · rw [hcol_eq.1]
          refine (totalDegree_add _ _).trans (max_le ?_ ?_)
          · exact (totalDegree_mul _ _).trans (by simp [totalDegree_C, hp_tilde_deg])
          · refine (totalDegree_mul _ _).trans ?_
            rw [totalDegree_C, zero_add]
            exact le_of_lt (lt_of_le_of_lt hq'deg hD'_lt_D)
        · rw [hcol_eq.2]
          refine (totalDegree_add _ _).trans (max_le ?_ ?_)
          · exact (totalDegree_mul _ _).trans (by simp [totalDegree_C, hp_tilde_deg])
          · refine (totalDegree_mul _ _).trans ?_
            rw [totalDegree_C, zero_add]
            exact le_of_lt (lt_of_le_of_lt hq'deg hD'_lt_D)
        · rw [hcol_eq.1, map_add, MvPolynomial.homogeneousComponent_C_mul,
            MvPolynomial.homogeneousComponent_C_mul, hp_tilde_top, hq'_top_D, mul_zero, add_zero,
            map_mul, mul_assoc]
        · rw [hcol_eq.2, map_add, MvPolynomial.homogeneousComponent_C_mul,
            MvPolynomial.homogeneousComponent_C_mul, hp_tilde_top, hq'_top_D, mul_zero, add_zero,
            map_mul, mul_assoc]
        · dsimp only
          intro hg₀10
          exact mul_ne_zero hg₀10 hβ'

/-- **Cohn's Theorem** (`Lemma 4.1`, first part): over any field `k`, the matrix
`[[1 + x y, y ^ 2], [-x ^ 2, 1 - x y]]` does not belong to `E₂(k[x, y])`. -/
theorem not_isElemMatrix2_cohnMatrix (k : Type*) [Field k] :
    ¬ IsElemMatrix2 (cohnMatrix k) := by
  rintro ⟨g, hg, hge⟩
  rcases elementarySubgroup_mem_reduced hg with ⟨w, hw, rfl⟩
  rcases reduced_col0_invariant w hw with
    ⟨D, H, α, β, hH0, _, hαβ, hpdeg, hqdeg, hptop, hqtop, _⟩
  have hp_eq :
      ((w.eval : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k)) 0 0) = 1 + X 0 * X 1 := by
    simpa using congrFun (congrFun hge 0) 0
  have hq_eq :
      ((w.eval : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k)) 1 0) = -X 0 ^ 2 := by
    simpa using congrFun (congrFun hge 1) 0
  rw [hp_eq] at hpdeg hptop
  rw [hq_eq] at hqdeg hqtop
  have hxy_hom : (X 0 * X 1 : MvPolynomial (Fin 2) k).IsHomogeneous 2 :=
    (isHomogeneous_X k 0).mul (isHomogeneous_X k 1)
  have hx2_hom : (-X 0 ^ 2 : MvPolynomial (Fin 2) k).IsHomogeneous 2 := by
    rw [sq]
    exact ((isHomogeneous_X k 0).mul (isHomogeneous_X k 0)).neg
  have h1_hom : (1 : MvPolynomial (Fin 2) k).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_one (Fin 2) k
  have hxy_eq : (X 0 * X 1 : MvPolynomial (Fin 2) k) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  have hx2_eq : (X 0 ^ 2 : MvPolynomial (Fin 2) k) =
      monomial (Finsupp.single 0 1 + Finsupp.single 0 1) 1 := by
    rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  have hne_mon0 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≠ 0 := by
    intro h
    have h0 := DFunLike.congr_fun h 0
    simp at h0
  have hD_eq2 : D = 2 := by
    by_contra hne2
    have hptop0 :
        MvPolynomial.homogeneousComponent D (1 + X 0 * X 1 : MvPolynomial (Fin 2) k) = 0 := by
      rw [map_add, MvPolynomial.homogeneousComponent_of_mem h1_hom,
        MvPolynomial.homogeneousComponent_of_mem hxy_hom,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne2), add_zero]
      by_cases hD0 : D = 0
      · subst hD0
        have hp_le : (1 + X 0 * X 1 : MvPolynomial (Fin 2) k).totalDegree ≤ 0 := hpdeg
        have h1xy_eq : (1 + X 0 * X 1 : MvPolynomial (Fin 2) k) =
            C (constantCoeff (1 + X 0 * X 1 : MvPolynomial (Fin 2) k)) := by
          rw [← MvPolynomial.sum_homogeneousComponent (1 + X 0 * X 1)]
          have h0 : (1 + X 0 * X 1 : MvPolynomial (Fin 2) k).totalDegree = 0 :=
            Nat.eq_zero_of_le_zero hp_le
          rw [h0, Finset.sum_range_one, MvPolynomial.homogeneousComponent_zero, constantCoeff_C]
        have hcoeff := congrArg (fun f : MvPolynomial (Fin 2) k ↦
          f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) h1xy_eq
        have h1_coeff : (1 : MvPolynomial (Fin 2) k).coeff
            (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 := by
          rw [← map_one C, MvPolynomial.coeff_C,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hne_mon0))]
        have hC_coeff :
            (C (constantCoeff (1 + X 0 * X 1 : MvPolynomial (Fin 2) k)) :
              MvPolynomial (Fin 2) k).coeff
              (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 := by
          rw [MvPolynomial.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hne_mon0))]
        rw [hC_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h1_coeff, zero_add,
          hxy_eq, coeff_monomial] at hcoeff
        split_ifs at hcoeff with h_eq
        · exact False.elim (one_ne_zero hcoeff)
        · exact False.elim (h_eq rfl)
      · exact ite_eq_right_iff.mpr (fun h ↦ absurd h hD0)
    have hqtop0 :
        MvPolynomial.homogeneousComponent D (-X 0 ^ 2 : MvPolynomial (Fin 2) k) = 0 := by
      rw [MvPolynomial.homogeneousComponent_of_mem hx2_hom,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne2)]
    rcases hαβ with hα | hβ
    · rw [hptop] at hptop0
      exact mul_ne_zero (C_ne_zero.mpr hα) hH0 hptop0
    · rw [hqtop] at hqtop0
      exact mul_ne_zero (C_ne_zero.mpr hβ) hH0 hqtop0
  subst hD_eq2
  rw [map_add, MvPolynomial.homogeneousComponent_of_mem h1_hom,
    MvPolynomial.homogeneousComponent_of_mem hxy_hom,
    ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega), zero_add] at hptop
  rw [MvPolynomial.homogeneousComponent_of_mem hx2_hom,
    ite_eq_left_iff.mpr (by omega)] at hqtop
  have hrel : C β * (X 0 * X 1 : MvPolynomial (Fin 2) k) = C α * (-X 0 ^ 2) := by
    calc C β * (X 0 * X 1) = C β * (C α * H) := by rw [hptop]
      _ = C α * (C β * H) := by ring
      _ = C α * (-X 0 ^ 2) := by rw [hqtop]
  rw [hxy_eq, hx2_eq, C_mul_monomial, mul_one, mul_neg, C_mul_monomial, mul_one] at hrel
  have hne_mon : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 0 1 ≠
      Finsupp.single 0 1 + Finsupp.single 1 1 := by
    intro h
    have h1 := DFunLike.congr_fun h 1
    simp at h1
  have hcoeff := congrArg (fun f : MvPolynomial (Fin 2) k ↦
    f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) hrel
  simp only [coeff_monomial, coeff_neg, ↓reduceIte, hne_mon, neg_zero] at hcoeff
  have hcoeff20 := congrArg (fun f : MvPolynomial (Fin 2) k ↦
    f.coeff (Finsupp.single 0 1 + Finsupp.single 0 1)) hrel
  simp only [coeff_monomial, coeff_neg, ↓reduceIte, Ne.symm hne_mon] at hcoeff20
  have hα0 : α = 0 := neg_eq_zero.mp hcoeff20.symm
  rcases hαβ with hα | hβ
  · exact hα hα0
  · exact hβ hcoeff

/-- **Cohn's Theorem** (`Lemma 4.1`, second part): over any field `k`, the transpose
`[[1 + x y, -x ^ 2], [y ^ 2, 1 - x y]]` of Cohn's matrix also does not belong to `E₂(k[x, y])`. -/
theorem not_isElemMatrix2_cohnMatrix_transpose (k : Type*) [Field k] :
    ¬ IsElemMatrix2 (cohnMatrix k)ᵀ := by
  intro ht
  let swapIdx : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let swapRing : MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 2) k :=
    (renameEquiv k swapIdx).toRingHom
  have hmap : IsElemMatrix2 (((cohnMatrix k)ᵀ).map swapRing) := ht.map swapRing
  let minusOne : (MvPolynomial (Fin 2) k)ˣ :=
    { val := -1
      inv := -1
      val_inv := by simp
      inv_val := by simp }
  have hconj := isElemMatrix2_conj_diag_mat2 hmap minusOne 1
  have heq :
      mat2 (minusOne : MvPolynomial (Fin 2) k) 0 0 (1 : (MvPolynomial (Fin 2) k)ˣ) *
          (((cohnMatrix k)ᵀ).map swapRing) *
          mat2 ((minusOne⁻¹ : (MvPolynomial (Fin 2) k)ˣ) : MvPolynomial (Fin 2) k) 0 0
            ((1⁻¹ : (MvPolynomial (Fin 2) k)ˣ) : MvPolynomial (Fin 2) k) =
        cohnMatrix k := by
    simp only [cohnMatrix, mat2_transpose, mat2_map, mat2_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [minusOne, swapRing, swapIdx, mul_comm]
  rw [heq] at hconj
  exact not_isElemMatrix2_cohnMatrix k hconj

end CohnMatrix

end Papers.arxiv_2407_04919
