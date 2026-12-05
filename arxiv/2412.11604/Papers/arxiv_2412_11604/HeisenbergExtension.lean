module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Gerasimov, D. R. Lebedev, S. V.
   Oblezin, "The Hecke-Baxter operators via Heisenberg group extensions", arXiv:2412.11604,
   https://arxiv.org/abs/2412.11604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Localization.CentralOre
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.SemiDirect
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
import Mathlib.Data.Matrix.Basis

/-!
# The Matrix Heisenberg Algebra and the Semidirect Sum Extension `𝔥𝔤𝔩_{ℓ+1}`

This file defines the algebraic Lie-algebra structures of Sections 3 and 4 of
Gerasimov–Lebedev–Oblezin (`arXiv:2412.11604`):

1. The symplectic form `Ω(X, Y) = Tr(X Yᵀ - Y Xᵀ)` on `Mat_n(R) ⊕ Mat_n(R)` and the associated
   matrix Heisenberg Lie algebra `ℋ^{(n)}` (`MatrixHeisenberg R n`), together with its defining
   canonical commutation relations (`main.tex` eqs. `(976)`–`(990)`).
2. The derivation action `glProdDerivation` of `𝔤𝔩_n(R) × 𝔤𝔩_n(R)` on `ℋ^{(n)}` and the
   semidirect sum `𝔥𝔤𝔩_n = (𝔤𝔩_n ⊕ 𝔤𝔩_n) ⋊ ℋ^{(n)}` (`HglLieAlgebra R n`), verifying all defining
   commutation relations (`(999)`–`(1012)`) and the `𝔰𝔬_n ⊕ 𝔰𝔬_n` spherical subalgebra relations
   (`(1152)`–`(1166)`).
3. The algebraic rank-one hyperbolic harmonic oscillator Lie algebra `𝔥𝔤𝔩₁ = 𝔤𝔩₁ ⋊ ℋ^{(1)}`
   (`Hgl1LieAlgebra R`, `(842)`–`(854)`).
4. Central Ore localizations `LocalizedHeisUEA`, `LocalizedHglUEA`, `LocalizedHgl1UEA`, the
   general central Ore `AlgHom` lifting API (`centralOreLiftAlgHom`, `centralPowersUnitHom`),
   and the quadratic oscillator commutator identities in associative rings used in
   `Papers/arxiv_2412_11604/UEAFactorization.lean`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.11604`):
- Section 3: `Hgl1LieAlgebra`, `hgl1H`, `hgl1X`, `hgl1Y`,
  `hgl1C`, `hgl1_lie_X_Y`, `hgl1_lie_H_X`, `hgl1_lie_H_Y`, `hgl1_lie_H_C`.
- Section 4: `matrixSymplecticForm`, `MatrixHeisenberg`,
  `glProdDerivation`, `HglLieAlgebra`, `hgl_lie_*`, `hgl_lie_KL_linearComb`,
  `hgl_lie_KR_linearComb`.
-/

public section

namespace Papers.arxiv_2412_11604

open Matrix OreLocalization

/-! ### 1. Symplectic matrix pairing and the matrix Heisenberg Lie algebra `ℋ^{(n)}` -/

/-- The canonical symplectic form `Ω((X₁, Y₁), (X₂, Y₂)) = Tr(X₁ Y₂ᵀ - X₂ Y₁ᵀ)` on
`Mat_n(R) ⊕ Mat_n(R)` (`main.tex` eq. `(980)`). -/
def matrixSymplecticForm {R : Type*} [CommRing R] {n : ℕ}
    (X₁ Y₁ X₂ Y₂ : Matrix (Fin n) (Fin n) R) : R :=
  (X₁ * Y₂ᵀ - X₂ * Y₁ᵀ).trace

theorem matrixSymplecticForm_def {R : Type*} [CommRing R] {n : ℕ}
    (X₁ Y₁ X₂ Y₂ : Matrix (Fin n) (Fin n) R) :
    matrixSymplecticForm X₁ Y₁ X₂ Y₂ = (X₁ * Y₂ᵀ - X₂ * Y₁ᵀ).trace := by
  rfl

/-- Coordinate expansion `Ω((X₁, Y₁), (X₂, Y₂)) = ∑_{i,j} (X₁_{ij} Y₂_{ij} - X₂_{ij} Y₁_{ij})`
matching `Tr(dX ∧ dYᵀ) = ∑_{i,j} dX_{ij} ∧ dY_{ij}` (`main.tex` eq. `(980)`). -/
theorem matrixSymplecticForm_eq_sum {R : Type*} [CommRing R] {n : ℕ}
    (X₁ Y₁ X₂ Y₂ : Matrix (Fin n) (Fin n) R) :
    matrixSymplecticForm X₁ Y₁ X₂ Y₂ =
      ∑ i : Fin n, ∑ j : Fin n, (X₁ i j * Y₂ i j - X₂ i j * Y₁ i j) := by
  rw [matrixSymplecticForm_def, Matrix.trace_sub]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    ← Finset.sum_sub_distrib]

theorem matrixSymplecticForm_skew {R : Type*} [CommRing R] {n : ℕ}
    (X₁ Y₁ X₂ Y₂ : Matrix (Fin n) (Fin n) R) :
    matrixSymplecticForm X₂ Y₂ X₁ Y₁ = -matrixSymplecticForm X₁ Y₁ X₂ Y₂ := by
  simp [matrixSymplecticForm_def, Matrix.trace_sub]

theorem matrixSymplecticForm_self {R : Type*} [CommRing R] {n : ℕ}
    (X Y : Matrix (Fin n) (Fin n) R) :
    matrixSymplecticForm X Y X Y = 0 := by
  simp [matrixSymplecticForm_def]

/-- The matrix Heisenberg Lie algebra `ℋ^{(n)}` associated with `Mat_n(R) ⊕ Mat_n(R)` and central
generator `C` (`main.tex` eqs. `(976)`–`(990)`). -/
@[ext]
structure MatrixHeisenberg (R : Type*) (n : ℕ) where
  /-- Position matrix component `X ∈ Mat_n(R)`. -/
  X : Matrix (Fin n) (Fin n) R
  /-- Momentum matrix component `Y ∈ Mat_n(R)`. -/
  Y : Matrix (Fin n) (Fin n) R
  /-- Central scalar component `C ∈ R`. -/
  C : R

section MatrixHeisenbergInstances

variable {R : Type*} [CommRing R] {n : ℕ}

instance instZeroMatrixHeisenberg : Zero (MatrixHeisenberg R n) :=
  ⟨⟨0, 0, 0⟩⟩

instance instAddMatrixHeisenberg : Add (MatrixHeisenberg R n) :=
  ⟨fun u v ↦ ⟨u.X + v.X, u.Y + v.Y, u.C + v.C⟩⟩

instance instNegMatrixHeisenberg : Neg (MatrixHeisenberg R n) :=
  ⟨fun u ↦ ⟨-u.X, -u.Y, -u.C⟩⟩

instance instSubMatrixHeisenberg : Sub (MatrixHeisenberg R n) :=
  ⟨fun u v ↦ ⟨u.X - v.X, u.Y - v.Y, u.C - v.C⟩⟩

instance instSMulMatrixHeisenberg {S : Type*} [SMul S R] : SMul S (MatrixHeisenberg R n) :=
  ⟨fun r u ↦ ⟨r • u.X, r • u.Y, r • u.C⟩⟩

@[simp] theorem MatrixHeisenberg.zero_X : (0 : MatrixHeisenberg R n).X = 0 := by rfl
@[simp] theorem MatrixHeisenberg.zero_Y : (0 : MatrixHeisenberg R n).Y = 0 := by rfl
@[simp] theorem MatrixHeisenberg.zero_C : (0 : MatrixHeisenberg R n).C = 0 := by rfl

@[simp] theorem MatrixHeisenberg.add_X (u v : MatrixHeisenberg R n) :
    (u + v).X = u.X + v.X := by rfl
@[simp] theorem MatrixHeisenberg.add_Y (u v : MatrixHeisenberg R n) :
    (u + v).Y = u.Y + v.Y := by rfl
@[simp] theorem MatrixHeisenberg.add_C (u v : MatrixHeisenberg R n) :
    (u + v).C = u.C + v.C := by rfl

@[simp] theorem MatrixHeisenberg.neg_X (u : MatrixHeisenberg R n) : (-u).X = -u.X := by rfl
@[simp] theorem MatrixHeisenberg.neg_Y (u : MatrixHeisenberg R n) : (-u).Y = -u.Y := by rfl
@[simp] theorem MatrixHeisenberg.neg_C (u : MatrixHeisenberg R n) : (-u).C = -u.C := by rfl

@[simp] theorem MatrixHeisenberg.sub_X (u v : MatrixHeisenberg R n) :
    (u - v).X = u.X - v.X := by rfl
@[simp] theorem MatrixHeisenberg.sub_Y (u v : MatrixHeisenberg R n) :
    (u - v).Y = u.Y - v.Y := by rfl
@[simp] theorem MatrixHeisenberg.sub_C (u v : MatrixHeisenberg R n) :
    (u - v).C = u.C - v.C := by rfl

omit [CommRing R] in
@[simp] theorem MatrixHeisenberg.smul_X {S : Type*} [SMul S R] (r : S)
    (u : MatrixHeisenberg R n) : (r • u).X = r • u.X := by rfl
omit [CommRing R] in
@[simp] theorem MatrixHeisenberg.smul_Y {S : Type*} [SMul S R] (r : S)
    (u : MatrixHeisenberg R n) : (r • u).Y = r • u.Y := by rfl
omit [CommRing R] in
@[simp] theorem MatrixHeisenberg.smul_C {S : Type*} [SMul S R] (r : S)
    (u : MatrixHeisenberg R n) : (r • u).C = r • u.C := by rfl

instance instAddCommGroupMatrixHeisenberg : AddCommGroup (MatrixHeisenberg R n) where
  add_assoc u v w := by ext <;> simp [add_assoc]
  zero_add u := by ext <;> simp
  add_zero u := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by ext <;> simp
  add_comm u v := by ext <;> simp [add_comm]
  sub_eq_add_neg u v := by ext <;> simp [sub_eq_add_neg]

instance instModuleMatrixHeisenberg : Module R (MatrixHeisenberg R n) where
  one_smul u := by ext <;> simp
  mul_smul r s u := by ext <;> simp [mul_assoc]
  smul_zero r := by ext <;> simp
  smul_add r u v := by ext <;> simp [mul_add]
  add_smul r s u := by ext <;> simp [add_mul]
  zero_smul u := by ext <;> simp

instance instBracketMatrixHeisenberg : Bracket (MatrixHeisenberg R n) (MatrixHeisenberg R n) where
  bracket u v := ⟨0, 0, matrixSymplecticForm u.X u.Y v.X v.Y⟩

@[simp]
theorem MatrixHeisenberg.lie_X (u v : MatrixHeisenberg R n) : ⁅u, v⁆.X = 0 := by rfl
@[simp]
theorem MatrixHeisenberg.lie_Y (u v : MatrixHeisenberg R n) : ⁅u, v⁆.Y = 0 := by rfl
@[simp]
theorem MatrixHeisenberg.lie_C (u v : MatrixHeisenberg R n) :
    ⁅u, v⁆.C = (u.X * v.Yᵀ - v.X * u.Yᵀ).trace := by rfl

instance instLieRingMatrixHeisenberg : LieRing (MatrixHeisenberg R n) where
  add_lie u v w := by
    ext
    · simp
    · simp
    · simp only [MatrixHeisenberg.lie_C, MatrixHeisenberg.add_X, MatrixHeisenberg.add_Y,
        MatrixHeisenberg.add_C, add_mul, Matrix.transpose_add, mul_add,
        Matrix.trace_sub, Matrix.trace_add]
      ring
  lie_add u v w := by
    ext
    · simp
    · simp
    · simp only [MatrixHeisenberg.lie_C, MatrixHeisenberg.add_X, MatrixHeisenberg.add_Y,
        MatrixHeisenberg.add_C, add_mul, Matrix.transpose_add, mul_add,
        Matrix.trace_sub, Matrix.trace_add]
      ring
  lie_self u := by ext <;> simp
  leibniz_lie u v w := by ext <;> simp

instance instLieAlgebraMatrixHeisenberg : LieAlgebra R (MatrixHeisenberg R n) where
  lie_smul r u v := by
    ext <;> simp [Matrix.transpose_smul, Matrix.trace_sub, Matrix.trace_smul, mul_sub]

/-- Generator `X_{ij}` of `MatrixHeisenberg R n`. -/
def heisX (i j : Fin n) : MatrixHeisenberg R n :=
  ⟨Matrix.single i j 1, 0, 0⟩

/-- Generator `Y_{ij}` of `MatrixHeisenberg R n`. -/
def heisY (i j : Fin n) : MatrixHeisenberg R n :=
  ⟨0, Matrix.single i j 1, 0⟩

/-- Central generator `C` of `MatrixHeisenberg R n`. -/
def heisC : MatrixHeisenberg R n :=
  ⟨0, 0, 1⟩

@[simp] theorem heisX_X (i j : Fin n) :
    (heisX i j : MatrixHeisenberg R n).X = Matrix.single i j 1 := by rfl
@[simp] theorem heisX_Y (i j : Fin n) : (heisX i j : MatrixHeisenberg R n).Y = 0 := by rfl
@[simp] theorem heisX_C (i j : Fin n) : (heisX i j : MatrixHeisenberg R n).C = 0 := by rfl

@[simp] theorem heisY_X (i j : Fin n) : (heisY i j : MatrixHeisenberg R n).X = 0 := by rfl
@[simp] theorem heisY_Y (i j : Fin n) :
    (heisY i j : MatrixHeisenberg R n).Y = Matrix.single i j 1 := by rfl
@[simp] theorem heisY_C (i j : Fin n) : (heisY i j : MatrixHeisenberg R n).C = 0 := by rfl

@[simp] theorem heisC_X : (heisC : MatrixHeisenberg R n).X = 0 := by rfl
@[simp] theorem heisC_Y : (heisC : MatrixHeisenberg R n).Y = 0 := by rfl
@[simp] theorem heisC_C : (heisC : MatrixHeisenberg R n).C = 1 := by rfl

private lemma trace_single_mul_single_transpose (i j k l : Fin n) :
    (Matrix.single i j (1 : R) * (Matrix.single k l (1 : R))ᵀ).trace =
      if i = k ∧ j = l then 1 else 0 := by
  rw [Matrix.transpose_single]
  by_cases hjl : j = l
  · subst hjl
    rw [Matrix.single_mul_single_same, mul_one]
    by_cases hik : i = k
    · subst hik
      simp [Matrix.trace, Matrix.diag, Matrix.single]
    · simp only [hik, false_and, ↓reduceIte, Matrix.trace, Matrix.diag, Matrix.single,
        Matrix.of_apply]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      split_ifs with h
      · exact absurd (h.1.trans h.2.symm) hik
      · rfl
  · rw [Matrix.single_mul_single_of_ne (h := hjl)]
    simp [hjl]

/-- Commutation relation `[X_{ij}, X_{kl}] = 0` (`main.tex` eq. `(987)`). -/
@[simp]
theorem heis_lie_X_X (i j k l : Fin n) :
    ⁅(heisX i j : MatrixHeisenberg R n), (heisX k l : MatrixHeisenberg R n)⁆ =
      (0 : MatrixHeisenberg R n) := by
  ext <;> simp

/-- Commutation relation `[Y_{ij}, Y_{kl}] = 0` (`main.tex` eq. `(988)`). -/
@[simp]
theorem heis_lie_Y_Y (i j k l : Fin n) :
    ⁅(heisY i j : MatrixHeisenberg R n), (heisY k l : MatrixHeisenberg R n)⁆ =
      (0 : MatrixHeisenberg R n) := by
  ext <;> simp

/-- Canonical commutation relation `[X_{ij}, Y_{kl}] = δ_{ik} δ_{jl} C` (`main.tex` eq. `(989)`). -/
theorem heis_lie_X_Y (i j k l : Fin n) :
    ⁅(heisX i j : MatrixHeisenberg R n), (heisY k l : MatrixHeisenberg R n)⁆ =
      (if i = k ∧ j = l then (1 : R) else 0) • (heisC : MatrixHeisenberg R n) := by
  by_cases h : i = k ∧ j = l
  · ext
    · simp [h]
    · simp [h]
    · simp only [MatrixHeisenberg.lie_C, heisX_X, heisY_Y, heisY_X, heisX_Y, Matrix.zero_mul,
        sub_zero, trace_single_mul_single_transpose, h, MatrixHeisenberg.smul_C,
        heisC_C, smul_eq_mul, mul_one]
  · ext
    · simp [h]
    · simp [h]
    · simp only [MatrixHeisenberg.lie_C, heisX_X, heisY_Y, heisY_X, heisX_Y, Matrix.zero_mul,
        sub_zero, trace_single_mul_single_transpose, h, MatrixHeisenberg.smul_C,
        heisC_C, smul_eq_mul, mul_one]

@[simp]
theorem heis_lie_C_right (u : MatrixHeisenberg R n) :
    ⁅u, (heisC : MatrixHeisenberg R n)⁆ = 0 := by
  ext <;> simp

@[simp]
theorem heis_lie_C_left (u : MatrixHeisenberg R n) :
    ⁅(heisC : MatrixHeisenberg R n), u⁆ = 0 := by
  ext <;> simp

private lemma MatrixHeisenberg.sum_X {ι : Type*} (s : Finset ι)
    (f : ι → MatrixHeisenberg R n) : (∑ i ∈ s, f i).X = ∑ i ∈ s, (f i).X := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

private lemma MatrixHeisenberg.sum_Y {ι : Type*} (s : Finset ι)
    (f : ι → MatrixHeisenberg R n) : (∑ i ∈ s, f i).Y = ∑ i ∈ s, (f i).Y := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

private lemma MatrixHeisenberg.sum_C {ι : Type*} (s : Finset ι)
    (f : ι → MatrixHeisenberg R n) : (∑ i ∈ s, f i).C = ∑ i ∈ s, (f i).C := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

/-- Basis expansion of every element of `MatrixHeisenberg R n` in terms of `X_{ij}, Y_{ij}, C`. -/
theorem MatrixHeisenberg.eq_sum_generators (u : MatrixHeisenberg R n) :
    u = (∑ i : Fin n, ∑ j : Fin n, u.X i j • heisX i j) +
        (∑ i : Fin n, ∑ j : Fin n, u.Y i j • heisY i j) +
        u.C • heisC := by
  ext p q
  · simp only [MatrixHeisenberg.add_X, MatrixHeisenberg.smul_X, heisC_X, smul_zero, add_zero,
      MatrixHeisenberg.sum_X, heisX_X, heisY_X, Finset.sum_const_zero, Matrix.add_apply,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro j _ hj; simp [hj]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hi]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  · simp only [MatrixHeisenberg.add_Y, MatrixHeisenberg.smul_Y, heisC_Y, smul_zero, add_zero,
      MatrixHeisenberg.sum_Y, heisX_Y, heisY_Y, Finset.sum_const_zero, zero_add,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro j _ hj; simp [hj]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hi]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  · simp [MatrixHeisenberg.sum_C]

end MatrixHeisenbergInstances

/-! ### 2. Semidirect sum `𝔥𝔤𝔩_n = (𝔤𝔩_n ⊕ 𝔤𝔩_n) ⋊ ℋ^{(n)}` -/

section SemidirectHgl

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Action of `(A, B) ∈ 𝔤𝔩_n(R) × 𝔤𝔩_n(R)` by Lie derivations on `MatrixHeisenberg R n`, sending
`(X, Y, C) ↦ (-Aᵀ X + X Bᵀ, A Y - Y B, 0)` (`main.tex` eqs. `(1006)`–`(1012)`). -/
def glProdDerivation (R : Type*) (n : ℕ) [CommRing R] :
    (Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) →ₗ⁅R⁆
      LieDerivation R (MatrixHeisenberg R n) (MatrixHeisenberg R n) where
  toFun p :=
    { toFun := fun u ↦ ⟨-(p.1ᵀ * u.X) + u.X * p.2ᵀ, p.1 * u.Y - u.Y * p.2, 0⟩
      map_add' := fun u v ↦ by
        ext
        · change (-(p.1ᵀ * (u.X + v.X)) + (u.X + v.X) * p.2ᵀ) _ _ =
            (-(p.1ᵀ * u.X) + u.X * p.2ᵀ + (-(p.1ᵀ * v.X) + v.X * p.2ᵀ)) _ _
          refine congrFun (congrFun ?_ _) _
          simp only [mul_add, add_mul, neg_add]; abel
        · change (p.1 * (u.Y + v.Y) - (u.Y + v.Y) * p.2) _ _ =
            ((p.1 * u.Y - u.Y * p.2) + (p.1 * v.Y - v.Y * p.2)) _ _
          refine congrFun (congrFun ?_ _) _
          simp only [mul_add, add_mul]; abel
        · change (0 : R) = 0 + 0; simp
      map_smul' := fun r u ↦ by
        ext <;> simp [mul_add, mul_sub]
      leibniz' := fun u v ↦ by
        ext a b
        · change (-(p.1ᵀ * (0 : Matrix (Fin n) (Fin n) R)) +
              (0 : Matrix (Fin n) (Fin n) R) * p.2ᵀ) a b = 0 - 0
          simp
        · change (p.1 * (0 : Matrix (Fin n) (Fin n) R) -
              (0 : Matrix (Fin n) (Fin n) R) * p.2) a b = 0 - 0
          simp
        · change (0 : R) =
            (u.X * (p.1 * v.Y - v.Y * p.2)ᵀ - (-(p.1ᵀ * v.X) + v.X * p.2ᵀ) * u.Yᵀ).trace -
            (v.X * (p.1 * u.Y - u.Y * p.2)ᵀ - (-(p.1ᵀ * u.X) + u.X * p.2ᵀ) * v.Yᵀ).trace
          have h1 : (p.1ᵀ * (u.X * v.Yᵀ)).trace = (u.X * (v.Yᵀ * p.1ᵀ)).trace := by
            rw [Matrix.trace_mul_comm p.1ᵀ (u.X * v.Yᵀ), Matrix.mul_assoc]
          have h2 : (p.1ᵀ * (v.X * u.Yᵀ)).trace = (v.X * (u.Yᵀ * p.1ᵀ)).trace := by
            rw [Matrix.trace_mul_comm p.1ᵀ (v.X * u.Yᵀ), Matrix.mul_assoc]
          simp only [Matrix.transpose_sub, Matrix.transpose_mul, add_mul, mul_sub, neg_mul,
            Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg, Matrix.mul_assoc] at h1 h2 ⊢
          rw [h1, h2]
          ring }
  map_add' p q := by
    ext u : 1
    ext
    · change (-((p.1 + q.1)ᵀ * u.X) + u.X * (p.2 + q.2)ᵀ) _ _ =
        ((-(p.1ᵀ * u.X) + u.X * p.2ᵀ) + (-(q.1ᵀ * u.X) + u.X * q.2ᵀ)) _ _
      refine congrFun (congrFun ?_ _) _
      simp only [Matrix.transpose_add, add_mul, mul_add, neg_add]; abel
    · change ((p.1 + q.1) * u.Y - u.Y * (p.2 + q.2)) _ _ =
        ((p.1 * u.Y - u.Y * p.2) + (q.1 * u.Y - u.Y * q.2)) _ _
      refine congrFun (congrFun ?_ _) _
      simp only [add_mul, mul_add]; abel
    · change (0 : R) = 0 + 0; simp
  map_smul' r p := by
    ext u : 1
    ext
    · change (-((r • p.1)ᵀ * u.X) + u.X * (r • p.2)ᵀ) _ _ =
        r * (-(p.1ᵀ * u.X) + u.X * p.2ᵀ) _ _
      simp [Matrix.transpose_smul, mul_add]
    · change ((r • p.1) * u.Y - u.Y * (r • p.2)) _ _ = r * (p.1 * u.Y - u.Y * p.2) _ _
      simp [mul_sub]
    · change (0 : R) = r * 0
      simp
  map_lie' {p q} := by
    ext u : 1
    ext
    · change (-((p.1 * q.1 - q.1 * p.1)ᵀ * u.X) + u.X * (p.2 * q.2 - q.2 * p.2)ᵀ) _ _ =
        ((-(p.1ᵀ * (-(q.1ᵀ * u.X) + u.X * q.2ᵀ)) + (-(q.1ᵀ * u.X) + u.X * q.2ᵀ) * p.2ᵀ) -
          (-(q.1ᵀ * (-(p.1ᵀ * u.X) + u.X * p.2ᵀ)) + (-(p.1ᵀ * u.X) + u.X * p.2ᵀ) * q.2ᵀ)) _ _
      refine congrFun (congrFun ?_ _) _
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, sub_mul, mul_sub, mul_add, add_mul,
        mul_neg, neg_mul, neg_add_rev, neg_neg, Matrix.mul_assoc]
      abel
    · change ((p.1 * q.1 - q.1 * p.1) * u.Y - u.Y * (p.2 * q.2 - q.2 * p.2)) _ _ =
        ((p.1 * (q.1 * u.Y - u.Y * q.2) - (q.1 * u.Y - u.Y * q.2) * p.2) -
          (q.1 * (p.1 * u.Y - u.Y * p.2) - (p.1 * u.Y - u.Y * p.2) * q.2)) _ _
      refine congrFun (congrFun ?_ _) _
      simp only [sub_mul, mul_sub, Matrix.mul_assoc]
      abel
    · change (0 : R) = 0 - 0
      simp

@[simp]
theorem glProdDerivation_apply_X {R : Type*} [CommRing R] {n : ℕ}
    (p : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) (u : MatrixHeisenberg R n) :
    (glProdDerivation R n p u).X = -(p.1ᵀ * u.X) + u.X * p.2ᵀ := by rfl

@[simp]
theorem glProdDerivation_apply_Y {R : Type*} [CommRing R] {n : ℕ}
    (p : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) (u : MatrixHeisenberg R n) :
    (glProdDerivation R n p u).Y = p.1 * u.Y - u.Y * p.2 := by rfl

@[simp]
theorem glProdDerivation_apply_C {R : Type*} [CommRing R] {n : ℕ}
    (p : Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) (u : MatrixHeisenberg R n) :
    (glProdDerivation R n p u).C = 0 := by rfl

/-- The Lie algebra `𝔥𝔤𝔩_n = (𝔤𝔩_n ⊕ 𝔤𝔩_n) ⋊ ℋ^{(n)}` defined as the canonical Mathlib semidirect
sum `MatrixHeisenberg R n ⋊⁅glProdDerivation R n⁆ (Mat_n(R) × Mat_n(R))`
(`main.tex` eqs. `(991)`–`(1015)`, `(1141)`–`(1145)`). -/
abbrev HglLieAlgebra (R : Type*) (n : ℕ) [CommRing R] :=
  LieAlgebra.SemiDirectSum (MatrixHeisenberg R n)
    (Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) (glProdDerivation R n)

section HglGenerators

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Left `𝔤𝔩_n` elementary generator `e^L_{ij} ∈ 𝔥𝔤𝔩_n`. -/
def hglEL (i j : Fin n) : HglLieAlgebra R n :=
  LieAlgebra.SemiDirectSum.inr (glProdDerivation R n) (Matrix.single i j 1, 0)

/-- Right `𝔤𝔩_n` elementary generator `e^R_{ij} ∈ 𝔥𝔤𝔩_n`. -/
def hglER (i j : Fin n) : HglLieAlgebra R n :=
  LieAlgebra.SemiDirectSum.inr (glProdDerivation R n) (0, Matrix.single i j 1)

/-- Heisenberg generator `X_{ij} ∈ 𝔥𝔤𝔩_n`. -/
def hglX (i j : Fin n) : HglLieAlgebra R n :=
  LieAlgebra.SemiDirectSum.inl (glProdDerivation R n) (heisX i j)

/-- Heisenberg generator `Y_{ij} ∈ 𝔥𝔤𝔩_n`. -/
def hglY (i j : Fin n) : HglLieAlgebra R n :=
  LieAlgebra.SemiDirectSum.inl (glProdDerivation R n) (heisY i j)

/-- Central Heisenberg generator `C ∈ 𝔥𝔤𝔩_n`. -/
def hglC : HglLieAlgebra R n :=
  LieAlgebra.SemiDirectSum.inl (glProdDerivation R n) heisC

/-- Left orthogonal generator `K^L_{ij} = e^L_{ij} - e^L_{ji} ∈ 𝔥𝔤𝔩_n` (`main.tex` L1148). -/
def hglKL (i j : Fin n) : HglLieAlgebra R n :=
  hglEL i j - hglEL j i

/-- Right orthogonal generator `K^R_{ij} = e^R_{ij} - e^R_{ji} ∈ 𝔥𝔤𝔩_n` (`main.tex` L1148). -/
def hglKR (i j : Fin n) : HglLieAlgebra R n :=
  hglER i j - hglER j i

theorem hglEL_def (i j : Fin n) :
    (hglEL i j : HglLieAlgebra R n) =
      LieAlgebra.SemiDirectSum.inr (glProdDerivation R n) (Matrix.single i j 1, 0) := by rfl

theorem hglER_def (i j : Fin n) :
    (hglER i j : HglLieAlgebra R n) =
      LieAlgebra.SemiDirectSum.inr (glProdDerivation R n) (0, Matrix.single i j 1) := by rfl

theorem hglX_def (i j : Fin n) :
    (hglX i j : HglLieAlgebra R n) =
      LieAlgebra.SemiDirectSum.inl (glProdDerivation R n) (heisX i j) := by rfl

theorem hglY_def (i j : Fin n) :
    (hglY i j : HglLieAlgebra R n) =
      LieAlgebra.SemiDirectSum.inl (glProdDerivation R n) (heisY i j) := by rfl

theorem hglC_def :
    (hglC : HglLieAlgebra R n) =
      LieAlgebra.SemiDirectSum.inl (glProdDerivation R n) heisC := by rfl

theorem hglKL_def (i j : Fin n) :
    (hglKL i j : HglLieAlgebra R n) = hglEL i j - hglEL j i := by rfl

theorem hglKR_def (i j : Fin n) :
    (hglKR i j : HglLieAlgebra R n) = hglER i j - hglER j i := by rfl

lemma single_mul_single_eq_ite (i j k l : Fin n) :
    Matrix.single i j (1 : R) * Matrix.single k l (1 : R) =
      (if j = k then (1 : R) else 0) • Matrix.single i l (1 : R) := by
  by_cases hjk : j = k
  · subst hjk
    simp [Matrix.single_mul_single_same]
  · rw [Matrix.single_mul_single_of_ne (h := hjk)]
    simp [hjk]

/-- `[X_{ij}, X_{kl}] = 0` in `𝔥𝔤𝔩_n` (`main.tex` eq. `(987)`). -/
theorem hgl_lie_X_X (i j k l : Fin n) :
    ⁅(hglX i j : HglLieAlgebra R n), (hglX k l : HglLieAlgebra R n)⁆ =
      (0 : HglLieAlgebra R n) := by
  rw [hglX, hglX, ← LieHom.map_lie, heis_lie_X_X, map_zero]

/-- `[Y_{ij}, Y_{kl}] = 0` in `𝔥𝔤𝔩_n` (`main.tex` eq. `(988)`). -/
theorem hgl_lie_Y_Y (i j k l : Fin n) :
    ⁅(hglY i j : HglLieAlgebra R n), (hglY k l : HglLieAlgebra R n)⁆ =
      (0 : HglLieAlgebra R n) := by
  rw [hglY, hglY, ← LieHom.map_lie, heis_lie_Y_Y, map_zero]

/-- `[X_{ij}, Y_{kl}] = δ_{ik} δ_{jl} C` in `𝔥𝔤𝔩_n` (`main.tex` eq. `(989)`). -/
theorem hgl_lie_X_Y (i j k l : Fin n) :
    ⁅(hglX i j : HglLieAlgebra R n), (hglY k l : HglLieAlgebra R n)⁆ =
      (if i = k ∧ j = l then (1 : R) else 0) • (hglC : HglLieAlgebra R n) := by
  rw [hglX, hglY, hglC, ← LieHom.map_lie, heis_lie_X_Y, map_smul]

/-- `C` lies in the center of `𝔥𝔤𝔩_n` (`main.tex` eq. `(1003)`). -/
theorem hgl_lie_C_right (z : HglLieAlgebra R n) :
    ⁅z, (hglC : HglLieAlgebra R n)⁆ = 0 := by
  rcases z with ⟨u, p⟩
  simp only [hglC, LieAlgebra.SemiDirectSum.inl_eq_mk, LieAlgebra.SemiDirectSum.lie_eq_mk,
    heis_lie_C_right, map_zero, LieDerivation.zero_apply, sub_zero, lie_zero]
  ext a b
  · change ((0 : Matrix (Fin n) (Fin n) R) +
        (-(p.1ᵀ * (0 : Matrix (Fin n) (Fin n) R)) + (0 : Matrix (Fin n) (Fin n) R) * p.2ᵀ)) a b = 0
    simp
  · change ((0 : Matrix (Fin n) (Fin n) R) +
        (p.1 * (0 : Matrix (Fin n) (Fin n) R) - (0 : Matrix (Fin n) (Fin n) R) * p.2)) a b = 0
    simp
  · change (0 : R) + 0 = 0
    simp
  · rfl
  · rfl

theorem hgl_lie_C_left (z : HglLieAlgebra R n) :
    ⁅(hglC : HglLieAlgebra R n), z⁆ = 0 := by
  rw [← lie_skew, hgl_lie_C_right, neg_zero]

/-- `[e^L_{ij}, e^L_{kl}] = δ_{jk} e^L_{il} - δ_{il} e^L_{kj}` (`main.tex` eq. `(1000)`). -/
theorem hgl_lie_EL_EL (i j k l : Fin n) :
    ⁅(hglEL i j : HglLieAlgebra R n), (hglEL k l : HglLieAlgebra R n)⁆ =
      (if j = k then (1 : R) else 0) • (hglEL i l : HglLieAlgebra R n) -
        (if l = i then (1 : R) else 0) • (hglEL k j : HglLieAlgebra R n) := by
  rw [hglEL, hglEL, hglEL, hglEL, ← LieHom.map_lie, ← map_smul, ← map_smul, ← map_sub]
  congr 1
  ext a b
  · change ((Matrix.single i j (1 : R) * Matrix.single k l (1 : R)) -
      (Matrix.single k l (1 : R) * Matrix.single i j (1 : R))) a b = _
    rw [single_mul_single_eq_ite, single_mul_single_eq_ite]
    by_cases h1 : j = k <;> by_cases h2 : l = i <;> simp [h1, h2]
  · change ((0 : Matrix (Fin n) (Fin n) R) * (0 : Matrix (Fin n) (Fin n) R) -
      (0 : Matrix (Fin n) (Fin n) R) * (0 : Matrix (Fin n) (Fin n) R)) a b = _
    by_cases h1 : j = k <;> by_cases h2 : l = i <;> simp [h1, h2]

/-- `[e^R_{ij}, e^R_{kl}] = δ_{jk} e^R_{il} - δ_{il} e^R_{kj}` (`main.tex` eq. `(1000)`). -/
theorem hgl_lie_ER_ER (i j k l : Fin n) :
    ⁅(hglER i j : HglLieAlgebra R n), (hglER k l : HglLieAlgebra R n)⁆ =
      (if j = k then (1 : R) else 0) • (hglER i l : HglLieAlgebra R n) -
        (if l = i then (1 : R) else 0) • (hglER k j : HglLieAlgebra R n) := by
  rw [hglER, hglER, hglER, hglER, ← LieHom.map_lie, ← map_smul, ← map_smul, ← map_sub]
  congr 1
  ext a b
  · change ((0 : Matrix (Fin n) (Fin n) R) * (0 : Matrix (Fin n) (Fin n) R) -
      (0 : Matrix (Fin n) (Fin n) R) * (0 : Matrix (Fin n) (Fin n) R)) a b = _
    by_cases h1 : j = k <;> by_cases h2 : l = i <;> simp [h1, h2]
  · change ((Matrix.single i j (1 : R) * Matrix.single k l (1 : R)) -
      (Matrix.single k l (1 : R) * Matrix.single i j (1 : R))) a b = _
    rw [single_mul_single_eq_ite, single_mul_single_eq_ite]
    by_cases h1 : j = k <;> by_cases h2 : l = i <;> simp [h1, h2]

/-- `[e^L_{ij}, e^R_{kl}] = 0` (`main.tex` eq. `(1002)`). -/
theorem hgl_lie_EL_ER (i j k l : Fin n) :
    ⁅(hglEL i j : HglLieAlgebra R n), (hglER k l : HglLieAlgebra R n)⁆ =
      (0 : HglLieAlgebra R n) := by
  simp [hglEL, hglER]

/-- `[e^L_{ij}, X_{kl}] = -δ_{ik} X_{jl}` (`main.tex` eq. `(1006)`). -/
theorem hgl_lie_EL_X (i j k l : Fin n) :
    ⁅(hglEL i j : HglLieAlgebra R n), (hglX k l : HglLieAlgebra R n)⁆ =
      -(if i = k then (1 : R) else 0) • (hglX j l : HglLieAlgebra R n) := by
  simp only [hglEL, hglX, LieAlgebra.SemiDirectSum.inr_eq_mk, LieAlgebra.SemiDirectSum.inl_eq_mk,
    LieAlgebra.SemiDirectSum.lie_eq_mk, LieAlgebra.SemiDirectSum.smul_eq_mk,
    zero_lie, zero_add, map_zero, sub_zero, lie_zero]
  ext a b
  · change (-((Matrix.single i j (1 : R))ᵀ * Matrix.single k l (1 : R)) +
      Matrix.single k l (1 : R) * (0 : Matrix (Fin n) (Fin n) R)ᵀ) a b =
      ((-if i = k then (1 : R) else 0) • Matrix.single j l (1 : R)) a b
    rw [Matrix.transpose_single, single_mul_single_eq_ite]
    by_cases h : i = k <;> simp [h]
  · change ((Matrix.single i j (1 : R) * (0 : Matrix (Fin n) (Fin n) R)) -
      (0 : Matrix (Fin n) (Fin n) R) * (0 : Matrix (Fin n) (Fin n) R)) a b =
      ((-if i = k then (1 : R) else 0) • (0 : Matrix (Fin n) (Fin n) R)) a b
    simp
  · change (0 : R) = (-if i = k then (1 : R) else 0) * 0
    simp
  · change (0 : Matrix (Fin n) (Fin n) R) a b =
      ((-if i = k then (1 : R) else 0) • (0 : Matrix (Fin n) (Fin n) R)) a b
    simp
  · change (0 : Matrix (Fin n) (Fin n) R) a b =
      ((-if i = k then (1 : R) else 0) • (0 : Matrix (Fin n) (Fin n) R)) a b
    simp

/-- `[e^L_{ij}, Y_{kl}] = δ_{jk} Y_{il}` (`main.tex` eq. `(1007)`). -/
theorem hgl_lie_EL_Y (i j k l : Fin n) :
    ⁅(hglEL i j : HglLieAlgebra R n), (hglY k l : HglLieAlgebra R n)⁆ =
      (if j = k then (1 : R) else 0) • (hglY i l : HglLieAlgebra R n) := by
  simp only [hglEL, hglY, LieAlgebra.SemiDirectSum.inr_eq_mk, LieAlgebra.SemiDirectSum.inl_eq_mk,
    LieAlgebra.SemiDirectSum.lie_eq_mk, LieAlgebra.SemiDirectSum.smul_eq_mk,
    zero_lie, zero_add, map_zero, sub_zero, lie_zero]
  ext a b
  · change (-((Matrix.single i j (1 : R))ᵀ * (0 : Matrix (Fin n) (Fin n) R)) +
      (0 : Matrix (Fin n) (Fin n) R) * (0 : Matrix (Fin n) (Fin n) R)ᵀ) a b =
      ((if j = k then (1 : R) else 0) • (0 : Matrix (Fin n) (Fin n) R)) a b
    simp
  · change (Matrix.single i j (1 : R) * Matrix.single k l (1 : R) -
      Matrix.single k l (1 : R) * (0 : Matrix (Fin n) (Fin n) R)) a b =
      ((if j = k then (1 : R) else 0) • Matrix.single i l (1 : R)) a b
    rw [single_mul_single_eq_ite]
    by_cases h : j = k <;> simp [h]
  · change (0 : R) = (if j = k then (1 : R) else 0) * 0
    simp
  · change (0 : Matrix (Fin n) (Fin n) R) a b =
      ((if j = k then (1 : R) else 0) • (0 : Matrix (Fin n) (Fin n) R)) a b
    simp
  · change (0 : Matrix (Fin n) (Fin n) R) a b =
      ((if j = k then (1 : R) else 0) • (0 : Matrix (Fin n) (Fin n) R)) a b
    simp

/-- `[e^R_{ij}, X_{kl}] = δ_{jl} X_{ki}` (`main.tex` eq. `(1010)`). -/
theorem hgl_lie_ER_X (i j k l : Fin n) :
    ⁅(hglER i j : HglLieAlgebra R n), (hglX k l : HglLieAlgebra R n)⁆ =
      (if j = l then (1 : R) else 0) • (hglX k i : HglLieAlgebra R n) := by
  simp only [hglER, hglX, LieAlgebra.SemiDirectSum.inr_eq_mk, LieAlgebra.SemiDirectSum.inl_eq_mk,
    LieAlgebra.SemiDirectSum.lie_eq_mk, LieAlgebra.SemiDirectSum.smul_eq_mk,
    zero_lie, zero_add, map_zero, sub_zero, lie_zero]
  ext a b
  · change (-((0 : Matrix (Fin n) (Fin n) R)ᵀ * Matrix.single k l (1 : R)) +
      Matrix.single k l (1 : R) * (Matrix.single i j (1 : R))ᵀ) a b =
      ((if j = l then (1 : R) else 0) • Matrix.single k i (1 : R)) a b
    rw [Matrix.transpose_single, single_mul_single_eq_ite]
    by_cases h : j = l <;> simp [h, eq_comm]
  · change ((0 : Matrix (Fin n) (Fin n) R) * (0 : Matrix (Fin n) (Fin n) R) -
      (0 : Matrix (Fin n) (Fin n) R) * Matrix.single i j (1 : R)) a b =
      ((if j = l then (1 : R) else 0) • (0 : Matrix (Fin n) (Fin n) R)) a b
    simp
  · change (0 : R) = (if j = l then (1 : R) else 0) * 0
    simp
  · change (0 : Matrix (Fin n) (Fin n) R) a b =
      ((if j = l then (1 : R) else 0) • (0 : Matrix (Fin n) (Fin n) R)) a b
    simp
  · change (0 : Matrix (Fin n) (Fin n) R) a b =
      ((if j = l then (1 : R) else 0) • (0 : Matrix (Fin n) (Fin n) R)) a b
    simp

/-- `[e^R_{ij}, Y_{kl}] = -δ_{il} Y_{kj}` (`main.tex` eq. `(1011)`). -/
theorem hgl_lie_ER_Y (i j k l : Fin n) :
    ⁅(hglER i j : HglLieAlgebra R n), (hglY k l : HglLieAlgebra R n)⁆ =
      -(if i = l then (1 : R) else 0) • (hglY k j : HglLieAlgebra R n) := by
  simp only [hglER, hglY, LieAlgebra.SemiDirectSum.inr_eq_mk, LieAlgebra.SemiDirectSum.inl_eq_mk,
    LieAlgebra.SemiDirectSum.lie_eq_mk, LieAlgebra.SemiDirectSum.smul_eq_mk,
    zero_lie, zero_add, map_zero, sub_zero, lie_zero]
  ext a b
  · change (-((0 : Matrix (Fin n) (Fin n) R)ᵀ * (0 : Matrix (Fin n) (Fin n) R)) +
      (0 : Matrix (Fin n) (Fin n) R) * (Matrix.single i j (1 : R))ᵀ) a b =
      ((-if i = l then (1 : R) else 0) • (0 : Matrix (Fin n) (Fin n) R)) a b
    simp
  · change ((0 : Matrix (Fin n) (Fin n) R) * Matrix.single k l (1 : R) -
      Matrix.single k l (1 : R) * Matrix.single i j (1 : R)) a b =
      ((-if i = l then (1 : R) else 0) • Matrix.single k j (1 : R)) a b
    rw [single_mul_single_eq_ite]
    by_cases h : i = l <;> simp [h, eq_comm]
  · change (0 : R) = (-if i = l then (1 : R) else 0) * 0
    simp
  · change (0 : Matrix (Fin n) (Fin n) R) a b =
      ((-if i = l then (1 : R) else 0) • (0 : Matrix (Fin n) (Fin n) R)) a b
    simp
  · change (0 : Matrix (Fin n) (Fin n) R) a b =
      ((-if i = l then (1 : R) else 0) • (0 : Matrix (Fin n) (Fin n) R)) a b
    simp

/-- Left spherical subalgebra relation `[e^L_{ij} - e^L_{ji}, X_{kl} + α Y_{kl}] =
δ_{jk} (X_{il} + α Y_{il}) - δ_{ik} (X_{jl} + α Y_{jl})` (`main.tex` eq. `(1160)`–`(1162)`). -/
theorem hgl_lie_KL_linearComb (i j k l : Fin n) (α : R) :
    ⁅(hglKL i j : HglLieAlgebra R n),
        (hglX k l : HglLieAlgebra R n) + α • (hglY k l : HglLieAlgebra R n)⁆ =
      (if j = k then (1 : R) else 0) •
          ((hglX i l : HglLieAlgebra R n) + α • (hglY i l : HglLieAlgebra R n)) -
        (if i = k then (1 : R) else 0) •
          ((hglX j l : HglLieAlgebra R n) + α • (hglY j l : HglLieAlgebra R n)) := by
  rw [hglKL, sub_lie, lie_add, lie_add, lie_smul, lie_smul,
    hgl_lie_EL_X, hgl_lie_EL_X, hgl_lie_EL_Y, hgl_lie_EL_Y]
  simp only [smul_add, neg_smul, smul_smul, mul_comm α]
  abel

/-- Right spherical subalgebra relation `[e^R_{ij} - e^R_{ji}, X_{kl} + α Y_{kl}] =
-δ_{il} (X_{kj} + α Y_{kj}) + δ_{jl} (X_{ki} + α Y_{ki})` (`main.tex` eq. `(1163)`–`(1165)`). -/
theorem hgl_lie_KR_linearComb (i j k l : Fin n) (α : R) :
    ⁅(hglKR i j : HglLieAlgebra R n),
        (hglX k l : HglLieAlgebra R n) + α • (hglY k l : HglLieAlgebra R n)⁆ =
      -(if i = l then (1 : R) else 0) •
          ((hglX k j : HglLieAlgebra R n) + α • (hglY k j : HglLieAlgebra R n)) +
        (if j = l then (1 : R) else 0) •
          ((hglX k i : HglLieAlgebra R n) + α • (hglY k i : HglLieAlgebra R n)) := by
  rw [hglKR, sub_lie, lie_add, lie_add, lie_smul, lie_smul,
    hgl_lie_ER_X, hgl_lie_ER_X, hgl_lie_ER_Y, hgl_lie_ER_Y]
  simp only [smul_add, neg_smul, smul_neg, smul_smul, neg_mul, mul_comm α]
  abel

/-- Basis decomposition of any element of `HglLieAlgebra R n` into `X_{ij}, Y_{ij}, C, e^L_{ij},
e^R_{ij}`. -/
theorem HglLieAlgebra.eq_sum_generators (z : HglLieAlgebra R n) :
    z = (∑ i : Fin n, ∑ j : Fin n, z.left.X i j • hglX i j) +
        (∑ i : Fin n, ∑ j : Fin n, z.left.Y i j • hglY i j) +
        z.left.C • hglC +
        (∑ i : Fin n, ∑ j : Fin n, z.right.1 i j • hglEL i j) +
        (∑ i : Fin n, ∑ j : Fin n, z.right.2 i j • hglER i j) := by
  have hL : LieAlgebra.SemiDirectSum.inl (glProdDerivation R n) z.left =
      (∑ i : Fin n, ∑ j : Fin n, z.left.X i j • hglX i j) +
        (∑ i : Fin n, ∑ j : Fin n, z.left.Y i j • hglY i j) +
        z.left.C • hglC := by
    conv_lhs => rw [MatrixHeisenberg.eq_sum_generators z.left]
    simp only [map_add, map_sum, map_smul, hglX, hglY, hglC]
  have hM : ∀ A : Matrix (Fin n) (Fin n) R,
      A = ∑ i : Fin n, ∑ j : Fin n, A i j • Matrix.single i j (1 : R) := by
    intro A; ext p q
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro j _ hj; simp [hj]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hi]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  have hR : LieAlgebra.SemiDirectSum.inr (glProdDerivation R n) z.right =
      (∑ i : Fin n, ∑ j : Fin n, z.right.1 i j • hglEL i j) +
        (∑ i : Fin n, ∑ j : Fin n, z.right.2 i j • hglER i j) := by
    have hp : z.right = (z.right.1, 0) + (0, z.right.2) := by ext <;> simp
    have hp1 : (z.right.1, (0 : Matrix (Fin n) (Fin n) R)) =
        ∑ i : Fin n, ∑ j : Fin n, z.right.1 i j • (Matrix.single i j (1 : R), 0) := by
      ext p q
      · conv_lhs => rw [hM z.right.1]
        simp [Prod.fst_sum]
      · simp [Prod.snd_sum]
    have hp2 : ((0 : Matrix (Fin n) (Fin n) R), z.right.2) =
        ∑ i : Fin n, ∑ j : Fin n, z.right.2 i j • (0, Matrix.single i j (1 : R)) := by
      ext p q
      · simp [Prod.fst_sum]
      · conv_lhs => rw [hM z.right.2]
        simp [Prod.snd_sum]
    conv_lhs => rw [hp, hp1, hp2]
    simp only [map_add, map_sum, map_smul, hglEL, hglER]
  have hz : z = LieAlgebra.SemiDirectSum.inl (glProdDerivation R n) z.left +
      LieAlgebra.SemiDirectSum.inr (glProdDerivation R n) z.right := by
    ext <;> simp
  calc
    z = LieAlgebra.SemiDirectSum.inl (glProdDerivation R n) z.left +
        LieAlgebra.SemiDirectSum.inr (glProdDerivation R n) z.right := hz
    _ = ((∑ i : Fin n, ∑ j : Fin n, z.left.X i j • hglX i j) +
          (∑ i : Fin n, ∑ j : Fin n, z.left.Y i j • hglY i j) +
          z.left.C • hglC) +
        ((∑ i : Fin n, ∑ j : Fin n, z.right.1 i j • hglEL i j) +
          (∑ i : Fin n, ∑ j : Fin n, z.right.2 i j • hglER i j)) := by rw [hL, hR]
    _ = _ := by abel

end HglGenerators

/-! ### 3. Algebraic rank-one `𝔥𝔤𝔩₁ = 𝔤𝔩₁ ⋊ ℋ^{(1)}` (`main.tex` Section 3) -/

section RankOneAlgebraic

variable (R : Type*) [CommRing R]

/-- Derivation action of `𝔤𝔩₁ = R` on `ℋ^{(1)} = MatrixHeisenberg R 1`: `[H, X] = X`,
`[H, Y] = -Y`, `[H, C] = 0` (`main.tex` eq. `(850)`). -/
def gl1Derivation : R →ₗ⁅R⁆ LieDerivation R (MatrixHeisenberg R 1) (MatrixHeisenberg R 1) where
  toFun r :=
    { toFun := fun u ↦ ⟨r • u.X, -(r • u.Y), 0⟩
      map_add' := fun u v ↦ by
        ext
        · simp [mul_add]
        · simp; ring
        · simp
      map_smul' := fun s u ↦ by
        ext
        · change (r * (s * u.X _ _)) = s * (r * u.X _ _)
          ring
        · change -(r * (s * u.Y _ _)) = s * -(r * u.Y _ _)
          ring
        · change (0 : R) = s * 0
          simp
      leibniz' := fun u v ↦ by
        ext
        · change (r • (0 : Matrix (Fin 1) (Fin 1) R)) _ _ = 0 - 0
          simp
        · change -(r • (0 : Matrix (Fin 1) (Fin 1) R)) _ _ = 0 - 0
          simp
        · change (0 : R) = (u.X * (-(r • v.Y))ᵀ - (r • v.X) * u.Yᵀ).trace -
            (v.X * (-(r • u.Y))ᵀ - (r • u.X) * v.Yᵀ).trace
          simp only [Matrix.transpose_neg, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.mul_neg, Matrix.trace_sub, Matrix.trace_neg, Matrix.trace_smul]
          ring }
  map_add' r s := by
    ext u : 1
    ext
    · change (r + s) * u.X _ _ = r * u.X _ _ + s * u.X _ _
      ring
    · change -((r + s) * u.Y _ _) = -(r * u.Y _ _) + -(s * u.Y _ _)
      ring
    · change (0 : R) = 0 + 0
      simp
  map_smul' s r := by
    ext u : 1
    ext
    · change (s * r) * u.X _ _ = s * (r * u.X _ _)
      ring
    · change -((s * r) * u.Y _ _) = s * -(r * u.Y _ _)
      ring
    · change (0 : R) = s * 0
      simp
  map_lie' {r s} := by
    ext u : 1
    ext
    · change (r * s - s * r) * u.X _ _ = r * (s * u.X _ _) - s * (r * u.X _ _)
      ring
    · change -((r * s - s * r) * u.Y _ _) = -(r * -(s * u.Y _ _)) - -(s * -(r * u.Y _ _))
      ring
    · change (0 : R) = 0 - 0
      simp

/-- The algebraic rank-one hyperbolic harmonic oscillator Lie algebra
`𝔥𝔤𝔩₁ = 𝔤𝔩₁ ⋊ ℋ^{(1)}` (`main.tex` eqs. `(842)`, `(850)`–`(854)`). -/
abbrev Hgl1LieAlgebra :=
  LieAlgebra.SemiDirectSum (MatrixHeisenberg R 1) R (gl1Derivation R)

/-- Scaling generator `H ∈ 𝔥𝔤𝔩₁`. -/
def hgl1H : Hgl1LieAlgebra R := LieAlgebra.SemiDirectSum.inr (gl1Derivation R) 1

/-- Position generator `X ∈ 𝔥𝔤𝔩₁`. -/
def hgl1X : Hgl1LieAlgebra R := LieAlgebra.SemiDirectSum.inl (gl1Derivation R) (heisX 0 0)

/-- Momentum generator `Y ∈ 𝔥𝔤𝔩₁`. -/
def hgl1Y : Hgl1LieAlgebra R := LieAlgebra.SemiDirectSum.inl (gl1Derivation R) (heisY 0 0)

/-- Central generator `C ∈ 𝔥𝔤𝔩₁`. -/
def hgl1C : Hgl1LieAlgebra R := LieAlgebra.SemiDirectSum.inl (gl1Derivation R) heisC

@[simp]
theorem gl1Derivation_X (r : R) (u : MatrixHeisenberg R 1) :
    (gl1Derivation R r u).X = r • u.X := by rfl

@[simp]
theorem gl1Derivation_Y (r : R) (u : MatrixHeisenberg R 1) :
    (gl1Derivation R r u).Y = -(r • u.Y) := by rfl

@[simp]
theorem gl1Derivation_C (r : R) (u : MatrixHeisenberg R 1) :
    (gl1Derivation R r u).C = 0 := by rfl

theorem hgl1H_def : hgl1H R = LieAlgebra.SemiDirectSum.inr (gl1Derivation R) 1 := by rfl

theorem hgl1X_def : hgl1X R = LieAlgebra.SemiDirectSum.inl (gl1Derivation R) (heisX 0 0) := by rfl

theorem hgl1Y_def : hgl1Y R = LieAlgebra.SemiDirectSum.inl (gl1Derivation R) (heisY 0 0) := by rfl

theorem hgl1C_def : hgl1C R = LieAlgebra.SemiDirectSum.inl (gl1Derivation R) heisC := by rfl

theorem hgl1_lie_X_Y : ⁅hgl1X R, hgl1Y R⁆ = hgl1C R := by
  rw [hgl1X, hgl1Y, hgl1C, ← LieHom.map_lie, heis_lie_X_Y]
  simp

theorem hgl1_lie_H_X : ⁅hgl1H R, hgl1X R⁆ = hgl1X R := by
  simp only [hgl1H, hgl1X, LieAlgebra.SemiDirectSum.inr_eq_mk, LieAlgebra.SemiDirectSum.inl_eq_mk,
    LieAlgebra.SemiDirectSum.lie_eq_mk, zero_lie, zero_add, map_zero, sub_zero, lie_zero]
  ext
  · change ((1 : R) • Matrix.single (0 : Fin 1) 0 (1 : R)) _ _ = _
    simp
  · change -((1 : R) • (0 : Matrix (Fin 1) (Fin 1) R)) _ _ = 0
    simp
  · rfl
  · rfl

theorem hgl1_lie_H_Y : ⁅hgl1H R, hgl1Y R⁆ = -hgl1Y R := by
  simp only [hgl1H, hgl1Y, LieAlgebra.SemiDirectSum.inr_eq_mk, LieAlgebra.SemiDirectSum.inl_eq_mk,
    LieAlgebra.SemiDirectSum.lie_eq_mk, LieAlgebra.SemiDirectSum.neg_eq_mk, zero_lie, zero_add,
    map_zero, sub_zero, lie_zero]
  ext
  · change ((1 : R) • (0 : Matrix (Fin 1) (Fin 1) R)) _ _ = -0
    simp
  · change (-((1 : R) • Matrix.single (0 : Fin 1) 0 (1 : R))) _ _ = _
    simp
  · change (0 : R) = -0
    simp
  · change (0 : R) = -0
    simp

theorem hgl1_lie_H_C : ⁅hgl1H R, hgl1C R⁆ = 0 := by
  simp only [hgl1H, hgl1C, LieAlgebra.SemiDirectSum.inr_eq_mk, LieAlgebra.SemiDirectSum.inl_eq_mk,
    LieAlgebra.SemiDirectSum.lie_eq_mk, zero_lie, zero_add, map_zero, sub_zero, lie_zero]
  ext
  · change ((1 : R) • (0 : Matrix (Fin 1) (Fin 1) R)) _ _ = 0
    simp
  · change (-((1 : R) • (0 : Matrix (Fin 1) (Fin 1) R))) _ _ = 0
    simp
  · rfl
  · rfl

end RankOneAlgebraic

/-! ### 4. Central Ore localization API for universal enveloping algebras -/

section CentralOreUEA

variable (R : Type*) (n : ℕ) [CommRing R]

/-- Central element `ι(C) ∈ U(ℋ^{(n)})`. -/
def heisUEACentral : UniversalEnvelopingAlgebra R (MatrixHeisenberg R n) :=
  UniversalEnvelopingAlgebra.ι R heisC

/-- Central element `ι(C) ∈ U(𝔥𝔤𝔩_n)`. -/
def hglUEACentral : UniversalEnvelopingAlgebra R (HglLieAlgebra R n) :=
  UniversalEnvelopingAlgebra.ι R hglC

/-- Central element `ι(C) ∈ U(𝔥𝔤𝔩₁)`. -/
def hgl1UEACentral : UniversalEnvelopingAlgebra R (Hgl1LieAlgebra R) :=
  UniversalEnvelopingAlgebra.ι R (hgl1C R)

theorem heisUEACentral_mem_center :
    heisUEACentral R n ∈
      Submonoid.center (UniversalEnvelopingAlgebra R (MatrixHeisenberg R n)) := by
  have hcent : heisUEACentral R n ∈
      Subalgebra.center R (UniversalEnvelopingAlgebra R (MatrixHeisenberg R n)) := by
    rw [TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι]
    intro u
    rw [heisUEACentral, ← LieHom.map_lie, heis_lie_C_left, map_zero]
  exact hcent

theorem hglUEACentral_mem_center :
    hglUEACentral R n ∈
      Submonoid.center (UniversalEnvelopingAlgebra R (HglLieAlgebra R n)) := by
  have hcent : hglUEACentral R n ∈
      Subalgebra.center R (UniversalEnvelopingAlgebra R (HglLieAlgebra R n)) := by
    rw [TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι]
    intro z
    rw [hglUEACentral, ← LieHom.map_lie, hgl_lie_C_left, map_zero]
  exact hcent

theorem hgl1UEACentral_mem_center :
    hgl1UEACentral R ∈ Submonoid.center (UniversalEnvelopingAlgebra R (Hgl1LieAlgebra R)) := by
  have hcent : hgl1UEACentral R ∈
      Subalgebra.center R (UniversalEnvelopingAlgebra R (Hgl1LieAlgebra R)) := by
    rw [TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι]
    intro z
    rw [hgl1UEACentral, ← LieHom.map_lie]
    have h0 : ⁅hgl1C R, z⁆ = 0 := by
      rcases z with ⟨u, r⟩
      simp only [hgl1C, LieAlgebra.SemiDirectSum.inl_eq_mk, LieAlgebra.SemiDirectSum.lie_eq_mk,
        heis_lie_C_left, map_zero, LieDerivation.zero_apply, zero_add, zero_lie]
      ext
      · change (0 - r • (0 : Matrix (Fin 1) (Fin 1) R)) _ _ = 0
        simp
      · change (0 - -(r • (0 : Matrix (Fin 1) (Fin 1) R))) _ _ = 0
        simp
      · change (0 : R) - 0 = 0
        simp
      · rfl
    rw [h0, map_zero]
  exact hcent

/-- Multiplicative submonoid generated by `C` in `U(ℋ^{(n)})`. -/
abbrev heisCentralPowers : Submonoid (UniversalEnvelopingAlgebra R (MatrixHeisenberg R n)) :=
  Submonoid.powers (heisUEACentral R n)

/-- Multiplicative submonoid generated by `C` in `U(𝔥𝔤𝔩_n)`. -/
abbrev hglCentralPowers : Submonoid (UniversalEnvelopingAlgebra R (HglLieAlgebra R n)) :=
  Submonoid.powers (hglUEACentral R n)

/-- Multiplicative submonoid generated by `C` in `U(𝔥𝔤𝔩₁)`. -/
abbrev hgl1CentralPowers : Submonoid (UniversalEnvelopingAlgebra R (Hgl1LieAlgebra R)) :=
  Submonoid.powers (hgl1UEACentral R)

instance instOreSetHeisCentralPowers : OreSet (heisCentralPowers R n) :=
  OreLocalization.oreSetOfLeCenter
    (Submonoid.powers_le_center_of_mem_center (heisUEACentral_mem_center R n))

instance instOreSetHglCentralPowers : OreSet (hglCentralPowers R n) :=
  OreLocalization.oreSetOfLeCenter
    (Submonoid.powers_le_center_of_mem_center (hglUEACentral_mem_center R n))

instance instOreSetHgl1CentralPowers : OreSet (hgl1CentralPowers R) :=
  OreLocalization.oreSetOfLeCenter
    (Submonoid.powers_le_center_of_mem_center (hgl1UEACentral_mem_center R))

/-- Localized Heisenberg universal enveloping algebra `U(ℋ^{(n)})[C⁻¹]`. -/
abbrev LocalizedHeisUEA :=
  OreLocalization (heisCentralPowers R n) (UniversalEnvelopingAlgebra R (MatrixHeisenberg R n))

/-- Localized `𝔥𝔤𝔩_n` universal enveloping algebra `U(𝔥𝔤𝔩_n)[C⁻¹]`. -/
abbrev LocalizedHglUEA :=
  OreLocalization (hglCentralPowers R n) (UniversalEnvelopingAlgebra R (HglLieAlgebra R n))

/-- Localized `𝔥𝔤𝔩₁` universal enveloping algebra `U(𝔥𝔤𝔩₁)[C⁻¹]`. -/
abbrev LocalizedHgl1UEA :=
  OreLocalization (hgl1CentralPowers R) (UniversalEnvelopingAlgebra R (Hgl1LieAlgebra R))

/-- Universal lift of an `R`-algebra homomorphism out of a central Ore localization `A[S⁻¹]`. -/
def centralOreLiftAlgHom {A T : Type*} [Ring A] [Algebra R A] [Ring T] [Algebra R T]
    {S : Submonoid A} [OreSet S] (f : A →ₐ[R] T) (fS : S →* Tˣ)
    (hf : ∀ s : S, f s = fS s) : OreLocalization S A →ₐ[R] T :=
  { OreLocalization.universalHom f.toRingHom fS hf with
    commutes' := fun r ↦ by
      change OreLocalization.universalHom f.toRingHom fS hf
        (OreLocalization.numeratorRingHom (algebraMap R A r)) = algebraMap R T r
      rw [OreLocalization.numeratorRingHom_apply, ← OreLocalization.numeratorHom_apply,
        OreLocalization.universalHom_commutes]
      exact f.commutes r }

theorem centralOreLiftAlgHom_numerator {A T : Type*} [Ring A] [Algebra R A] [Ring T] [Algebra R T]
    {S : Submonoid A} [OreSet S] (f : A →ₐ[R] T) (fS : S →* Tˣ)
    (hf : ∀ s : S, f s = fS s) (a : A) :
    centralOreLiftAlgHom R f fS hf (OreLocalization.numeratorRingHom a) = f a :=
  OreLocalization.universalHom_commutes f.toRingHom fS hf

@[simp]
theorem centralOreLiftAlgHom_oreDiv_one {A T : Type*} [Ring A] [Algebra R A] [Ring T] [Algebra R T]
    {S : Submonoid A} [OreSet S] (f : A →ₐ[R] T) (fS : S →* Tˣ)
    (hf : ∀ s : S, f s = fS s) (a : A) :
    centralOreLiftAlgHom R f fS hf (a /ₒ (1 : S)) = f a :=
  OreLocalization.universalHom_commutes f.toRingHom fS hf

theorem centralOreLiftAlgHom_ext {A T : Type*} [Ring A] [Algebra R A] [Ring T] [Algebra R T]
    {S : Submonoid A} [OreSet S] {g₁ g₂ : OreLocalization S A →ₐ[R] T}
    (h : ∀ a : A, g₁ (OreLocalization.numeratorRingHom a) =
      g₂ (OreLocalization.numeratorRingHom a)) :
    g₁ = g₂ := by
  ext x
  induction x using OreLocalization.ind with | _ a s =>
  have hs_unit : IsUnit (OreLocalization.numeratorRingHom (S := S) (s : A)) :=
    (OreLocalization.numeratorUnit s).isUnit
  have hg1s : IsUnit (g₁ (OreLocalization.numeratorRingHom (S := S) (s : A))) :=
    hs_unit.map g₁.toMonoidHom
  refine hg1s.mul_right_inj.mp ?_
  have hmul : OreLocalization.numeratorRingHom (S := S) (s : A) * (a /ₒ s) =
      OreLocalization.numeratorRingHom (S := S) a := by
    rw [OreLocalization.numeratorRingHom_apply, OreLocalization.mul_cancel,
      ← OreLocalization.numeratorRingHom_apply]
  rw [← map_mul, hmul, h a, h (s : A), ← map_mul, hmul]

/-- Monoid homomorphism `Submonoid.powers c →* Tˣ` induced by sending `c` to a unit `u`. -/
noncomputable def centralPowersUnitHom {A T : Type*} [Monoid A] [Monoid T] {c : A}
    (f : A →* T) (u : Tˣ) (hu : f c = u) : Submonoid.powers c →* Tˣ where
  toFun s :=
    let k := Classical.choose s.2
    have hk : c ^ k = (s : A) := Classical.choose_spec s.2
    ⟨f (s : A), ((u⁻¹ ^ k : Tˣ) : T),
      by
        have hinv : u ^ k * u⁻¹ ^ k = 1 := by
          rw [inv_pow, mul_inv_cancel]
        rw [← hk, map_pow, hu, ← Units.val_pow_eq_pow_val, ← Units.val_mul, hinv, Units.val_one],
      by
        have hinv : u⁻¹ ^ k * u ^ k = 1 := by
          rw [inv_pow, inv_mul_cancel]
        rw [← hk, map_pow, hu, ← Units.val_pow_eq_pow_val, ← Units.val_mul, hinv, Units.val_one]⟩
  map_one' := by ext; exact map_one f
  map_mul' s₁ s₂ := by ext; exact map_mul f (s₁ : A) (s₂ : A)

@[simp]
theorem centralPowersUnitHom_coe {A T : Type*} [Monoid A] [Monoid T] {c : A} (f : A →* T)
    (u : Tˣ) (hu : f c = u) (s : Submonoid.powers c) :
    ((centralPowersUnitHom f u hu s : Tˣ) : T) = f (s : A) := by
  rfl

/-- Any central element `c ∈ Submonoid.center A` maps to the center of `OreLocalization S A`. -/
theorem numeratorRingHom_commute_of_mem_center {A : Type*} [Semiring A] {S : Submonoid A}
    [OreSet S] {c : A} (hc : c ∈ Submonoid.center A)
    (z : OreLocalization S A) : Commute (OreLocalization.numeratorRingHom (S := S) c) z := by
  induction z using OreLocalization.ind with | _ a s =>
  change (c /ₒ (1 : S)) * (a /ₒ s) = (a /ₒ s) * (c /ₒ (1 : S))
  have hcs : (s : A) * c = c * (s : A) := Submonoid.mem_center_iff.mp hc (s : A)
  have hca : c * a = a * c := (Submonoid.mem_center_iff.mp hc a).symm
  rw [OreLocalization.oreDiv_mul_char c a 1 s c s hcs, mul_one,
    OreLocalization.oreDiv_mul_char a c s 1 a 1 (by simp), one_mul, hca]

/-- If a unit `u : Aˣ` commutes with `z`, so does `u⁻¹`. -/
theorem commute_unit_inv_of_commute {A : Type*} [Monoid A] (u : Aˣ) {z : A}
    (h : Commute (u : A) z) : Commute ((u⁻¹ : Aˣ) : A) z := by
  calc
    ((u⁻¹ : Aˣ) : A) * z = ((u⁻¹ : Aˣ) : A) * (z * ((u : A) * ((u⁻¹ : Aˣ) : A))) := by
      rw [Units.mul_inv, mul_one]
    _ = ((u⁻¹ : Aˣ) : A) * ((u : A) * z) * ((u⁻¹ : Aˣ) : A) := by
      rw [← mul_assoc z, ← h.eq, ← mul_assoc]
    _ = z * ((u⁻¹ : Aˣ) : A) := by
      rw [← mul_assoc, Units.inv_mul, one_mul]

/-- Canonical Lie homomorphism from a Lie algebra `L` into a localized UEA `U(L)[S⁻¹]`. -/
def localizedUEAIota {L : Type*} [LieRing L] [LieAlgebra R L]
    (S : Submonoid (UniversalEnvelopingAlgebra R L)) [OreSet S] :
    L →ₗ⁅R⁆ OreLocalization S (UniversalEnvelopingAlgebra R L) where
  toFun x := OreLocalization.numeratorRingHom (S := S) (UniversalEnvelopingAlgebra.ι R x)
  map_add' x y := by simp [map_add]
  map_smul' r x := by
    rw [map_smul, RingHom.id_apply, Algebra.smul_def, map_mul, Algebra.smul_def]
    rfl
  map_lie' {x y} := by
    have hlie := (UniversalEnvelopingAlgebra.ι R).map_lie x y
    rw [hlie]
    simp [LieRing.of_associative_ring_bracket, map_sub, map_mul]

@[simp]
theorem localizedUEAIota_apply {L : Type*} [LieRing L] [LieAlgebra R L]
    (S : Submonoid (UniversalEnvelopingAlgebra R L)) [OreSet S] (x : L) :
    localizedUEAIota R S x =
      OreLocalization.numeratorRingHom (S := S) (UniversalEnvelopingAlgebra.ι R x) := by
  rfl

/-- Unit `C` in `(LocalizedHeisUEA R n)ˣ`. -/
def locHeisCUnit : (LocalizedHeisUEA R n)ˣ :=
  OreLocalization.numeratorUnit
    (⟨heisUEACentral R n, Submonoid.mem_powers _⟩ : heisCentralPowers R n)

/-- Unit `C` in `(LocalizedHglUEA R n)ˣ`. -/
def locHglCUnit : (LocalizedHglUEA R n)ˣ :=
  OreLocalization.numeratorUnit
    (⟨hglUEACentral R n, Submonoid.mem_powers _⟩ : hglCentralPowers R n)

/-- Unit `C` in `(LocalizedHgl1UEA R)ˣ`. -/
def locHgl1CUnit : (LocalizedHgl1UEA R)ˣ :=
  OreLocalization.numeratorUnit
    (⟨hgl1UEACentral R, Submonoid.mem_powers _⟩ : hgl1CentralPowers R)

/-- Inverse element `C⁻¹` in `LocalizedHeisUEA R n`. -/
def heisCInv : LocalizedHeisUEA R n :=
  ((locHeisCUnit R n)⁻¹ : (LocalizedHeisUEA R n)ˣ)

/-- Inverse element `C⁻¹` in `LocalizedHglUEA R n`. -/
def hglCInv : LocalizedHglUEA R n :=
  ((locHglCUnit R n)⁻¹ : (LocalizedHglUEA R n)ˣ)

/-- Inverse element `C⁻¹` in `LocalizedHgl1UEA R`. -/
def hgl1CInv : LocalizedHgl1UEA R :=
  ((locHgl1CUnit R)⁻¹ : (LocalizedHgl1UEA R)ˣ)

/-- Image of `X_{ij}` in `LocalizedHeisUEA R n`. -/
def locHeisX (i j : Fin n) : LocalizedHeisUEA R n :=
  localizedUEAIota R (heisCentralPowers R n) (heisX i j)

/-- Image of `Y_{ij}` in `LocalizedHeisUEA R n`. -/
def locHeisY (i j : Fin n) : LocalizedHeisUEA R n :=
  localizedUEAIota R (heisCentralPowers R n) (heisY i j)

/-- Image of `C` in `LocalizedHeisUEA R n`. -/
def locHeisC : LocalizedHeisUEA R n :=
  localizedUEAIota R (heisCentralPowers R n) heisC

/-- Image of `X_{ij}` in `LocalizedHglUEA R n`. -/
def locHglX (i j : Fin n) : LocalizedHglUEA R n :=
  localizedUEAIota R (hglCentralPowers R n) (hglX i j)

/-- Image of `Y_{ij}` in `LocalizedHglUEA R n`. -/
def locHglY (i j : Fin n) : LocalizedHglUEA R n :=
  localizedUEAIota R (hglCentralPowers R n) (hglY i j)

/-- Image of `C` in `LocalizedHglUEA R n`. -/
def locHglC : LocalizedHglUEA R n :=
  localizedUEAIota R (hglCentralPowers R n) hglC

/-- Image of `e^L_{ij}` in `LocalizedHglUEA R n`. -/
def locHglEL (i j : Fin n) : LocalizedHglUEA R n :=
  localizedUEAIota R (hglCentralPowers R n) (hglEL i j)

/-- Image of `e^R_{ij}` in `LocalizedHglUEA R n`. -/
def locHglER (i j : Fin n) : LocalizedHglUEA R n :=
  localizedUEAIota R (hglCentralPowers R n) (hglER i j)

/-- Images of `H, X, Y, C` in `LocalizedHgl1UEA R`. -/
def locHgl1H : LocalizedHgl1UEA R := localizedUEAIota R (hgl1CentralPowers R) (hgl1H R)
/-- Image of `X` in `LocalizedHgl1UEA R`. -/
def locHgl1X : LocalizedHgl1UEA R := localizedUEAIota R (hgl1CentralPowers R) (hgl1X R)
/-- Image of `Y` in `LocalizedHgl1UEA R`. -/
def locHgl1Y : LocalizedHgl1UEA R := localizedUEAIota R (hgl1CentralPowers R) (hgl1Y R)
/-- Image of `C` in `LocalizedHgl1UEA R`. -/
def locHgl1C : LocalizedHgl1UEA R := localizedUEAIota R (hgl1CentralPowers R) (hgl1C R)

theorem locHeisC_mul_heisCInv : locHeisC R n * heisCInv R n = 1 :=
  Units.mul_inv (locHeisCUnit R n)

theorem heisCInv_mul_locHeisC : heisCInv R n * locHeisC R n = 1 :=
  Units.inv_mul (locHeisCUnit R n)

theorem locHglC_mul_hglCInv : locHglC R n * hglCInv R n = 1 :=
  Units.mul_inv (locHglCUnit R n)

theorem hglCInv_mul_locHglC : hglCInv R n * locHglC R n = 1 :=
  Units.inv_mul (locHglCUnit R n)

theorem locHgl1C_mul_hgl1CInv : locHgl1C R * hgl1CInv R = 1 :=
  Units.mul_inv (locHgl1CUnit R)

theorem hgl1CInv_mul_locHgl1C : hgl1CInv R * locHgl1C R = 1 :=
  Units.inv_mul (locHgl1CUnit R)

theorem heisUEACentral_def :
    heisUEACentral R n = UniversalEnvelopingAlgebra.ι R heisC := by rfl

theorem hglUEACentral_def :
    hglUEACentral R n = UniversalEnvelopingAlgebra.ι R hglC := by rfl

theorem hgl1UEACentral_def :
    hgl1UEACentral R = UniversalEnvelopingAlgebra.ι R (hgl1C R) := by rfl

theorem locHeisCUnit_val : ((locHeisCUnit R n : (LocalizedHeisUEA R n)ˣ) : LocalizedHeisUEA R n) =
    locHeisC R n := by rfl

theorem locHglCUnit_val : ((locHglCUnit R n : (LocalizedHglUEA R n)ˣ) : LocalizedHglUEA R n) =
    locHglC R n := by rfl

theorem locHgl1CUnit_val : ((locHgl1CUnit R : (LocalizedHgl1UEA R)ˣ) : LocalizedHgl1UEA R) =
    locHgl1C R := by rfl

theorem locHeisX_def (i j : Fin n) :
    locHeisX R n i j = localizedUEAIota R (heisCentralPowers R n) (heisX i j) := by rfl

theorem locHeisY_def (i j : Fin n) :
    locHeisY R n i j = localizedUEAIota R (heisCentralPowers R n) (heisY i j) := by rfl

theorem locHeisC_def :
    locHeisC R n = localizedUEAIota R (heisCentralPowers R n) heisC := by rfl

theorem locHglX_def (i j : Fin n) :
    locHglX R n i j = localizedUEAIota R (hglCentralPowers R n) (hglX i j) := by rfl

theorem locHglY_def (i j : Fin n) :
    locHglY R n i j = localizedUEAIota R (hglCentralPowers R n) (hglY i j) := by rfl

theorem locHglC_def :
    locHglC R n = localizedUEAIota R (hglCentralPowers R n) hglC := by rfl

theorem locHglEL_def (i j : Fin n) :
    locHglEL R n i j = localizedUEAIota R (hglCentralPowers R n) (hglEL i j) := by rfl

theorem locHglER_def (i j : Fin n) :
    locHglER R n i j = localizedUEAIota R (hglCentralPowers R n) (hglER i j) := by rfl

theorem locHgl1H_def : locHgl1H R = localizedUEAIota R (hgl1CentralPowers R) (hgl1H R) := by rfl
theorem locHgl1X_def : locHgl1X R = localizedUEAIota R (hgl1CentralPowers R) (hgl1X R) := by rfl
theorem locHgl1Y_def : locHgl1Y R = localizedUEAIota R (hgl1CentralPowers R) (hgl1Y R) := by rfl
theorem locHgl1C_def : locHgl1C R = localizedUEAIota R (hgl1CentralPowers R) (hgl1C R) := by rfl

theorem localizedUEAIota_comm {L : Type*} [LieRing L] [LieAlgebra R L]
    (S : Submonoid (UniversalEnvelopingAlgebra R L)) [OreSet S] (x y : L) :
    localizedUEAIota R S x * localizedUEAIota R S y -
      localizedUEAIota R S y * localizedUEAIota R S x = localizedUEAIota R S ⁅x, y⁆ := by
  exact ((localizedUEAIota R S).map_lie x y).symm

theorem locHeisC_commute (z : LocalizedHeisUEA R n) : Commute (locHeisC R n) z :=
  numeratorRingHom_commute_of_mem_center (heisUEACentral_mem_center R n) z

theorem heisCInv_commute (z : LocalizedHeisUEA R n) : Commute (heisCInv R n) z :=
  commute_unit_inv_of_commute (locHeisCUnit R n) (locHeisC_commute R n z)

theorem locHglC_commute (z : LocalizedHglUEA R n) : Commute (locHglC R n) z :=
  numeratorRingHom_commute_of_mem_center (hglUEACentral_mem_center R n) z

theorem hglCInv_commute (z : LocalizedHglUEA R n) : Commute (hglCInv R n) z :=
  commute_unit_inv_of_commute (locHglCUnit R n) (locHglC_commute R n z)

theorem locHgl1C_commute (z : LocalizedHgl1UEA R) : Commute (locHgl1C R) z :=
  numeratorRingHom_commute_of_mem_center (hgl1UEACentral_mem_center R) z

theorem hgl1CInv_commute (z : LocalizedHgl1UEA R) : Commute (hgl1CInv R) z :=
  commute_unit_inv_of_commute (locHgl1CUnit R) (locHgl1C_commute R z)

end CentralOreUEA

end SemidirectHgl

end Papers.arxiv_2412_11604
