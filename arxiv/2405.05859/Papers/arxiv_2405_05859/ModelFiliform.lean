module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Fernández Ouaridi, Rosa María Navarro, and David A. Towers, "Abelian Subalgebras and Ideals of
Maximal Dimension in Poisson algebras", arXiv:2405.05859, https://arxiv.org/abs/2405.05859
(Journal of Algebra, 2024, https://doi.org/10.1016/j.jalgebra.2024.07.032). Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2405_05859.Defs

/-!
# Classification of Complex Poisson Algebras on the Model Filiform Lie Algebra

Coordinate model and classification theorem for complex Poisson structures whose underlying Lie
algebra is isomorphic to the `n`-dimensional model filiform Lie algebra `L^n` (`n ≥ 3`):
- `LieAlgebra.ModelFiliform R n` with basis `x_0, ..., x_{n-1}` and `[x_0, x_i] = x_{i+1}`
  (`1 ≤ i ≤ n - 2`).
- `PoissonAlgebra.ModelFiliformPoisson R n lam₁ lam₂ lam₃` and `modelFiliformBracket` with
  associative products `x_0 * x_0 = lam₁ x_{n-1}`, `x_0 * x_1 = lam₂ x_{n-1}`,
  `x_1 * x_1 = lam₃ x_{n-1}`.
- Classification of complex Poisson algebras with Lie part isomorphic to `L^n`
  (`PoissonAlgebra.modelFiliform_classification`).

## Main declarations

- `LieAlgebra.ModelFiliform`, `LieAlgebra.ModelFiliform.toLinearEquiv`,
  `LieAlgebra.ModelFiliform.basis`, `LieAlgebra.ModelFiliform.x`,
  `LieAlgebra.finrank_modelFiliform`
- `PoissonAlgebra.ModelFiliformPoisson`, `PoissonAlgebra.modelFiliformBracket`,
  `PoissonAlgebra.isPoissonBracket_modelFiliformBracket`,
  `PoissonAlgebra.ModelFiliformPoisson.lieAlgEquiv`, `PoissonAlgebra.finrank_modelFiliformPoisson`
- `PoissonAlgebra.modelFiliform_classification`

## Source correspondence

- Section 5.3, Theorem `\label{n-filiform}`: `PoissonAlgebra.modelFiliform_classification`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_05859

namespace LieAlgebra

/-- The `n`-dimensional model filiform Lie algebra `L^n` over `R`, with basis `x_0, ..., x_{n-1}`
and Lie brackets `[x_0, x_i] = x_{i+1}` for `1 ≤ i ≤ n - 2`. -/
@[ext]
structure ModelFiliform (R : Type*) (n : ℕ) where
  /-- Coordinate vector in `Fin n → R` with respect to `(x_0, ..., x_{n-1})`. -/
  coords : Fin n → R

namespace ModelFiliform

/-- Coordinate Lie bracket on `ModelFiliform R n`. -/
def bracketCoords {R : Type*} [CommRing R] {n : ℕ} (u v : Fin n → R) (k : Fin n) : R :=
  if hk : 2 ≤ k.1 then
    u ⟨0, by omega⟩ * v ⟨k.1 - 1, by omega⟩ - v ⟨0, by omega⟩ * u ⟨k.1 - 1, by omega⟩
  else 0

lemma bracketCoords_eq_zero_of_lt_two {R : Type*} [CommRing R] {n : ℕ} {u v : Fin n → R}
    {k : Fin n} (hk : k.1 < 2) : bracketCoords u v k = 0 := by simp [bracketCoords, not_le.mpr hk]

lemma bracketCoords_eq_of_two_le {R : Type*} [CommRing R] {n : ℕ} {u v : Fin n → R}
    {k : Fin n} (hk : 2 ≤ k.1) :
    bracketCoords u v k =
      u ⟨0, by omega⟩ * v ⟨k.1 - 1, by omega⟩ - v ⟨0, by omega⟩ * u ⟨k.1 - 1, by omega⟩ := by
  simp [bracketCoords, hk]

section CommRing
variable {R : Type*} [CommRing R] {n : ℕ}
instance : Zero (ModelFiliform R n) := ⟨⟨0⟩⟩
instance : Add (ModelFiliform R n) := ⟨fun a b ↦ ⟨a.coords + b.coords⟩⟩
instance : Neg (ModelFiliform R n) := ⟨fun a ↦ ⟨-a.coords⟩⟩
instance : Sub (ModelFiliform R n) := ⟨fun a b ↦ ⟨a.coords - b.coords⟩⟩
instance : SMul ℕ (ModelFiliform R n) := ⟨fun k a ↦ ⟨k • a.coords⟩⟩
instance : SMul ℤ (ModelFiliform R n) := ⟨fun k a ↦ ⟨k • a.coords⟩⟩
instance : SMul R (ModelFiliform R n) := ⟨fun r a ↦ ⟨r • a.coords⟩⟩
instance : Bracket (ModelFiliform R n) (ModelFiliform R n) :=
  ⟨fun a b ↦ ⟨bracketCoords a.coords b.coords⟩⟩
@[simp] lemma zero_coords : (0 : ModelFiliform R n).coords = 0 := rfl
@[simp] lemma add_coords (a b : ModelFiliform R n) : (a + b).coords = a.coords + b.coords := rfl
@[simp] lemma neg_coords (a : ModelFiliform R n) : (-a).coords = -a.coords := rfl
@[simp] lemma sub_coords (a b : ModelFiliform R n) : (a - b).coords = a.coords - b.coords := rfl
@[simp] lemma smul_coords (r : R) (a : ModelFiliform R n) : (r • a).coords = r • a.coords := rfl
@[simp] lemma bracket_coords (a b : ModelFiliform R n) :
    ⁅a, b⁆.coords = bracketCoords a.coords b.coords := rfl
/-- Additive group structure on `ModelFiliform R n`. -/
instance : AddCommGroup (ModelFiliform R n) :=
  Function.Injective.addCommGroup ModelFiliform.coords (fun _ _ ↦ ModelFiliform.ext) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- `R`-module structure on `ModelFiliform R n`. -/
instance : Module R (ModelFiliform R n) :=
  Function.Injective.module R
    { toFun := ModelFiliform.coords, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ ModelFiliform.ext) (fun _ _ ↦ rfl)
/-- `LieRing` structure on `ModelFiliform R n`. -/
instance : LieRing (ModelFiliform R n) where
  add_lie a b c := by
    ext k; simp only [bracket_coords, add_coords, bracketCoords, Pi.add_apply]; split_ifs <;> ring
  lie_add a b c := by
    ext k; simp only [bracket_coords, add_coords, bracketCoords, Pi.add_apply]; split_ifs <;> ring
  lie_self a := by
    ext k; simp only [bracket_coords, zero_coords, bracketCoords, Pi.zero_apply]; split_ifs <;> ring
  leibniz_lie a b c := by
    ext k; simp only [bracket_coords, add_coords, Pi.add_apply]
    by_cases hk : 2 ≤ k.1
    · have hz : ∀ u v : Fin n → R, bracketCoords u v ⟨0, by omega⟩ = 0 := fun u v ↦
        bracketCoords_eq_zero_of_lt_two (by dsimp; omega)
      rw [bracketCoords_eq_of_two_le hk, bracketCoords_eq_of_two_le hk,
        bracketCoords_eq_of_two_le hk, hz a.coords b.coords, hz b.coords c.coords,
        hz a.coords c.coords]
      by_cases hk3 : 3 ≤ k.1
      · have hk1 : 2 ≤ (⟨k.1 - 1, by omega⟩ : Fin n).1 := by dsimp; omega
        rw [bracketCoords_eq_of_two_le hk1, bracketCoords_eq_of_two_le hk1,
          bracketCoords_eq_of_two_le hk1, show (⟨(⟨k.1 - 1, by omega⟩ : Fin n).1 - 1,
            by omega⟩ : Fin n) = ⟨k.1 - 2, by omega⟩ from Fin.ext (by dsimp; omega)]; ring
      · have hk1 : (⟨k.1 - 1, by omega⟩ : Fin n).1 < 2 := by dsimp; omega
        rw [bracketCoords_eq_zero_of_lt_two hk1, bracketCoords_eq_zero_of_lt_two hk1,
          bracketCoords_eq_zero_of_lt_two hk1]; ring
    · have hk' : k.1 < 2 := by omega
      rw [bracketCoords_eq_zero_of_lt_two hk', bracketCoords_eq_zero_of_lt_two hk',
        bracketCoords_eq_zero_of_lt_two hk', add_zero]
/-- `LieAlgebra` structure on `ModelFiliform R n` over `R`. -/
instance : LieAlgebra R (ModelFiliform R n) where
  lie_smul r a b := by
    ext k; simp only [bracket_coords, smul_coords, bracketCoords, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
end CommRing
/-- Canonical `R`-linear equivalence between `ModelFiliform R n` and `Fin n → R`. -/
def toLinearEquiv (R : Type*) [CommRing R] (n : ℕ) : ModelFiliform R n ≃ₗ[R] (Fin n → R) where
  toFun := ModelFiliform.coords; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun := ModelFiliform.mk; left_inv _ := rfl; right_inv _ := rfl
@[simp] lemma toLinearEquiv_apply {R : Type*} [CommRing R] {n : ℕ} (a : ModelFiliform R n) :
    toLinearEquiv R n a = a.coords := rfl
@[simp] lemma toLinearEquiv_symm_apply {R : Type*} [CommRing R] {n : ℕ} (f : Fin n → R) :
    (toLinearEquiv R n).symm f = ⟨f⟩ := rfl
/-- Standard coordinate basis `(x_0, ..., x_{n-1})` of `ModelFiliform R n`. -/
noncomputable def basis (R : Type*) [CommRing R] (n : ℕ) :
    Module.Basis (Fin n) R (ModelFiliform R n) :=
  Module.Basis.ofEquivFun (toLinearEquiv R n)
/-- The `i`-th standard basis vector `x_i` (`0 ≤ i < n`) of `ModelFiliform R n`. -/
def x (R : Type*) [CommRing R] (n : ℕ) (i : Fin n) : ModelFiliform R n := ⟨Pi.single i 1⟩
@[simp] lemma x_coords {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) :
    (x R n i).coords = Pi.single i 1 := rfl
@[simp] lemma basis_apply {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) :
    basis R n i = x R n i := by ext j; simp [basis, Module.Basis.ofEquivFun, Pi.single_apply]

@[simp] lemma bracket_x_zero_of_pos {R : Type*} [CommRing R] {n : ℕ} {i : Fin n}
    (hi1 : 1 ≤ i.1) (hi2 : i.1 + 1 < n) :
    ⁅x R n ⟨0, by omega⟩, x R n i⁆ = x R n ⟨i.1 + 1, hi2⟩ := by
  ext k
  by_cases hk : 2 ≤ k.1
  · rw [bracket_coords, bracketCoords_eq_of_two_le hk, x_coords, x_coords, x_coords]
    have hi0 : (⟨0, by omega⟩ : Fin n) ≠ i := Fin.ne_of_val_ne (by dsimp; omega)
    simp only [Pi.single_eq_same, one_mul, Pi.single_eq_of_ne hi0, zero_mul, sub_zero]
    by_cases hki : k.1 - 1 = i.1
    · have hk1 : (⟨k.1 - 1, by omega⟩ : Fin n) = i := Fin.ext hki
      have hk2 : k = ⟨i.1 + 1, hi2⟩ := Fin.ext (by dsimp; omega)
      rw [hk1, Pi.single_eq_same, hk2, Pi.single_eq_same]
    · have hne1 : (⟨k.1 - 1, by omega⟩ : Fin n) ≠ i := Fin.ne_of_val_ne hki
      have hne2 : k ≠ ⟨i.1 + 1, hi2⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
  · have hne2 : k ≠ ⟨i.1 + 1, hi2⟩ := Fin.ne_of_val_ne (by omega : k.1 ≠ i.1 + 1)
    rw [bracket_coords, bracketCoords_eq_zero_of_lt_two (by omega), x_coords,
      Pi.single_eq_of_ne hne2]

@[simp] lemma bracket_x_zero_last {R : Type*} [CommRing R] {n : ℕ} (hn : 3 ≤ n) :
    ⁅x R n ⟨0, by omega⟩, x R n ⟨n - 1, by omega⟩⁆ = 0 := by
  ext k
  by_cases hk : 2 ≤ k.1
  · rw [bracket_coords, bracketCoords_eq_of_two_le hk, x_coords, x_coords, zero_coords]
    have hne1 : (⟨k.1 - 1, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    have hne2 : (⟨k.1 - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    simp [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
  · rw [bracket_coords, bracketCoords_eq_zero_of_lt_two (by omega), zero_coords, Pi.zero_apply]

@[simp] lemma bracket_x_of_pos {R : Type*} [CommRing R] {n : ℕ} {i j : Fin n}
    (hi : 1 ≤ i.1) (hj : 1 ≤ j.1) : ⁅x R n i, x R n j⁆ = 0 := by
  ext k
  by_cases hk : 2 ≤ k.1
  · rw [bracket_coords, bracketCoords_eq_of_two_le hk, x_coords, x_coords, zero_coords]
    have h0i : (⟨0, by omega⟩ : Fin n) ≠ i := Fin.ne_of_val_ne (by dsimp; omega)
    have h0j : (⟨0, by omega⟩ : Fin n) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
    simp [Pi.single_eq_of_ne h0i, Pi.single_eq_of_ne h0j]
  · rw [bracket_coords, bracketCoords_eq_zero_of_lt_two (by omega), zero_coords, Pi.zero_apply]

/-- `ModelFiliform F n` is finite-dimensional over `F`. -/
instance instFiniteDimensional (F : Type*) [Field F] (n : ℕ) :
    FiniteDimensional F (ModelFiliform F n) :=
  (toLinearEquiv F n).symm.finiteDimensional

end ModelFiliform

/-- The dimension of `ModelFiliform F n` over `F` is `n`. -/
@[simp]
theorem finrank_modelFiliform (F : Type*) [Field F] (n : ℕ) :
    Module.finrank F (ModelFiliform F n) = n :=
  (ModelFiliform.toLinearEquiv F n).finrank_eq.trans (Module.finrank_fin_fun F)

end LieAlgebra

namespace PoissonAlgebra

/-- Carrier of the `n`-dimensional Poisson algebra on the model filiform Lie algebra `L^n` over
`R` with parameters `(lam₁, lam₂, lam₃)`, having associative products `x_0 * x_0 = lam₁ • x_{n-1}`,
`x_0 * x_1 = lam₂ • x_{n-1}`, and `x_1 * x_1 = lam₃ • x_{n-1}` when `3 ≤ n` (and `0` when
`n < 3`). -/
@[ext]
structure ModelFiliformPoisson (R : Type*) (n : ℕ) (lam₁ lam₂ lam₃ : R) where
  /-- Coordinate vector in `Fin n → R` with respect to `(x_0, ..., x_{n-1})`. -/
  coords : Fin n → R

namespace ModelFiliformPoisson

/-- Coordinate associative multiplication on `ModelFiliformPoisson R n lam₁ lam₂ lam₃`. -/
def mulCoords {R : Type*} [CommRing R] (n : ℕ) (lam₁ lam₂ lam₃ : R)
    (u v : Fin n → R) (k : Fin n) : R :=
  if hn : 3 ≤ n then
    if k.1 = n - 1 then
      lam₁ * (u ⟨0, by omega⟩ * v ⟨0, by omega⟩) +
        lam₂ * (u ⟨0, by omega⟩ * v ⟨1, by omega⟩ + u ⟨1, by omega⟩ * v ⟨0, by omega⟩) +
        lam₃ * (u ⟨1, by omega⟩ * v ⟨1, by omega⟩)
    else 0
  else 0

lemma mulCoords_def {R : Type*} [CommRing R] (n : ℕ) (lam₁ lam₂ lam₃ : R)
    (u v : Fin n → R) (k : Fin n) :
    mulCoords n lam₁ lam₂ lam₃ u v k =
      if hn : 3 ≤ n then
        if k.1 = n - 1 then
          lam₁ * (u ⟨0, by omega⟩ * v ⟨0, by omega⟩) +
            lam₂ * (u ⟨0, by omega⟩ * v ⟨1, by omega⟩ + u ⟨1, by omega⟩ * v ⟨0, by omega⟩) +
            lam₃ * (u ⟨1, by omega⟩ * v ⟨1, by omega⟩)
        else 0
      else 0 := rfl

section CommRing
variable {R : Type*} [CommRing R] {n : ℕ} {lam₁ lam₂ lam₃ : R}
instance : Zero (ModelFiliformPoisson R n lam₁ lam₂ lam₃) := ⟨⟨0⟩⟩
instance : Add (ModelFiliformPoisson R n lam₁ lam₂ lam₃) := ⟨fun a b ↦ ⟨a.coords + b.coords⟩⟩
instance : Neg (ModelFiliformPoisson R n lam₁ lam₂ lam₃) := ⟨fun a ↦ ⟨-a.coords⟩⟩
instance : Sub (ModelFiliformPoisson R n lam₁ lam₂ lam₃) := ⟨fun a b ↦ ⟨a.coords - b.coords⟩⟩
instance : SMul ℕ (ModelFiliformPoisson R n lam₁ lam₂ lam₃) := ⟨fun k a ↦ ⟨k • a.coords⟩⟩
instance : SMul ℤ (ModelFiliformPoisson R n lam₁ lam₂ lam₃) := ⟨fun k a ↦ ⟨k • a.coords⟩⟩
instance : SMul R (ModelFiliformPoisson R n lam₁ lam₂ lam₃) := ⟨fun r a ↦ ⟨r • a.coords⟩⟩
instance : Mul (ModelFiliformPoisson R n lam₁ lam₂ lam₃) :=
  ⟨fun a b ↦ ⟨mulCoords n lam₁ lam₂ lam₃ a.coords b.coords⟩⟩
@[simp] lemma zero_coords : (0 : ModelFiliformPoisson R n lam₁ lam₂ lam₃).coords = 0 := rfl
@[simp] lemma add_coords (a b : ModelFiliformPoisson R n lam₁ lam₂ lam₃) :
    (a + b).coords = a.coords + b.coords := rfl
@[simp] lemma neg_coords (a : ModelFiliformPoisson R n lam₁ lam₂ lam₃) :
    (-a).coords = -a.coords := rfl
@[simp] lemma sub_coords (a b : ModelFiliformPoisson R n lam₁ lam₂ lam₃) :
    (a - b).coords = a.coords - b.coords := rfl
@[simp] lemma smul_coords (r : R) (a : ModelFiliformPoisson R n lam₁ lam₂ lam₃) :
    (r • a).coords = r • a.coords := rfl
@[simp] lemma mul_coords (a b : ModelFiliformPoisson R n lam₁ lam₂ lam₃) :
    (a * b).coords = mulCoords n lam₁ lam₂ lam₃ a.coords b.coords := rfl
lemma mul_coords_eq_zero_of_lt (a b : ModelFiliformPoisson R n lam₁ lam₂ lam₃) {k : Fin n}
    (hk : k.1 < n - 1) : (a * b).coords k = 0 := by
  rw [mul_coords, mulCoords]; split_ifs with hn hkn <;> [omega; rfl; rfl]
/-- Additive group structure on `ModelFiliformPoisson`. -/
instance : AddCommGroup (ModelFiliformPoisson R n lam₁ lam₂ lam₃) :=
  Function.Injective.addCommGroup ModelFiliformPoisson.coords
    (fun _ _ ↦ ModelFiliformPoisson.ext) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Non-unital commutative associative ring structure on `ModelFiliformPoisson`. -/
instance : NonUnitalCommRing (ModelFiliformPoisson R n lam₁ lam₂ lam₃) :=
  { (inferInstance : AddCommGroup (ModelFiliformPoisson R n lam₁ lam₂ lam₃)) with
    mul := (· * ·)
    left_distrib := fun a b c ↦ by
      ext k; simp only [mul_coords, add_coords, mulCoords, Pi.add_apply]; split_ifs <;> ring
    right_distrib := fun a b c ↦ by
      ext k; simp only [mul_coords, add_coords, mulCoords, Pi.add_apply]; split_ifs <;> ring
    zero_mul := fun a ↦ by
      ext k; simp only [mul_coords, zero_coords, mulCoords, Pi.zero_apply]; split_ifs <;> ring
    mul_zero := fun a ↦ by
      ext k; simp only [mul_coords, zero_coords, mulCoords, Pi.zero_apply]; split_ifs <;> ring
    mul_assoc := fun a b c ↦ by
      ext k
      by_cases hn : 3 ≤ n
      · have ha0 : (a * b).coords ⟨0, by omega⟩ = 0 :=
          mul_coords_eq_zero_of_lt a b (by dsimp; omega)
        have ha1 : (a * b).coords ⟨1, by omega⟩ = 0 :=
          mul_coords_eq_zero_of_lt a b (by dsimp; omega)
        have hb0 : (b * c).coords ⟨0, by omega⟩ = 0 :=
          mul_coords_eq_zero_of_lt b c (by dsimp; omega)
        have hb1 : (b * c).coords ⟨1, by omega⟩ = 0 :=
          mul_coords_eq_zero_of_lt b c (by dsimp; omega)
        simp only [mul_coords, mulCoords, hn, ↓reduceDIte, ha0, ha1, hb0, hb1]; split_ifs <;> ring
      · simp only [mul_coords, mulCoords, hn, ↓reduceDIte]
    mul_comm := fun a b ↦ by
      ext k; simp only [mul_coords, mulCoords]; split_ifs <;> ring }
/-- `R`-module structure on `ModelFiliformPoisson`. -/
instance : Module R (ModelFiliformPoisson R n lam₁ lam₂ lam₃) :=
  Function.Injective.module R
    { toFun := ModelFiliformPoisson.coords, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ ModelFiliformPoisson.ext) (fun _ _ ↦ rfl)
/-- Scalar tower compatibility on `ModelFiliformPoisson`. -/
instance : IsScalarTower R (ModelFiliformPoisson R n lam₁ lam₂ lam₃)
    (ModelFiliformPoisson R n lam₁ lam₂ lam₃) where
  smul_assoc r a b := by
    ext k; simp only [mul_coords, smul_coords, mulCoords, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
end CommRing

/-- Canonical `R`-linear equivalence between `ModelFiliformPoisson` and `Fin n → R`. -/
def toLinearEquiv (R : Type*) [CommRing R] (n : ℕ) (lam₁ lam₂ lam₃ : R) :
    ModelFiliformPoisson R n lam₁ lam₂ lam₃ ≃ₗ[R] (Fin n → R) where
  toFun := ModelFiliformPoisson.coords; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun := ModelFiliformPoisson.mk; left_inv _ := rfl; right_inv _ := rfl
@[simp] lemma toLinearEquiv_apply {R : Type*} [CommRing R] {n : ℕ} {lam₁ lam₂ lam₃ : R}
    (a : ModelFiliformPoisson R n lam₁ lam₂ lam₃) :
    toLinearEquiv R n lam₁ lam₂ lam₃ a = a.coords := rfl
@[simp] lemma toLinearEquiv_symm_apply {R : Type*} [CommRing R] {n : ℕ} {lam₁ lam₂ lam₃ : R}
    (f : Fin n → R) : (toLinearEquiv R n lam₁ lam₂ lam₃).symm f = ⟨f⟩ := rfl
/-- Standard coordinate basis `(x_0, ..., x_{n-1})` of `ModelFiliformPoisson`. -/
noncomputable def basis (R : Type*) [CommRing R] (n : ℕ) (lam₁ lam₂ lam₃ : R) :
    Module.Basis (Fin n) R (ModelFiliformPoisson R n lam₁ lam₂ lam₃) :=
  Module.Basis.ofEquivFun (toLinearEquiv R n lam₁ lam₂ lam₃)
/-- The `i`-th coordinate linear functional on `ModelFiliformPoisson`. -/
def coord (R : Type*) [CommRing R] (n : ℕ) (lam₁ lam₂ lam₃ : R) (i : Fin n) :
    ModelFiliformPoisson R n lam₁ lam₂ lam₃ →ₗ[R] R :=
  (LinearMap.proj i).comp (toLinearEquiv R n lam₁ lam₂ lam₃).toLinearMap
@[simp] lemma coord_apply {R : Type*} [CommRing R] {n : ℕ} {lam₁ lam₂ lam₃ : R} (i : Fin n)
    (a : ModelFiliformPoisson R n lam₁ lam₂ lam₃) :
    coord R n lam₁ lam₂ lam₃ i a = a.coords i := rfl
/-- The `i`-th standard basis vector `x_i` (`0 ≤ i < n`) of `ModelFiliformPoisson`. -/
def x (R : Type*) [CommRing R] (n : ℕ) (lam₁ lam₂ lam₃ : R) (i : Fin n) :
    ModelFiliformPoisson R n lam₁ lam₂ lam₃ := ⟨Pi.single i 1⟩
@[simp] lemma x_coords {R : Type*} [CommRing R] {n : ℕ} {lam₁ lam₂ lam₃ : R} (i : Fin n) :
    (x R n lam₁ lam₂ lam₃ i).coords = Pi.single i 1 := rfl
@[simp] lemma basis_apply {R : Type*} [CommRing R] {n : ℕ} {lam₁ lam₂ lam₃ : R} (i : Fin n) :
    basis R n lam₁ lam₂ lam₃ i = x R n lam₁ lam₂ lam₃ i := by
  ext j; simp [basis, Module.Basis.ofEquivFun, Pi.single_apply]

lemma eq_sum_x {R : Type*} [CommRing R] {n : ℕ} {lam₁ lam₂ lam₃ : R}
    (a : ModelFiliformPoisson R n lam₁ lam₂ lam₃) :
    a = ∑ i : Fin n, a.coords i • x R n lam₁ lam₂ lam₃ i := by
  ext j
  change a.coords j =
    (toLinearEquiv R n lam₁ lam₂ lam₃ (∑ i : Fin n, a.coords i • x R n lam₁ lam₂ lam₃ i)) j
  rw [map_sum]; simp [Finset.sum_apply, Pi.single_apply]

lemma span_x_eq_top {R : Type*} [CommRing R] {n : ℕ} {lam₁ lam₂ lam₃ : R} :
    Submodule.span R (Set.range (x R n lam₁ lam₂ lam₃)) = ⊤ := by
  rw [Submodule.eq_top_iff']; intro a; rw [eq_sum_x a]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma mul_eq_smul_last {R : Type*} [CommRing R] {n : ℕ} (hn : 3 ≤ n) {lam₁ lam₂ lam₃ : R}
    (a b : ModelFiliformPoisson R n lam₁ lam₂ lam₃) :
    a * b = (mulCoords n lam₁ lam₂ lam₃ a.coords b.coords ⟨n - 1, by omega⟩) •
      x R n lam₁ lam₂ lam₃ ⟨n - 1, by omega⟩ := by
  ext k
  by_cases hk : k.1 = n - 1
  · rw [show k = ⟨n - 1, by omega⟩ from Fin.ext hk, smul_coords, Pi.smul_apply, smul_eq_mul,
      x_coords, Pi.single_eq_same, mul_one, mul_coords]
  · rw [mul_coords_eq_zero_of_lt a b (by omega), smul_coords, Pi.smul_apply, smul_eq_mul,
      x_coords, Pi.single_eq_of_ne (Fin.ne_of_val_ne hk), mul_zero]

@[simp] lemma x_zero_mul_x_zero {R : Type*} [CommRing R] {n : ℕ} (hn : 3 ≤ n)
    {lam₁ lam₂ lam₃ : R} :
    x R n lam₁ lam₂ lam₃ ⟨0, by omega⟩ * x R n lam₁ lam₂ lam₃ ⟨0, by omega⟩ =
      lam₁ • x R n lam₁ lam₂ lam₃ ⟨n - 1, by omega⟩ := by
  rw [mul_eq_smul_last hn]; simp [mulCoords, hn]

@[simp] lemma x_zero_mul_x_one {R : Type*} [CommRing R] {n : ℕ} (hn : 3 ≤ n)
    {lam₁ lam₂ lam₃ : R} :
    x R n lam₁ lam₂ lam₃ ⟨0, by omega⟩ * x R n lam₁ lam₂ lam₃ ⟨1, by omega⟩ =
      lam₂ • x R n lam₁ lam₂ lam₃ ⟨n - 1, by omega⟩ := by
  rw [mul_eq_smul_last hn]; simp [mulCoords, hn]

@[simp] lemma x_one_mul_x_one {R : Type*} [CommRing R] {n : ℕ} (hn : 3 ≤ n)
    {lam₁ lam₂ lam₃ : R} :
    x R n lam₁ lam₂ lam₃ ⟨1, by omega⟩ * x R n lam₁ lam₂ lam₃ ⟨1, by omega⟩ =
      lam₃ • x R n lam₁ lam₂ lam₃ ⟨n - 1, by omega⟩ := by
  rw [mul_eq_smul_last hn]; simp [mulCoords, hn]

lemma x_mul_x_eq_zero_of_two_le {R : Type*} [CommRing R] {n : ℕ} {lam₁ lam₂ lam₃ : R}
    {i j : Fin n} (hij : 2 ≤ i.1 ∨ 2 ≤ j.1) :
    x R n lam₁ lam₂ lam₃ i * x R n lam₁ lam₂ lam₃ j = 0 := by
  by_cases hn : 3 ≤ n
  · rw [mul_eq_smul_last hn]
    rcases hij with hi | hj
    · have h0 : (⟨0, by omega⟩ : Fin n) ≠ i := Fin.ne_of_val_ne (by dsimp; omega)
      have h1 : (⟨1, by omega⟩ : Fin n) ≠ i := Fin.ne_of_val_ne (by dsimp; omega)
      simp [mulCoords, hn, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1]
    · have h0 : (⟨0, by omega⟩ : Fin n) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
      have h1 : (⟨1, by omega⟩ : Fin n) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
      simp [mulCoords, hn, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1]
  · ext k; simp [mulCoords, hn]

/-- `ModelFiliformPoisson F n lam₁ lam₂ lam₃` is finite-dimensional over `F`. -/
instance instFiniteDimensional (F : Type*) [Field F] (n : ℕ) (lam₁ lam₂ lam₃ : F) :
    FiniteDimensional F (ModelFiliformPoisson F n lam₁ lam₂ lam₃) :=
  (toLinearEquiv F n lam₁ lam₂ lam₃).symm.finiteDimensional

end ModelFiliformPoisson

/-- The dimension of `ModelFiliformPoisson F n lam₁ lam₂ lam₃` over `F` is `n`. -/
@[simp]
theorem finrank_modelFiliformPoisson (F : Type*) [Field F] (n : ℕ) (lam₁ lam₂ lam₃ : F) :
    Module.finrank F (ModelFiliformPoisson F n lam₁ lam₂ lam₃) = n :=
  (ModelFiliformPoisson.toLinearEquiv F n lam₁ lam₂ lam₃).finrank_eq.trans
    (Module.finrank_fin_fun F)

/-- The model filiform Lie bracket on `ModelFiliformPoisson R n lam₁ lam₂ lam₃`, given by
`[x_0, x_i] = x_{i+1}` for `1 ≤ i ≤ n - 2`. -/
def modelFiliformBracket (R : Type*) [CommRing R] (n : ℕ) (lam₁ lam₂ lam₃ : R) :
    ModelFiliformPoisson R n lam₁ lam₂ lam₃ →ₗ[R]
      ModelFiliformPoisson R n lam₁ lam₂ lam₃ →ₗ[R]
      ModelFiliformPoisson R n lam₁ lam₂ lam₃ where
  toFun a :=
    { toFun := fun b ↦ ⟨LieAlgebra.ModelFiliform.bracketCoords a.coords b.coords⟩
      map_add' := fun b₁ b₂ ↦ by
        ext k
        simp only [ModelFiliformPoisson.add_coords, LieAlgebra.ModelFiliform.bracketCoords,
          Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun r b ↦ by
        ext k
        simp only [ModelFiliformPoisson.smul_coords, LieAlgebra.ModelFiliform.bracketCoords,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  map_add' a₁ a₂ := LinearMap.ext fun b ↦ by
    ext k; simp only [ModelFiliformPoisson.add_coords, LieAlgebra.ModelFiliform.bracketCoords,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply]; split_ifs <;> ring
  map_smul' r a := LinearMap.ext fun b ↦ by
    ext k; simp only [ModelFiliformPoisson.smul_coords, LieAlgebra.ModelFiliform.bracketCoords,
      LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul]
    split_ifs <;> ring

@[simp] lemma modelFiliformBracket_coords {R : Type*} [CommRing R] (n : ℕ) (lam₁ lam₂ lam₃ : R)
    (a b : ModelFiliformPoisson R n lam₁ lam₂ lam₃) :
    (modelFiliformBracket R n lam₁ lam₂ lam₃ a b).coords =
      LieAlgebra.ModelFiliform.bracketCoords a.coords b.coords := rfl

/-- `modelFiliformBracket R n lam₁ lam₂ lam₃` is a Poisson bracket on
`ModelFiliformPoisson R n lam₁ lam₂ lam₃`. -/
theorem isPoissonBracket_modelFiliformBracket (R : Type*) [CommRing R] (n : ℕ)
    (lam₁ lam₂ lam₃ : R) :
    IsPoissonBracket (modelFiliformBracket R n lam₁ lam₂ lam₃) := by
  rw [isPoissonBracket_iff]
  refine ⟨fun a ↦ ?_, fun a b c ↦ ?_, fun a b c ↦ ?_⟩
  · ext k; simp only [modelFiliformBracket_coords, ModelFiliformPoisson.zero_coords,
      LieAlgebra.ModelFiliform.bracketCoords]; split_ifs <;> simp
  · ext k; simp only [ModelFiliformPoisson.add_coords, Pi.add_apply, modelFiliformBracket_coords,
      ModelFiliformPoisson.zero_coords, Pi.zero_apply]
    have hjac := congrFun (congrArg LieAlgebra.ModelFiliform.coords
      (lie_jacobi (⟨a.coords⟩ : LieAlgebra.ModelFiliform R n) ⟨b.coords⟩ ⟨c.coords⟩)) k
    simpa [LieAlgebra.ModelFiliform.bracket_coords] using hjac
  · ext k; simp only [modelFiliformBracket_coords, ModelFiliformPoisson.add_coords, Pi.add_apply]
    have hbr_mul : ∀ u v w : ModelFiliformPoisson R n lam₁ lam₂ lam₃,
        (modelFiliformBracket R n lam₁ lam₂ lam₃ u v * w).coords k = 0 := fun u v w ↦ by
      simp only [ModelFiliformPoisson.mul_coords, ModelFiliformPoisson.mulCoords,
        modelFiliformBracket_coords]
      split_ifs with hn hk
      · rw [LieAlgebra.ModelFiliform.bracketCoords_eq_zero_of_lt_two (by dsimp; omega),
          LieAlgebra.ModelFiliform.bracketCoords_eq_zero_of_lt_two (by dsimp; omega)]; ring
      · rfl
      · rfl
    have hlhs : LieAlgebra.ModelFiliform.bracketCoords (a * b).coords c.coords k = 0 := by
      by_cases hk2 : 2 ≤ k.1
      · rw [LieAlgebra.ModelFiliform.bracketCoords_eq_of_two_le hk2,
          ModelFiliformPoisson.mul_coords_eq_zero_of_lt a b (by dsimp; omega),
          ModelFiliformPoisson.mul_coords_eq_zero_of_lt a b (by dsimp; omega)]; ring
      · exact LieAlgebra.ModelFiliform.bracketCoords_eq_zero_of_lt_two (by omega)
    rw [hlhs, hbr_mul a c b, mul_comm a _, hbr_mul b c a, add_zero]

namespace ModelFiliformPoisson

/-- Lie algebra isomorphism between the underlying Lie algebra of
`ModelFiliformPoisson R n lam₁ lam₂ lam₃` and `LieAlgebra.ModelFiliform R n`. -/
def lieAlgEquiv (R : Type*) [CommRing R] (n : ℕ) (lam₁ lam₂ lam₃ : R) :
    (isPoissonBracket_modelFiliformBracket R n lam₁ lam₂ lam₃).LieAlg ≃ₗ⁅R⁆
      LieAlgebra.ModelFiliform R n where
  toFun p := ⟨p.val.coords⟩; invFun y := ⟨⟨y.coords⟩⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  map_lie' {_ _} := rfl

@[simp] lemma lieAlgEquiv_apply {R : Type*} [CommRing R] {n : ℕ} {lam₁ lam₂ lam₃ : R}
    (p : (isPoissonBracket_modelFiliformBracket R n lam₁ lam₂ lam₃).LieAlg) :
    lieAlgEquiv R n lam₁ lam₂ lam₃ p = ⟨p.val.coords⟩ := rfl

@[simp] lemma lieAlgEquiv_symm_apply {R : Type*} [CommRing R] {n : ℕ} {lam₁ lam₂ lam₃ : R}
    (y : LieAlgebra.ModelFiliform R n) :
    (lieAlgEquiv R n lam₁ lam₂ lam₃).symm y = ⟨⟨y.coords⟩⟩ := rfl

end ModelFiliformPoisson

section Classification

private lemma modelFiliform_mul_table_aux {P : Type*} [NonUnitalCommRing P] [Module ℂ P]
    [IsScalarTower ℂ P P] {B : P →ₗ[ℂ] P →ₗ[ℂ] P} (hB : IsPoissonBracket B) {n : ℕ}
    (hn : 3 ≤ n) (e : hB.LieAlg ≃ₗ⁅ℂ⁆ LieAlgebra.ModelFiliform ℂ n) :
    ∃ lam₁ lam₂ lam₃ : ℂ,
      (e.symm (LieAlgebra.ModelFiliform.x ℂ n ⟨0, by omega⟩)).val *
          (e.symm (LieAlgebra.ModelFiliform.x ℂ n ⟨0, by omega⟩)).val =
        lam₁ • (e.symm (LieAlgebra.ModelFiliform.x ℂ n ⟨n - 1, by omega⟩)).val ∧
      (e.symm (LieAlgebra.ModelFiliform.x ℂ n ⟨0, by omega⟩)).val *
          (e.symm (LieAlgebra.ModelFiliform.x ℂ n ⟨1, by omega⟩)).val =
        lam₂ • (e.symm (LieAlgebra.ModelFiliform.x ℂ n ⟨n - 1, by omega⟩)).val ∧
      (e.symm (LieAlgebra.ModelFiliform.x ℂ n ⟨1, by omega⟩)).val *
          (e.symm (LieAlgebra.ModelFiliform.x ℂ n ⟨1, by omega⟩)).val =
        lam₃ • (e.symm (LieAlgebra.ModelFiliform.x ℂ n ⟨n - 1, by omega⟩)).val ∧
      (∀ i j : Fin n, 2 ≤ i.1 ∨ 2 ≤ j.1 →
        (e.symm (LieAlgebra.ModelFiliform.x ℂ n i)).val *
          (e.symm (LieAlgebra.ModelFiliform.x ℂ n j)).val = 0) := by
  let x : Fin n → P := fun i ↦ (e.symm (LieAlgebra.ModelFiliform.x ℂ n i)).val
  let c : P →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun u ↦ (e ⟨u⟩).coords
      map_add' := fun u v ↦ congrArg LieAlgebra.ModelFiliform.coords (e.map_add ⟨u⟩ ⟨v⟩)
      map_smul' := fun r u ↦ congrArg LieAlgebra.ModelFiliform.coords (e.map_smul r ⟨u⟩) }
  have hc_inj : Function.Injective c := fun u v h ↦ congrArg LiePart.val <|
    e.injective (LieAlgebra.ModelFiliform.ext h)
  have hc_x : ∀ i : Fin n, c (x i) = Pi.single i 1 := fun i ↦ by
    change (e (e.symm (LieAlgebra.ModelFiliform.x ℂ n i))).coords = _
    rw [e.apply_symm_apply, LieAlgebra.ModelFiliform.x_coords]
  have hc_br : ∀ u v : P, ∀ k : Fin n,
      c (B u v) k = LieAlgebra.ModelFiliform.bracketCoords (c u) (c v) k := fun u v k ↦ by
    change (e ⁅(⟨u⟩ : hB.LieAlg), ⟨v⟩⁆).coords k = _
    rw [e.map_lie]
    exact congrFun (LieAlgebra.ModelFiliform.bracket_coords (e ⟨u⟩) (e ⟨v⟩)) k
  have hms : ∀ (r : ℂ) (u v : P), u * (r • v) = r • (u * v) := fun r u v ↦ by
    rw [mul_comm, smul_mul_assoc, mul_comm]
  have hne01 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  have hne1_last : (⟨1, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  have hne0_last : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  have hc_Bx0 : ∀ u : P, ∀ m : Fin n, 2 ≤ m.1 →
      c (B (x ⟨0, by omega⟩) u) m = c u ⟨m.1 - 1, by omega⟩ := fun u m hm ↦ by
    have hm0 : (⟨m.1 - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    rw [hc_br, LieAlgebra.ModelFiliform.bracketCoords_eq_of_two_le hm, hc_x,
      Pi.single_eq_same, Pi.single_eq_of_ne hm0]
    ring
  have hBx0_shift : ∀ i : Fin n, 2 ≤ i.1 → B (x ⟨0, by omega⟩) (x ⟨i.1 - 1, by omega⟩) = x i :=
    fun i hi ↦ hc_inj <| funext fun k ↦ by
      rw [hc_br]
      by_cases hk : 2 ≤ k.1
      · have h0i : (⟨0, by omega⟩ : Fin n) ≠ ⟨i.1 - 1, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        have hk0 : (⟨k.1 - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        rw [LieAlgebra.ModelFiliform.bracketCoords_eq_of_two_le hk, hc_x, hc_x, hc_x,
          Pi.single_eq_same, Pi.single_eq_of_ne h0i, Pi.single_eq_of_ne hk0, one_mul, mul_zero,
          sub_zero]
        by_cases hki : k.1 = i.1
        · have hk_eq : k = i := Fin.ext hki
          have hk1 : (⟨k.1 - 1, by omega⟩ : Fin n) = ⟨i.1 - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hk1, Pi.single_eq_same, hk_eq, Pi.single_eq_same]
        · have hne1 : (⟨k.1 - 1, by omega⟩ : Fin n) ≠ ⟨i.1 - 1, by omega⟩ :=
            Fin.ne_of_val_ne (by dsimp; omega)
          rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne (Fin.ne_of_val_ne hki)]
      · have hne : k ≠ i := Fin.ne_of_val_ne (by omega)
        rw [LieAlgebra.ModelFiliform.bracketCoords_eq_zero_of_lt_two (by omega), hc_x,
          Pi.single_eq_of_ne hne]
  have hBpos : ∀ i j : Fin n, 1 ≤ i.1 → 1 ≤ j.1 → B (x i) (x j) = 0 := fun i j hi hj ↦
    hc_inj <| funext fun k ↦ by
      rw [hc_br, map_zero, Pi.zero_apply]
      by_cases hk : 2 ≤ k.1
      · have h0i : (⟨0, by omega⟩ : Fin n) ≠ i := Fin.ne_of_val_ne (by dsimp; omega)
        have h0j : (⟨0, by omega⟩ : Fin n) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
        rw [LieAlgebra.ModelFiliform.bracketCoords_eq_of_two_le hk, hc_x, hc_x,
          Pi.single_eq_of_ne h0i, Pi.single_eq_of_ne h0j]; ring
      · exact LieAlgebra.ModelFiliform.bracketCoords_eq_zero_of_lt_two (by omega)
  have hBx01 : B (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) = x ⟨2, by omega⟩ :=
    hBx0_shift ⟨2, by omega⟩ (by dsimp; omega)
  have hBx1_2 : ∀ u : P, c (B (x ⟨1, by omega⟩) u) ⟨2, by omega⟩ = -c u ⟨0, by omega⟩ :=
    fun u ↦ by
      have h12 : (⟨(⟨2, by omega⟩ : Fin n).1 - 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ :=
        Fin.ext rfl
      rw [hc_br, LieAlgebra.ModelFiliform.bracketCoords_eq_of_two_le (by dsimp; omega), hc_x,
        Pi.single_eq_of_ne hne01.symm, h12, Pi.single_eq_same]; ring
  have hdecomp : ∀ (u : P) (a₀ a₁ al : ℂ), c u ⟨0, by omega⟩ = a₀ →
      c u ⟨1, by omega⟩ = a₁ → c u ⟨n - 1, by omega⟩ = al →
      (∀ k : Fin n, 2 ≤ k.1 → k.1 + 1 < n → c u k = 0) →
      u = a₀ • x ⟨0, by omega⟩ + a₁ • x ⟨1, by omega⟩ + al • x ⟨n - 1, by omega⟩ := by
    intro u a₀ a₁ al h0 h1 hl hmid
    refine hc_inj (funext fun k ↦ ?_)
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc_x]
    by_cases hk0 : k.1 = 0
    · have hk0' : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hk0', h0, Pi.single_eq_same, Pi.single_eq_of_ne hne01.symm,
        Pi.single_eq_of_ne hne0_last]; ring
    · by_cases hk1 : k.1 = 1
      · have hk1' : k = ⟨1, by omega⟩ := Fin.ext hk1
        rw [hk1', h1, Pi.single_eq_of_ne hne01, Pi.single_eq_same,
          Pi.single_eq_of_ne hne1_last]; ring
      · by_cases hk_last : k.1 = n - 1
        · have hkl' : k = ⟨n - 1, by omega⟩ := Fin.ext hk_last
          rw [hkl', hl, Pi.single_eq_of_ne hne0_last.symm,
            Pi.single_eq_of_ne hne1_last.symm, Pi.single_eq_same]; ring
        · rw [hmid k (by omega) (by omega), Pi.single_eq_of_ne (Fin.ne_of_val_ne hk0),
            Pi.single_eq_of_ne (Fin.ne_of_val_ne hk1),
            Pi.single_eq_of_ne (Fin.ne_of_val_ne hk_last)]; ring
  let lam₀₀ : ℂ := c (x ⟨0, by omega⟩ * x ⟨0, by omega⟩) ⟨0, by omega⟩
  let lam₁ : ℂ := c (x ⟨0, by omega⟩ * x ⟨0, by omega⟩) ⟨n - 1, by omega⟩
  have hx0x0_mid : ∀ k : Fin n, 1 ≤ k.1 → k.1 + 1 < n →
      c (x ⟨0, by omega⟩ * x ⟨0, by omega⟩) k = 0 := fun k hk1 hk2 ↦ by
    have h0 : B (x ⟨0, by omega⟩) (x ⟨0, by omega⟩ * x ⟨0, by omega⟩) = 0 := by
      rw [hB.skew, hB.leibniz_left, hB.apply_self, zero_mul, mul_zero, add_zero, neg_zero]
    have h1 := congrArg (fun z ↦ c z ⟨k.1 + 1, hk2⟩) h0
    rw [hc_Bx0 _ ⟨k.1 + 1, hk2⟩ (by dsimp; omega), map_zero, Pi.zero_apply] at h1
    have hk_eq : (⟨(⟨k.1 + 1, hk2⟩ : Fin n).1 - 1, by omega⟩ : Fin n) = k := Fin.ext rfl
    rw [hk_eq] at h1; exact h1
  have hx0x0_eq : x ⟨0, by omega⟩ * x ⟨0, by omega⟩ =
      lam₀₀ • x ⟨0, by omega⟩ + lam₁ • x ⟨n - 1, by omega⟩ := by
    have hd := hdecomp _ lam₀₀ 0 lam₁ rfl
      (hx0x0_mid ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)) rfl
      (fun k hk _ ↦ hx0x0_mid k (by omega) (by omega))
    simpa only [zero_smul, add_zero] using hd
  have hx1x1_0 : c (x ⟨1, by omega⟩ * x ⟨1, by omega⟩) ⟨0, by omega⟩ = 0 := by
    have h0 : B (x ⟨1, by omega⟩) (x ⟨1, by omega⟩ * x ⟨1, by omega⟩) = 0 := by
      rw [hB.skew, hB.leibniz_left, hB.apply_self, zero_mul, mul_zero, add_zero, neg_zero]
    have h1 := congrArg (fun z ↦ c z ⟨2, by omega⟩) h0
    rw [hBx1_2, map_zero, Pi.zero_apply, neg_eq_zero] at h1; exact h1
  let lam₀₁ : ℂ := c (x ⟨0, by omega⟩ * x ⟨1, by omega⟩) ⟨0, by omega⟩
  have hx1x2_eq : x ⟨1, by omega⟩ * x ⟨2, by omega⟩ = lam₀₁ • x ⟨2, by omega⟩ := by
    have h1 := hB.leibniz_left (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨1, by omega⟩)
    rw [hBx01, hB.apply_self, mul_zero, add_zero,
      mul_comm (x ⟨2, by omega⟩) (x ⟨1, by omega⟩)] at h1
    rw [← h1, hB.skew]
    refine hc_inj (funext fun k ↦ ?_)
    rw [map_neg, map_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hc_br, hc_x, hc_x]
    by_cases hk2 : 2 ≤ k.1
    · rw [LieAlgebra.ModelFiliform.bracketCoords_eq_of_two_le hk2]
      by_cases hk_eq2 : k.1 = 2
      · have hk2' : k = ⟨2, by omega⟩ := Fin.ext hk_eq2
        have h_k2 : (Pi.single ⟨2, by omega⟩ (1 : ℂ) : Fin n → ℂ) k = 1 := by
          rw [hk2', Pi.single_eq_same]
        have hk1' : (⟨k.1 - 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
        have h_k1 : (Pi.single ⟨1, by omega⟩ (1 : ℂ) : Fin n → ℂ) ⟨k.1 - 1, by omega⟩ = 1 := by
          rw [hk1', Pi.single_eq_same]
        rw [Pi.single_eq_of_ne hne01.symm, h_k1, h_k2]; ring
      · have hne2 : k ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne hk_eq2
        have hne1' : (⟨k.1 - 1, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        rw [Pi.single_eq_of_ne hne2, Pi.single_eq_of_ne hne1', Pi.single_eq_of_ne hne01.symm]
        ring
    · have hne2 : k ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by omega : k.1 ≠ 2)
      rw [LieAlgebra.ModelFiliform.bracketCoords_eq_zero_of_lt_two (by omega),
        Pi.single_eq_of_ne hne2]; ring
  have hx1x1_coeff : ∀ m : Fin n, 2 ≤ m.1 →
      (2 : ℂ) * c (x ⟨1, by omega⟩ * x ⟨2, by omega⟩) m =
        c (x ⟨1, by omega⟩ * x ⟨1, by omega⟩) ⟨m.1 - 1, by omega⟩ := fun m hm ↦ by
    have h1 : (2 : ℂ) • (x ⟨1, by omega⟩ * x ⟨2, by omega⟩) =
        B (x ⟨0, by omega⟩) (x ⟨1, by omega⟩ * x ⟨1, by omega⟩) := by
      have h2 := hB.leibniz_left (x ⟨1, by omega⟩) (x ⟨1, by omega⟩) (x ⟨0, by omega⟩)
      rw [hB.skew (x ⟨1, by omega⟩) (x ⟨0, by omega⟩), hBx01, neg_mul, mul_neg,
        mul_comm (x ⟨2, by omega⟩) (x ⟨1, by omega⟩), ← two_smul ℂ,
        hB.skew (x ⟨1, by omega⟩ * x ⟨1, by omega⟩) (x ⟨0, by omega⟩)] at h2
      have h3 := congrArg Neg.neg h2
      simpa [smul_neg] using h3.symm
    have h2 := congrArg (fun z ↦ c z m) h1
    rw [map_smul, Pi.smul_apply, smul_eq_mul, hc_Bx0 _ m hm] at h2; exact h2
  let lam₃ : ℂ := c (x ⟨1, by omega⟩ * x ⟨1, by omega⟩) ⟨n - 1, by omega⟩
  have hx1x1_eq : x ⟨1, by omega⟩ * x ⟨1, by omega⟩ =
      (2 * lam₀₁) • x ⟨1, by omega⟩ + lam₃ • x ⟨n - 1, by omega⟩ := by
    have h1 : c (x ⟨1, by omega⟩ * x ⟨1, by omega⟩) ⟨1, by omega⟩ = 2 * lam₀₁ := by
      have h := hx1x1_coeff ⟨2, by omega⟩ (by dsimp; omega)
      rw [hx1x2_eq, map_smul, Pi.smul_apply, smul_eq_mul, hc_x, Pi.single_eq_same, mul_one] at h
      exact h.symm
    have hmid : ∀ k : Fin n, 2 ≤ k.1 → k.1 + 1 < n →
        c (x ⟨1, by omega⟩ * x ⟨1, by omega⟩) k = 0 := fun k hk2 hk3 ↦ by
      have h := hx1x1_coeff ⟨k.1 + 1, hk3⟩ (by dsimp; omega)
      rw [hx1x2_eq, map_smul, Pi.smul_apply, smul_eq_mul, hc_x,
        Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega)), mul_zero, mul_zero] at h
      have hk_eq : (⟨(⟨k.1 + 1, hk3⟩ : Fin n).1 - 1, by omega⟩ : Fin n) = k := Fin.ext rfl
      rw [hk_eq] at h; exact h.symm
    simpa only [zero_smul, zero_add] using
      hdecomp (x ⟨1, by omega⟩ * x ⟨1, by omega⟩) 0 (2 * lam₀₁) lam₃ hx1x1_0 h1 rfl hmid
  have hx0xi_eq : ∀ i : Fin n, 2 ≤ i.1 → x ⟨0, by omega⟩ * x i = (lam₀₀ / 2) • x i := fun i hi ↦ by
    have h1 := hB.leibniz_left (x ⟨0, by omega⟩) (x ⟨0, by omega⟩) (x ⟨i.1 - 1, by omega⟩)
    rw [hBx0_shift i hi, mul_comm (x i) (x ⟨0, by omega⟩), ← two_smul ℂ (x ⟨0, by omega⟩ * x i),
      hx0x0_eq, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, hBx0_shift i hi, hBpos ⟨n - 1, by omega⟩ ⟨i.1 - 1, by omega⟩
        (by dsimp; omega) (by dsimp; omega), smul_zero, add_zero] at h1
    have h2 := congrArg ((2 : ℂ)⁻¹ • ·) h1.symm
    rwa [smul_smul, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, mul_comm (2 : ℂ)⁻¹ lam₀₀,
      ← div_eq_mul_inv] at h2
  have hx0x1_coeff : ∀ m : Fin n, 2 ≤ m.1 →
      c (x ⟨0, by omega⟩ * x ⟨2, by omega⟩) m =
        c (x ⟨0, by omega⟩ * x ⟨1, by omega⟩) ⟨m.1 - 1, by omega⟩ := fun m hm ↦ by
    have h1 := hB.leibniz_left (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨0, by omega⟩)
    rw [hB.apply_self, zero_mul, zero_add, hB.skew (x ⟨1, by omega⟩) (x ⟨0, by omega⟩), hBx01,
      mul_neg, hB.skew (x ⟨0, by omega⟩ * x ⟨1, by omega⟩) (x ⟨0, by omega⟩)] at h1
    have h2 := congrArg (fun z ↦ c (-z) m) h1
    rw [map_neg, Pi.neg_apply, neg_neg, map_neg, Pi.neg_apply, neg_neg, hc_Bx0 _ m hm] at h2
    exact h2.symm
  let lam₂ : ℂ := c (x ⟨0, by omega⟩ * x ⟨1, by omega⟩) ⟨n - 1, by omega⟩
  have hx0x1_eq : x ⟨0, by omega⟩ * x ⟨1, by omega⟩ =
      lam₀₁ • x ⟨0, by omega⟩ + (lam₀₀ / 2) • x ⟨1, by omega⟩ + lam₂ • x ⟨n - 1, by omega⟩ := by
    have h1 : c (x ⟨0, by omega⟩ * x ⟨1, by omega⟩) ⟨1, by omega⟩ = lam₀₀ / 2 := by
      have h := hx0x1_coeff ⟨2, by omega⟩ (by dsimp; omega)
      rw [hx0xi_eq ⟨2, by omega⟩ (by dsimp; omega), map_smul, Pi.smul_apply, smul_eq_mul, hc_x,
        Pi.single_eq_same, mul_one] at h; exact h.symm
    have hmid : ∀ k : Fin n, 2 ≤ k.1 → k.1 + 1 < n →
        c (x ⟨0, by omega⟩ * x ⟨1, by omega⟩) k = 0 := fun k hk2 hk3 ↦ by
      have h := hx0x1_coeff ⟨k.1 + 1, hk3⟩ (by dsimp; omega)
      rw [hx0xi_eq ⟨2, by omega⟩ (by dsimp; omega), map_smul, Pi.smul_apply, smul_eq_mul, hc_x,
        Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega)), mul_zero] at h
      have hk_eq : (⟨(⟨k.1 + 1, hk3⟩ : Fin n).1 - 1, by omega⟩ : Fin n) = k := Fin.ext rfl
      rw [hk_eq] at h; exact h.symm
    exact hdecomp _ lam₀₁ (lam₀₀ / 2) lam₂ rfl h1 rfl hmid
  have hx1xi_eq : ∀ i : Fin n, 2 ≤ i.1 → x ⟨1, by omega⟩ * x i = lam₀₁ • x i := fun i hi ↦ by
    have h1 := hB.leibniz_left (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨i.1 - 1, by omega⟩)
    rw [hBx0_shift i hi, mul_comm (x i) (x ⟨1, by omega⟩),
      hBpos ⟨1, by omega⟩ ⟨i.1 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega), mul_zero,
      add_zero, hx0x1_eq, map_add, map_add, map_smul, map_smul, map_smul, LinearMap.add_apply,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      hBx0_shift i hi, hBpos ⟨1, by omega⟩ ⟨i.1 - 1, by omega⟩ (by dsimp; omega)
        (by dsimp; omega), hBpos ⟨n - 1, by omega⟩ ⟨i.1 - 1, by omega⟩ (by dsimp; omega)
        (by dsimp; omega), smul_zero, smul_zero, add_zero, add_zero] at h1
    exact h1.symm
  have hxixj_eq : ∀ i j : Fin n, 2 ≤ i.1 → 2 ≤ j.1 → x i * x j = 0 := fun i j hi hj ↦ by
    have h1 := hB.leibniz_left (x ⟨0, by omega⟩) (x j) (x ⟨i.1 - 1, by omega⟩)
    rw [hBx0_shift i hi, hBpos j ⟨i.1 - 1, by omega⟩ (by omega) (by dsimp; omega), mul_zero,
      add_zero, hx0xi_eq j hj, map_smul, LinearMap.smul_apply,
      hBpos j ⟨i.1 - 1, by omega⟩ (by omega) (by dsimp; omega), smul_zero] at h1
    exact h1.symm
  have hlam00 : lam₀₀ = 0 := by
    have hassoc := mul_assoc (x ⟨0, by omega⟩) (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)
    have h1 : (x ⟨0, by omega⟩ * x ⟨0, by omega⟩) * x ⟨1, by omega⟩ =
        lam₀₀ • (lam₀₁ • x ⟨0, by omega⟩ + (lam₀₀ / 2) • x ⟨1, by omega⟩ +
          lam₂ • x ⟨n - 1, by omega⟩) + (lam₁ * lam₀₁) • x ⟨n - 1, by omega⟩ := by
      rw [hx0x0_eq, add_mul, smul_mul_assoc, smul_mul_assoc, hx0x1_eq,
        mul_comm (x ⟨n - 1, by omega⟩) (x ⟨1, by omega⟩),
        hx1xi_eq ⟨n - 1, by omega⟩ (by dsimp; omega), smul_smul]
    have h2 : x ⟨0, by omega⟩ * (x ⟨0, by omega⟩ * x ⟨1, by omega⟩) =
        lam₀₁ • (lam₀₀ • x ⟨0, by omega⟩ + lam₁ • x ⟨n - 1, by omega⟩) +
          (lam₀₀ / 2) • (lam₀₁ • x ⟨0, by omega⟩ + (lam₀₀ / 2) • x ⟨1, by omega⟩ +
            lam₂ • x ⟨n - 1, by omega⟩) +
          (lam₂ * (lam₀₀ / 2)) • x ⟨n - 1, by omega⟩ := by
      rw [hx0x1_eq, mul_add, mul_add, hms, hms, hms, hx0x0_eq, hx0x1_eq,
        hx0xi_eq ⟨n - 1, by omega⟩ (by dsimp; omega), smul_smul]
    rw [h1, h2] at hassoc
    have hc1 := congrArg (fun z ↦ c z ⟨1, by omega⟩) hassoc
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc_x,
      Pi.single_eq_same, Pi.single_eq_of_ne hne01, Pi.single_eq_of_ne hne1_last,
      mul_zero, mul_one, zero_add, add_zero] at hc1
    have hsq : lam₀₀ * lam₀₀ = 0 := calc
      lam₀₀ * lam₀₀ = 4 * (lam₀₀ * (lam₀₀ / 2) - lam₀₀ / 2 * (lam₀₀ / 2)) := by ring
      _ = 0 := by rw [sub_eq_zero.mpr hc1, mul_zero]
    exact mul_self_eq_zero.mp hsq
  have hlam01 : lam₀₁ = 0 := by
    have hx0x1' : x ⟨0, by omega⟩ * x ⟨1, by omega⟩ =
        lam₀₁ • x ⟨0, by omega⟩ + lam₂ • x ⟨n - 1, by omega⟩ := by
      rw [hx0x1_eq, hlam00, zero_div, zero_smul, add_zero]
    have hx0x_last : x ⟨0, by omega⟩ * x ⟨n - 1, by omega⟩ = 0 := by
      rw [hx0xi_eq ⟨n - 1, by omega⟩ (by dsimp; omega), hlam00, zero_div, zero_smul]
    have hassoc := mul_assoc (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨1, by omega⟩)
    have h1 : (x ⟨0, by omega⟩ * x ⟨1, by omega⟩) * x ⟨1, by omega⟩ =
        lam₀₁ • (lam₀₁ • x ⟨0, by omega⟩ + lam₂ • x ⟨n - 1, by omega⟩) +
          (lam₂ * lam₀₁) • x ⟨n - 1, by omega⟩ := by
      rw [hx0x1', add_mul, smul_mul_assoc, smul_mul_assoc, hx0x1',
        mul_comm (x ⟨n - 1, by omega⟩) (x ⟨1, by omega⟩),
        hx1xi_eq ⟨n - 1, by omega⟩ (by dsimp; omega), smul_smul]
    have h2 : x ⟨0, by omega⟩ * (x ⟨1, by omega⟩ * x ⟨1, by omega⟩) =
        (2 * lam₀₁) • (lam₀₁ • x ⟨0, by omega⟩ + lam₂ • x ⟨n - 1, by omega⟩) := by
      rw [hx1x1_eq, mul_add, hms, hms, hx0x1', hx0x_last, smul_zero, add_zero]
    rw [h1, h2] at hassoc
    have hc0 := congrArg (fun z ↦ c z ⟨0, by omega⟩) hassoc
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc_x,
      Pi.single_eq_same, Pi.single_eq_of_ne hne0_last, mul_zero, mul_one, add_zero] at hc0
    have hsq : lam₀₁ * lam₀₁ = 0 := calc
      lam₀₁ * lam₀₁ = 2 * lam₀₁ * lam₀₁ - lam₀₁ * lam₀₁ := by ring
      _ = 0 := sub_eq_zero.mpr hc0.symm
    exact mul_self_eq_zero.mp hsq
  refine ⟨lam₁, lam₂, lam₃, ?_, ?_, ?_, fun i j hij ↦ ?_⟩
  · rw [hx0x0_eq, hlam00, zero_smul, zero_add]
  · rw [hx0x1_eq, hlam00, hlam01, zero_smul, zero_div, zero_smul, zero_add, zero_add]
  · rw [hx1x1_eq, hlam01, mul_zero, zero_smul, zero_add]
  · have hzero : ∀ p q : Fin n, 2 ≤ q.1 → x p * x q = 0 := fun p q hq ↦ by
      by_cases hp0 : p.1 = 0
      · have hp0' : p = ⟨0, by omega⟩ := Fin.ext hp0
        rw [hp0', hx0xi_eq q hq, hlam00, zero_div, zero_smul]
      · by_cases hp1 : p.1 = 1
        · have hp1' : p = ⟨1, by omega⟩ := Fin.ext hp1
          rw [hp1', hx1xi_eq q hq, hlam01, zero_smul]
        · exact hxixj_eq p q (by omega) hq
    rcases hij with hi | hj
    · rw [mul_comm]; exact hzero j i hi
    · exact hzero i j hj

/-- Classification of complex Poisson algebras on the `n`-dimensional model filiform Lie algebra
`L^n` (`3 ≤ n`): every such Poisson algebra has multiplication table
`x_0 * x_0 = lam₁ • x_{n-1}`, `x_0 * x_1 = lam₂ • x_{n-1}`, `x_1 * x_1 = lam₃ • x_{n-1}` (and `0`
elsewhere) along `x_i = (e.symm (ModelFiliform.x ℂ n i)).val`, and is isomorphic as a Poisson
algebra to `ModelFiliformPoisson ℂ n lam₁ lam₂ lam₃`. -/
theorem modelFiliform_classification {P : Type*} [NonUnitalCommRing P] [Module ℂ P]
    [IsScalarTower ℂ P P] {B : P →ₗ[ℂ] P →ₗ[ℂ] P} (hB : IsPoissonBracket B)
    {n : ℕ} (hn : 3 ≤ n) (e : hB.LieAlg ≃ₗ⁅ℂ⁆ LieAlgebra.ModelFiliform ℂ n) :
    ∃ lam₁ lam₂ lam₃ : ℂ,
      (e.symm (LieAlgebra.ModelFiliform.x ℂ n ⟨0, by omega⟩)).val *
          (e.symm (LieAlgebra.ModelFiliform.x ℂ n ⟨0, by omega⟩)).val =
        lam₁ • (e.symm (LieAlgebra.ModelFiliform.x ℂ n ⟨n - 1, by omega⟩)).val ∧
      (e.symm (LieAlgebra.ModelFiliform.x ℂ n ⟨0, by omega⟩)).val *
          (e.symm (LieAlgebra.ModelFiliform.x ℂ n ⟨1, by omega⟩)).val =
        lam₂ • (e.symm (LieAlgebra.ModelFiliform.x ℂ n ⟨n - 1, by omega⟩)).val ∧
      (e.symm (LieAlgebra.ModelFiliform.x ℂ n ⟨1, by omega⟩)).val *
          (e.symm (LieAlgebra.ModelFiliform.x ℂ n ⟨1, by omega⟩)).val =
        lam₃ • (e.symm (LieAlgebra.ModelFiliform.x ℂ n ⟨n - 1, by omega⟩)).val ∧
      (∀ i j : Fin n, 2 ≤ i.1 ∨ 2 ≤ j.1 →
        (e.symm (LieAlgebra.ModelFiliform.x ℂ n i)).val *
          (e.symm (LieAlgebra.ModelFiliform.x ℂ n j)).val = 0) ∧
      Nonempty (PoissonEquiv ℂ B (modelFiliformBracket ℂ n lam₁ lam₂ lam₃)) := by
  obtain ⟨lam₁, lam₂, lam₃, hm00, hm01, hm11, hmvan⟩ := modelFiliform_mul_table_aux hB hn e
  refine ⟨lam₁, lam₂, lam₃, hm00, hm01, hm11, hmvan, ⟨?_⟩⟩
  let Φ : P ≃ₗ[ℂ] ModelFiliformPoisson ℂ n lam₁ lam₂ lam₃ :=
    { toFun := fun u ↦ ⟨(e ⟨u⟩).coords⟩
      invFun := fun y ↦ (e.symm ⟨y.coords⟩).val
      left_inv := fun u ↦ congrArg LiePart.val (e.symm_apply_apply ⟨u⟩)
      right_inv := fun y ↦ ModelFiliformPoisson.ext
        (congrArg LieAlgebra.ModelFiliform.coords (e.apply_symm_apply ⟨y.coords⟩))
      map_add' := fun u v ↦ ModelFiliformPoisson.ext
        (congrArg LieAlgebra.ModelFiliform.coords (e.map_add ⟨u⟩ ⟨v⟩))
      map_smul' := fun r u ↦ ModelFiliformPoisson.ext
        (congrArg LieAlgebra.ModelFiliform.coords (e.map_smul r ⟨u⟩)) }
  have hΦ_symm_x : ∀ i : Fin n,
      Φ.symm (ModelFiliformPoisson.x ℂ n lam₁ lam₂ lam₃ i) =
        (e.symm (LieAlgebra.ModelFiliform.x ℂ n i)).val := fun _ ↦ rfl
  have hΦ_x : ∀ i : Fin n,
      Φ (e.symm (LieAlgebra.ModelFiliform.x ℂ n i)).val =
        ModelFiliformPoisson.x ℂ n lam₁ lam₂ lam₃ i := fun i ↦ by
    rw [← hΦ_symm_x i, Φ.apply_symm_apply]
  let b : Module.Basis (Fin n) ℂ P := (ModelFiliformPoisson.basis ℂ n lam₁ lam₂ lam₃).map Φ.symm
  have hbi : ∀ i : Fin n, b i = (e.symm (LieAlgebra.ModelFiliform.x ℂ n i)).val := fun i ↦ by
    simp [b, hΦ_symm_x]
  have hmul_basis : ∀ i j : Fin n,
      Φ ((e.symm (LieAlgebra.ModelFiliform.x ℂ n i)).val *
          (e.symm (LieAlgebra.ModelFiliform.x ℂ n j)).val) =
        Φ (e.symm (LieAlgebra.ModelFiliform.x ℂ n i)).val *
          Φ (e.symm (LieAlgebra.ModelFiliform.x ℂ n j)).val := fun i j ↦ by
    rw [hΦ_x i, hΦ_x j]
    by_cases hi : 2 ≤ i.1
    · rw [hmvan i j (Or.inl hi), map_zero,
        ModelFiliformPoisson.x_mul_x_eq_zero_of_two_le (Or.inl hi)]
    · by_cases hj : 2 ≤ j.1
      · rw [hmvan i j (Or.inr hj), map_zero,
          ModelFiliformPoisson.x_mul_x_eq_zero_of_two_le (Or.inr hj)]
      · have hi01 : i.1 = 0 ∨ i.1 = 1 := by omega
        have hj01 : j.1 = 0 ∨ j.1 = 1 := by omega
        rcases hi01 with hi0 | hi1 <;> rcases hj01 with hj0 | hj1
        · have hi0' : i = ⟨0, by omega⟩ := Fin.ext hi0
          have hj0' : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hi0', hj0', hm00, map_smul, hΦ_x, ModelFiliformPoisson.x_zero_mul_x_zero hn]
        · have hi0' : i = ⟨0, by omega⟩ := Fin.ext hi0
          have hj1' : j = ⟨1, by omega⟩ := Fin.ext hj1
          rw [hi0', hj1', hm01, map_smul, hΦ_x, ModelFiliformPoisson.x_zero_mul_x_one hn]
        · have hi1' : i = ⟨1, by omega⟩ := Fin.ext hi1
          have hj0' : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hi1', hj0', mul_comm, hm01, map_smul, hΦ_x, mul_comm,
            ModelFiliformPoisson.x_zero_mul_x_one hn]
        · have hi1' : i = ⟨1, by omega⟩ := Fin.ext hi1
          have hj1' : j = ⟨1, by omega⟩ := Fin.ext hj1
          rw [hi1', hj1', hm11, map_smul, hΦ_x, ModelFiliformPoisson.x_one_mul_x_one hn]
  have hms : ∀ (r : ℂ) (u v : P), u * (r • v) = r • (u * v) := fun r u v ↦ by
    rw [mul_comm, smul_mul_assoc, mul_comm]
  have hms' : ∀ (r : ℂ) (u v : ModelFiliformPoisson ℂ n lam₁ lam₂ lam₃),
      u * (r • v) = r • (u * v) := fun r u v ↦ by rw [mul_comm, smul_mul_assoc, mul_comm]
  refine
    { toLinearEquiv := Φ
      map_mul' := fun u v ↦ by
        change Φ (u * v) = Φ u * Φ v
        conv_lhs =>
          rw [← b.sum_repr u, ← b.sum_repr v, Finset.sum_mul]
          simp only [Finset.mul_sum, smul_mul_assoc, hms, map_sum, map_smul, hbi]
        conv_rhs =>
          rw [← b.sum_repr u, ← b.sum_repr v, map_sum, map_sum, Finset.sum_mul]
          simp only [Finset.mul_sum, map_smul, smul_mul_assoc, hms', hbi]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [hmul_basis i j, smul_comm]
      map_bracket' := fun u v ↦ by
        change Φ (B u v) = modelFiliformBracket ℂ n lam₁ lam₂ lam₃ (Φ u) (Φ v)
        apply ModelFiliformPoisson.ext
        have h0 : ⁅(⟨u⟩ : hB.LieAlg), ⟨v⟩⁆ = (⟨B u v⟩ : hB.LieAlg) := rfl
        have h := congrArg LieAlgebra.ModelFiliform.coords (e.map_lie (x := (⟨u⟩ : hB.LieAlg)) ⟨v⟩)
        rw [h0] at h
        simpa [Φ] using h }

end Classification

end PoissonAlgebra

end Papers.arxiv_2405_05859
