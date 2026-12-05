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

public import Papers.arxiv_2405_05859.Models
public import Papers.arxiv_2405_05859.ModelsQ4

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The 3-Dimensional Family `𝔮₃(λ)`, Simplicity vs. Solvability, and Isomorphism with `L₁(γ)`

Coordinate-space model and structural properties for the 3-dimensional skew-symmetric family
`𝔮₃(λ)` over arbitrary commutative rings and fields:
- `LieAlgebra.Q3`, `LieAlgebra.Q3Bracket`, Jacobi characterization `Matrix.trace lam = 0`
  (`LieAlgebra.Q3.jacobi_iff`), and the Lie algebra wrapper `LieAlgebra.Q3Lie`.
- Direct-sum abbreviations `LieAlgebra.Q3Prod` (`𝔮₃(λ) ⊕ F^k`) and `LieAlgebra.Q4Prod`
  (`𝔮₄(λ, μ) ⊕ F^k`), and isomorphism `L₁(γ) ≃ₗ⁅R⁆ 𝔮₃([[1, 0], [γ, -1]])`.
- Simplicity when `Matrix.det lam ≠ 0`, 2-step solvability when `Matrix.det lam = 0`, and
  isomorphism `𝔮₃(λ) ≃ₗ⁅F⁆ L₁(γ)` whenever `lam.charpoly` admits a root in `F`.

## Main declarations

- `LieAlgebra.Q3`, `LieAlgebra.Q3Bracket`, `LieAlgebra.Q3.jacobi_iff`, `LieAlgebra.Q3Lie`,
  `LieAlgebra.finrank_Q3Lie`, `LieAlgebra.Q3Prod`, `LieAlgebra.finrank_Q3Prod`,
  `LieAlgebra.Q4Prod`, `LieAlgebra.finrank_Q4Prod`, `LieAlgebra.L1.equivQ3Lie`
- `LieAlgebra.exists_mulVec_eq_zero_of_det_eq_zero`
- `LieAlgebra.Q3Lie.isSimple_of_det_ne_zero`, `LieAlgebra.Q3Lie.not_isSolvable_of_det_ne_zero`,
  `LieAlgebra.Q3Lie.center_eq_bot_of_det_ne_zero`,
  `LieAlgebra.Q3Lie.derivedSeries_two_eq_bot_of_det_eq_zero`,
  `LieAlgebra.Q3Lie.derivedSeries_three_eq_bot_of_det_eq_zero`,
  `LieAlgebra.Q3Lie.isSolvable_of_det_eq_zero`,
  `LieAlgebra.Q3Lie.exists_lieEquiv_L1_of_isRoot_charpoly`

## Source correspondence

- Section 4.2, Remark `\label{remq3}`: `LieAlgebra.Q3`, `LieAlgebra.Q3Bracket`,
  `LieAlgebra.Q3.jacobi_iff`, `LieAlgebra.Q3Lie`.
- Section 4.2, Lemma `\label{q3sim}`: `LieAlgebra.Q3Lie.isSimple_of_det_ne_zero`,
  `LieAlgebra.Q3Lie.isSolvable_of_det_eq_zero`.
- Section 4.2, Remark `\label{reml1}`:
  `LieAlgebra.Q3Lie.exists_lieEquiv_L1_of_isRoot_charpoly`, `LieAlgebra.L1.equivQ3Lie`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_05859

namespace LieAlgebra

/-- The 3-dimensional skew-symmetric algebra `𝔮₃(λ)` over `R` with basis `(h, x, y)` and bilinear
bracket `[h, x] = λ₀₀ x + λ₀₁ y`, `[h, y] = λ₁₀ x + λ₁₁ y`, `[x, y] = h`. -/
@[ext]
structure Q3 (R : Type*) (lam : Matrix (Fin 2) (Fin 2) R) where
  /-- Coordinate vector in `Fin 3 → R` with respect to `(h, x, y)`. -/
  coords : Fin 3 → R

namespace Q3

section CommRing

variable {R : Type*} [CommRing R] {lam : Matrix (Fin 2) (Fin 2) R}

instance : Zero (Q3 R lam) := ⟨⟨0⟩⟩
instance : Add (Q3 R lam) := ⟨fun u v ↦ ⟨u.coords + v.coords⟩⟩
instance : Neg (Q3 R lam) := ⟨fun u ↦ ⟨-u.coords⟩⟩
instance : Sub (Q3 R lam) := ⟨fun u v ↦ ⟨u.coords - v.coords⟩⟩
instance : SMul ℕ (Q3 R lam) := ⟨fun n u ↦ ⟨n • u.coords⟩⟩
instance : SMul ℤ (Q3 R lam) := ⟨fun n u ↦ ⟨n • u.coords⟩⟩
instance : SMul R (Q3 R lam) := ⟨fun r u ↦ ⟨r • u.coords⟩⟩
@[simp] lemma zero_coords : (0 : Q3 R lam).coords = 0 := rfl
@[simp] lemma add_coords (u v : Q3 R lam) : (u + v).coords = u.coords + v.coords := rfl
@[simp] lemma neg_coords (u : Q3 R lam) : (-u).coords = -u.coords := rfl
@[simp] lemma sub_coords (u v : Q3 R lam) : (u - v).coords = u.coords - v.coords := rfl
@[simp] lemma smul_coords (r : R) (u : Q3 R lam) : (r • u).coords = r • u.coords := rfl

/-- Additive group structure on `Q3 R lam`. -/
instance : AddCommGroup (Q3 R lam) :=
  Function.Injective.addCommGroup Q3.coords (fun _ _ ↦ Q3.ext) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `Q3 R lam`. -/
instance : Module R (Q3 R lam) :=
  Function.Injective.module R
    { toFun := Q3.coords, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ Q3.ext) (fun _ _ ↦ rfl)

/-- Coordinate skew-symmetric bracket on `𝔮₃(λ)`. -/
def bracketCoords (lam : Matrix (Fin 2) (Fin 2) R) (u v : Fin 3 → R) : Fin 3 → R
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => lam 0 0 * (u 0 * v 1 - u 1 * v 0) + lam 1 0 * (u 0 * v 2 - u 2 * v 0)
  | 2 => lam 0 1 * (u 0 * v 1 - u 1 * v 0) + lam 1 1 * (u 0 * v 2 - u 2 * v 0)

@[simp] lemma bracketCoords_zero (u v : Fin 3 → R) :
    bracketCoords lam u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
@[simp] lemma bracketCoords_one (u v : Fin 3 → R) : bracketCoords lam u v 1 =
    lam 0 0 * (u 0 * v 1 - u 1 * v 0) + lam 1 0 * (u 0 * v 2 - u 2 * v 0) := rfl
@[simp] lemma bracketCoords_two (u v : Fin 3 → R) : bracketCoords lam u v 2 =
    lam 0 1 * (u 0 * v 1 - u 1 * v 0) + lam 1 1 * (u 0 * v 2 - u 2 * v 0) := rfl

end CommRing

/-- Canonical `R`-linear equivalence between `Q3 R lam` and `Fin 3 → R`. -/
def toLinearEquiv (R : Type*) [CommRing R] (lam : Matrix (Fin 2) (Fin 2) R) :
    Q3 R lam ≃ₗ[R] (Fin 3 → R) where
  toFun := Q3.coords; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun := Q3.mk; left_inv _ := rfl; right_inv _ := rfl

/-- Standard coordinate basis `(h, x, y)` of `Q3 R lam`. -/
noncomputable def basis (R : Type*) [CommRing R] (lam : Matrix (Fin 2) (Fin 2) R) :
    Module.Basis (Fin 3) R (Q3 R lam) :=
  Module.Basis.ofEquivFun (toLinearEquiv R lam)

/-- Basis element `h` of `𝔮₃(λ)`. -/
def h (R : Type*) [CommRing R] (lam : Matrix (Fin 2) (Fin 2) R) : Q3 R lam := ⟨![1, 0, 0]⟩
/-- Basis element `x` of `𝔮₃(λ)`. -/
def x (R : Type*) [CommRing R] (lam : Matrix (Fin 2) (Fin 2) R) : Q3 R lam := ⟨![0, 1, 0]⟩
/-- Basis element `y` of `𝔮₃(λ)`. -/
def y (R : Type*) [CommRing R] (lam : Matrix (Fin 2) (Fin 2) R) : Q3 R lam := ⟨![0, 0, 1]⟩

section BasisAPI

variable {R : Type*} [CommRing R] {lam : Matrix (Fin 2) (Fin 2) R}

@[simp] lemma toLinearEquiv_apply (u : Q3 R lam) : toLinearEquiv R lam u = u.coords := rfl
@[simp] lemma toLinearEquiv_symm_apply (f : Fin 3 → R) :
    (toLinearEquiv R lam).symm f = ⟨f⟩ := rfl
@[simp] lemma h_coords_0 : (h R lam).coords 0 = 1 := rfl
@[simp] lemma h_coords_1 : (h R lam).coords 1 = 0 := rfl
@[simp] lemma h_coords_2 : (h R lam).coords 2 = 0 := rfl
@[simp] lemma x_coords_0 : (x R lam).coords 0 = 0 := rfl
@[simp] lemma x_coords_1 : (x R lam).coords 1 = 1 := rfl
@[simp] lemma x_coords_2 : (x R lam).coords 2 = 0 := rfl
@[simp] lemma y_coords_0 : (y R lam).coords 0 = 0 := rfl
@[simp] lemma y_coords_1 : (y R lam).coords 1 = 0 := rfl
@[simp] lemma y_coords_2 : (y R lam).coords 2 = 1 := rfl
lemma coords_eq_sum (u : Q3 R lam) :
    u = u.coords 0 • h R lam + u.coords 1 • x R lam + u.coords 2 • y R lam := by
  ext i; fin_cases i <;> simp

end BasisAPI

end Q3

/-- The `R`-bilinear skew-symmetric bracket on `𝔮₃(λ)`. -/
def Q3Bracket (R : Type*) [CommRing R] (lam : Matrix (Fin 2) (Fin 2) R) :
    Q3 R lam →ₗ[R] Q3 R lam →ₗ[R] Q3 R lam where
  toFun u :=
    { toFun := fun v ↦ ⟨Q3.bracketCoords lam u.coords v.coords⟩
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := LinearMap.ext fun _ ↦ by ext i; fin_cases i <;> simp <;> ring

section Q3BracketAPI

variable {R : Type*} [CommRing R] {lam : Matrix (Fin 2) (Fin 2) R}

@[simp] lemma Q3Bracket_coords (u v : Q3 R lam) :
    (Q3Bracket R lam u v).coords = Q3.bracketCoords lam u.coords v.coords := rfl
@[simp] lemma Q3Bracket_self (u : Q3 R lam) : Q3Bracket R lam u u = 0 := by
  ext i; fin_cases i <;> simp <;> ring
lemma Q3Bracket_skew (u v : Q3 R lam) : Q3Bracket R lam u v = -Q3Bracket R lam v u := by
  ext i; fin_cases i <;> simp <;> ring
@[simp] lemma Q3Bracket_h_x : Q3Bracket R lam (Q3.h R lam) (Q3.x R lam) =
    lam 0 0 • Q3.x R lam + lam 0 1 • Q3.y R lam := by ext i; fin_cases i <;> simp
@[simp] lemma Q3Bracket_x_h : Q3Bracket R lam (Q3.x R lam) (Q3.h R lam) =
    -(lam 0 0 • Q3.x R lam + lam 0 1 • Q3.y R lam) := by rw [Q3Bracket_skew, Q3Bracket_h_x]
@[simp] lemma Q3Bracket_h_y : Q3Bracket R lam (Q3.h R lam) (Q3.y R lam) =
    lam 1 0 • Q3.x R lam + lam 1 1 • Q3.y R lam := by ext i; fin_cases i <;> simp
@[simp] lemma Q3Bracket_y_h : Q3Bracket R lam (Q3.y R lam) (Q3.h R lam) =
    -(lam 1 0 • Q3.x R lam + lam 1 1 • Q3.y R lam) := by rw [Q3Bracket_skew, Q3Bracket_h_y]
@[simp] lemma Q3Bracket_x_y : Q3Bracket R lam (Q3.x R lam) (Q3.y R lam) = Q3.h R lam := by
  ext i; fin_cases i <;> simp
@[simp] lemma Q3Bracket_y_x : Q3Bracket R lam (Q3.y R lam) (Q3.x R lam) = -Q3.h R lam := by
  rw [Q3Bracket_skew, Q3Bracket_x_y]

end Q3BracketAPI

namespace Q3

/-- `𝔮₃(λ)` satisfies the Jacobi identity if and only if `Matrix.trace lam = 0`. -/
@[simp]
theorem jacobi_iff {R : Type*} [CommRing R] (lam : Matrix (Fin 2) (Fin 2) R) :
    (∀ u v w : Q3 R lam,
      Q3Bracket R lam u (Q3Bracket R lam v w) +
        Q3Bracket R lam v (Q3Bracket R lam w u) +
        Q3Bracket R lam w (Q3Bracket R lam u v) = 0) ↔
      Matrix.trace lam = 0 := by
  constructor
  · intro hjac
    have hc := congrFun (congrArg Q3.coords (hjac (h R lam) (x R lam) (y R lam))) 0
    simp only [add_coords, Pi.add_apply, zero_coords, Pi.zero_apply, Q3Bracket_x_y,
      Q3Bracket_y_h, Q3Bracket_h_x, Q3Bracket_coords, neg_coords, smul_coords, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, bracketCoords_zero, h_coords_1, h_coords_2, x_coords_1,
      x_coords_2, y_coords_1, y_coords_2] at hc
    simpa [Matrix.trace, Fin.sum_univ_two, add_comm] using
      (show lam 0 0 + lam 1 1 = 0 by linear_combination -hc)
  · intro htr u v w
    have hl11 : lam 1 1 = -lam 0 0 := eq_neg_of_add_eq_zero_right
      (by simpa [Matrix.trace, Fin.sum_univ_two] using htr)
    ext i; fin_cases i <;> simp [hl11] <;> ring

end Q3

/-- The 3-dimensional Lie algebra `𝔮₃(λ)` for `λ ∈ 𝔰𝔩₂(R)`. -/
@[ext]
structure Q3Lie (R : Type*) (lam : Matrix (Fin 2) (Fin 2) R) where
  /-- Underlying element of `Q3 R lam`. -/
  toQ3 : Q3 R lam

namespace Q3Lie

section CommRing

variable {R : Type*} [CommRing R] {lam : Matrix (Fin 2) (Fin 2) R}

instance : Zero (Q3Lie R lam) := ⟨⟨0⟩⟩
instance : Add (Q3Lie R lam) := ⟨fun u v ↦ ⟨u.toQ3 + v.toQ3⟩⟩
instance : Neg (Q3Lie R lam) := ⟨fun u ↦ ⟨-u.toQ3⟩⟩
instance : Sub (Q3Lie R lam) := ⟨fun u v ↦ ⟨u.toQ3 - v.toQ3⟩⟩
instance : SMul ℕ (Q3Lie R lam) := ⟨fun n u ↦ ⟨n • u.toQ3⟩⟩
instance : SMul ℤ (Q3Lie R lam) := ⟨fun n u ↦ ⟨n • u.toQ3⟩⟩
instance : SMul R (Q3Lie R lam) := ⟨fun r u ↦ ⟨r • u.toQ3⟩⟩
instance : Bracket (Q3Lie R lam) (Q3Lie R lam) := ⟨fun u v ↦ ⟨Q3Bracket R lam u.toQ3 v.toQ3⟩⟩
@[simp] lemma zero_toQ3 : (0 : Q3Lie R lam).toQ3 = 0 := rfl
@[simp] lemma add_toQ3 (u v : Q3Lie R lam) : (u + v).toQ3 = u.toQ3 + v.toQ3 := rfl
@[simp] lemma neg_toQ3 (u : Q3Lie R lam) : (-u).toQ3 = -u.toQ3 := rfl
@[simp] lemma sub_toQ3 (u v : Q3Lie R lam) : (u - v).toQ3 = u.toQ3 - v.toQ3 := rfl
@[simp] lemma smul_toQ3 (r : R) (u : Q3Lie R lam) : (r • u).toQ3 = r • u.toQ3 := rfl
@[simp] lemma bracket_toQ3 (u v : Q3Lie R lam) :
    ⁅u, v⁆.toQ3 = Q3Bracket R lam u.toQ3 v.toQ3 := rfl

/-- Additive group structure on `Q3Lie R lam`. -/
instance : AddCommGroup (Q3Lie R lam) :=
  Function.Injective.addCommGroup Q3Lie.toQ3 (fun _ _ ↦ Q3Lie.ext) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `Q3Lie R lam`. -/
instance : Module R (Q3Lie R lam) :=
  Function.Injective.module R
    { toFun := Q3Lie.toQ3, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ Q3Lie.ext) (fun _ _ ↦ rfl)

/-- `LieRing` instance on `Q3Lie R lam` when `Matrix.trace lam = 0`. -/
@[instance_reducible]
def instLieRing (htr : Matrix.trace lam = 0) : LieRing (Q3Lie R lam) where
  add_lie a b c := Q3Lie.ext <| by
    change Q3Bracket R lam (a.toQ3 + b.toQ3) c.toQ3 =
      Q3Bracket R lam a.toQ3 c.toQ3 + Q3Bracket R lam b.toQ3 c.toQ3
    rw [map_add, LinearMap.add_apply]
  lie_add a b c := Q3Lie.ext (map_add (Q3Bracket R lam a.toQ3) b.toQ3 c.toQ3)
  lie_self a := Q3Lie.ext (Q3Bracket_self a.toQ3)
  leibniz_lie a b c := by
    have hj := (Q3.jacobi_iff lam).mpr htr a.toQ3 b.toQ3 c.toQ3
    rw [Q3Bracket_skew c.toQ3 (Q3Bracket R lam a.toQ3 b.toQ3),
      Q3Bracket_skew c.toQ3 a.toQ3, map_neg] at hj
    apply Q3Lie.ext
    change Q3Bracket R lam a.toQ3 (Q3Bracket R lam b.toQ3 c.toQ3) =
      Q3Bracket R lam (Q3Bracket R lam a.toQ3 b.toQ3) c.toQ3 +
        Q3Bracket R lam b.toQ3 (Q3Bracket R lam a.toQ3 c.toQ3)
    exact eq_of_sub_eq_zero (by rw [← hj]; abel)

/-- `LieAlgebra` instance on `Q3Lie R lam` when `Matrix.trace lam = 0`. -/
@[instance_reducible]
def instLieAlgebra (htr : Matrix.trace lam = 0) :
    let _ := instLieRing htr
    LieAlgebra R (Q3Lie R lam) :=
  let _ := instLieRing htr
  { lie_smul := fun r a b ↦ Q3Lie.ext (map_smul (Q3Bracket R lam a.toQ3) r b.toQ3) }

end CommRing

/-- Canonical `R`-linear equivalence between `Q3Lie R lam` and `Fin 3 → R`. -/
def toLinearEquiv (R : Type*) [CommRing R] (lam : Matrix (Fin 2) (Fin 2) R) :
    Q3Lie R lam ≃ₗ[R] (Fin 3 → R) where
  toFun u := u.toQ3.coords; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun f := ⟨⟨f⟩⟩; left_inv _ := rfl; right_inv _ := rfl

/-- Basis element `h` of `Q3Lie R lam`. -/
def h (R : Type*) [CommRing R] (lam : Matrix (Fin 2) (Fin 2) R) : Q3Lie R lam := ⟨Q3.h R lam⟩
/-- Basis element `x` of `Q3Lie R lam`. -/
def x (R : Type*) [CommRing R] (lam : Matrix (Fin 2) (Fin 2) R) : Q3Lie R lam := ⟨Q3.x R lam⟩
/-- Basis element `y` of `Q3Lie R lam`. -/
def y (R : Type*) [CommRing R] (lam : Matrix (Fin 2) (Fin 2) R) : Q3Lie R lam := ⟨Q3.y R lam⟩

section BasisAPI

variable {R : Type*} [CommRing R] {lam : Matrix (Fin 2) (Fin 2) R}

@[simp] lemma toLinearEquiv_apply (u : Q3Lie R lam) :
    toLinearEquiv R lam u = u.toQ3.coords := rfl
@[simp] lemma toLinearEquiv_symm_apply (f : Fin 3 → R) :
    (toLinearEquiv R lam).symm f = ⟨⟨f⟩⟩ := rfl
@[simp] lemma h_toQ3 : (h R lam).toQ3 = Q3.h R lam := rfl
@[simp] lemma x_toQ3 : (x R lam).toQ3 = Q3.x R lam := rfl
@[simp] lemma y_toQ3 : (y R lam).toQ3 = Q3.y R lam := rfl
lemma coords_eq_sum (u : Q3Lie R lam) :
    u = u.toQ3.coords 0 • h R lam + u.toQ3.coords 1 • x R lam + u.toQ3.coords 2 • y R lam :=
  Q3Lie.ext (Q3.coords_eq_sum u.toQ3)
@[simp] lemma lie_h_x : ⁅h R lam, x R lam⁆ = lam 0 0 • x R lam + lam 0 1 • y R lam :=
  Q3Lie.ext Q3Bracket_h_x
@[simp] lemma lie_x_h : ⁅x R lam, h R lam⁆ = -(lam 0 0 • x R lam + lam 0 1 • y R lam) :=
  Q3Lie.ext Q3Bracket_x_h
@[simp] lemma lie_h_y : ⁅h R lam, y R lam⁆ = lam 1 0 • x R lam + lam 1 1 • y R lam :=
  Q3Lie.ext Q3Bracket_h_y
@[simp] lemma lie_y_h : ⁅y R lam, h R lam⁆ = -(lam 1 0 • x R lam + lam 1 1 • y R lam) :=
  Q3Lie.ext Q3Bracket_y_h
@[simp] lemma lie_x_y : ⁅x R lam, y R lam⁆ = h R lam := Q3Lie.ext Q3Bracket_x_y
@[simp] lemma lie_y_x : ⁅y R lam, x R lam⁆ = -h R lam := Q3Lie.ext Q3Bracket_y_x

end BasisAPI

section Field

variable {F : Type*} [Field F] {lam : Matrix (Fin 2) (Fin 2) F}

/-- `Q3Lie F lam` is finite-dimensional over `F`. -/
instance instFiniteDimensional : FiniteDimensional F (Q3Lie F lam) :=
  (toLinearEquiv F lam).symm.finiteDimensional

end Field

end Q3Lie

/-- The dimension of `Q3Lie F lam` over `F` is `3`. -/
@[simp]
theorem finrank_Q3Lie (F : Type*) [Field F] (lam : Matrix (Fin 2) (Fin 2) F) :
    Module.finrank F (Q3Lie F lam) = 3 :=
  (Q3Lie.toLinearEquiv F lam).finrank_eq.trans (Module.finrank_fin_fun F)

/-- Direct sum `𝔮₃(λ) ⊕ F^k` of `𝔮₃(λ)` with a `k`-dimensional abelian Lie algebra. -/
abbrev Q3Prod (R : Type*) (lam : Matrix (Fin 2) (Fin 2) R) (k : ℕ) : Type _ :=
  Q3Lie R lam × AbelianLie R k

/-- The dimension of `Q3Prod F lam k` over `F` is `3 + k`. -/
theorem finrank_Q3Prod (F : Type*) [Field F] (lam : Matrix (Fin 2) (Fin 2) F) (k : ℕ) :
    Module.finrank F (Q3Prod F lam k) = 3 + k := by
  rw [Module.finrank_prod, finrank_Q3Lie, finrank_abelianLie]

/-- Direct sum `𝔮₄(λ, μ) ⊕ F^k` of `𝔮₄(λ, μ)` with a `k`-dimensional abelian Lie algebra. -/
abbrev Q4Prod (R : Type*) (lam mu : Matrix (Fin 2) (Fin 2) R) (k : ℕ) : Type _ :=
  Q4Lie R lam mu × AbelianLie R k

/-- The dimension of `Q4Prod F lam mu k` over `F` is `4 + k`. -/
theorem finrank_Q4Prod (F : Type*) [Field F] (lam mu : Matrix (Fin 2) (Fin 2) F) (k : ℕ) :
    Module.finrank F (Q4Prod F lam mu k) = 4 + k := by
  rw [Module.finrank_prod, finrank_Q4Lie, finrank_abelianLie]

namespace L1

/-- The traceless `2 × 2` matrix `[[1, 0], [γ, -1]]` realizing `L₁(γ)` as `𝔮₃(q3Mat γ)`. -/
def q3Mat {R : Type*} [CommRing R] (γ : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![1, 0], ![γ, -1]]

@[simp] lemma q3Mat_00 {R : Type*} [CommRing R] (γ : R) : q3Mat γ 0 0 = 1 := rfl
@[simp] lemma q3Mat_01 {R : Type*} [CommRing R] (γ : R) : q3Mat γ 0 1 = 0 := rfl
@[simp] lemma q3Mat_10 {R : Type*} [CommRing R] (γ : R) : q3Mat γ 1 0 = γ := rfl
@[simp] lemma q3Mat_11 {R : Type*} [CommRing R] (γ : R) : q3Mat γ 1 1 = -1 := rfl
@[simp] lemma trace_q3Mat {R : Type*} [CommRing R] (γ : R) : Matrix.trace (q3Mat γ) = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two]
@[simp] lemma det_q3Mat {R : Type*} [CommRing R] (γ : R) : Matrix.det (q3Mat γ) = -1 := by
  simp [Matrix.det_fin_two]

/-- Canonical Lie algebra isomorphism `L₁(γ) ≃ₗ⁅R⁆ 𝔮₃([[1, 0], [γ, -1]])`. -/
def equivQ3Lie {R : Type*} [CommRing R] (γ : R) :
    let _ := Q3Lie.instLieRing (trace_q3Mat γ)
    let _ := Q3Lie.instLieAlgebra (trace_q3Mat γ)
    L1 R γ ≃ₗ⁅R⁆ Q3Lie R (q3Mat γ) :=
  let _ := Q3Lie.instLieRing (trace_q3Mat γ)
  let _ := Q3Lie.instLieAlgebra (trace_q3Mat γ)
  { toFun := fun u ↦ ⟨⟨u.coords⟩⟩, invFun := fun v ↦ ⟨v.toQ3.coords⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    map_lie' := fun {u v} ↦ by apply Q3Lie.ext; ext i; fin_cases i <;> simp }

@[simp]
lemma equivQ3Lie_coords {R : Type*} [CommRing R] (γ : R) (u : L1 R γ) :
    ((equivQ3Lie γ u).toQ3).coords = u.coords := rfl

@[simp]
lemma equivQ3Lie_symm_coords {R : Type*} [CommRing R] (γ : R) (v : Q3Lie R (q3Mat γ)) :
    let _ := Q3Lie.instLieRing (trace_q3Mat γ)
    let _ := Q3Lie.instLieAlgebra (trace_q3Mat γ)
    ((equivQ3Lie γ).symm v).coords = v.toQ3.coords := by
  let _ := Q3Lie.instLieRing (trace_q3Mat γ); let _ := Q3Lie.instLieAlgebra (trace_q3Mat γ)
  rfl

end L1

section Matrix2x2Kernel

/-- Any `2 × 2` matrix over a field with determinant `0` has a nonzero kernel vector. -/
theorem exists_mulVec_eq_zero_of_det_eq_zero {F : Type*} [Field F]
    {M : Matrix (Fin 2) (Fin 2) F} (hd : Matrix.det M = 0) :
    ∃ u : Fin 2 → F, u ≠ 0 ∧ M.mulVec u = 0 := by
  rw [Matrix.det_fin_two] at hd
  by_cases h0 : M 0 0 ≠ 0 ∨ M 0 1 ≠ 0
  · refine ⟨![-M 0 1, M 0 0], fun hz ↦ h0.elim (fun h ↦ h (congrFun hz 1))
      (fun h ↦ h (neg_eq_zero.mp (congrFun hz 0))), ?_⟩
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · ring
    · linear_combination hd
  · push Not at h0
    by_cases h1 : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0
    · refine ⟨![-M 1 1, M 1 0], fun hz ↦ h1.elim (fun h ↦ h (congrFun hz 1))
        (fun h ↦ h (neg_eq_zero.mp (congrFun hz 0))), ?_⟩
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2]
      ring
    · push Not at h1
      refine ⟨![1, 0], fun hz ↦ one_ne_zero (congrFun hz 0), ?_⟩
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        h0.1, h0.2, h1.1, h1.2]

end Matrix2x2Kernel

namespace Q3Lie

section Structure

variable {F : Type*} [Field F] {lam : Matrix (Fin 2) (Fin 2) F}

private lemma eq_top_of_h_mem (htr : Matrix.trace lam = 0) (hdet : Matrix.det lam ≠ 0)
    {I : let _ := instLieRing htr; let _ := instLieAlgebra htr; LieIdeal F (Q3Lie F lam)}
    (hh : h F lam ∈ I) : I = ⊤ := by
  let _ := instLieRing htr; let _ := instLieAlgebra htr
  let u₁ := ⁅h F lam, x F lam⁆; let u₂ := ⁅h F lam, y F lam⁆
  have hu₁ : u₁ ∈ I := by
    have hm : ⁅x F lam, h F lam⁆ ∈ I := I.lie_mem hh
    rw [← lie_skew] at hm; exact neg_neg u₁ ▸ I.neg_mem hm
  have hu₂ : u₂ ∈ I := by
    have hm : ⁅y F lam, h F lam⁆ ∈ I := I.lie_mem hh
    rw [← lie_skew] at hm; exact neg_neg u₂ ▸ I.neg_mem hm
  let d := Matrix.det lam
  have hd_eq : d = lam 0 0 * lam 1 1 - lam 0 1 * lam 1 0 := Matrix.det_fin_two lam
  have hx_lin : lam 1 1 • u₁ - lam 0 1 • u₂ = d • x F lam := by
    dsimp only [u₁, u₂]; rw [lie_h_x, lie_h_y, hd_eq]; ext i; fin_cases i <;> simp <;> ring
  have hy_lin : (-lam 1 0) • u₁ + lam 0 0 • u₂ = d • y F lam := by
    dsimp only [u₁, u₂]; rw [lie_h_x, lie_h_y, hd_eq]; ext i; fin_cases i <;> simp <;> ring
  have hxI : x F lam ∈ I := by
    have hm := I.smul_mem d⁻¹ (I.sub_mem (I.smul_mem (lam 1 1) hu₁) (I.smul_mem (lam 0 1) hu₂))
    rwa [hx_lin, inv_smul_smul₀ hdet] at hm
  have hyI : y F lam ∈ I := by
    have hm := I.smul_mem d⁻¹ (I.add_mem (I.smul_mem (-lam 1 0) hu₁) (I.smul_mem (lam 0 0) hu₂))
    rwa [hy_lin, inv_smul_smul₀ hdet] at hm
  rw [eq_top_iff]; intro v _; rw [coords_eq_sum v]
  exact I.add_mem (I.add_mem (I.smul_mem _ hh) (I.smul_mem _ hxI)) (I.smul_mem _ hyI)

/-- Over any field `F`, if `Matrix.trace lam = 0` and `Matrix.det lam ≠ 0`, then `𝔮₃(λ)` is a
simple Lie algebra. -/
theorem isSimple_of_det_ne_zero (htr : Matrix.trace lam = 0) (hdet : Matrix.det lam ≠ 0) :
    let _ := instLieRing htr; let _ := instLieAlgebra htr
    LieAlgebra.IsSimple F (Q3Lie F lam) := by
  let _ := instLieRing htr; let _ := instLieAlgebra htr
  refine ⟨fun I ↦ ?_, fun hAb ↦ ?_⟩
  · by_cases hbot : I = ⊥
    · exact Or.inl hbot
    · refine Or.inr ?_
      obtain ⟨z, hzI, hz0⟩ : ∃ z ∈ I, z ≠ 0 := by
        by_contra! hall
        exact hbot (eq_bot_iff.mpr fun v hv ↦ by rw [hall v hv]; exact LieSubmodule.zero_mem ⊥)
      let c₀ := z.toQ3.coords 0; let c₁ := z.toQ3.coords 1; let c₂ := z.toQ3.coords 2
      by_cases hc12 : c₁ ≠ 0 ∨ c₂ ≠ 0
      · let w := ⁅h F lam, z⁆; have hwI : w ∈ I := I.lie_mem hzI
        let p := lam 0 0 * c₁ + lam 1 0 * c₂; let q := lam 0 1 * c₁ + lam 1 1 * c₂
        have hw_eq : w = p • x F lam + q • y F lam := by
          dsimp only [w, p, q]; ext i; fin_cases i <;> simp [c₁, c₂]
        have hpq_ne : p ≠ 0 ∨ q ≠ 0 := by
          by_contra! hpq
          have hd0 : Matrix.det lam * c₁ = 0 := by
            rw [Matrix.det_fin_two]; linear_combination lam 1 1 * hpq.1 - lam 1 0 * hpq.2
          have hd1 : Matrix.det lam * c₂ = 0 := by
            rw [Matrix.det_fin_two]; linear_combination -lam 0 1 * hpq.1 + lam 0 0 * hpq.2
          exact hc12.elim (fun h ↦ h ((mul_eq_zero.mp hd0).resolve_left hdet))
            (fun h ↦ h ((mul_eq_zero.mp hd1).resolve_left hdet))
        have hxh : q • h F lam ∈ I := by
          have hm : ⁅x F lam, w⁆ ∈ I := I.lie_mem hwI
          rwa [show ⁅x F lam, w⁆ = q • h F lam by rw [hw_eq]; simp [lie_add, lie_smul]] at hm
        have hyh : (-p) • h F lam ∈ I := by
          have hm : ⁅y F lam, w⁆ ∈ I := I.lie_mem hwI
          rwa [show ⁅y F lam, w⁆ = (-p) • h F lam by rw [hw_eq]; simp [lie_add, lie_smul]] at hm
        refine eq_top_of_h_mem htr hdet (hpq_ne.elim (fun hp ↦ ?_) (fun hq ↦ ?_))
        · have hm := I.smul_mem (-p)⁻¹ hyh; rwa [inv_smul_smul₀ (neg_ne_zero.mpr hp)] at hm
        · have hm := I.smul_mem q⁻¹ hxh; rwa [inv_smul_smul₀ hq] at hm
      · push Not at hc12
        have hc0 : c₀ ≠ 0 := fun hc0 ↦ hz0 <| by
          ext i; fin_cases i
          · exact hc0
          · exact hc12.1
          · exact hc12.2
        have hz_eq : z = c₀ • h F lam := by
          have h1 : z.toQ3.coords 1 = 0 := hc12.1
          have h2 : z.toQ3.coords 2 = 0 := hc12.2
          ext i; fin_cases i <;> simp [c₀, h1, h2]
        rw [hz_eq] at hzI
        have hhI := I.smul_mem c₀⁻¹ hzI; rw [inv_smul_smul₀ hc0] at hhI
        exact eq_top_of_h_mem htr hdet hhI
  · have h0 : ⁅x F lam, y F lam⁆ = 0 := hAb.trivial _ _
    rw [lie_x_y] at h0
    exact one_ne_zero
      (by simpa using congrFun (congrArg (fun u ↦ u.toQ3.coords) h0) 0 : (1 : F) = 0)

/-- When `Matrix.trace lam = 0` and `Matrix.det lam ≠ 0`, `𝔮₃(λ)` is not solvable. -/
theorem not_isSolvable_of_det_ne_zero (htr : Matrix.trace lam = 0) (hdet : Matrix.det lam ≠ 0) :
    let _ := instLieRing htr; let _ := instLieAlgebra htr
    ¬ _root_.LieAlgebra.IsSolvable (Q3Lie F lam) := by
  let _ := instLieRing htr; let _ := instLieAlgebra htr
  change ¬ _root_.LieAlgebra.IsSolvable (Q3Lie F lam)
  have hsimp := isSimple_of_det_ne_zero htr hdet
  have hds_top : ∀ k : ℕ, _root_.LieAlgebra.derivedSeries F (Q3Lie F lam) k = ⊤ := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hsucc : _root_.LieAlgebra.derivedSeries F (Q3Lie F lam) (k + 1) =
          ⁅(⊤ : LieIdeal F (Q3Lie F lam)), (⊤ : LieIdeal F (Q3Lie F lam))⁆ := by
        rw [_root_.LieAlgebra.derivedSeries_def, _root_.LieAlgebra.derivedSeriesOfIdeal_succ,
          ← _root_.LieAlgebra.derivedSeries_def, ih]
      rcases hsimp.eq_bot_or_eq_top (_root_.LieAlgebra.derivedSeries F (Q3Lie F lam) (k + 1)) with
        hb | ht
      · exfalso
        have hh_mem : h F lam ∈ _root_.LieAlgebra.derivedSeries F (Q3Lie F lam) (k + 1) := by
          rw [hsucc, ← lie_x_y]
          exact LieSubmodule.lie_mem_lie (hx := (trivial : x F lam ∈ (⊤ : LieIdeal F _)))
            (hm := (trivial : y F lam ∈ (⊤ : LieIdeal F _)))
        rw [hb, LieSubmodule.mem_bot] at hh_mem
        exact one_ne_zero
          (by simpa using congrFun (congrArg (fun u ↦ u.toQ3.coords) hh_mem) 0 : (1 : F) = 0)
      · exact ht
  intro hsol
  obtain ⟨k, hk⟩ := (_root_.LieAlgebra.isSolvable_iff F (Q3Lie F lam)).mp hsol
  rw [hds_top k] at hk
  have hh_bot : h F lam ∈ (⊥ : LieIdeal F (Q3Lie F lam)) := hk ▸ trivial
  rw [LieSubmodule.mem_bot] at hh_bot
  exact one_ne_zero
    (by simpa using congrFun (congrArg (fun u ↦ u.toQ3.coords) hh_bot) 0 : (1 : F) = 0)

/-- When `Matrix.trace lam = 0` and `Matrix.det lam ≠ 0`, `𝔮₃(λ)` has trivial Lie center. -/
theorem center_eq_bot_of_det_ne_zero (htr : Matrix.trace lam = 0) (hdet : Matrix.det lam ≠ 0) :
    let _ := instLieRing htr; let _ := instLieAlgebra htr
    _root_.LieAlgebra.center F (Q3Lie F lam) = ⊥ := by
  let _ := instLieRing htr; let _ := instLieAlgebra htr
  have _ := isSimple_of_det_ne_zero htr hdet
  exact (_root_.LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals F (Q3Lie F lam)).mp
    inferInstance (_root_.LieAlgebra.center F (Q3Lie F lam)) inferInstance

/-- If `Matrix.trace lam = 0` and `Matrix.det lam = 0`, then
`derivedSeries F (Q3Lie F lam) 2 = ⊥`. -/
theorem derivedSeries_two_eq_bot_of_det_eq_zero (htr : Matrix.trace lam = 0)
    (hdet : Matrix.det lam = 0) :
    let _ := instLieRing htr; let _ := instLieAlgebra htr
    LieAlgebra.derivedSeries F (Q3Lie F lam) 2 = ⊥ := by
  let _ := instLieRing htr; let _ := instLieAlgebra htr
  have hl11 : lam 1 1 = -lam 0 0 := eq_neg_of_add_eq_zero_right
    (by simpa [Matrix.trace, Fin.sum_univ_two] using htr)
  have hd : lam 0 0 * (-lam 0 0) - lam 0 1 * lam 1 0 = 0 := by
    simpa [Matrix.det_fin_two, hl11] using hdet
  let v₁ : Q3Lie F lam := ⁅h F lam, x F lam⁆; let v₂ : Q3Lie F lam := ⁅h F lam, y F lam⁆
  let S : Submodule F (Q3Lie F lam) := Submodule.span F {h F lam, v₁, v₂}
  have hD1_le : (LieAlgebra.derivedSeries F (Q3Lie F lam) 1).toSubmodule ≤ S := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span',
      Submodule.span_le]
    rintro _ ⟨a, _, b, _, rfl⟩
    have hab : ⁅a, b⁆ =
        (a.toQ3.coords 1 * b.toQ3.coords 2 - a.toQ3.coords 2 * b.toQ3.coords 1) • h F lam +
        (a.toQ3.coords 0 * b.toQ3.coords 1 - a.toQ3.coords 1 * b.toQ3.coords 0) • v₁ +
        (a.toQ3.coords 0 * b.toQ3.coords 2 - a.toQ3.coords 2 * b.toQ3.coords 0) • v₂ := by
      dsimp only [v₁, v₂]; rw [lie_h_x, lie_h_y]; ext i; fin_cases i <;> simp <;> ring
    rw [hab]
    exact S.add_mem (S.add_mem (S.smul_mem _ (Submodule.subset_span (by simp)))
      (S.smul_mem _ (Submodule.subset_span (by simp))))
      (S.smul_mem _ (Submodule.subset_span (by simp)))
  have hS_ab : ∀ u ∈ S, ∀ v ∈ S, ⁅u, v⁆ = 0 := by
    have h_hv1 : ⁅h F lam, v₁⁆ = 0 := by
      dsimp only [v₁]; rw [lie_h_x]; ext i; fin_cases i <;> simp [hl11]
      · linear_combination -hd
      · ring
    have h_hv2 : ⁅h F lam, v₂⁆ = 0 := by
      dsimp only [v₂]; rw [lie_h_y]; ext i; fin_cases i <;> simp [hl11]
      · ring
      · linear_combination -hd
    have h_v1v2 : ⁅v₁, v₂⁆ = 0 := by
      dsimp only [v₁, v₂]; rw [lie_h_x, lie_h_y]; ext i; fin_cases i <;> simp [hl11]
      linear_combination hd
    have hgen : ∀ g₁ ∈ ({h F lam, v₁, v₂} : Set (Q3Lie F lam)),
        ∀ g₂ ∈ ({h F lam, v₁, v₂} : Set (Q3Lie F lam)), ⁅g₁, g₂⁆ = 0 := by
      rintro g₁ (rfl | rfl | rfl) g₂ (rfl | rfl | rfl)
      · exact lie_self _
      · exact h_hv1
      · exact h_hv2
      · rw [← lie_skew, h_hv1, neg_zero]
      · exact lie_self _
      · exact h_v1v2
      · rw [← lie_skew, h_hv2, neg_zero]
      · rw [← lie_skew, h_v1v2, neg_zero]
      · exact lie_self _
    intro u hu v hv
    refine Submodule.span_induction (p := fun u _ ↦ ⁅u, v⁆ = 0)
      (fun g₁ hg₁ ↦ Submodule.span_induction (p := fun v _ ↦ ⁅g₁, v⁆ = 0)
        (fun g₂ hg₂ ↦ hgen g₁ hg₁ g₂ hg₂) (lie_zero g₁)
        (fun x y _ _ hx hy ↦ by rw [lie_add, hx, hy, add_zero])
        (fun r x _ hx ↦ by rw [lie_smul, hx, smul_zero]) hv)
      (zero_lie v) (fun x y _ _ hx hy ↦ by rw [add_lie, hx, hy, add_zero])
      (fun r x _ hx ↦ by rw [smul_lie, hx, smul_zero]) hu
  rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.bot_toSubmodule,
    show (2 : ℕ) = 1 + 1 from rfl, LieAlgebra.derivedSeries_def,
    LieAlgebra.derivedSeriesOfIdeal_succ, LieSubmodule.lieIdeal_oper_eq_linear_span',
    eq_bot_iff, Submodule.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact (Submodule.mem_bot F).mpr (hS_ab a (hD1_le ha) b (hD1_le hb))

/-- If `Matrix.trace lam = 0` and `Matrix.det lam = 0`, then
`derivedSeries F (Q3Lie F lam) 3 = ⊥`. -/
theorem derivedSeries_three_eq_bot_of_det_eq_zero (htr : Matrix.trace lam = 0)
    (hdet : Matrix.det lam = 0) :
    let _ := instLieRing htr; let _ := instLieAlgebra htr
    LieAlgebra.derivedSeries F (Q3Lie F lam) 3 = ⊥ := by
  let _ := instLieRing htr; let _ := instLieAlgebra htr
  have h2 := derivedSeries_two_eq_bot_of_det_eq_zero htr hdet
  change ⁅LieAlgebra.derivedSeries F (Q3Lie F lam) 2,
    LieAlgebra.derivedSeries F (Q3Lie F lam) 2⁆ = ⊥
  rw [h2, LieSubmodule.lie_bot]

/-- Over any field `F`, if `Matrix.trace lam = 0` and `Matrix.det lam = 0`, then `𝔮₃(λ)` is
solvable. -/
theorem isSolvable_of_det_eq_zero (htr : Matrix.trace lam = 0) (hdet : Matrix.det lam = 0) :
    let _ := instLieRing htr; let _ := instLieAlgebra htr
    LieAlgebra.IsSolvable (Q3Lie F lam) := by
  let _ := instLieRing htr; let _ := instLieAlgebra htr
  exact (_root_.LieAlgebra.isSolvable_iff F (Q3Lie F lam)).mpr
    ⟨2, derivedSeries_two_eq_bot_of_det_eq_zero htr hdet⟩

/-- Over any field `F` of arbitrary characteristic, if `trace lam = 0`, `det lam ≠ 0`, and
`lam.charpoly` has a root in `F`, then `𝔮₃(λ)` is isomorphic as a Lie algebra to `L₁(γ)` for some
`γ : F`. -/
theorem exists_lieEquiv_L1_of_isRoot_charpoly (htr : Matrix.trace lam = 0)
    (hdet : Matrix.det lam ≠ 0) (hroot : ∃ r : F, lam.charpoly.IsRoot r) :
    let _ := instLieRing htr; let _ := instLieAlgebra htr
    ∃ γ : F, Nonempty (Q3Lie F lam ≃ₗ⁅F⁆ L1 F γ) := by
  let _ := instLieRing htr; let _ := instLieAlgebra htr
  change ∃ γ : F, Nonempty (Q3Lie F lam ≃ₗ⁅F⁆ L1 F γ)
  obtain ⟨r, hr⟩ := hroot
  have hl11 : lam 1 1 = -lam 0 0 := eq_neg_of_add_eq_zero_right
    (by simpa [Matrix.trace, Fin.sum_univ_two] using htr)
  have hr_eq : r ^ 2 + Matrix.det lam = 0 := by
    rw [Matrix.charpoly_fin_two, htr, map_zero, zero_mul, sub_zero] at hr
    simpa [Polynomial.IsRoot] using hr
  have hr_ne : r ≠ 0 := fun h0 ↦ hdet <| by
    rw [h0, sq, zero_mul, zero_add] at hr_eq; exact hr_eq
  let B : Matrix (Fin 2) (Fin 2) F := lam.transpose - r • 1
  have hdetB : Matrix.det B = 0 := by
    dsimp only [B]; rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero, smul_eq_mul,
      mul_one, mul_zero, sub_zero, hl11]
    have hd : Matrix.det lam = -(lam 0 0 ^ 2) - lam 0 1 * lam 1 0 := by
      rw [Matrix.det_fin_two, hl11]; ring
    linear_combination hr_eq - hd
  obtain ⟨u, hu_ne, hBu⟩ := exists_mulVec_eq_zero_of_det_eq_zero hdetB
  have hu0_eq : lam 0 0 * u 0 + lam 1 0 * u 1 = r * u 0 := by
    have h0 := congrFun hBu 0
    simp only [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Pi.zero_apply,
      Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, zero_ne_one, not_false_eq_true, smul_eq_mul, mul_one, mul_zero, sub_zero] at h0
    linear_combination h0
  have hu1_eq : lam 0 1 * u 0 + lam 1 1 * u 1 = r * u 1 := by
    have h1 := congrFun hBu 1
    simp only [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Pi.zero_apply,
      Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, one_ne_zero, not_false_eq_true, smul_eq_mul, mul_one, mul_zero, sub_zero] at h1
    linear_combination h1
  obtain ⟨w, hd_ne⟩ : ∃ w : Fin 2 → F, u 0 * w 1 - u 1 * w 0 ≠ 0 := by
    by_cases hu0 : u 0 ≠ 0
    · exact ⟨![0, 1], by simpa using hu0⟩
    · push Not at hu0
      have hu1 : u 1 ≠ 0 := fun hu1 ↦ hu_ne (by ext i; fin_cases i <;> simp [hu0, hu1])
      exact ⟨![1, 0], by simpa using hu1⟩
  let d : F := u 0 * w 1 - u 1 * w 0
  let p₀ : F := w 0 * lam 0 0 + w 1 * lam 1 0; let p₁ : F := w 0 * lam 0 1 + w 1 * lam 1 1
  let c : F := (p₀ * w 1 - p₁ * w 0) * d⁻¹; let γ : F := c * (r ^ 2 * d)⁻¹
  have hp_det : u 0 * p₁ - u 1 * p₀ = -(r * d) := by
    dsimp only [p₀, p₁, d]; rw [hl11] at hu1_eq ⊢
    linear_combination w 0 * hu1_eq - w 1 * hu0_eq
  have hp0_eq : p₀ = c * u 0 - r * w 0 := mul_right_cancel₀ hd_ne <| by
    have h1 : (c * u 0 - r * w 0) * d =
        (p₀ * w 1 - p₁ * w 0) * (d⁻¹ * d) * u 0 + (-(r * d)) * w 0 := by dsimp only [c]; ring
    rw [h1, inv_mul_cancel₀ hd_ne, mul_one, ← hp_det]; ring
  have hp1_eq : p₁ = c * u 1 - r * w 1 := mul_right_cancel₀ hd_ne <| by
    have h1 : (c * u 1 - r * w 1) * d =
        (p₀ * w 1 - p₁ * w 0) * (d⁻¹ * d) * u 1 + (-(r * d)) * w 1 := by dsimp only [c]; ring
    rw [h1, inv_mul_cancel₀ hd_ne, mul_one, ← hp_det]; ring
  have hlin2_0 : lam 0 0 * w 0 + lam 1 0 * w 1 = c * u 0 - r * w 0 := by
    rw [← hp0_eq]; dsimp only [p₀]; ring
  have hlin2_1 : lam 0 1 * w 0 + lam 1 1 * w 1 = c * u 1 - r * w 1 := by
    rw [← hp1_eq]; dsimp only [p₁]; ring
  let eqvInv : L1 F γ ≃ₗ⁅F⁆ Q3Lie F lam :=
    { toFun := fun a ↦ ⟨⟨![a.coords 0 * r⁻¹,
        a.coords 1 * u 0 + a.coords 2 * (r * d)⁻¹ * w 0,
        a.coords 1 * u 1 + a.coords 2 * (r * d)⁻¹ * w 1]⟩⟩
      invFun := fun v ↦ ⟨![r * v.toQ3.coords 0,
        (v.toQ3.coords 1 * w 1 - v.toQ3.coords 2 * w 0) * d⁻¹,
        r * (u 0 * v.toQ3.coords 2 - u 1 * v.toQ3.coords 1)]⟩
      left_inv := fun a ↦ by
        ext i; fin_cases i
        · change r * (a.coords 0 * r⁻¹) = a.coords 0
          field_simp [hr_ne]
        · change ((a.coords 1 * u 0 + a.coords 2 * (r * d)⁻¹ * w 0) * w 1 -
            (a.coords 1 * u 1 + a.coords 2 * (r * d)⁻¹ * w 1) * w 0) * d⁻¹ = a.coords 1
          dsimp only [d]; field_simp [hr_ne, hd_ne]; ring
        · change r * (u 0 * (a.coords 1 * u 1 + a.coords 2 * (r * d)⁻¹ * w 1) -
            u 1 * (a.coords 1 * u 0 + a.coords 2 * (r * d)⁻¹ * w 0)) = a.coords 2
          dsimp only [d]; field_simp [hr_ne, hd_ne]; ring
      right_inv := fun v ↦ by
        have hd_ne' : d ≠ 0 := hd_ne
        apply Q3Lie.ext; ext i; fin_cases i
        · change r * v.toQ3.coords 0 * r⁻¹ = v.toQ3.coords 0
          field_simp [hr_ne]
        · change (v.toQ3.coords 1 * w 1 - v.toQ3.coords 2 * w 0) * d⁻¹ * u 0 +
            r * (u 0 * v.toQ3.coords 2 - u 1 * v.toQ3.coords 1) * (r * d)⁻¹ * w 0 =
            v.toQ3.coords 1
          field_simp [hr_ne, hd_ne']; dsimp only [d]; ring
        · change (v.toQ3.coords 1 * w 1 - v.toQ3.coords 2 * w 0) * d⁻¹ * u 1 +
            r * (u 0 * v.toQ3.coords 2 - u 1 * v.toQ3.coords 1) * (r * d)⁻¹ * w 1 =
            v.toQ3.coords 2
          field_simp [hr_ne, hd_ne']; dsimp only [d]; ring
      map_add' := fun a b ↦ by apply Q3Lie.ext; ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun s a ↦ by apply Q3Lie.ext; ext i; fin_cases i <;> simp <;> ring
      map_lie' := fun {a b} ↦ by
        apply Q3Lie.ext; ext i; fin_cases i
        · change (a.coords 1 * b.coords 2 - a.coords 2 * b.coords 1) * r⁻¹ =
            (a.coords 1 * u 0 + a.coords 2 * (r * d)⁻¹ * w 0) *
              (b.coords 1 * u 1 + b.coords 2 * (r * d)⁻¹ * w 1) -
            (a.coords 1 * u 1 + a.coords 2 * (r * d)⁻¹ * w 1) *
              (b.coords 1 * u 0 + b.coords 2 * (r * d)⁻¹ * w 0)
          have hsub : (a.coords 1 * u 0 + a.coords 2 * (r * d)⁻¹ * w 0) *
              (b.coords 1 * u 1 + b.coords 2 * (r * d)⁻¹ * w 1) -
              (a.coords 1 * u 1 + a.coords 2 * (r * d)⁻¹ * w 1) *
              (b.coords 1 * u 0 + b.coords 2 * (r * d)⁻¹ * w 0) =
              (a.coords 1 * b.coords 2 - a.coords 2 * b.coords 1) * ((r * d)⁻¹ * d) := by
            dsimp only [d]; ring
          rw [hsub, mul_inv_rev, mul_assoc d⁻¹ r⁻¹ d, mul_comm r⁻¹ d, ← mul_assoc d⁻¹ d r⁻¹,
            inv_mul_cancel₀ hd_ne, one_mul]
        · let s1 := a.coords 0 * b.coords 1 - a.coords 1 * b.coords 0
          let s2 := a.coords 0 * b.coords 2 - a.coords 2 * b.coords 0
          change (s1 + γ * s2) * u 0 + (-s2) * (r * d)⁻¹ * w 0 =
            lam 0 0 * (a.coords 0 * r⁻¹ * (b.coords 1 * u 0 + b.coords 2 * (r * d)⁻¹ * w 0) -
              (a.coords 1 * u 0 + a.coords 2 * (r * d)⁻¹ * w 0) * (b.coords 0 * r⁻¹)) +
            lam 1 0 * (a.coords 0 * r⁻¹ * (b.coords 1 * u 1 + b.coords 2 * (r * d)⁻¹ * w 1) -
              (a.coords 1 * u 1 + a.coords 2 * (r * d)⁻¹ * w 1) * (b.coords 0 * r⁻¹))
          have hrhs : lam 0 0 * (a.coords 0 * r⁻¹ * (b.coords 1 * u 0 +
                b.coords 2 * (r * d)⁻¹ * w 0) -
              (a.coords 1 * u 0 + a.coords 2 * (r * d)⁻¹ * w 0) * (b.coords 0 * r⁻¹)) +
            lam 1 0 * (a.coords 0 * r⁻¹ * (b.coords 1 * u 1 +
                b.coords 2 * (r * d)⁻¹ * w 1) -
              (a.coords 1 * u 1 + a.coords 2 * (r * d)⁻¹ * w 1) * (b.coords 0 * r⁻¹)) =
            s1 * r⁻¹ * (lam 0 0 * u 0 + lam 1 0 * u 1) +
              s2 * r⁻¹ * (r * d)⁻¹ * (lam 0 0 * w 0 + lam 1 0 * w 1) := by
            dsimp only [s1, s2]; ring
          rw [hrhs, hu0_eq, hlin2_0]; dsimp only [γ]; field_simp [hr_ne, hd_ne]; ring
        · let s1 := a.coords 0 * b.coords 1 - a.coords 1 * b.coords 0
          let s2 := a.coords 0 * b.coords 2 - a.coords 2 * b.coords 0
          change (s1 + γ * s2) * u 1 + (-s2) * (r * d)⁻¹ * w 1 =
            lam 0 1 * (a.coords 0 * r⁻¹ * (b.coords 1 * u 0 + b.coords 2 * (r * d)⁻¹ * w 0) -
              (a.coords 1 * u 0 + a.coords 2 * (r * d)⁻¹ * w 0) * (b.coords 0 * r⁻¹)) +
            lam 1 1 * (a.coords 0 * r⁻¹ * (b.coords 1 * u 1 + b.coords 2 * (r * d)⁻¹ * w 1) -
              (a.coords 1 * u 1 + a.coords 2 * (r * d)⁻¹ * w 1) * (b.coords 0 * r⁻¹))
          have hrhs : lam 0 1 * (a.coords 0 * r⁻¹ * (b.coords 1 * u 0 +
                b.coords 2 * (r * d)⁻¹ * w 0) -
              (a.coords 1 * u 0 + a.coords 2 * (r * d)⁻¹ * w 0) * (b.coords 0 * r⁻¹)) +
            lam 1 1 * (a.coords 0 * r⁻¹ * (b.coords 1 * u 1 +
                b.coords 2 * (r * d)⁻¹ * w 1) -
              (a.coords 1 * u 1 + a.coords 2 * (r * d)⁻¹ * w 1) * (b.coords 0 * r⁻¹)) =
            s1 * r⁻¹ * (lam 0 1 * u 0 + lam 1 1 * u 1) +
              s2 * r⁻¹ * (r * d)⁻¹ * (lam 0 1 * w 0 + lam 1 1 * w 1) := by
            dsimp only [s1, s2]; ring
          rw [hrhs, hu1_eq, hlin2_1]; dsimp only [γ]; field_simp [hr_ne, hd_ne]; ring }
  exact ⟨γ, ⟨eqvInv.symm⟩⟩

end Structure

end Q3Lie

end LieAlgebra

end Papers.arxiv_2405_05859
