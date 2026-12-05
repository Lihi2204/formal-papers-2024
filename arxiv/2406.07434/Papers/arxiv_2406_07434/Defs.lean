module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry V. Talalaev, "RE-algebras,
   quasi-determinants and the full Toda system", arXiv:2406.07434 (v1),
   https://arxiv.org/abs/2406.07434. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuantumGroup.ReflectionEquation.Basic
public import PaperLib.Algebra.QuantumGroup.ReflectionEquation.Localization
public import PaperLib.LinearAlgebra.NoncommMatrix.Quasideterminant
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Definitions, Toda Chopping Polynomials, and Localized RE-Algebras

This module establishes the foundational definitions, matrix constructions, localized Reflection
Equation (RE) algebras, and Gelfand–Retakh quasideterminant coordinates for the formalization of
Dmitry V. Talalaev, *"RE-algebras, quasi-determinants and the full Toda system"*,
`arXiv:2406.07434v1` (`main.tex` §§1.3, 2.1, 2.2, 2.3):

1. **§1.3 Full Toda Chopping Procedure (`main.tex:183–206`)**: chopped submatrices `todaChopMatrix`,
   partial characteristic polynomials `todaChopPoly`, classical `n = 3` DLNT invariants
   `todaI01`, `todaI02`, `todaI03`, `todaI11`, explicit polynomial expansions
   `todaChopPoly_three_zero`, `todaChopPoly_three_one`, `todaChopPoly_three_two`, and classical
   quasideterminant comparison `todaI11_eq_neg_quasiDet`.
2. **§2.1 `3 × 3` Generating Matrix Entries (`main.tex:215–223`)**: entry accessors
   `entryL1`–`entryCm`, Hecke parameter `heckeLam`, and universal RE-algebras `REAlg3`, `genMat3`,
   `REAlg2`, `genMat2`.
3. **§§2.2–2.3 Localized RE-Algebras (`main.tex:272–378`)**: `LocREAlgebra3`, `LocREAlgebra2`,
   upper-right blocks `upperRightBlock`, and general-`n` Cohn matrix localization
   `AntiDiagLocREAlgebra`.
4. **§2.2 Flag Coordinates, Antidiagonal Quasideterminants, and Pyatov Formulas
   (`main.tex:272–348`)**: `flagDelta`, `delta12_13`, `delta12_23`, `delta23_13`, `delta23_23`,
   `quasiI1`, `quasiI2`, `quasiI3`, `prodY`, their `LocREAlgebra3` specializations, and Pyatov's
   combinations `pyatovE2` and `pyatovE3`.

All declarations in this module depend only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2406_07434

/-! ### 1. Classical Full Toda Chopping Polynomials and `n = 3` Invariants (§1.3) -/

section ClassicalToda

/-- Chopped `(n - k) × (n - k)` submatrix obtained from `A` by removing the first `k` columns and
the last `k` rows. -/
def todaChopMatrix {α : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) α) (k : ℕ) (hk : k ≤ n) :
    Matrix (Fin (n - k)) (Fin (n - k)) α :=
  Matrix.of fun i j ↦ A ⟨i.1, by omega⟩ ⟨k + j.1, by omega⟩

theorem todaChopMatrix_def {α : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) α)
    (k : ℕ) (hk : k ≤ n) :
    todaChopMatrix A k hk = Matrix.of fun i j ↦ A ⟨i.1, by omega⟩ ⟨k + j.1, by omega⟩ := by rfl

@[simp, grind =]
theorem todaChopMatrix_apply {α : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) α)
    (k : ℕ) (hk : k ≤ n) (i j : Fin (n - k)) :
    todaChopMatrix A k hk i j = A ⟨i.1, by omega⟩ ⟨k + j.1, by omega⟩ := by rfl

/-- Chopped partial characteristic polynomial `det((L - X · 1)_k)` of `L`. -/
noncomputable def todaChopPoly {R₀ : Type*} [CommRing R₀] {n : ℕ}
    (L : Matrix (Fin n) (Fin n) R₀) (k : ℕ) (hk : k ≤ n) : Polynomial R₀ :=
  (todaChopMatrix
    (L.map Polynomial.C -
      (Polynomial.X : Polynomial R₀) • (1 : Matrix (Fin n) (Fin n) (Polynomial R₀))) k hk).det

theorem todaChopPoly_def {R₀ : Type*} [CommRing R₀] {n : ℕ}
    (L : Matrix (Fin n) (Fin n) R₀) (k : ℕ) (hk : k ≤ n) :
    todaChopPoly L k hk =
      (todaChopMatrix
        (L.map Polynomial.C -
          (Polynomial.X : Polynomial R₀) • (1 : Matrix (Fin n) (Fin n) (Polynomial R₀)))
        k hk).det := by rfl

/-- First trace invariant `Tr(L)` of a `3 × 3` matrix `L`. -/
def todaI01 {R₀ : Type*} [CommRing R₀] (L : Matrix (Fin 3) (Fin 3) R₀) : R₀ := L.trace

theorem todaI01_def {R₀ : Type*} [CommRing R₀] (L : Matrix (Fin 3) (Fin 3) R₀) :
    todaI01 L = L.trace := by rfl

/-- Second principal minor sum `σ₂(L)` of a `3 × 3` matrix `L`. -/
def todaI02 {R₀ : Type*} [CommRing R₀] (L : Matrix (Fin 3) (Fin 3) R₀) : R₀ :=
  (L 0 0 * L 1 1 - L 0 1 * L 1 0) + (L 0 0 * L 2 2 - L 0 2 * L 2 0) +
    (L 1 1 * L 2 2 - L 1 2 * L 2 1)

theorem todaI02_def {R₀ : Type*} [CommRing R₀] (L : Matrix (Fin 3) (Fin 3) R₀) :
    todaI02 L = (L 0 0 * L 1 1 - L 0 1 * L 1 0) + (L 0 0 * L 2 2 - L 0 2 * L 2 0) +
      (L 1 1 * L 2 2 - L 1 2 * L 2 1) := by rfl

/-- Determinant invariant `det(L)` of a `3 × 3` matrix `L`. -/
def todaI03 {R₀ : Type*} [CommRing R₀] (L : Matrix (Fin 3) (Fin 3) R₀) : R₀ := L.det

theorem todaI03_def {R₀ : Type*} [CommRing R₀] (L : Matrix (Fin 3) (Fin 3) R₀) :
    todaI03 L = L.det := by rfl

/-- Chopped rational Toda invariant `(L 0 1 * L 1 2 - L 1 1 * L 0 2) * (L 0 2)⁻¹` of `L`. -/
noncomputable def todaI11 {R₀ : Type*} [CommRing R₀] (L : Matrix (Fin 3) (Fin 3) R₀) : R₀ :=
  (L 0 1 * L 1 2 - L 1 1 * L 0 2) * Ring.inverse (L 0 2)

theorem todaI11_def {R₀ : Type*} [CommRing R₀] (L : Matrix (Fin 3) (Fin 3) R₀) :
    todaI11 L = (L 0 1 * L 1 2 - L 1 1 * L 0 2) * Ring.inverse (L 0 2) := by rfl

theorem todaChopPoly_three_zero {R₀ : Type*} [CommRing R₀] (L : Matrix (Fin 3) (Fin 3) R₀) :
    todaChopPoly L 0 (by omega) =
      -Polynomial.X ^ 3 + Polynomial.C (todaI01 L) * Polynomial.X ^ 2 -
        Polynomial.C (todaI02 L) * Polynomial.X + Polynomial.C (todaI03 L) := by
  let P : Matrix (Fin 3) (Fin 3) (Polynomial R₀) :=
    L.map Polynomial.C -
      (Polynomial.X : Polynomial R₀) • (1 : Matrix (Fin 3) (Fin 3) (Polynomial R₀))
  have hchop : todaChopMatrix P 0 (by omega) = P := by ext i j; simp [todaChopMatrix_apply]
  rw [todaChopPoly_def]
  change (todaChopMatrix P 0 (by omega)).det = _
  rw [hchop, Matrix.det_fin_three, todaI01_def, Matrix.trace_fin_three,
    todaI02_def, todaI03_def, Matrix.det_fin_three]
  simp only [P, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
    Fin.isValue, ↓reduceIte, Fin.reduceEq, smul_eq_mul, mul_one, mul_zero, sub_zero,
    map_add, map_sub, map_mul]
  ring

theorem todaChopPoly_three_one {R₀ : Type*} [CommRing R₀] (L : Matrix (Fin 3) (Fin 3) R₀) :
    todaChopPoly L 1 (by omega) =
      Polynomial.C (L 0 2) * Polynomial.X + Polynomial.C (L 0 1 * L 1 2 - L 1 1 * L 0 2) := by
  let P : Matrix (Fin 3) (Fin 3) (Polynomial R₀) :=
    L.map Polynomial.C -
      (Polynomial.X : Polynomial R₀) • (1 : Matrix (Fin 3) (Fin 3) (Polynomial R₀))
  have hchop : todaChopMatrix P 1 (by omega) = P.finTwoSubmatrix 0 1 1 2 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [todaChopPoly_def]
  change (todaChopMatrix P 1 (by omega)).det = _
  rw [hchop, Matrix.det_fin_two]
  simp only [P, Matrix.finTwoSubmatrix_apply, Matrix.sub_apply, Matrix.map_apply,
    Matrix.smul_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq,
    smul_eq_mul, mul_one, mul_zero, sub_zero, map_sub, map_mul]
  ring

theorem todaChopPoly_three_two {R₀ : Type*} [CommRing R₀] (L : Matrix (Fin 3) (Fin 3) R₀) :
    todaChopPoly L 2 (by omega) = Polynomial.C (L 0 2) := by
  let P : Matrix (Fin 3) (Fin 3) (Polynomial R₀) :=
    L.map Polynomial.C -
      (Polynomial.X : Polynomial R₀) • (1 : Matrix (Fin 3) (Fin 3) (Polynomial R₀))
  rw [todaChopPoly_def]
  change (todaChopMatrix P 2 (by omega)).det = _
  rw [Matrix.det_fin_one]
  change P 0 2 = _
  simp [P]

theorem todaI11_eq_neg_quasiDet {R₀ : Type*} [CommRing R₀] (L : Matrix (Fin 3) (Fin 3) R₀)
    (h : IsUnit (L 0 2)) :
    todaI11 L = -(L.finTwoSubmatrix 0 1 1 2).quasiDet 1 0 := by
  have h1 : L 0 2 * Ring.inverse (L 0 2) = 1 := Ring.mul_inverse_cancel (L 0 2) h
  have h2 : Ring.inverse (L 0 2) * L 0 2 = 1 := Ring.inverse_mul_cancel (L 0 2) h
  have hsub01 : (L.finTwoSubmatrix 0 1 1 2) 0 1 = L 0 2 := by simp
  have hqd := Matrix.quasiDet_fin_two_lowerLeft (L.finTwoSubmatrix 0 1 1 2)
    (v := Ring.inverse (L 0 2)) (by rwa [hsub01]) (by rwa [hsub01])
  simp only [Matrix.finTwoSubmatrix_apply, Fin.isValue, ↓reduceIte, one_ne_zero] at hqd
  rw [hqd, todaI11_def]
  calc (L 0 1 * L 1 2 - L 1 1 * L 0 2) * Ring.inverse (L 0 2)
      = L 0 1 * L 1 2 * Ring.inverse (L 0 2) - L 1 1 * (L 0 2 * Ring.inverse (L 0 2)) := by ring
    _ = L 0 1 * L 1 2 * Ring.inverse (L 0 2) - L 1 1 * 1 := by rw [h1]
    _ = -(L 1 1 - L 1 2 * Ring.inverse (L 0 2) * L 0 1) := by ring

end ClassicalToda

/-! ### 2. `3 × 3` Generating Matrix Entries and Hecke Parameter (§2.1) -/

section GeneratingEntries

/-- `(0, 0)` diagonal entry `l₁` of a `3 × 3` matrix `L`. -/
def entryL1 {A : Type*} (L : Matrix (Fin 3) (Fin 3) A) : A := L 0 0
/-- `(1, 1)` diagonal entry `l₂` of a `3 × 3` matrix `L`. -/
def entryL2 {A : Type*} (L : Matrix (Fin 3) (Fin 3) A) : A := L 1 1
/-- `(2, 2)` diagonal entry `l₃` of a `3 × 3` matrix `L`. -/
def entryL3 {A : Type*} (L : Matrix (Fin 3) (Fin 3) A) : A := L 2 2
/-- `(0, 1)` superdiagonal entry `a⁺` of a `3 × 3` matrix `L`. -/
def entryAp {A : Type*} (L : Matrix (Fin 3) (Fin 3) A) : A := L 0 1
/-- `(1, 2)` superdiagonal entry `b⁺` of a `3 × 3` matrix `L`. -/
def entryBp {A : Type*} (L : Matrix (Fin 3) (Fin 3) A) : A := L 1 2
/-- `(0, 2)` top-right corner entry `c⁺` of a `3 × 3` matrix `L`. -/
def entryCp {A : Type*} (L : Matrix (Fin 3) (Fin 3) A) : A := L 0 2
/-- `(1, 0)` subdiagonal entry `a⁻` of a `3 × 3` matrix `L`. -/
def entryAm {A : Type*} (L : Matrix (Fin 3) (Fin 3) A) : A := L 1 0
/-- `(2, 1)` subdiagonal entry `b⁻` of a `3 × 3` matrix `L`. -/
def entryBm {A : Type*} (L : Matrix (Fin 3) (Fin 3) A) : A := L 2 1
/-- `(2, 0)` bottom-left corner entry `c⁻` of a `3 × 3` matrix `L`. -/
def entryCm {A : Type*} (L : Matrix (Fin 3) (Fin 3) A) : A := L 2 0

@[simp, grind =] theorem entryL1_eq {A : Type*} (L : Matrix (Fin 3) (Fin 3) A) :
    entryL1 L = L 0 0 := by rfl
@[simp, grind =] theorem entryL2_eq {A : Type*} (L : Matrix (Fin 3) (Fin 3) A) :
    entryL2 L = L 1 1 := by rfl
@[simp, grind =] theorem entryL3_eq {A : Type*} (L : Matrix (Fin 3) (Fin 3) A) :
    entryL3 L = L 2 2 := by rfl
@[simp, grind =] theorem entryAp_eq {A : Type*} (L : Matrix (Fin 3) (Fin 3) A) :
    entryAp L = L 0 1 := by rfl
@[simp, grind =] theorem entryBp_eq {A : Type*} (L : Matrix (Fin 3) (Fin 3) A) :
    entryBp L = L 1 2 := by rfl
@[simp, grind =] theorem entryCp_eq {A : Type*} (L : Matrix (Fin 3) (Fin 3) A) :
    entryCp L = L 0 2 := by rfl
@[simp, grind =] theorem entryAm_eq {A : Type*} (L : Matrix (Fin 3) (Fin 3) A) :
    entryAm L = L 1 0 := by rfl
@[simp, grind =] theorem entryBm_eq {A : Type*} (L : Matrix (Fin 3) (Fin 3) A) :
    entryBm L = L 2 1 := by rfl
@[simp, grind =] theorem entryCm_eq {A : Type*} (L : Matrix (Fin 3) (Fin 3) A) :
    entryCm L = L 2 0 := by rfl

/-- Hecke deformation parameter `q - q⁻¹` associated with `q : R₀ˣ`. -/
def heckeLam {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) : R₀ := (q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)

theorem heckeLam_def {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) :
    heckeLam q = (q : R₀) - ((q⁻¹ : R₀ˣ) : R₀) := by rfl

/-- Universal `3 × 3` Hecke Reflection Equation algebra over `R₀`. -/
abbrev REAlg3 {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) : Type _ := ReflectionEquation.REAlgebra q 3

/-- Generating `3 × 3` reflection matrix of `REAlg3 q`. -/
def genMat3 {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) : Matrix (Fin 3) (Fin 3) (REAlg3 q) :=
  ReflectionEquation.REAlgebra.genMatrix q 3

theorem genMat3_def {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) :
    genMat3 q = ReflectionEquation.REAlgebra.genMatrix q 3 := by rfl

@[simp, grind =]
theorem genMat3_apply {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) (i j : Fin 3) :
    genMat3 q i j = ReflectionEquation.REAlgebra.gen q i j := by
  exact ReflectionEquation.REAlgebra.genMatrix_apply q 3 i j

theorem isReflectionMatrix_genMat3 {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) :
    (genMat3 q).IsReflectionMatrix q :=
  ReflectionEquation.REAlgebra.isReflectionMatrix_genMatrix q 3

/-- Universal `2 × 2` Hecke Reflection Equation algebra over `R₀`. -/
abbrev REAlg2 {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) : Type _ := ReflectionEquation.REAlgebra q 2

/-- Generating `2 × 2` reflection matrix of `REAlg2 q`. -/
def genMat2 {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) : Matrix (Fin 2) (Fin 2) (REAlg2 q) :=
  ReflectionEquation.REAlgebra.genMatrix q 2

theorem genMat2_def {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) :
    genMat2 q = ReflectionEquation.REAlgebra.genMatrix q 2 := by rfl

@[simp, grind =]
theorem genMat2_apply {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) (i j : Fin 2) :
    genMat2 q i j = ReflectionEquation.REAlgebra.gen q i j := by
  exact ReflectionEquation.REAlgebra.genMatrix_apply q 2 i j

theorem isReflectionMatrix_genMat2 {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) :
    (genMat2 q).IsReflectionMatrix q :=
  ReflectionEquation.REAlgebra.isReflectionMatrix_genMatrix q 2

end GeneratingEntries

/-! ### 3. Localized `3 × 3`, `2 × 2`, and General-`n` Antidiagonal RE-Algebras (§§2.2–2.3) -/

section LocalizedAlgebras

variable {R₀ : Type*} [CommRing R₀]

/-- Generating subset inverted in `LocREAlgebra3 q`: `c⁺`, `b⁺`, and `c⁺ l₂ - q b⁺ a⁺`. -/
def locSet3 (q : R₀ˣ) : Set (ReflectionEquation.REAlgebra q 3) :=
  { ReflectionEquation.REAlgebra.gen q 0 2,
    ReflectionEquation.REAlgebra.gen q 1 2,
    ReflectionEquation.REAlgebra.gen q 0 2 * ReflectionEquation.REAlgebra.gen q 1 1 -
      (q : R₀) •
        (ReflectionEquation.REAlgebra.gen q 1 2 * ReflectionEquation.REAlgebra.gen q 0 1) }

theorem locSet3_def (q : R₀ˣ) :
    locSet3 q =
      { ReflectionEquation.REAlgebra.gen q 0 2,
        ReflectionEquation.REAlgebra.gen q 1 2,
        ReflectionEquation.REAlgebra.gen q 0 2 * ReflectionEquation.REAlgebra.gen q 1 1 -
          (q : R₀) •
            (ReflectionEquation.REAlgebra.gen q 1 2 *
              ReflectionEquation.REAlgebra.gen q 0 1) } := by rfl

/-- Universal localized `3 × 3` RE-algebra inverting `c⁺`, `b⁺`, and `c⁺ l₂ - q b⁺ a⁺`. -/
@[expose] def LocREAlgebra3 (q : R₀ˣ) : Type _ :=
  ReflectionEquation.LocalizedREAlgebra q (locSet3 q)

instance instRingLocREAlgebra3 (q : R₀ˣ) : Ring (LocREAlgebra3 q) :=
  inferInstanceAs (Ring (ReflectionEquation.LocalizedREAlgebra q (locSet3 q)))

instance instAlgebraLocREAlgebra3 (q : R₀ˣ) : Algebra R₀ (LocREAlgebra3 q) :=
  inferInstanceAs (Algebra R₀ (ReflectionEquation.LocalizedREAlgebra q (locSet3 q)))

instance instInhabitedLocREAlgebra3 (q : R₀ˣ) : Inhabited (LocREAlgebra3 q) :=
  inferInstanceAs (Inhabited (ReflectionEquation.LocalizedREAlgebra q (locSet3 q)))

/-- Canonical localization homomorphism `REAlg3 q →ₐ[R₀] LocREAlgebra3 q`. -/
def locMap3 (q : R₀ˣ) : REAlg3 q →ₐ[R₀] LocREAlgebra3 q :=
  ReflectionEquation.locMap q (locSet3 q)

/-- `(i, j)`-th matrix generator of `LocREAlgebra3 q`. -/
def locGen3 (q : R₀ˣ) (i j : Fin 3) : LocREAlgebra3 q :=
  ReflectionEquation.locGen q (locSet3 q) i j

theorem locGen3_def (q : R₀ˣ) (i j : Fin 3) :
    locGen3 q i j = locMap3 q (ReflectionEquation.REAlgebra.gen q i j) := by rfl

/-- Generating `3 × 3` reflection matrix of `LocREAlgebra3 q`. -/
def locMat3 (q : R₀ˣ) : Matrix (Fin 3) (Fin 3) (LocREAlgebra3 q) :=
  ReflectionEquation.locGenMatrix q (locSet3 q)

theorem locMat3_def (q : R₀ˣ) : locMat3 q = Matrix.of fun i j ↦ locGen3 q i j := by rfl

@[simp, grind =]
theorem locMat3_apply (q : R₀ˣ) (i j : Fin 3) : locMat3 q i j = locGen3 q i j := by rfl

theorem locMap3_mapMatrix_genMat3 (q : R₀ˣ) :
    (locMap3 q).toRingHom.mapMatrix (genMat3 q) = locMat3 q := by ext i j; rfl

theorem isReflectionMatrix_locMat3 (q : R₀ˣ) : (locMat3 q).IsReflectionMatrix q :=
  ReflectionEquation.isReflectionMatrix_locGenMatrix q (locSet3 q)

/-- Canonical two-sided inverse `(c⁺)⁻¹` in `LocREAlgebra3 q`. -/
def cp3Inv (q : R₀ˣ) : LocREAlgebra3 q :=
  Algebra.UniversalLocalization.inv (locSet3 q)
    ⟨ReflectionEquation.REAlgebra.gen q 0 2, Or.inl rfl⟩

/-- Canonical two-sided inverse `(b⁺)⁻¹` in `LocREAlgebra3 q`. -/
def bp3Inv (q : R₀ˣ) : LocREAlgebra3 q :=
  Algebra.UniversalLocalization.inv (locSet3 q)
    ⟨ReflectionEquation.REAlgebra.gen q 1 2, Or.inr (Or.inl rfl)⟩

/-- Canonical two-sided inverse `(c⁺ l₂ - q b⁺ a⁺)⁻¹` in `LocREAlgebra3 q`. -/
def schur2Inv3 (q : R₀ˣ) : LocREAlgebra3 q :=
  Algebra.UniversalLocalization.inv (locSet3 q)
    ⟨ReflectionEquation.REAlgebra.gen q 0 2 * ReflectionEquation.REAlgebra.gen q 1 1 -
        (q : R₀) •
          (ReflectionEquation.REAlgebra.gen q 1 2 * ReflectionEquation.REAlgebra.gen q 0 1),
      Or.inr (Or.inr rfl)⟩

@[simp] theorem cp3_mul_cp3Inv (q : R₀ˣ) : locGen3 q 0 2 * cp3Inv q = 1 :=
  Algebra.UniversalLocalization.mul_inv (R₀ := R₀) (locSet3 q)
    ⟨ReflectionEquation.REAlgebra.gen q 0 2, Or.inl rfl⟩

@[simp] theorem cp3Inv_mul_cp3 (q : R₀ˣ) : cp3Inv q * locGen3 q 0 2 = 1 :=
  Algebra.UniversalLocalization.inv_mul (R₀ := R₀) (locSet3 q)
    ⟨ReflectionEquation.REAlgebra.gen q 0 2, Or.inl rfl⟩

@[simp] theorem bp3_mul_bp3Inv (q : R₀ˣ) : locGen3 q 1 2 * bp3Inv q = 1 :=
  Algebra.UniversalLocalization.mul_inv (R₀ := R₀) (locSet3 q)
    ⟨ReflectionEquation.REAlgebra.gen q 1 2, Or.inr (Or.inl rfl)⟩

@[simp] theorem bp3Inv_mul_bp3 (q : R₀ˣ) : bp3Inv q * locGen3 q 1 2 = 1 :=
  Algebra.UniversalLocalization.inv_mul (R₀ := R₀) (locSet3 q)
    ⟨ReflectionEquation.REAlgebra.gen q 1 2, Or.inr (Or.inl rfl)⟩

private theorem locMap3_schur2 (q : R₀ˣ) :
    locMap3 q
        (ReflectionEquation.REAlgebra.gen q 0 2 * ReflectionEquation.REAlgebra.gen q 1 1 -
          (q : R₀) •
            (ReflectionEquation.REAlgebra.gen q 1 2 * ReflectionEquation.REAlgebra.gen q 0 1)) =
      locGen3 q 0 2 * locGen3 q 1 1 - (q : R₀) • (locGen3 q 1 2 * locGen3 q 0 1) := by
  simp only [map_sub, map_mul, map_smul, locGen3_def]

@[simp]
theorem schur2_mul_schur2Inv3 (q : R₀ˣ) :
    (locGen3 q 0 2 * locGen3 q 1 1 - (q : R₀) • (locGen3 q 1 2 * locGen3 q 0 1)) *
      schur2Inv3 q = 1 := by
  rw [← locMap3_schur2]
  exact Algebra.UniversalLocalization.mul_inv (R₀ := R₀) (locSet3 q) ⟨_, Or.inr (Or.inr rfl)⟩

@[simp]
theorem schur2Inv3_mul_schur2 (q : R₀ˣ) :
    schur2Inv3 q *
      (locGen3 q 0 2 * locGen3 q 1 1 - (q : R₀) • (locGen3 q 1 2 * locGen3 q 0 1)) = 1 := by
  rw [← locMap3_schur2]
  exact Algebra.UniversalLocalization.inv_mul (R₀ := R₀) (locSet3 q) ⟨_, Or.inr (Or.inr rfl)⟩

theorem isUnit_cp3 (q : R₀ˣ) : IsUnit (locGen3 q 0 2) :=
  ⟨⟨locGen3 q 0 2, cp3Inv q, cp3_mul_cp3Inv q, cp3Inv_mul_cp3 q⟩, rfl⟩

theorem isUnit_bp3 (q : R₀ˣ) : IsUnit (locGen3 q 1 2) :=
  ⟨⟨locGen3 q 1 2, bp3Inv q, bp3_mul_bp3Inv q, bp3Inv_mul_bp3 q⟩, rfl⟩

theorem isUnit_schur2_3 (q : R₀ˣ) :
    IsUnit (locGen3 q 0 2 * locGen3 q 1 1 - (q : R₀) • (locGen3 q 1 2 * locGen3 q 0 1)) :=
  ⟨⟨_, schur2Inv3 q, schur2_mul_schur2Inv3 q, schur2Inv3_mul_schur2 q⟩, rfl⟩

/-- Universal mapping property of `LocREAlgebra3 q` for `3 × 3` reflection matrices over `B`. -/
noncomputable def liftLoc3 {B : Type*} [Ring B] [Algebra R₀ B] {q : R₀ˣ}
    (L : Matrix (Fin 3) (Fin 3) B) (hL : L.IsReflectionMatrix q)
    (hcp : IsUnit (L 0 2)) (hbp : IsUnit (L 1 2))
    (hschur : IsUnit (L 0 2 * L 1 1 - (q : R₀) • (L 1 2 * L 0 1))) :
    LocREAlgebra3 q →ₐ[R₀] B :=
  ReflectionEquation.LocalizedREAlgebra.lift (locSet3 q) L hL (by
    rintro ⟨x, rfl | rfl | rfl⟩
    · simpa using hcp
    · simpa using hbp
    · simpa [map_sub, map_mul, map_smul] using hschur)

@[simp, grind =]
theorem liftLoc3_locMap3 {B : Type*} [Ring B] [Algebra R₀ B] {q : R₀ˣ}
    (L : Matrix (Fin 3) (Fin 3) B) (hL : L.IsReflectionMatrix q)
    (hcp : IsUnit (L 0 2)) (hbp : IsUnit (L 1 2))
    (hschur : IsUnit (L 0 2 * L 1 1 - (q : R₀) • (L 1 2 * L 0 1))) (a : REAlg3 q) :
    liftLoc3 L hL hcp hbp hschur (locMap3 q a) = ReflectionEquation.REAlgebra.lift L hL a :=
  ReflectionEquation.LocalizedREAlgebra.lift_locMap (locSet3 q) L hL _ a

@[simp, grind =]
theorem liftLoc3_locGen3 {B : Type*} [Ring B] [Algebra R₀ B] {q : R₀ˣ}
    (L : Matrix (Fin 3) (Fin 3) B) (hL : L.IsReflectionMatrix q)
    (hcp : IsUnit (L 0 2)) (hbp : IsUnit (L 1 2))
    (hschur : IsUnit (L 0 2 * L 1 1 - (q : R₀) • (L 1 2 * L 0 1))) (i j : Fin 3) :
    liftLoc3 L hL hcp hbp hschur (locGen3 q i j) = L i j :=
  ReflectionEquation.LocalizedREAlgebra.lift_locGen (locSet3 q) L hL _ i j

theorem liftLoc3_mapMatrix_locMat3 {B : Type*} [Ring B] [Algebra R₀ B] {q : R₀ˣ}
    (L : Matrix (Fin 3) (Fin 3) B) (hL : L.IsReflectionMatrix q)
    (hcp : IsUnit (L 0 2)) (hbp : IsUnit (L 1 2))
    (hschur : IsUnit (L 0 2 * L 1 1 - (q : R₀) • (L 1 2 * L 0 1))) :
    (liftLoc3 L hL hcp hbp hschur).toRingHom.mapMatrix (locMat3 q) = L := by ext i j; simp

@[simp]
theorem liftLoc3_map_locMat3 {B : Type*} [Ring B] [Algebra R₀ B] {q : R₀ˣ}
    (L : Matrix (Fin 3) (Fin 3) B) (hL : L.IsReflectionMatrix q)
    (hcp : IsUnit (L 0 2)) (hbp : IsUnit (L 1 2))
    (hschur : IsUnit (L 0 2 * L 1 1 - (q : R₀) • (L 1 2 * L 0 1))) :
    (locMat3 q).map (liftLoc3 L hL hcp hbp hschur) = L := by ext i j; simp

@[ext]
theorem locREAlgebra3_algHom_ext {B : Type*} [Ring B] [Algebra R₀ B] {q : R₀ˣ}
    {f g : LocREAlgebra3 q →ₐ[R₀] B}
    (h : ∀ i j : Fin 3, f (locGen3 q i j) = g (locGen3 q i j)) : f = g :=
  ReflectionEquation.LocalizedREAlgebra.algHom_ext h

theorem mem_center_locMap3 {q : R₀ˣ} {z : REAlg3 q}
    (hz : z ∈ Subalgebra.center R₀ (REAlg3 q)) :
    locMap3 q z ∈ Subalgebra.center R₀ (LocREAlgebra3 q) :=
  ReflectionEquation.LocalizedREAlgebra.mem_center_locMap (locSet3 q) hz

/-- Singleton generating set `{a⁺}` inverted in `LocREAlgebra2 q`. -/
def locSet2 (q : R₀ˣ) : Set (ReflectionEquation.REAlgebra q 2) :=
  { ReflectionEquation.REAlgebra.gen q 0 1 }

theorem locSet2_def (q : R₀ˣ) : locSet2 q = { ReflectionEquation.REAlgebra.gen q 0 1 } := by rfl

/-- Universal localized `2 × 2` RE-algebra inverting the `(0, 1)` entry `a⁺`. -/
@[expose] def LocREAlgebra2 (q : R₀ˣ) : Type _ :=
  ReflectionEquation.LocalizedREAlgebra q (locSet2 q)

instance instRingLocREAlgebra2 (q : R₀ˣ) : Ring (LocREAlgebra2 q) :=
  inferInstanceAs (Ring (ReflectionEquation.LocalizedREAlgebra q (locSet2 q)))

instance instAlgebraLocREAlgebra2 (q : R₀ˣ) : Algebra R₀ (LocREAlgebra2 q) :=
  inferInstanceAs (Algebra R₀ (ReflectionEquation.LocalizedREAlgebra q (locSet2 q)))

instance instInhabitedLocREAlgebra2 (q : R₀ˣ) : Inhabited (LocREAlgebra2 q) :=
  inferInstanceAs (Inhabited (ReflectionEquation.LocalizedREAlgebra q (locSet2 q)))

/-- Canonical localization homomorphism `REAlg2 q →ₐ[R₀] LocREAlgebra2 q`. -/
def locMap2 (q : R₀ˣ) : REAlg2 q →ₐ[R₀] LocREAlgebra2 q :=
  ReflectionEquation.locMap q (locSet2 q)

/-- `(i, j)`-th matrix generator of `LocREAlgebra2 q`. -/
def locGen2 (q : R₀ˣ) (i j : Fin 2) : LocREAlgebra2 q :=
  ReflectionEquation.locGen q (locSet2 q) i j

theorem locGen2_def (q : R₀ˣ) (i j : Fin 2) :
    locGen2 q i j = locMap2 q (ReflectionEquation.REAlgebra.gen q i j) := by rfl

/-- Generating `2 × 2` reflection matrix of `LocREAlgebra2 q`. -/
def locMat2 (q : R₀ˣ) : Matrix (Fin 2) (Fin 2) (LocREAlgebra2 q) :=
  ReflectionEquation.locGenMatrix q (locSet2 q)

theorem locMat2_def (q : R₀ˣ) : locMat2 q = Matrix.of fun i j ↦ locGen2 q i j := by rfl

@[simp, grind =]
theorem locMat2_apply (q : R₀ˣ) (i j : Fin 2) : locMat2 q i j = locGen2 q i j := by rfl

theorem locMap2_mapMatrix_genMat2 (q : R₀ˣ) :
    (locMap2 q).toRingHom.mapMatrix (genMat2 q) = locMat2 q := by ext i j; rfl

theorem isReflectionMatrix_locMat2 (q : R₀ˣ) : (locMat2 q).IsReflectionMatrix q :=
  ReflectionEquation.isReflectionMatrix_locGenMatrix q (locSet2 q)

/-- Canonical two-sided inverse `(a⁺)⁻¹` in `LocREAlgebra2 q`. -/
def ap2Inv (q : R₀ˣ) : LocREAlgebra2 q :=
  Algebra.UniversalLocalization.inv (locSet2 q) ⟨ReflectionEquation.REAlgebra.gen q 0 1, rfl⟩

@[simp] theorem ap2_mul_ap2Inv (q : R₀ˣ) : locGen2 q 0 1 * ap2Inv q = 1 :=
  Algebra.UniversalLocalization.mul_inv (R₀ := R₀) (locSet2 q)
    ⟨ReflectionEquation.REAlgebra.gen q 0 1, rfl⟩

@[simp] theorem ap2Inv_mul_ap2 (q : R₀ˣ) : ap2Inv q * locGen2 q 0 1 = 1 :=
  Algebra.UniversalLocalization.inv_mul (R₀ := R₀) (locSet2 q)
    ⟨ReflectionEquation.REAlgebra.gen q 0 1, rfl⟩

theorem isUnit_ap2 (q : R₀ˣ) : IsUnit (locGen2 q 0 1) :=
  ⟨⟨locGen2 q 0 1, ap2Inv q, ap2_mul_ap2Inv q, ap2Inv_mul_ap2 q⟩, rfl⟩

/-- Universal mapping property of `LocREAlgebra2 q` for `2 × 2` reflection matrices over `B`. -/
noncomputable def liftLoc2 {B : Type*} [Ring B] [Algebra R₀ B] {q : R₀ˣ}
    (L : Matrix (Fin 2) (Fin 2) B) (hL : L.IsReflectionMatrix q) (hap : IsUnit (L 0 1)) :
    LocREAlgebra2 q →ₐ[R₀] B :=
  ReflectionEquation.LocalizedREAlgebra.lift (locSet2 q) L hL (by
    rintro ⟨x, rfl⟩; simpa using hap)

@[simp, grind =]
theorem liftLoc2_locMap2 {B : Type*} [Ring B] [Algebra R₀ B] {q : R₀ˣ}
    (L : Matrix (Fin 2) (Fin 2) B) (hL : L.IsReflectionMatrix q) (hap : IsUnit (L 0 1))
    (a : REAlg2 q) :
    liftLoc2 L hL hap (locMap2 q a) = ReflectionEquation.REAlgebra.lift L hL a :=
  ReflectionEquation.LocalizedREAlgebra.lift_locMap (locSet2 q) L hL _ a

@[simp, grind =]
theorem liftLoc2_locGen2 {B : Type*} [Ring B] [Algebra R₀ B] {q : R₀ˣ}
    (L : Matrix (Fin 2) (Fin 2) B) (hL : L.IsReflectionMatrix q) (hap : IsUnit (L 0 1))
    (i j : Fin 2) :
    liftLoc2 L hL hap (locGen2 q i j) = L i j :=
  ReflectionEquation.LocalizedREAlgebra.lift_locGen (locSet2 q) L hL _ i j

theorem liftLoc2_mapMatrix_locMat2 {B : Type*} [Ring B] [Algebra R₀ B] {q : R₀ˣ}
    (L : Matrix (Fin 2) (Fin 2) B) (hL : L.IsReflectionMatrix q) (hap : IsUnit (L 0 1)) :
    (liftLoc2 L hL hap).toRingHom.mapMatrix (locMat2 q) = L := by ext i j; simp

@[simp]
theorem liftLoc2_map_locMat2 {B : Type*} [Ring B] [Algebra R₀ B] {q : R₀ˣ}
    (L : Matrix (Fin 2) (Fin 2) B) (hL : L.IsReflectionMatrix q) (hap : IsUnit (L 0 1)) :
    (locMat2 q).map (liftLoc2 L hL hap) = L := by ext i j; simp

@[ext]
theorem locREAlgebra2_algHom_ext {B : Type*} [Ring B] [Algebra R₀ B] {q : R₀ˣ}
    {f g : LocREAlgebra2 q →ₐ[R₀] B}
    (h : ∀ i j : Fin 2, f (locGen2 q i j) = g (locGen2 q i j)) : f = g :=
  ReflectionEquation.LocalizedREAlgebra.algHom_ext h

theorem mem_center_locMap2 {q : R₀ˣ} {z : REAlg2 q}
    (hz : z ∈ Subalgebra.center R₀ (REAlg2 q)) :
    locMap2 q z ∈ Subalgebra.center R₀ (LocREAlgebra2 q) :=
  ReflectionEquation.LocalizedREAlgebra.mem_center_locMap (locSet2 q) hz

theorem nontrivial_locREAlgebra2 [Nontrivial R₀] (q : R₀ˣ) : Nontrivial (LocREAlgebra2 q) :=
  ReflectionEquation.nontrivial_localizedREAlgebra_gen01 q

/-- Upper-right `(m + 1) × (m + 1)` block submatrix of `A` obtained by deleting the bottom
`n - (m + 1)` rows and the left `n - (m + 1)` columns. -/
def upperRightBlock {B : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) B) (m : Fin n) :
    Matrix (Fin (m.1 + 1)) (Fin (m.1 + 1)) B :=
  Matrix.of fun i j ↦ A ⟨i.1, by omega⟩ ⟨n - (m.1 + 1) + j.1, by omega⟩

theorem upperRightBlock_def {B : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) B) (m : Fin n) :
    upperRightBlock A m =
      Matrix.of fun i j ↦ A ⟨i.1, by omega⟩ ⟨n - (m.1 + 1) + j.1, by omega⟩ := by rfl

@[simp, grind =]
theorem upperRightBlock_apply {B : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) B) (m : Fin n)
    (i j : Fin (m.1 + 1)) :
    upperRightBlock A m i j = A ⟨i.1, by omega⟩ ⟨n - (m.1 + 1) + j.1, by omega⟩ := by rfl

@[simp]
theorem map_upperRightBlock {B C : Type*} (f : B → C) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) B) (m : Fin n) :
    (upperRightBlock A m).map f = upperRightBlock (A.map f) m := by ext i j; rfl

theorem mapMatrix_upperRightBlock {B C : Type*} [Ring B] [Ring C] (f : B →+* C) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) B) (m : Fin n) :
    f.mapMatrix (upperRightBlock A m) = upperRightBlock (f.mapMatrix A) m := by ext i j; rfl

theorem upperRightBlock_lowerTriangularUnipotent_mul {B : Type*} [Ring B] {n : ℕ}
    (U A : Matrix (Fin n) (Fin n) B) (hU : U.IsLowerTriangularUnipotent) (m : Fin n) :
    Matrix.IsLowerTriangularUnipotent
        (Matrix.of fun i j : Fin (m.1 + 1) ↦ U ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) ∧
      upperRightBlock (U * A) m =
        (Matrix.of fun i j : Fin (m.1 + 1) ↦ U ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) *
          upperRightBlock A m := by
  rw [Matrix.isLowerTriangularUnipotent_def] at hU ⊢
  refine ⟨⟨fun i j hij ↦ hU.1 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hij,
    fun i ↦ hU.2 ⟨i.1, by omega⟩⟩, ?_⟩
  ext i j
  simp only [upperRightBlock_apply, Matrix.mul_apply, Matrix.of_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin n ↦ t.1 < m.1 + 1)]
  have hzero : (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ ¬ t.1 < m.1 + 1),
      U ⟨i.1, by omega⟩ t * A t ⟨n - (m.1 + 1) + j.1, by omega⟩) = 0 :=
    Finset.sum_eq_zero fun t ht ↦ by
      have hnt : ¬ t.1 < m.1 + 1 := (Finset.mem_filter.mp ht).2
      have hlt : (⟨i.1, by omega⟩ : Fin n) < t :=
        Nat.lt_of_lt_of_le i.isLt (Nat.le_of_not_lt hnt)
      rw [hU.1 _ t hlt, zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun t ht ↦ ⟨t.1, (Finset.mem_filter.mp ht).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun t _ ↦ ⟨⟨t.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, rfl⟩)
    (fun _ _ ↦ rfl)

theorem upperRightBlock_fin_three_one {B : Type*} (L : Matrix (Fin 3) (Fin 3) B) :
    upperRightBlock L 1 = L.finTwoSubmatrix 0 1 1 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem upperRightBlock_fin_three_two {B : Type*} (L : Matrix (Fin 3) (Fin 3) B) :
    upperRightBlock L 2 = L := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Family of `m × m` lower-left minor submatrices of the upper-right blocks of
`REAlgebra.genMatrix q n`. -/
def antiDiagMinorFamily (q : R₀ˣ) (n : ℕ) (m : Fin n) :
    Matrix (Fin m.1) (Fin m.1) (ReflectionEquation.REAlgebra q n) :=
  (upperRightBlock (ReflectionEquation.REAlgebra.genMatrix q n) m).minorSubmatrix (Fin.last m.1) 0

theorem antiDiagMinorFamily_def (q : R₀ˣ) (n : ℕ) (m : Fin n) :
    antiDiagMinorFamily q n m =
      (upperRightBlock (ReflectionEquation.REAlgebra.genMatrix q n) m).minorSubmatrix
        (Fin.last m.1) 0 := by rfl

/-- Cohn universal matrix localization of `REAlgebra q n` inverting `antiDiagMinorFamily q n`. -/
@[expose] def AntiDiagLocREAlgebra (q : R₀ˣ) (n : ℕ) : Type _ :=
  Algebra.MatrixUniversalLocalization R₀ (ReflectionEquation.REAlgebra q n)
    (antiDiagMinorFamily q n)

instance instRingAntiDiagLocREAlgebra (q : R₀ˣ) (n : ℕ) : Ring (AntiDiagLocREAlgebra q n) :=
  inferInstanceAs
    (Ring (Algebra.MatrixUniversalLocalization R₀ (ReflectionEquation.REAlgebra q n)
      (antiDiagMinorFamily q n)))

instance instAlgebraAntiDiagLocREAlgebra (q : R₀ˣ) (n : ℕ) :
    Algebra R₀ (AntiDiagLocREAlgebra q n) :=
  inferInstanceAs
    (Algebra R₀ (Algebra.MatrixUniversalLocalization R₀ (ReflectionEquation.REAlgebra q n)
      (antiDiagMinorFamily q n)))

instance instInhabitedAntiDiagLocREAlgebra (q : R₀ˣ) (n : ℕ) :
    Inhabited (AntiDiagLocREAlgebra q n) :=
  inferInstanceAs
    (Inhabited (Algebra.MatrixUniversalLocalization R₀ (ReflectionEquation.REAlgebra q n)
      (antiDiagMinorFamily q n)))

/-- Canonical matrix-localization homomorphism `REAlgebra q n →ₐ[R₀] AntiDiagLocREAlgebra q n`. -/
def antiDiagLocMap (q : R₀ˣ) (n : ℕ) :
    ReflectionEquation.REAlgebra q n →ₐ[R₀] AntiDiagLocREAlgebra q n :=
  Algebra.MatrixUniversalLocalization.ι (R₀ := R₀) (antiDiagMinorFamily q n)

theorem antiDiagLocMap_def (q : R₀ˣ) (n : ℕ) :
    antiDiagLocMap q n =
      Algebra.MatrixUniversalLocalization.ι (R₀ := R₀) (antiDiagMinorFamily q n) := by rfl

/-- Generating `n × n` reflection matrix of `AntiDiagLocREAlgebra q n`. -/
def antiDiagLocMat (q : R₀ˣ) (n : ℕ) : Matrix (Fin n) (Fin n) (AntiDiagLocREAlgebra q n) :=
  (antiDiagLocMap q n).toRingHom.mapMatrix (ReflectionEquation.REAlgebra.genMatrix q n)

theorem antiDiagLocMat_def (q : R₀ˣ) (n : ℕ) :
    antiDiagLocMat q n =
      (antiDiagLocMap q n).toRingHom.mapMatrix (ReflectionEquation.REAlgebra.genMatrix q n) := by
  rfl

@[simp, grind =]
theorem antiDiagLocMat_apply (q : R₀ˣ) (n : ℕ) (i j : Fin n) :
    antiDiagLocMat q n i j = antiDiagLocMap q n (ReflectionEquation.REAlgebra.gen q i j) := by rfl

theorem isReflectionMatrix_antiDiagLocMat (q : R₀ˣ) (n : ℕ) :
    (antiDiagLocMat q n).IsReflectionMatrix q :=
  (ReflectionEquation.REAlgebra.isReflectionMatrix_genMatrix q n).map (antiDiagLocMap q n)

theorem isUnit_antiDiagMinor (q : R₀ˣ) (n : ℕ) (m : Fin n) :
    IsUnit ((upperRightBlock (antiDiagLocMat q n) m).minorSubmatrix (Fin.last m.1) 0) := by
  have hmap :
      (upperRightBlock (antiDiagLocMat q n) m).minorSubmatrix (Fin.last m.1) 0 =
        (antiDiagLocMap q n).toRingHom.mapMatrix (antiDiagMinorFamily q n m) := by ext u v; rfl
  rw [hmap]
  exact Algebra.MatrixUniversalLocalization.isUnit_mapMatrix (R₀ := R₀)
    (antiDiagMinorFamily q n) m

/-- `(m + 1)`-st antidiagonal-principal quasideterminant in `AntiDiagLocREAlgebra q n`. -/
noncomputable def antiDiagQuasiDet (q : R₀ˣ) (n : ℕ) (m : Fin n) : AntiDiagLocREAlgebra q n :=
  (upperRightBlock (antiDiagLocMat q n) m).quasiDet (Fin.last m.1) 0

theorem antiDiagQuasiDet_def (q : R₀ˣ) (n : ℕ) (m : Fin n) :
    antiDiagQuasiDet q n m =
      (upperRightBlock (antiDiagLocMat q n) m).quasiDet (Fin.last m.1) 0 := by rfl

private theorem isUnit_entry_of_isUnit_fin_one {B : Type*} [Ring B]
    {M : Matrix (Fin 1) (Fin 1) B} (hM : IsUnit M) : IsUnit (M 0 0) := by
  rcases hM with ⟨u, rfl⟩
  refine ⟨⟨u.1 0 0, (↑u⁻¹ : Matrix (Fin 1) (Fin 1) B) 0 0, ?_, ?_⟩, rfl⟩
  · simpa [Matrix.mul_apply] using congrFun (congrFun u.val_inv 0) 0
  · simpa [Matrix.mul_apply] using congrFun (congrFun u.inv_val 0) 0

theorem isUnit_antiDiagLocMat_fin_two_ap (q : R₀ˣ) : IsUnit (antiDiagLocMat q 2 0 1) :=
  isUnit_entry_of_isUnit_fin_one (isUnit_antiDiagMinor q 2 1)

theorem isUnit_antiDiagLocMat_fin_three_cp (q : R₀ˣ) : IsUnit (antiDiagLocMat q 3 0 2) :=
  isUnit_entry_of_isUnit_fin_one (isUnit_antiDiagMinor q 3 1)

theorem isUnit_antiDiagLocMat_fin_three_minor20 (q : R₀ˣ) :
    IsUnit ((antiDiagLocMat q 3).minorSubmatrix 2 0) := by
  simpa using isUnit_antiDiagMinor q 3 2

/-- Universal mapping property of `AntiDiagLocREAlgebra q n` for reflection matrices over `B`. -/
noncomputable def liftAntiDiagLoc {B : Type*} [Ring B] [Algebra R₀ B] {q : R₀ˣ} {n : ℕ}
    (L : Matrix (Fin n) (Fin n) B) (hL : L.IsReflectionMatrix q)
    (hM : ∀ m : Fin n, IsUnit ((upperRightBlock L m).minorSubmatrix (Fin.last m.1) 0)) :
    AntiDiagLocREAlgebra q n →ₐ[R₀] B :=
  Algebra.MatrixUniversalLocalization.lift (antiDiagMinorFamily q n)
    (ReflectionEquation.REAlgebra.lift L hL) (fun m ↦ by
      have hmap :
          (ReflectionEquation.REAlgebra.lift L hL).toRingHom.mapMatrix
              (antiDiagMinorFamily q n m) =
            (upperRightBlock L m).minorSubmatrix (Fin.last m.1) 0 := by
        ext u v; simp [antiDiagMinorFamily_def, Matrix.minorSubmatrix_apply]
      rw [hmap]; exact hM m)

@[simp, grind =]
theorem liftAntiDiagLoc_antiDiagLocMap {B : Type*} [Ring B] [Algebra R₀ B] {q : R₀ˣ} {n : ℕ}
    (L : Matrix (Fin n) (Fin n) B) (hL : L.IsReflectionMatrix q)
    (hM : ∀ m : Fin n, IsUnit ((upperRightBlock L m).minorSubmatrix (Fin.last m.1) 0))
    (a : ReflectionEquation.REAlgebra q n) :
    liftAntiDiagLoc L hL hM (antiDiagLocMap q n a) =
      ReflectionEquation.REAlgebra.lift L hL a :=
  Algebra.MatrixUniversalLocalization.lift_ι (antiDiagMinorFamily q n)
    (ReflectionEquation.REAlgebra.lift L hL) _ a

theorem liftAntiDiagLoc_mapMatrix_antiDiagLocMat {B : Type*} [Ring B] [Algebra R₀ B]
    {q : R₀ˣ} {n : ℕ} (L : Matrix (Fin n) (Fin n) B) (hL : L.IsReflectionMatrix q)
    (hM : ∀ m : Fin n, IsUnit ((upperRightBlock L m).minorSubmatrix (Fin.last m.1) 0)) :
    (liftAntiDiagLoc L hL hM).toRingHom.mapMatrix (antiDiagLocMat q n) = L := by ext i j; simp

@[simp]
theorem liftAntiDiagLoc_map_antiDiagLocMat {B : Type*} [Ring B] [Algebra R₀ B]
    {q : R₀ˣ} {n : ℕ} (L : Matrix (Fin n) (Fin n) B) (hL : L.IsReflectionMatrix q)
    (hM : ∀ m : Fin n, IsUnit ((upperRightBlock L m).minorSubmatrix (Fin.last m.1) 0)) :
    (antiDiagLocMat q n).map (liftAntiDiagLoc L hL hM) = L := by ext i j; simp

theorem liftAntiDiagLoc_antiDiagQuasiDet {B : Type*} [Ring B] [Algebra R₀ B]
    {q : R₀ˣ} {n : ℕ} (L : Matrix (Fin n) (Fin n) B) (hL : L.IsReflectionMatrix q)
    (hM : ∀ m : Fin n, IsUnit ((upperRightBlock L m).minorSubmatrix (Fin.last m.1) 0))
    (m : Fin n) :
    liftAntiDiagLoc L hL hM (antiDiagQuasiDet q n m) =
      (upperRightBlock L m).quasiDet (Fin.last m.1) 0 := by
  rw [antiDiagQuasiDet_def]
  change (liftAntiDiagLoc L hL hM).toRingHom
      ((upperRightBlock (antiDiagLocMat q n) m).quasiDet (Fin.last m.1) 0) = _
  rw [Matrix.ringHom_map_quasiDet (liftAntiDiagLoc L hL hM).toRingHom
    (upperRightBlock (antiDiagLocMat q n) m) (Fin.last m.1) 0 (isUnit_antiDiagMinor q n m),
    mapMatrix_upperRightBlock, liftAntiDiagLoc_mapMatrix_antiDiagLocMat]

@[ext]
theorem antiDiagLocREAlgebra_algHom_ext {B : Type*} [Ring B] [Algebra R₀ B] {q : R₀ˣ} {n : ℕ}
    {f g : AntiDiagLocREAlgebra q n →ₐ[R₀] B}
    (h : ∀ i j : Fin n, f (antiDiagLocMat q n i j) = g (antiDiagLocMat q n i j)) : f = g := by
  apply Algebra.MatrixUniversalLocalization.algHom_ext
  intro a
  change (f.comp (antiDiagLocMap q n)) a = (g.comp (antiDiagLocMap q n)) a
  congr 1
  exact ReflectionEquation.REAlgebra.algHom_ext h

theorem mem_center_antiDiagLocMap {q : R₀ˣ} {n : ℕ} {z : ReflectionEquation.REAlgebra q n}
    (hz : z ∈ Subalgebra.center R₀ (ReflectionEquation.REAlgebra q n)) :
    antiDiagLocMap q n z ∈ Subalgebra.center R₀ (AntiDiagLocREAlgebra q n) :=
  Algebra.MatrixUniversalLocalization.mem_center_ι (antiDiagMinorFamily q n) hz

end LocalizedAlgebras

/-! ### 4. Flag Coordinates, Antidiagonal Quasideterminants, and Pyatov Formulas (§2.2) -/

section QuasideterminantsAndPyatov

section RingQuasidet

variable {A : Type*} [Ring A]

/-- Second-order lower-left flag quasideterminant of `L` on rows `(i, j)` and columns `(k, l)`. -/
noncomputable def flagDelta (L : Matrix (Fin 3) (Fin 3) A) (i j k l : Fin 3) : A :=
  (L.finTwoSubmatrix i j k l).quasiDet 1 0

theorem flagDelta_def (L : Matrix (Fin 3) (Fin 3) A) (i j k l : Fin 3) :
    flagDelta L i j k l = (L.finTwoSubmatrix i j k l).quasiDet 1 0 := by rfl

/-- Flag coordinate on rows `(0, 1)` and columns `(0, 2)`. -/
noncomputable def delta12_13 (L : Matrix (Fin 3) (Fin 3) A) : A := flagDelta L 0 1 0 2
theorem delta12_13_def (L : Matrix (Fin 3) (Fin 3) A) : delta12_13 L = flagDelta L 0 1 0 2 := by
  rfl

/-- Flag coordinate on rows `(0, 1)` and columns `(1, 2)`. -/
noncomputable def delta12_23 (L : Matrix (Fin 3) (Fin 3) A) : A := flagDelta L 0 1 1 2
theorem delta12_23_def (L : Matrix (Fin 3) (Fin 3) A) : delta12_23 L = flagDelta L 0 1 1 2 := by
  rfl

/-- Flag coordinate on rows `(1, 2)` and columns `(0, 2)`. -/
noncomputable def delta23_13 (L : Matrix (Fin 3) (Fin 3) A) : A := flagDelta L 1 2 0 2
theorem delta23_13_def (L : Matrix (Fin 3) (Fin 3) A) : delta23_13 L = flagDelta L 1 2 0 2 := by
  rfl

/-- Flag coordinate on rows `(1, 2)` and columns `(1, 2)`. -/
noncomputable def delta23_23 (L : Matrix (Fin 3) (Fin 3) A) : A := flagDelta L 1 2 1 2
theorem delta23_23_def (L : Matrix (Fin 3) (Fin 3) A) : delta23_23 L = flagDelta L 1 2 1 2 := by
  rfl

/-- First antidiagonal-principal quasideterminant `I₁` of a `3 × 3` matrix `L`. -/
noncomputable def quasiI1 (L : Matrix (Fin 3) (Fin 3) A) : A := (upperRightBlock L 0).quasiDet 0 0
theorem quasiI1_def (L : Matrix (Fin 3) (Fin 3) A) :
    quasiI1 L = (upperRightBlock L 0).quasiDet 0 0 := by rfl

@[simp, grind =]
theorem quasiI1_eq (L : Matrix (Fin 3) (Fin 3) A) : quasiI1 L = L 0 2 := by
  rw [quasiI1_def, Matrix.quasiDet_fin_one, upperRightBlock_apply]; rfl

/-- Second antidiagonal-principal quasideterminant `I₂` of a `3 × 3` matrix `L`. -/
noncomputable def quasiI2 (L : Matrix (Fin 3) (Fin 3) A) : A := (upperRightBlock L 1).quasiDet 1 0
theorem quasiI2_def (L : Matrix (Fin 3) (Fin 3) A) :
    quasiI2 L = (upperRightBlock L 1).quasiDet 1 0 := by rfl

theorem quasiI2_eq_delta12_23 (L : Matrix (Fin 3) (Fin 3) A) : quasiI2 L = delta12_23 L := by
  rw [quasiI2_def, upperRightBlock_fin_three_one, delta12_23_def, flagDelta_def]

/-- Third antidiagonal-principal quasideterminant `I₃` of a `3 × 3` matrix `L`. -/
noncomputable def quasiI3 (L : Matrix (Fin 3) (Fin 3) A) : A := L.quasiDet 2 0
theorem quasiI3_def (L : Matrix (Fin 3) (Fin 3) A) : quasiI3 L = L.quasiDet 2 0 := by rfl

theorem quasiI3_eq_upperRightBlock (L : Matrix (Fin 3) (Fin 3) A) :
    quasiI3 L = (upperRightBlock L 2).quasiDet 2 0 := by
  rw [quasiI3_def, upperRightBlock_fin_three_two]

/-- Ordered product `Y = I₃ I₂ I₁` of the antidiagonal-principal quasideterminants of `L`. -/
noncomputable def prodY (L : Matrix (Fin 3) (Fin 3) A) : A := quasiI3 L * quasiI2 L * quasiI1 L
theorem prodY_def (L : Matrix (Fin 3) (Fin 3) A) :
    prodY L = quasiI3 L * quasiI2 L * quasiI1 L := by rfl

theorem ringHom_map_quasiI2 {B : Type*} [Ring B] (f : A →+* B)
    (L : Matrix (Fin 3) (Fin 3) A) (hcp : IsUnit (L 0 2)) :
    f (quasiI2 L) = quasiI2 (f.mapMatrix L) := by
  rcases hcp with ⟨u, hu⟩
  have hminor : IsUnit ((upperRightBlock L 1).minorSubmatrix 1 0) := by
    refine ⟨⟨(upperRightBlock L 1).minorSubmatrix 1 0, Matrix.of fun _ _ ↦ ↑u⁻¹, ?_, ?_⟩, rfl⟩
    · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, ← hu]
    · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, ← hu]
  rw [quasiI2_def, quasiI2_def, Matrix.ringHom_map_quasiDet f (upperRightBlock L 1) 1 0 hminor,
    mapMatrix_upperRightBlock]

theorem ringHom_map_quasiI3 {B : Type*} [Ring B] (f : A →+* B)
    (L : Matrix (Fin 3) (Fin 3) A) (hminor : IsUnit (L.minorSubmatrix 2 0)) :
    f (quasiI3 L) = quasiI3 (f.mapMatrix L) := by
  rw [quasiI3_def, quasiI3_def, Matrix.ringHom_map_quasiDet f L 2 0 hminor]

end RingQuasidet

section LocAndPyatov

variable {R₀ : Type*} [CommRing R₀]

theorem todaI11_eq_neg_quasiI2 (L : Matrix (Fin 3) (Fin 3) R₀) (h : IsUnit (L 0 2)) :
    todaI11 L = -quasiI2 L := by
  rw [todaI11_eq_neg_quasiDet L h, quasiI2_eq_delta12_23, delta12_23_def, flagDelta_def]

theorem antiDiagQuasiDet_fin_three_zero (q : R₀ˣ) :
    antiDiagQuasiDet q 3 0 = quasiI1 (antiDiagLocMat q 3) := by rfl

theorem antiDiagQuasiDet_fin_three_one (q : R₀ˣ) :
    antiDiagQuasiDet q 3 1 = quasiI2 (antiDiagLocMat q 3) := by rfl

theorem antiDiagQuasiDet_fin_three_two (q : R₀ˣ) :
    antiDiagQuasiDet q 3 2 = quasiI3 (antiDiagLocMat q 3) :=
  (quasiI3_eq_upperRightBlock (antiDiagLocMat q 3)).symm

/-- Localized flag coordinate on rows `(0, 1)` and columns `(0, 2)` in `LocREAlgebra3 q`. -/
noncomputable def locDelta12_13 (q : R₀ˣ) : LocREAlgebra3 q := delta12_13 (locMat3 q)
theorem locDelta12_13_def (q : R₀ˣ) : locDelta12_13 q = delta12_13 (locMat3 q) := by rfl

/-- Localized flag coordinate on rows `(0, 1)` and columns `(1, 2)` in `LocREAlgebra3 q`. -/
noncomputable def locDelta12_23 (q : R₀ˣ) : LocREAlgebra3 q := delta12_23 (locMat3 q)
theorem locDelta12_23_def (q : R₀ˣ) : locDelta12_23 q = delta12_23 (locMat3 q) := by rfl

/-- Localized flag coordinate on rows `(1, 2)` and columns `(0, 2)` in `LocREAlgebra3 q`. -/
noncomputable def locDelta23_13 (q : R₀ˣ) : LocREAlgebra3 q := delta23_13 (locMat3 q)
theorem locDelta23_13_def (q : R₀ˣ) : locDelta23_13 q = delta23_13 (locMat3 q) := by rfl

/-- Localized flag coordinate on rows `(1, 2)` and columns `(1, 2)` in `LocREAlgebra3 q`. -/
noncomputable def locDelta23_23 (q : R₀ˣ) : LocREAlgebra3 q := delta23_23 (locMat3 q)
theorem locDelta23_23_def (q : R₀ˣ) : locDelta23_23 q = delta23_23 (locMat3 q) := by rfl

/-- First antidiagonal-principal quasideterminant `I₁` in `LocREAlgebra3 q`. -/
noncomputable def locI1 (q : R₀ˣ) : LocREAlgebra3 q := quasiI1 (locMat3 q)
theorem locI1_def (q : R₀ˣ) : locI1 q = quasiI1 (locMat3 q) := by rfl
theorem locI1_eq_locGen3 (q : R₀ˣ) : locI1 q = locGen3 q 0 2 := by simp [locI1_def]

/-- Second antidiagonal-principal quasideterminant `I₂` in `LocREAlgebra3 q`. -/
noncomputable def locI2 (q : R₀ˣ) : LocREAlgebra3 q := quasiI2 (locMat3 q)
theorem locI2_def (q : R₀ˣ) : locI2 q = quasiI2 (locMat3 q) := by rfl
theorem locI2_eq_locDelta12_23 (q : R₀ˣ) : locI2 q = locDelta12_23 q :=
  quasiI2_eq_delta12_23 (locMat3 q)

/-- Third antidiagonal-principal quasideterminant `I₃` in `LocREAlgebra3 q`. -/
noncomputable def locI3 (q : R₀ˣ) : LocREAlgebra3 q := quasiI3 (locMat3 q)
theorem locI3_def (q : R₀ˣ) : locI3 q = quasiI3 (locMat3 q) := by rfl

/-- Product `Y = I₃ I₂ I₁` in `LocREAlgebra3 q`. -/
noncomputable def locY (q : R₀ˣ) : LocREAlgebra3 q := prodY (locMat3 q)
theorem locY_def (q : R₀ˣ) : locY q = prodY (locMat3 q) := by rfl
theorem locY_eq (q : R₀ˣ) : locY q = locI3 q * locI2 q * locI1 q := by rfl

/-- Pyatov's quadratic combination `-a⁺ a⁻ + l₁ (l₂ - λ q⁻¹ l₁)` for a `3 × 3` matrix `L`. -/
def pyatovE2 {A : Type*} [Ring A] [Algebra R₀ A] (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A) : A :=
  -(L 0 1 * L 1 0) + L 0 0 * (L 1 1 - (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀)) • L 0 0)

theorem pyatovE2_def {A : Type*} [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A) :
    pyatovE2 q L =
      -(L 0 1 * L 1 0) + L 0 0 * (L 1 1 - (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀)) • L 0 0) := by rfl

/-- Pyatov's cubic quantum-determinant combination for a `3 × 3` matrix `L`. -/
def pyatovE3 {A : Type*} [Ring A] [Algebra R₀ A] (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A) : A :=
  L 0 2 * L 2 1 * L 1 0 +
    ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 0 1 * L 1 2 * L 2 0) +
    (L 2 2 - (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀)) • (L 1 1 + ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • L 0 0)) *
      pyatovE2 q L -
    L 0 0 * L 1 2 * L 2 1 -
    ((q⁻¹ : R₀ˣ) : R₀) ^ 2 •
      ((L 1 1 - (heckeLam q * ((q : R₀) + ((q⁻¹ : R₀ˣ) : R₀))) • L 0 0) * L 0 2 * L 2 0)

theorem pyatovE3_def {A : Type*} [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A) :
    pyatovE3 q L =
      L 0 2 * L 2 1 * L 1 0 +
        ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 0 1 * L 1 2 * L 2 0) +
        (L 2 2 -
          (heckeLam q * ((q⁻¹ : R₀ˣ) : R₀)) • (L 1 1 + ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • L 0 0)) *
          pyatovE2 q L -
        L 0 0 * L 1 2 * L 2 1 -
        ((q⁻¹ : R₀ˣ) : R₀) ^ 2 •
          ((L 1 1 - (heckeLam q * ((q : R₀) + ((q⁻¹ : R₀ˣ) : R₀))) • L 0 0) * L 0 2 * L 2 0) := by
  rfl

theorem algHom_map_pyatovE2 {A B : Type*} [Ring A] [Algebra R₀ A] [Ring B] [Algebra R₀ B]
    (f : A →ₐ[R₀] B) (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A) :
    f (pyatovE2 q L) = pyatovE2 q (f.toRingHom.mapMatrix L) := by simp [pyatovE2_def]

theorem algHom_map_pyatovE3 {A B : Type*} [Ring A] [Algebra R₀ A] [Ring B] [Algebra R₀ B]
    (f : A →ₐ[R₀] B) (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A) :
    f (pyatovE3 q L) = pyatovE3 q (f.toRingHom.mapMatrix L) := by
  simp [pyatovE3_def, algHom_map_pyatovE2]

end LocAndPyatov

end QuasideterminantsAndPyatov

end Papers.arxiv_2406_07434

end
