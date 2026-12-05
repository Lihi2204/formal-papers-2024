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
public import PaperLib.Algebra.QuantumGroup.ReflectionEquation.QuantumDeterminant
public import PaperLib.LinearAlgebra.NoncommMatrix.Quasideterminant
public import Papers.arxiv_2406_07434.Defs
import PaperLib.Algebra.QuantumGroup.ReflectionEquation.PyatovPBW
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Flag Quasideterminant Identities and Centrality of `Y` (§2.2)

This module formalizes every claim, display formula, and intermediate proof step of §2.2
(`main.tex:271–350`) of Dmitry V. Talalaev, *"RE-algebras,
quasi-determinants and the full Toda system"*, `arXiv:2406.07434v1`:

1. **Flag Coordinates & Unipotent Left-Multiplication Invariance (`main.tex:272–290`)**:
   Explicit formulas for `delta12_13`, `delta12_23` (`quasiI2`), `delta23_13`, `delta23_23`, and
   `quasiI3`, together with invariance of `quasiI1`, `quasiI2`, `delta12_13`, and `quasiI3` under
   left multiplication by any `3 × 3` lower-triangular unipotent matrix.
2. **Lemma 2.1 (`\label{commI1I2}`, `main.tex:293–298`)**: Commutativity `[I₁, I₂] = 0` for any
   `3 × 3` reflection matrix with invertible `c⁺`, and specializations to `LocREAlgebra3 q` and
   `AntiDiagLocREAlgebra q 3`.
3. **Lemma 2.2 (`main.tex:300–304`)**: Dodgson condensation for `I₃` (`quasiI3_eq_dodgson` and its
   `b⁺⁻¹`-free upper-right variant `quasiI3_eq_dodgson_upperRight`), specialized to both
   `LocREAlgebra3 q` and `AntiDiagLocREAlgebra q 3`.
4. **Lemma 2.3 (`\label{Lem12131223}`, `main.tex:306–323`)**: Full proof chain of
   `[Δ¹²₂₃, Δ¹²₁₃] = 0` via the `(c⁺)⁻¹`-factoring identity (`main.tex:316`) and the
   fraction-free polynomial identity (`main.tex:320`).
5. **Display Equations (`main.tex:325–333`) & Lemma 2.4 (`\label{center}`, `main.tex:334–349`)**:
   Right-division formula for `I₃`, expanded product `Y = I₃ I₂ I₁`, fraction elimination both
   with and without `(b⁺)⁻¹`, identification `pyatovE3 = gpsElement3 = quantumDet`,
   `Y = -q² e₃^{(3)}`, and centrality of `Y` in `REAlg3 q`, `LocREAlgebra3 q`, and
   `AntiDiagLocREAlgebra q 3`.

All declarations in this module depend only on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2406_07434

/-! ### 1. Flag Coordinates and Unipotent Left-Multiplication Invariance -/

section FlagCoordinates

variable {A : Type*} [Ring A]

/-- Explicit `2 × 2` formula for `flagDelta L i j k l` when `L i l` has two-sided inverse `v`. -/
theorem flagDelta_eq (L : Matrix (Fin 3) (Fin 3) A) (i j k l : Fin 3) {v : A}
    (hv₁ : L i l * v = 1) (hv₂ : v * L i l = 1) :
    flagDelta L i j k l = L j k - L j l * v * L i k := by
  rw [flagDelta_def]
  exact Matrix.quasiDet_fin_two_lowerLeft (L.finTwoSubmatrix i j k l) hv₁ hv₂

/-- Explicit formula `Δ¹²₁₃ = a⁻ - b⁺ (c⁺)⁻¹ l₁` (`main.tex:274`). -/
theorem delta12_13_eq (L : Matrix (Fin 3) (Fin 3) A) {cInv : A}
    (hc₁ : L 0 2 * cInv = 1) (hc₂ : cInv * L 0 2 = 1) :
    delta12_13 L = L 1 0 - L 1 2 * cInv * L 0 0 := by
  rw [delta12_13_def]
  exact flagDelta_eq L 0 1 0 2 hc₁ hc₂

/-- Explicit formula `Δ¹²₂₃ = l₂ - b⁺ (c⁺)⁻¹ a⁺`. -/
theorem delta12_23_eq (L : Matrix (Fin 3) (Fin 3) A) {cInv : A}
    (hc₁ : L 0 2 * cInv = 1) (hc₂ : cInv * L 0 2 = 1) :
    delta12_23 L = L 1 1 - L 1 2 * cInv * L 0 1 := by
  rw [delta12_23_def]
  exact flagDelta_eq L 0 1 1 2 hc₁ hc₂

/-- Explicit formula `I₂ = l₂ - b⁺ (c⁺)⁻¹ a⁺` (`main.tex:280`). -/
theorem quasiI2_eq (L : Matrix (Fin 3) (Fin 3) A) {cInv : A}
    (hc₁ : L 0 2 * cInv = 1) (hc₂ : cInv * L 0 2 = 1) :
    quasiI2 L = L 1 1 - L 1 2 * cInv * L 0 1 := by
  rw [quasiI2_eq_delta12_23]
  exact delta12_23_eq L hc₁ hc₂

/-- Explicit formula `Δ²³₁₃ = c⁻ - l₃ (b⁺)⁻¹ a⁻`. -/
theorem delta23_13_eq (L : Matrix (Fin 3) (Fin 3) A) {bInv : A}
    (hb₁ : L 1 2 * bInv = 1) (hb₂ : bInv * L 1 2 = 1) :
    delta23_13 L = L 2 0 - L 2 2 * bInv * L 1 0 := by
  rw [delta23_13_def]
  exact flagDelta_eq L 1 2 0 2 hb₁ hb₂

/-- Explicit formula `Δ²³₂₃ = b⁻ - l₃ (b⁺)⁻¹ l₂`. -/
theorem delta23_23_eq (L : Matrix (Fin 3) (Fin 3) A) {bInv : A}
    (hb₁ : L 1 2 * bInv = 1) (hb₂ : bInv * L 1 2 = 1) :
    delta23_23 L = L 2 1 - L 2 2 * bInv * L 1 1 := by
  rw [delta23_23_def]
  exact flagDelta_eq L 1 2 1 2 hb₁ hb₂

/-- Explicit block-inverse formula for `I₃` (`main.tex:281–290`) given a two-sided inverse `B` of
`L.minorSubmatrix 2 0`. -/
theorem quasiI3_eq (L : Matrix (Fin 3) (Fin 3) A) (B : Matrix (Fin 2) (Fin 2) A)
    (hB₁ : L.minorSubmatrix 2 0 * B = 1) (hB₂ : B * L.minorSubmatrix 2 0 = 1) :
    quasiI3 L =
      L 2 0 -
        (fun j : Fin 2 ↦ if j = 0 then L 2 1 else L 2 2) ⬝ᵥ
          (B.mulVec (fun i : Fin 2 ↦ if i = 0 then L 0 0 else L 1 0)) := by
  rw [quasiI3_def, Matrix.quasiDet_eq_of_mul_eq_one L 2 0 B hB₁ hB₂]
  have hrow : L.deletedRow 2 0 = fun j : Fin 2 ↦ if j = 0 then L 2 1 else L 2 2 := by
    ext j; fin_cases j <;> rfl
  have hcol : L.deletedCol 2 0 = fun i : Fin 2 ↦ if i = 0 then L 0 0 else L 1 0 := by
    ext i; fin_cases i <;> rfl
  rw [hrow, hcol]

/-- Invariance of `I₁` under left multiplication by a lower-triangular unipotent matrix
(`main.tex:276`). -/
theorem quasiI1_lowerTriangularUnipotent_mul (U L : Matrix (Fin 3) (Fin 3) A)
    (hU : U.IsLowerTriangularUnipotent) :
    quasiI1 (U * L) = quasiI1 L := by
  have hblk :=
    (Matrix.upperRightSubmatrix_lowerTriangularUnipotent_mul (n := 1) (k := 2) U hU L).2
  have h02 :
      ((U * L).submatrix (Fin.castAdd 2 : Fin 1 → Fin 3) (Fin.natAdd 1 : Fin 2 → Fin 3)) 0 1 =
        (U * L) 0 2 := rfl
  have hU00 : (U.submatrix (Fin.castAdd 2 : Fin 1 → Fin 3) (Fin.castAdd 2 : Fin 1 → Fin 3)) 0 0 =
      1 := by
    simpa using (Matrix.isLowerTriangularUnipotent_def U).mp hU |>.2 0
  have hmul :
      ((U.submatrix (Fin.castAdd 2 : Fin 1 → Fin 3) (Fin.castAdd 2 : Fin 1 → Fin 3)) *
        (L.submatrix (Fin.castAdd 2 : Fin 1 → Fin 3) (Fin.natAdd 1 : Fin 2 → Fin 3))) 0 1 =
        L 0 2 := by
    rw [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hU00,
      one_mul]
    rfl
  rw [quasiI1_eq, quasiI1_eq, ← h02, hblk, hmul]

/-- Invariance of any row-`(0, 1)` flag coordinate `flagDelta L 0 1 k l` under left multiplication
by a lower-triangular unipotent matrix `U` (`main.tex:276`). -/
theorem flagDelta_zero_one_lowerTriangularUnipotent_mul (U L : Matrix (Fin 3) (Fin 3) A)
    (hU : U.IsLowerTriangularUnipotent) (k l : Fin 3) (hl : IsUnit (L 0 l)) :
    flagDelta (U * L) 0 1 k l = flagDelta L 0 1 k l := by
  let U₂ : Matrix (Fin 2) (Fin 2) A := U.submatrix (Fin.castAdd 1) (Fin.castAdd 1)
  have hU₂ : U₂.IsLowerTriangularUnipotent :=
    (Matrix.upperRightSubmatrix_lowerTriangularUnipotent_mul (n := 2) (k := 1) U hU L).1
  have hU_raw := (Matrix.isLowerTriangularUnipotent_def U).mp hU
  have hU02 : U 0 2 = 0 := hU_raw.1 0 2 (by decide)
  have hU12 : U 1 2 = 0 := hU_raw.1 1 2 (by decide)
  have hsub : (U * L).finTwoSubmatrix 0 1 k l = U₂ * L.finTwoSubmatrix 0 1 k l := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U₂, Matrix.mul_apply, Fin.sum_univ_three, hU02, hU12]
  rcases hl with ⟨u, hu⟩
  have hminor : IsUnit ((L.finTwoSubmatrix 0 1 k l).minorSubmatrix (Fin.last 1) 0) := by
    refine ⟨⟨(L.finTwoSubmatrix 0 1 k l).minorSubmatrix (Fin.last 1) 0,
      Matrix.of fun _ _ ↦ ↑u⁻¹, ?_, ?_⟩, rfl⟩
    · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, ← hu]
    · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, ← hu]
  rw [flagDelta_def, flagDelta_def, hsub]
  exact (Matrix.quasiDet_lowerTriangularUnipotent_mul U₂ hU₂
    (L.finTwoSubmatrix 0 1 k l) hminor).2

/-- Invariance of `I₂` under left multiplication by a lower-triangular unipotent matrix
(`main.tex:276`). -/
theorem quasiI2_lowerTriangularUnipotent_mul (U L : Matrix (Fin 3) (Fin 3) A)
    (hU : U.IsLowerTriangularUnipotent) (hcp : IsUnit (L 0 2)) :
    quasiI2 (U * L) = quasiI2 L := by
  rw [quasiI2_eq_delta12_23, quasiI2_eq_delta12_23, delta12_23_def, delta12_23_def]
  exact flagDelta_zero_one_lowerTriangularUnipotent_mul U L hU 1 2 hcp

/-- Invariance of `Δ¹²₁₃` under left multiplication by a lower-triangular unipotent matrix
(`main.tex:276`). -/
theorem delta12_13_lowerTriangularUnipotent_mul (U L : Matrix (Fin 3) (Fin 3) A)
    (hU : U.IsLowerTriangularUnipotent) (hcp : IsUnit (L 0 2)) :
    delta12_13 (U * L) = delta12_13 L := by
  rw [delta12_13_def, delta12_13_def]
  exact flagDelta_zero_one_lowerTriangularUnipotent_mul U L hU 0 2 hcp

/-- Invariance of `I₃` under left multiplication by a lower-triangular unipotent matrix
(`main.tex:276`). -/
theorem quasiI3_lowerTriangularUnipotent_mul (U L : Matrix (Fin 3) (Fin 3) A)
    (hU : U.IsLowerTriangularUnipotent) (hminor : IsUnit (L.minorSubmatrix 2 0)) :
    quasiI3 (U * L) = quasiI3 L := by
  rw [quasiI3_def, quasiI3_def]
  exact (Matrix.quasiDet_lowerTriangularUnipotent_mul U hU L hminor).2

end FlagCoordinates

section LocFlagCoordinates

variable {R₀ : Type*} [CommRing R₀]

private theorem locMat3_mul_cp3Inv (q : R₀ˣ) : locMat3 q 0 2 * cp3Inv q = 1 := by simp
private theorem cp3Inv_mul_locMat3 (q : R₀ˣ) : cp3Inv q * locMat3 q 0 2 = 1 := by simp
private theorem locMat3_mul_bp3Inv (q : R₀ˣ) : locMat3 q 1 2 * bp3Inv q = 1 := by simp
private theorem bp3Inv_mul_locMat3 (q : R₀ˣ) : bp3Inv q * locMat3 q 1 2 = 1 := by simp

theorem locDelta12_13_eq (q : R₀ˣ) :
    locDelta12_13 q = locGen3 q 1 0 - locGen3 q 1 2 * cp3Inv q * locGen3 q 0 0 := by
  rw [locDelta12_13_def]
  simpa only [locMat3_apply] using
    delta12_13_eq (locMat3 q) (locMat3_mul_cp3Inv q) (cp3Inv_mul_locMat3 q)

theorem locDelta12_23_eq (q : R₀ˣ) :
    locDelta12_23 q = locGen3 q 1 1 - locGen3 q 1 2 * cp3Inv q * locGen3 q 0 1 := by
  rw [locDelta12_23_def]
  simpa only [locMat3_apply] using
    delta12_23_eq (locMat3 q) (locMat3_mul_cp3Inv q) (cp3Inv_mul_locMat3 q)

theorem locI2_eq (q : R₀ˣ) :
    locI2 q = locGen3 q 1 1 - locGen3 q 1 2 * cp3Inv q * locGen3 q 0 1 := by
  rw [locI2_eq_locDelta12_23]
  exact locDelta12_23_eq q

theorem locDelta23_13_eq (q : R₀ˣ) :
    locDelta23_13 q = locGen3 q 2 0 - locGen3 q 2 2 * bp3Inv q * locGen3 q 1 0 := by
  rw [locDelta23_13_def]
  simpa only [locMat3_apply] using
    delta23_13_eq (locMat3 q) (locMat3_mul_bp3Inv q) (bp3Inv_mul_locMat3 q)

theorem locDelta23_23_eq (q : R₀ˣ) :
    locDelta23_23 q = locGen3 q 2 1 - locGen3 q 2 2 * bp3Inv q * locGen3 q 1 1 := by
  rw [locDelta23_23_def]
  simpa only [locMat3_apply] using
    delta23_23_eq (locMat3 q) (locMat3_mul_bp3Inv q) (bp3Inv_mul_locMat3 q)

end LocFlagCoordinates

/-! ### 2. PBW Straightening Helpers & Lemma 2.1 (`[I₁, I₂] = 0`) -/

section PBWHelpers

open ReflectionEquation

private theorem vars3_0 {A : Type*} (L : Matrix (Fin 3) (Fin 3) A) :
    vars3 L 0 = L 0 0 := vars3_idx3 L 0 0
private theorem vars3_1 {A : Type*} (L : Matrix (Fin 3) (Fin 3) A) :
    vars3 L 1 = L 1 1 := vars3_idx3 L 1 1
private theorem vars3_2 {A : Type*} (L : Matrix (Fin 3) (Fin 3) A) :
    vars3 L 2 = L 2 2 := vars3_idx3 L 2 2
private theorem vars3_3 {A : Type*} (L : Matrix (Fin 3) (Fin 3) A) :
    vars3 L 3 = L 0 1 := vars3_idx3 L 0 1
private theorem vars3_4 {A : Type*} (L : Matrix (Fin 3) (Fin 3) A) :
    vars3 L 4 = L 1 2 := vars3_idx3 L 1 2
private theorem vars3_5 {A : Type*} (L : Matrix (Fin 3) (Fin 3) A) :
    vars3 L 5 = L 0 2 := vars3_idx3 L 0 2
private theorem vars3_6 {A : Type*} (L : Matrix (Fin 3) (Fin 3) A) :
    vars3 L 6 = L 1 0 := vars3_idx3 L 1 0
private theorem vars3_7 {A : Type*} (L : Matrix (Fin 3) (Fin 3) A) :
    vars3 L 7 = L 2 1 := vars3_idx3 L 2 1
private theorem vars3_8 {A : Type*} (L : Matrix (Fin 3) (Fin 3) A) :
    vars3 L 8 = L 2 0 := vars3_idx3 L 2 0

private theorem pbw3_cp_l1 {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    {q : R₀ˣ} {L : Matrix (Fin 3) (Fin 3) A} (hL : L.IsReflectionMatrix q) :
    L 0 2 * L 0 0 = (q : R₀) ^ 2 • (L 0 0 * L 0 2) :=
  ((Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL).2.2.2.1.1

private theorem pbw3_cp_ap {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    {q : R₀ˣ} {L : Matrix (Fin 3) (Fin 3) A} (hL : L.IsReflectionMatrix q) :
    L 0 2 * L 0 1 = (q : R₀) • (L 0 1 * L 0 2) :=
  ((Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL).2.2.2.1.2.2.2.1

private theorem pbw3_cp_bp {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    {q : R₀ˣ} {L : Matrix (Fin 3) (Fin 3) A} (hL : L.IsReflectionMatrix q) :
    L 0 2 * L 1 2 = (q : R₀) • (L 1 2 * L 0 2) :=
  ((Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL).2.2.2.1.2.2.2.2

private theorem bp_mul_cpInv {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    {q : R₀ˣ} {L : Matrix (Fin 3) (Fin 3) A} (hL : L.IsReflectionMatrix q)
    {cInv : A} (hc₁ : L 0 2 * cInv = 1) (hc₂ : cInv * L 0 2 = 1) :
    L 1 2 * cInv = (q : R₀) • (cInv * L 1 2) := by
  calc L 1 2 * cInv
      = (cInv * L 0 2) * L 1 2 * cInv := by rw [hc₂, one_mul]
    _ = cInv * (L 0 2 * L 1 2) * cInv := by simp only [mul_assoc]
    _ = cInv * ((q : R₀) • (L 1 2 * L 0 2)) * cInv := by rw [pbw3_cp_bp hL]
    _ = (q : R₀) • (cInv * L 1 2 * (L 0 2 * cInv)) := by
        simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
    _ = (q : R₀) • (cInv * L 1 2) := by rw [hc₁, mul_one]

private theorem cpInv_mul_ap {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    {q : R₀ˣ} {L : Matrix (Fin 3) (Fin 3) A} (hL : L.IsReflectionMatrix q)
    {cInv : A} (hc₁ : L 0 2 * cInv = 1) (hc₂ : cInv * L 0 2 = 1) :
    cInv * L 0 1 = ((q⁻¹ : R₀ˣ) : R₀) • (L 0 1 * cInv) := by
  have h : L 0 1 * cInv = (q : R₀) • (cInv * L 0 1) := by
    calc L 0 1 * cInv
        = (cInv * L 0 2) * L 0 1 * cInv := by rw [hc₂, one_mul]
      _ = cInv * (L 0 2 * L 0 1) * cInv := by simp only [mul_assoc]
      _ = cInv * ((q : R₀) • (L 0 1 * L 0 2)) * cInv := by rw [pbw3_cp_ap hL]
      _ = (q : R₀) • (cInv * L 0 1 * (L 0 2 * cInv)) := by
          simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = (q : R₀) • (cInv * L 0 1) := by rw [hc₁, mul_one]
  rw [h, smul_smul, Units.inv_mul, one_smul]

private theorem cpInv_mul_l1 {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    {q : R₀ˣ} {L : Matrix (Fin 3) (Fin 3) A} (hL : L.IsReflectionMatrix q)
    {cInv : A} (hc₁ : L 0 2 * cInv = 1) (hc₂ : cInv * L 0 2 = 1) :
    cInv * L 0 0 = ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 0 0 * cInv) := by
  have h : L 0 0 * cInv = (q : R₀) ^ 2 • (cInv * L 0 0) := by
    calc L 0 0 * cInv
        = (cInv * L 0 2) * L 0 0 * cInv := by rw [hc₂, one_mul]
      _ = cInv * (L 0 2 * L 0 0) * cInv := by simp only [mul_assoc]
      _ = cInv * ((q : R₀) ^ 2 • (L 0 0 * L 0 2)) * cInv := by rw [pbw3_cp_l1 hL]
      _ = (q : R₀) ^ 2 • (cInv * L 0 0 * (L 0 2 * cInv)) := by
          simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = (q : R₀) ^ 2 • (cInv * L 0 0) := by rw [hc₁, mul_one]
  have hq : ((q⁻¹ : R₀ˣ) : R₀) ^ 2 * (q : R₀) ^ 2 = 1 := by
    calc ((q⁻¹ : R₀ˣ) : R₀) ^ 2 * (q : R₀) ^ 2 = (((q⁻¹ : R₀ˣ) : R₀) * (q : R₀)) ^ 2 := by ring
      _ = 1 := by rw [Units.inv_mul, one_pow]
  rw [h, smul_smul, hq, one_smul]

open LPoly NCPoly in
private def schur2Poly9 : NCPoly9 :=
  subPoly (term2 one 5 1) (term2 (qPow 1) 4 3)

private theorem eval_schur2Poly9 {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A) :
    NCPoly.eval q (vars3 L) schur2Poly9 =
      L 0 2 * L 1 1 - (q : R₀) • (L 1 2 * L 0 1) := by
  simp [schur2Poly9, vars3_5, vars3_1, vars3_4, vars3_3]

end PBWHelpers

section Lemma21

variable {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]

/-- In any `3 × 3` reflection matrix `L`, `c⁺ = L 0 2` commutes with the `2 × 2` Schur minor
`c⁺ l₂ - q b⁺ a⁺`. -/
theorem commute_cp_schur2 (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A)
    (hL : L.IsReflectionMatrix q) :
    Commute (L 0 2) (L 0 2 * L 1 1 - (q : R₀) • (L 1 2 * L 0 1)) := by
  have hrules := ReflectionEquation.pbw3_rules_of_isPyatovPBW3 q L
    ((Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL)
  have hnorm : ReflectionEquation.NCPoly9.normPoly 3
      (ReflectionEquation.NCPoly9.subPoly
        (ReflectionEquation.NCPoly9.mulPoly (ReflectionEquation.NCPoly.var 5) schur2Poly9)
        (ReflectionEquation.NCPoly9.mulPoly schur2Poly9 (ReflectionEquation.NCPoly.var 5))) =
      [] := by decide
  have h := ReflectionEquation.NCPoly9.eval_eq_zero_of_normPoly q
    (ReflectionEquation.vars3 L) hrules 3 _ hnorm
  simp only [ReflectionEquation.NCPoly9.subPoly_def, ReflectionEquation.NCPoly9.mulPoly_def,
    ReflectionEquation.NCPoly9.eval_def, ReflectionEquation.NCPoly.eval_subPoly,
    ReflectionEquation.NCPoly.eval_mulPoly, ReflectionEquation.NCPoly.eval_var,
    eval_schur2Poly9, sub_eq_zero] at h
  rw [commute_iff_eq]
  simpa [vars3_5] using h

/-- Left-factored form `I₂ = (c⁺)⁻¹ (c⁺ l₂ - q b⁺ a⁺)` for a `3 × 3` reflection matrix. -/
theorem quasiI2_eq_cpInv_mul_schur2 (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A)
    (hL : L.IsReflectionMatrix q) {cInv : A}
    (hc₁ : L 0 2 * cInv = 1) (hc₂ : cInv * L 0 2 = 1) :
    quasiI2 L = cInv * (L 0 2 * L 1 1 - (q : R₀) • (L 1 2 * L 0 1)) := by
  rw [quasiI2_eq L hc₁ hc₂, bp_mul_cpInv hL hc₁ hc₂]
  calc L 1 1 - (q : R₀) • (cInv * L 1 2) * L 0 1
      = (cInv * L 0 2) * L 1 1 - (q : R₀) • (cInv * (L 1 2 * L 0 1)) := by
        rw [hc₂, one_mul, smul_mul_assoc, mul_assoc]
    _ = cInv * (L 0 2 * L 1 1 - (q : R₀) • (L 1 2 * L 0 1)) := by
        rw [mul_sub, mul_smul_comm, mul_assoc]

/-- **Lemma 2.1** (`\label{commI1I2}`, `main.tex:293–298`): for any `3 × 3` reflection matrix `L`
with invertible `c⁺ = L 0 2`, `I₁` and `I₂` commute (`[I₁, I₂] = 0`). -/
theorem commute_quasiI1_quasiI2 (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A)
    (hL : L.IsReflectionMatrix q) (hcp : IsUnit (L 0 2)) :
    Commute (quasiI1 L) (quasiI2 L) := by
  let cInv := Ring.inverse (L 0 2)
  have hc₁ : L 0 2 * cInv = 1 := Ring.mul_inverse_cancel (L 0 2) hcp
  have hc₂ : cInv * L 0 2 = 1 := Ring.inverse_mul_cancel (L 0 2) hcp
  have hcomm_c : Commute (L 0 2) cInv := hc₁.trans hc₂.symm
  have hcomm_s := commute_cp_schur2 q L hL
  rw [quasiI1_eq, quasiI2_eq_cpInv_mul_schur2 q L hL hc₁ hc₂]
  exact hcomm_c.mul_right hcomm_s

/-- Commutator form `I₁ I₂ - I₂ I₁ = 0` of Lemma 2.1 (`main.tex:296`). -/
theorem commutator_quasiI1_quasiI2 (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A)
    (hL : L.IsReflectionMatrix q) (hcp : IsUnit (L 0 2)) :
    quasiI1 L * quasiI2 L - quasiI2 L * quasiI1 L = 0 :=
  sub_eq_zero.mpr (commute_quasiI1_quasiI2 q L hL hcp).eq

/-- Specialization of Lemma 2.1 to `LocREAlgebra3 q`: `Commute (locI1 q) (locI2 q)`. -/
theorem commute_locI1_locI2 (q : R₀ˣ) : Commute (locI1 q) (locI2 q) := by
  rw [locI1_def, locI2_def]
  refine commute_quasiI1_quasiI2 q (locMat3 q) (isReflectionMatrix_locMat3 q) ?_
  simpa using isUnit_cp3 (R₀ := R₀) q

/-- Commutator form `[locI1 q, locI2 q] = 0` in `LocREAlgebra3 q`. -/
theorem commutator_locI1_locI2 (q : R₀ˣ) :
    locI1 q * locI2 q - locI2 q * locI1 q = 0 :=
  sub_eq_zero.mpr (commute_locI1_locI2 q).eq

/-- Any `3 × 3` matrix `L` over a ring whose corner `L 0 2` and minor `L.minorSubmatrix 2 0`
are units also has invertible Schur complement `quasiI2 L` (without assuming `IsUnit (L 1 2)`). -/
theorem isUnit_quasiI2_of_isUnit_cp_minor20 (L : Matrix (Fin 3) (Fin 3) A)
    (hcp : IsUnit (L 0 2)) (hminor : IsUnit (L.minorSubmatrix 2 0)) :
    IsUnit (quasiI2 L) := by
  let cInv := Ring.inverse (L 0 2)
  have hc₁ : L 0 2 * cInv = 1 := Ring.mul_inverse_cancel (L 0 2) hcp
  have hc₂ : cInv * L 0 2 = 1 := Ring.inverse_mul_cancel (L 0 2) hcp
  rcases hminor with ⟨u, hu⟩
  let W : Matrix (Fin 2) (Fin 2) A := ↑u⁻¹
  have hMW : L.minorSubmatrix 2 0 * W = 1 := by rw [← hu]; exact u.mul_inv
  have hWM : W * L.minorSubmatrix 2 0 = 1 := by rw [← hu]; exact u.inv_mul
  have h01 : L 0 1 * W 0 1 + L 0 2 * W 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hMW 0) 1
  have h11 : L 1 1 * W 0 1 + L 1 2 * W 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Fin.succAbove] using congrFun (congrFun hMW 1) 1
  have hW11 : W 1 1 = -(cInv * L 0 1 * W 0 1) := by
    have hmul := congrArg (cInv * ·) h01
    rw [mul_add, ← mul_assoc, ← mul_assoc, hc₂, one_mul, mul_zero] at hmul
    exact eq_neg_of_add_eq_zero_right hmul
  have hright : quasiI2 L * W 0 1 = 1 := by
    rw [quasiI2_eq L hc₁ hc₂, sub_mul]
    rw [hW11, mul_neg, ← mul_assoc, ← mul_assoc] at h11
    simpa [sub_eq_add_neg, mul_assoc] using h11
  have h01' : W 0 0 * L 0 2 + W 0 1 * L 1 2 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Fin.succAbove] using congrFun (congrFun hWM 0) 1
  have h00' : W 0 0 * L 0 1 + W 0 1 * L 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Fin.succAbove] using congrFun (congrFun hWM 0) 0
  have hW00 : W 0 0 = -(W 0 1 * L 1 2 * cInv) := by
    have hmul := congrArg (· * cInv) h01'
    rw [add_mul, mul_assoc, hc₁, mul_one, zero_mul] at hmul
    exact eq_neg_of_add_eq_zero_left hmul
  have hleft : W 0 1 * quasiI2 L = 1 := by
    rw [quasiI2_eq L hc₁ hc₂, mul_sub]
    rw [hW00, neg_mul, mul_assoc (W 0 1 * L 1 2) cInv (L 0 1), add_comm] at h00'
    simpa [sub_eq_add_neg, mul_assoc] using h00'
  exact ⟨⟨quasiI2 L, W 0 1, hright, hleft⟩, rfl⟩

/-- In `AntiDiagLocREAlgebra q 3`, the second antidiagonal quasideterminant `quasiI2` is a
unit. -/
theorem isUnit_antiDiag_quasiI2 (q : R₀ˣ) : IsUnit (quasiI2 (antiDiagLocMat (R₀ := R₀) q 3)) :=
  isUnit_quasiI2_of_isUnit_cp_minor20 (antiDiagLocMat q 3)
    (isUnit_antiDiagLocMat_fin_three_cp q) (isUnit_antiDiagLocMat_fin_three_minor20 q)

/-- Specialization of Lemma 2.1 to `AntiDiagLocREAlgebra q 3`: `I₁` and `I₂` commute. -/
theorem commute_antiDiag_I1_I2 (q : R₀ˣ) :
    Commute (quasiI1 (antiDiagLocMat (R₀ := R₀) q 3))
      (quasiI2 (antiDiagLocMat (R₀ := R₀) q 3)) :=
  commute_quasiI1_quasiI2 q (antiDiagLocMat q 3)
    (isReflectionMatrix_antiDiagLocMat q 3) (isUnit_antiDiagLocMat_fin_three_cp q)

/-- Specialization of Lemma 2.1 to `antiDiagQuasiDet q 3 0` and `antiDiagQuasiDet q 3 1`. -/
theorem commute_antiDiagQuasiDet_zero_one (q : R₀ˣ) :
    Commute (antiDiagQuasiDet (R₀ := R₀) q 3 0) (antiDiagQuasiDet (R₀ := R₀) q 3 1) := by
  rw [antiDiagQuasiDet_fin_three_zero, antiDiagQuasiDet_fin_three_one]
  exact commute_antiDiag_I1_I2 q

end Lemma21

/-! ### 3. Lemma 2.2: Dodgson Condensation for `I₃` (`main.tex:300–304`) -/

section Lemma22

variable {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]

/-- Explicit two-sided inverse `I₂⁻¹ = (c⁺ l₂ - q b⁺ a⁺)⁻¹ c⁺` of `locI2 q` in
`LocREAlgebra3 q`. -/
def locI2Inv (q : R₀ˣ) : LocREAlgebra3 q := schur2Inv3 q * locGen3 q 0 2

/-- Definitional expansion of `locI2Inv`. -/
theorem locI2Inv_def (q : R₀ˣ) : locI2Inv q = schur2Inv3 q * locGen3 q 0 2 := by rfl

@[simp]
theorem locI2_mul_locI2Inv (q : R₀ˣ) : locI2 q * locI2Inv q = 1 := by
  have h := quasiI2_eq_cpInv_mul_schur2 q (locMat3 q) (isReflectionMatrix_locMat3 q)
    (locMat3_mul_cp3Inv q) (cp3Inv_mul_locMat3 q)
  rw [locI2_def, h, locI2Inv_def]
  simp only [locMat3_apply]
  calc (cp3Inv q * (locGen3 q 0 2 * locGen3 q 1 1 -
          (q : R₀) • (locGen3 q 1 2 * locGen3 q 0 1))) *
        (schur2Inv3 q * locGen3 q 0 2)
      = cp3Inv q * ((locGen3 q 0 2 * locGen3 q 1 1 -
          (q : R₀) • (locGen3 q 1 2 * locGen3 q 0 1)) * schur2Inv3 q) *
        locGen3 q 0 2 := by simp only [mul_assoc]
    _ = cp3Inv q * locGen3 q 0 2 := by rw [schur2_mul_schur2Inv3, mul_one]
    _ = 1 := cp3Inv_mul_cp3 q

@[simp]
theorem locI2Inv_mul_locI2 (q : R₀ˣ) : locI2Inv q * locI2 q = 1 := by
  have h := quasiI2_eq_cpInv_mul_schur2 q (locMat3 q) (isReflectionMatrix_locMat3 q)
    (locMat3_mul_cp3Inv q) (cp3Inv_mul_locMat3 q)
  rw [locI2_def, h, locI2Inv_def]
  simp only [locMat3_apply]
  calc (schur2Inv3 q * locGen3 q 0 2) *
        (cp3Inv q * (locGen3 q 0 2 * locGen3 q 1 1 -
          (q : R₀) • (locGen3 q 1 2 * locGen3 q 0 1)))
      = schur2Inv3 q * (locGen3 q 0 2 * cp3Inv q) *
        (locGen3 q 0 2 * locGen3 q 1 1 - (q : R₀) • (locGen3 q 1 2 * locGen3 q 0 1)) := by
        simp only [mul_assoc]
    _ = schur2Inv3 q *
        (locGen3 q 0 2 * locGen3 q 1 1 - (q : R₀) • (locGen3 q 1 2 * locGen3 q 0 1)) := by
        rw [cp3_mul_cp3Inv, mul_one]
    _ = 1 := schur2Inv3_mul_schur2 q

theorem isUnit_locI2 (q : R₀ˣ) : IsUnit (locI2 (R₀ := R₀) q) :=
  ⟨⟨locI2 q, locI2Inv q, locI2_mul_locI2Inv q, locI2Inv_mul_locI2 q⟩, rfl⟩

theorem ring_inverse_locI2 (q : R₀ˣ) : Ring.inverse (locI2 (R₀ := R₀) q) = locI2Inv q :=
  Ring.inverse_unit ⟨locI2 q, locI2Inv q, locI2_mul_locI2Inv q, locI2Inv_mul_locI2 q⟩

/-- **Lemma 2.2** (`main.tex:300–304`): Dodgson condensation formula
`I₃ = Δ²³₁₃ - Δ²³₂₃ (Δ¹²₂₃)⁻¹ Δ¹²₁₃` for any `3 × 3` matrix with two-sided inverses for
`c⁺ = L 0 2`, `b⁺ = L 1 2`, and `Δ¹²₂₃`. -/
theorem quasiI3_eq_dodgson (L : Matrix (Fin 3) (Fin 3) A) {cInv bInv I2Inv : A}
    (hc₁ : L 0 2 * cInv = 1) (hc₂ : cInv * L 0 2 = 1)
    (hb₁ : L 1 2 * bInv = 1) (hb₂ : bInv * L 1 2 = 1)
    (hI₂₁ : delta12_23 L * I2Inv = 1) (hI₂₂ : I2Inv * delta12_23 L = 1) :
    IsUnit (L.minorSubmatrix 2 0) ∧
      quasiI3 L = delta23_13 L - delta23_23 L * I2Inv * delta12_13 L := by
  have hd : delta12_23 L = L 1 1 - L 1 2 * cInv * L 0 1 := delta12_23_eq L hc₁ hc₂
  rw [hd] at hI₂₁ hI₂₂
  simpa only [quasiI3_def, delta23_13_def, delta23_23_def, delta12_13_def, flagDelta_def] using
    Matrix.quasiDet_fin_three_dodgson L hc₁ hc₂ hb₁ hb₂ hI₂₁ hI₂₂

/-- Unit-based version of Lemma 2.2 using `Ring.inverse (delta12_23 L)`. -/
theorem quasiI3_eq_dodgson_isUnit (L : Matrix (Fin 3) (Fin 3) A)
    (hcp : IsUnit (L 0 2)) (hbp : IsUnit (L 1 2)) (hI2 : IsUnit (delta12_23 L)) :
    IsUnit (L.minorSubmatrix 2 0) ∧
      quasiI3 L = delta23_13 L - delta23_23 L * Ring.inverse (delta12_23 L) * delta12_13 L :=
  quasiI3_eq_dodgson L (Ring.mul_inverse_cancel _ hcp) (Ring.inverse_mul_cancel _ hcp)
    (Ring.mul_inverse_cancel _ hbp) (Ring.inverse_mul_cancel _ hbp)
    (Ring.mul_inverse_cancel _ hI2) (Ring.inverse_mul_cancel _ hI2)

theorem isUnit_locMat3_minor20 (q : R₀ˣ) :
    IsUnit ((locMat3 (R₀ := R₀) q).minorSubmatrix 2 0) :=
  (quasiI3_eq_dodgson (locMat3 q) (locMat3_mul_cp3Inv q) (cp3Inv_mul_locMat3 q)
    (locMat3_mul_bp3Inv q) (bp3Inv_mul_locMat3 q)
    (by rw [← locDelta12_23_def, ← locI2_eq_locDelta12_23]; exact locI2_mul_locI2Inv q)
    (by rw [← locDelta12_23_def, ← locI2_eq_locDelta12_23]; exact locI2Inv_mul_locI2 q)).1

/-- Specialization of Lemma 2.2 to `LocREAlgebra3 q`. -/
theorem locI3_eq_dodgson (q : R₀ˣ) :
    locI3 q = locDelta23_13 q - locDelta23_23 q * locI2Inv q * locDelta12_13 q := by
  rw [locI3_def, locDelta23_13_def, locDelta23_23_def, locDelta12_13_def]
  exact (quasiI3_eq_dodgson (locMat3 q) (locMat3_mul_cp3Inv q) (cp3Inv_mul_locMat3 q)
    (locMat3_mul_bp3Inv q) (bp3Inv_mul_locMat3 q)
    (by rw [← locDelta12_23_def, ← locI2_eq_locDelta12_23]; exact locI2_mul_locI2Inv q)
    (by rw [← locDelta12_23_def, ← locI2_eq_locDelta12_23]; exact locI2Inv_mul_locI2 q)).2

/-- Upper-right Dodgson condensation variant without assuming `IsUnit (L 1 2)`: requires only
`IsUnit (L 0 2)` and `IsUnit (quasiI2 L)`. -/
theorem quasiI3_eq_dodgson_upperRight (L : Matrix (Fin 3) (Fin 3) A)
    (hcp : IsUnit (L 0 2)) (hI2 : IsUnit (quasiI2 L)) :
    IsUnit (L.minorSubmatrix 2 0) ∧
      quasiI3 L =
        flagDelta L 0 2 0 2 - flagDelta L 0 2 1 2 * Ring.inverse (quasiI2 L) * delta12_13 L := by
  let cInv := Ring.inverse (L 0 2)
  let I2Inv := Ring.inverse (quasiI2 L)
  have hc₁ : L 0 2 * cInv = 1 := Ring.mul_inverse_cancel _ hcp
  have hc₂ : cInv * L 0 2 = 1 := Ring.inverse_mul_cancel _ hcp
  have hI₂₁ : (L 1 1 - L 1 2 * cInv * L 0 1) * I2Inv = 1 := by
    rw [← quasiI2_eq L hc₁ hc₂]; exact Ring.mul_inverse_cancel _ hI2
  have hI₂₂ : I2Inv * (L 1 1 - L 1 2 * cInv * L 0 1) = 1 := by
    rw [← quasiI2_eq L hc₁ hc₂]; exact Ring.inverse_mul_cancel _ hI2
  have hunit : IsUnit (L.minorSubmatrix 2 0) :=
    Matrix.isUnit_finTwo_of_antiDiag_schur (L.minorSubmatrix 2 0) hc₁ hc₂ hI₂₁ hI₂₂
  refine ⟨hunit, ?_⟩
  rw [quasiI3_def, flagDelta_def, flagDelta_def, delta12_13_def, flagDelta_def]
  exact Matrix.quasiDet_fin_three_dodgson_upperRight L hc₁ hc₂ hI₂₁ hI₂₂

/-- Specialization of upper-right Dodgson condensation to `AntiDiagLocREAlgebra q 3`. -/
theorem antiDiag_I3_eq_dodgson_upperRight (q : R₀ˣ) :
    quasiI3 (antiDiagLocMat (R₀ := R₀) q 3) =
      flagDelta (antiDiagLocMat q 3) 0 2 0 2 -
        flagDelta (antiDiagLocMat q 3) 0 2 1 2 *
          Ring.inverse (quasiI2 (antiDiagLocMat q 3)) * delta12_13 (antiDiagLocMat q 3) :=
  (quasiI3_eq_dodgson_upperRight (antiDiagLocMat q 3)
    (isUnit_antiDiagLocMat_fin_three_cp q) (isUnit_antiDiag_quasiI2 q)).2

end Lemma22

/-! ### 4. Lemma 2.3: `[Δ¹²₂₃, Δ¹²₁₃] = 0` (`main.tex:306–323`) -/

section Lemma23

open ReflectionEquation LPoly NCPoly

private def f1Poly9 : NCPoly9 := subPoly (term2 one 5 1) (term2 (qPow 1) 4 3)
private def f2Poly9 : NCPoly9 := subPoly (term2 one 6 5) (term2 (qPow (-2)) 4 0)
private def f3Poly9 : NCPoly9 := subPoly (term2 one 5 6) (term2 (qPow 1) 4 0)
private def f4Poly9 : NCPoly9 := subPoly (term2 one 1 5) (term2 (qPow (-1)) 4 3)

private def lem23Poly9 : NCPoly9 :=
  subPoly (mulPoly f1Poly9 f2Poly9) (mulPoly f3Poly9 f4Poly9)

private theorem lem23_norm : NCPoly9.normPoly 10 lem23Poly9 = [] := by decide

private theorem eval_f1Poly9 {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A) :
    NCPoly.eval q (vars3 L) f1Poly9 = L 0 2 * L 1 1 - (q : R₀) • (L 1 2 * L 0 1) := by
  simp [f1Poly9, vars3_5, vars3_1, vars3_4, vars3_3]

private theorem eval_f2Poly9 {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A) :
    NCPoly.eval q (vars3 L) f2Poly9 =
      L 1 0 * L 0 2 - ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 1 2 * L 0 0) := by
  simp [f2Poly9, vars3_6, vars3_5, vars3_4, vars3_0]

private theorem eval_f3Poly9 {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A) :
    NCPoly.eval q (vars3 L) f3Poly9 = L 0 2 * L 1 0 - (q : R₀) • (L 1 2 * L 0 0) := by
  simp [f3Poly9, vars3_5, vars3_6, vars3_4, vars3_0]

private theorem eval_f4Poly9 {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A) :
    NCPoly.eval q (vars3 L) f4Poly9 =
      L 1 1 * L 0 2 - ((q⁻¹ : R₀ˣ) : R₀) • (L 1 2 * L 0 1) := by
  simp [f4Poly9, vars3_1, vars3_5, vars3_4, vars3_3]

variable {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]

/-- Right-factored form `Δ¹²₂₃ = (l₂ c⁺ - q⁻¹ b⁺ a⁺) (c⁺)⁻¹` (`main.tex:316`). -/
theorem delta12_23_eq_mul_cpInv (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A)
    (hL : L.IsReflectionMatrix q) {cInv : A}
    (hc₁ : L 0 2 * cInv = 1) (hc₂ : cInv * L 0 2 = 1) :
    delta12_23 L = (L 1 1 * L 0 2 - ((q⁻¹ : R₀ˣ) : R₀) • (L 1 2 * L 0 1)) * cInv := by
  rw [delta12_23_eq L hc₁ hc₂, mul_assoc (L 1 2) cInv (L 0 1), cpInv_mul_ap hL hc₁ hc₂]
  calc L 1 1 - L 1 2 * (((q⁻¹ : R₀ˣ) : R₀) • (L 0 1 * cInv))
      = L 1 1 * (L 0 2 * cInv) - ((q⁻¹ : R₀ˣ) : R₀) • (L 1 2 * L 0 1) * cInv := by
        rw [hc₁, mul_one, mul_smul_comm, smul_mul_assoc, mul_assoc]
    _ = (L 1 1 * L 0 2 - ((q⁻¹ : R₀ˣ) : R₀) • (L 1 2 * L 0 1)) * cInv := by
        rw [sub_mul, mul_assoc]

/-- Right-factored form `Δ¹²₁₃ = (a⁻ c⁺ - q⁻² b⁺ l₁) (c⁺)⁻¹` (`main.tex:316`). -/
theorem delta12_13_eq_mul_cpInv (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A)
    (hL : L.IsReflectionMatrix q) {cInv : A}
    (hc₁ : L 0 2 * cInv = 1) (hc₂ : cInv * L 0 2 = 1) :
    delta12_13 L = (L 1 0 * L 0 2 - ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 1 2 * L 0 0)) * cInv := by
  rw [delta12_13_eq L hc₁ hc₂, mul_assoc (L 1 2) cInv (L 0 0), cpInv_mul_l1 hL hc₁ hc₂]
  calc L 1 0 - L 1 2 * (((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 0 0 * cInv))
      = L 1 0 * (L 0 2 * cInv) - ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 1 2 * L 0 0) * cInv := by
        rw [hc₁, mul_one, mul_smul_comm, smul_mul_assoc, mul_assoc]
    _ = (L 1 0 * L 0 2 - ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 1 2 * L 0 0)) * cInv := by
        rw [sub_mul, mul_assoc]

/-- Left-factored form `Δ¹²₁₃ = (c⁺)⁻¹ (c⁺ a⁻ - q b⁺ l₁)` (`main.tex:316`). -/
theorem delta12_13_eq_cpInv_mul (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A)
    (hL : L.IsReflectionMatrix q) {cInv : A}
    (hc₁ : L 0 2 * cInv = 1) (hc₂ : cInv * L 0 2 = 1) :
    delta12_13 L = cInv * (L 0 2 * L 1 0 - (q : R₀) • (L 1 2 * L 0 0)) := by
  rw [delta12_13_eq L hc₁ hc₂, bp_mul_cpInv hL hc₁ hc₂]
  calc L 1 0 - (q : R₀) • (cInv * L 1 2) * L 0 0
      = (cInv * L 0 2) * L 1 0 - (q : R₀) • (cInv * (L 1 2 * L 0 0)) := by
        rw [hc₂, one_mul, smul_mul_assoc, mul_assoc]
    _ = cInv * (L 0 2 * L 1 0 - (q : R₀) • (L 1 2 * L 0 0)) := by
        rw [mul_sub, mul_smul_comm, mul_assoc]

/-- Exact `(c⁺)⁻¹`-factoring identity (`main.tex:315–317`) inside the proof of Lemma 2.3. -/
theorem delta12_commutator_factor_eq (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A)
    (hL : L.IsReflectionMatrix q) {cInv : A}
    (hc₁ : L 0 2 * cInv = 1) (hc₂ : cInv * L 0 2 = 1) :
    (L 1 1 - L 1 2 * cInv * L 0 1) * (L 1 0 - L 1 2 * cInv * L 0 0) -
        (L 1 0 - L 1 2 * cInv * L 0 0) * (L 1 1 - L 1 2 * cInv * L 0 1) =
      cInv *
        ((L 0 2 * L 1 1 - (q : R₀) • (L 1 2 * L 0 1)) *
            (L 1 0 * L 0 2 - ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 1 2 * L 0 0)) -
          (L 0 2 * L 1 0 - (q : R₀) • (L 1 2 * L 0 0)) *
            (L 1 1 * L 0 2 - ((q⁻¹ : R₀ˣ) : R₀) • (L 1 2 * L 0 1))) *
        cInv := by
  have hL12_23 :
      L 1 1 - L 1 2 * cInv * L 0 1 = cInv * (L 0 2 * L 1 1 - (q : R₀) • (L 1 2 * L 0 1)) := by
    rw [← quasiI2_eq L hc₁ hc₂]; exact quasiI2_eq_cpInv_mul_schur2 q L hL hc₁ hc₂
  have hR12_23 :
      L 1 1 - L 1 2 * cInv * L 0 1 =
        (L 1 1 * L 0 2 - ((q⁻¹ : R₀ˣ) : R₀) • (L 1 2 * L 0 1)) * cInv := by
    rw [← delta12_23_eq L hc₁ hc₂]; exact delta12_23_eq_mul_cpInv q L hL hc₁ hc₂
  have hL12_13 :
      L 1 0 - L 1 2 * cInv * L 0 0 = cInv * (L 0 2 * L 1 0 - (q : R₀) • (L 1 2 * L 0 0)) := by
    rw [← delta12_13_eq L hc₁ hc₂]; exact delta12_13_eq_cpInv_mul q L hL hc₁ hc₂
  have hR12_13 :
      L 1 0 - L 1 2 * cInv * L 0 0 =
        (L 1 0 * L 0 2 - ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 1 2 * L 0 0)) * cInv := by
    rw [← delta12_13_eq L hc₁ hc₂]; exact delta12_13_eq_mul_cpInv q L hL hc₁ hc₂
  conv_lhs => arg 1; rw [hL12_23, hR12_13]
  conv_lhs => arg 2; rw [hL12_13, hR12_23]
  simp only [mul_assoc, mul_sub, sub_mul]

/-- Exact fraction-free polynomial identity (`main.tex:320`) inside the proof of Lemma 2.3. -/
theorem delta12_bracket_poly_eq_zero (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A)
    (hL : L.IsReflectionMatrix q) :
    (L 0 2 * L 1 1 - (q : R₀) • (L 1 2 * L 0 1)) *
        (L 1 0 * L 0 2 - ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 1 2 * L 0 0)) -
      (L 0 2 * L 1 0 - (q : R₀) • (L 1 2 * L 0 0)) *
        (L 1 1 * L 0 2 - ((q⁻¹ : R₀ˣ) : R₀) • (L 1 2 * L 0 1)) = 0 := by
  have hrules := pbw3_rules_of_isPyatovPBW3 q L
    ((Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL)
  have h := NCPoly9.eval_eq_zero_of_normPoly q (vars3 L) hrules 10 lem23Poly9 lem23_norm
  rw [NCPoly9.eval_def, lem23Poly9, eval_subPoly, eval_mulPoly, eval_mulPoly,
    eval_f1Poly9, eval_f2Poly9, eval_f3Poly9, eval_f4Poly9] at h
  exact h

/-- **Lemma 2.3** (`\label{Lem12131223}`, `main.tex:306–323`): `[Δ¹²₂₃, Δ¹²₁₃] = 0` for any
`3 × 3` reflection matrix `L` with invertible `c⁺ = L 0 2`. -/
theorem commute_delta12_23_delta12_13 (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A)
    (hL : L.IsReflectionMatrix q) (hcp : IsUnit (L 0 2)) :
    Commute (delta12_23 L) (delta12_13 L) := by
  let cInv := Ring.inverse (L 0 2)
  have hc₁ : L 0 2 * cInv = 1 := Ring.mul_inverse_cancel _ hcp
  have hc₂ : cInv * L 0 2 = 1 := Ring.inverse_mul_cancel _ hcp
  rw [commute_iff_eq, ← sub_eq_zero, delta12_23_eq L hc₁ hc₂, delta12_13_eq L hc₁ hc₂,
    delta12_commutator_factor_eq q L hL hc₁ hc₂, delta12_bracket_poly_eq_zero q L hL,
    mul_zero, zero_mul]

/-- Commutator form `[Δ¹²₂₃, Δ¹²₁₃] = 0` of Lemma 2.3 (`main.tex:309`). -/
theorem commutator_delta12_23_delta12_13 (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A)
    (hL : L.IsReflectionMatrix q) (hcp : IsUnit (L 0 2)) :
    delta12_23 L * delta12_13 L - delta12_13 L * delta12_23 L = 0 :=
  sub_eq_zero.mpr (commute_delta12_23_delta12_13 q L hL hcp).eq

/-- Specialization of Lemma 2.3 to `LocREAlgebra3 q`. -/
theorem commute_locDelta12_23_locDelta12_13 (q : R₀ˣ) :
    Commute (locDelta12_23 q) (locDelta12_13 q) := by
  rw [locDelta12_23_def, locDelta12_13_def]
  refine commute_delta12_23_delta12_13 q (locMat3 q) (isReflectionMatrix_locMat3 q) ?_
  simpa using isUnit_cp3 (R₀ := R₀) q

/-- Specialization of Lemma 2.3 to `AntiDiagLocREAlgebra q 3`. -/
theorem commute_antiDiag_delta12_23_delta12_13 (q : R₀ˣ) :
    Commute (delta12_23 (antiDiagLocMat (R₀ := R₀) q 3))
      (delta12_13 (antiDiagLocMat (R₀ := R₀) q 3)) :=
  commute_delta12_23_delta12_13 q (antiDiagLocMat q 3)
    (isReflectionMatrix_antiDiagLocMat q 3) (isUnit_antiDiagLocMat_fin_three_cp q)

end Lemma23

/-! ### 5. Fraction Elimination, Pyatov `e₃^{(3)}`, and Lemma 2.4 (`main.tex:325–349`) -/

section Lemma24

open ReflectionEquation LPoly NCPoly

private def pyatovE2Poly9 : NCPoly9 :=
  addPoly (negPoly (term2 one 3 6))
    (mulPoly (var 0) (subPoly (var 1) (scalePoly (mul lam (qPow (-1))) (var 0))))

private def fracElimWithBpPoly9 : NCPoly9 :=
  subPoly (subPoly (mulPoly (var 6) f4Poly9) (mulPoly (var 1) f2Poly9))
    (scalePoly (qPow (-2)) (mulPoly (var 4) pyatovE2Poly9))

private def fracElimWithoutBpPoly9 : NCPoly9 :=
  subPoly (subPoly (mulPoly (var 0) f4Poly9) (mulPoly (var 3) f2Poly9))
    (scalePoly (qPow (-2)) (mulPoly (var 5) pyatovE2Poly9))

private def prodYFracFreePoly9 : NCPoly9 :=
  subPoly
    (subPoly (mulPoly (var 8) f4Poly9) (mulPoly (var 7) f2Poly9))
    (scalePoly (qPow (-2)) (mulPoly (var 2) pyatovE2Poly9))

private def pyatovE3Poly9 : NCPoly9 :=
  let lq1 := mul lam (qPow (-1))
  let lqsum := mul lam (add (qPow 1) (qPow (-1)))
  let d3 := subPoly (var 2) (scalePoly lq1 (addPoly (var 1) (scalePoly (qPow (-2)) (var 0))))
  let d2 := subPoly (var 1) (scalePoly lqsum (var 0))
  subPoly
    (subPoly
      (addPoly
        (addPoly (mulPoly (term2 one 5 7) (var 6))
          (scalePoly (qPow (-2)) (mulPoly (term2 one 3 4) (var 8))))
        (mulPoly d3 pyatovE2Poly9))
      (mulPoly (term2 one 0 4) (var 7)))
    (scalePoly (qPow (-2)) (mulPoly (mulPoly d2 (var 5)) (var 8)))

private def gpsElement3Poly9 : NCPoly9 :=
  let lq1 := mul lam (qPow (-1)); let lq3 := mul lam (qPow (-3))
  let gps2 := subPoly (subPoly (term2 one 0 1) (term2 one 3 6)) (term2 lq1 0 0)
  let d2 := subPoly (subPoly (var 2) (scalePoly lq1 (var 1))) (scalePoly lq3 (var 0))
  addPoly
    (addPoly
      (subPoly
        (subPoly (mulPoly gps2 d2) (mulPoly (term2 one 0 4) (var 7)))
        (scalePoly (qPow (-2)) (mulPoly (mulPoly (subPoly (var 1) (scalePoly lq1 (var 0)))
          (var 5)) (var 8))))
      (scalePoly (qPow (-2)) (mulPoly (term2 one 3 4) (var 8))))
    (scalePoly (qPow (-1)) (mulPoly (term2 one 5 6) (var 7)))

private theorem fracElimWithBp_norm : NCPoly9.normPoly 4 fracElimWithBpPoly9 = [] := by decide
private theorem fracElimWithoutBp_norm : NCPoly9.normPoly 3 fracElimWithoutBpPoly9 = [] := by
  decide
private theorem pyatovE3_sub_gps_norm :
    NCPoly9.normPoly 4 (subPoly pyatovE3Poly9 gpsElement3Poly9) = [] := by decide
private theorem prodY_add_q2_pyatovE3_norm :
    NCPoly9.normPoly 6 (addPoly prodYFracFreePoly9 (scalePoly (qPow 2) pyatovE3Poly9)) = [] := by
  decide

private theorem eval_pyatovE2Poly9 {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A) :
    NCPoly.eval q (vars3 L) pyatovE2Poly9 = pyatovE2 q L := by
  simp [pyatovE2Poly9, vars3_0, vars3_1, vars3_3, vars3_6, pyatovE2_def, heckeLam_def]

private theorem eval_pyatovE3Poly9 {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A) :
    NCPoly.eval q (vars3 L) pyatovE3Poly9 = pyatovE3 q L := by
  simp [pyatovE3Poly9, eval_pyatovE2Poly9, vars3_0, vars3_1, vars3_2, vars3_3, vars3_4,
    vars3_5, vars3_6, vars3_7, vars3_8, pyatovE3_def, heckeLam_def]

private theorem eval_gpsElement3Poly9 {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A) :
    NCPoly.eval q (vars3 L) gpsElement3Poly9 = gpsElement3 q L := by
  simp [gpsElement3Poly9, vars3_0, vars3_1, vars3_2, vars3_3, vars3_4, vars3_5, vars3_6,
    vars3_7, vars3_8, gpsElement3_def, gpsElement2Sub_def]

variable {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]

private theorem commute_I2Inv_delta12_13 (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A)
    (hL : L.IsReflectionMatrix q) (hcp : IsUnit (L 0 2)) {I2Inv : A}
    (hI₂₁ : delta12_23 L * I2Inv = 1) (hI₂₂ : I2Inv * delta12_23 L = 1) :
    I2Inv * delta12_13 L = delta12_13 L * I2Inv := by
  have hcomm := (commute_delta12_23_delta12_13 q L hL hcp).eq
  calc I2Inv * delta12_13 L
      = I2Inv * delta12_13 L * (delta12_23 L * I2Inv) := by rw [hI₂₁, mul_one]
    _ = I2Inv * (delta12_13 L * delta12_23 L) * I2Inv := by simp only [mul_assoc]
    _ = (I2Inv * delta12_23 L) * delta12_13 L * I2Inv := by rw [← hcomm]; simp only [mul_assoc]
    _ = delta12_13 L * I2Inv := by rw [hI₂₂, one_mul]

/-- Display Eq. (`main.tex:326`): `I₃ = (Δ²³₁₃ Δ¹²₂₃ - Δ²³₂₃ Δ¹²₁₃) I₂⁻¹`. -/
theorem quasiI3_eq_right_div (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A)
    (hL : L.IsReflectionMatrix q) {cInv bInv I2Inv : A}
    (hc₁ : L 0 2 * cInv = 1) (hc₂ : cInv * L 0 2 = 1)
    (hb₁ : L 1 2 * bInv = 1) (hb₂ : bInv * L 1 2 = 1)
    (hI₂₁ : delta12_23 L * I2Inv = 1) (hI₂₂ : I2Inv * delta12_23 L = 1) :
    quasiI3 L = (delta23_13 L * delta12_23 L - delta23_23 L * delta12_13 L) * I2Inv := by
  have hcp : IsUnit (L 0 2) := ⟨⟨L 0 2, cInv, hc₁, hc₂⟩, rfl⟩
  rw [(quasiI3_eq_dodgson L hc₁ hc₂ hb₁ hb₂ hI₂₁ hI₂₂).2,
    mul_assoc (delta23_23 L) I2Inv (delta12_13 L),
    commute_I2Inv_delta12_13 q L hL hcp hI₂₁ hI₂₂,
    ← mul_assoc (delta23_23 L) (delta12_13 L) I2Inv]
  calc delta23_13 L - delta23_23 L * delta12_13 L * I2Inv
      = delta23_13 L * (delta12_23 L * I2Inv) - delta23_23 L * delta12_13 L * I2Inv := by
        rw [hI₂₁, mul_one]
    _ = (delta23_13 L * delta12_23 L - delta23_23 L * delta12_13 L) * I2Inv := by
        simp only [sub_mul, mul_assoc]

/-- Specialization of `quasiI3_eq_right_div` to `LocREAlgebra3 q`. -/
theorem locI3_eq_right_div (q : R₀ˣ) :
    locI3 q =
      (locDelta23_13 q * locDelta12_23 q - locDelta23_23 q * locDelta12_13 q) * locI2Inv q := by
  rw [locI3_def, locDelta23_13_def, locDelta12_23_def, locDelta23_23_def, locDelta12_13_def]
  exact quasiI3_eq_right_div q (locMat3 q) (isReflectionMatrix_locMat3 q)
    (locMat3_mul_cp3Inv q) (cp3Inv_mul_locMat3 q)
    (locMat3_mul_bp3Inv q) (bp3Inv_mul_locMat3 q)
    (by rw [← locDelta12_23_def, ← locI2_eq_locDelta12_23]; exact locI2_mul_locI2Inv q)
    (by rw [← locDelta12_23_def, ← locI2_eq_locDelta12_23]; exact locI2Inv_mul_locI2 q)

/-- Upper-right right-division formula for `I₃` requiring only `IsUnit (L 0 2)` and
`IsUnit (quasiI2 L)`. -/
theorem quasiI3_eq_right_div_upperRight (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A)
    (hL : L.IsReflectionMatrix q) (hcp : IsUnit (L 0 2)) (hI2 : IsUnit (quasiI2 L)) :
    quasiI3 L =
      (flagDelta L 0 2 0 2 * delta12_23 L - flagDelta L 0 2 1 2 * delta12_13 L) *
        Ring.inverse (quasiI2 L) := by
  have hI₂₁ : delta12_23 L * Ring.inverse (quasiI2 L) = 1 := by
    rw [← quasiI2_eq_delta12_23]; exact Ring.mul_inverse_cancel _ hI2
  have hI₂₂ : Ring.inverse (quasiI2 L) * delta12_23 L = 1 := by
    rw [← quasiI2_eq_delta12_23]; exact Ring.inverse_mul_cancel _ hI2
  rw [(quasiI3_eq_dodgson_upperRight L hcp hI2).2,
    mul_assoc (flagDelta L 0 2 1 2) (Ring.inverse (quasiI2 L)) (delta12_13 L),
    commute_I2Inv_delta12_13 q L hL hcp hI₂₁ hI₂₂,
    ← mul_assoc (flagDelta L 0 2 1 2) (delta12_13 L) (Ring.inverse (quasiI2 L))]
  calc flagDelta L 0 2 0 2 - flagDelta L 0 2 1 2 * delta12_13 L * Ring.inverse (quasiI2 L)
      = flagDelta L 0 2 0 2 * (delta12_23 L * Ring.inverse (quasiI2 L)) -
          flagDelta L 0 2 1 2 * delta12_13 L * Ring.inverse (quasiI2 L) := by rw [hI₂₁, mul_one]
    _ = (flagDelta L 0 2 0 2 * delta12_23 L - flagDelta L 0 2 1 2 * delta12_13 L) *
          Ring.inverse (quasiI2 L) := by simp only [sub_mul, mul_assoc]

/-- Display Eq. (`main.tex:330`): `Y = (Δ²³₁₃ Δ¹²₂₃ - Δ²³₂₃ Δ¹²₁₃) c⁺`. -/
theorem prodY_eq_sub_mul_cp (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A)
    (hL : L.IsReflectionMatrix q) {cInv bInv I2Inv : A}
    (hc₁ : L 0 2 * cInv = 1) (hc₂ : cInv * L 0 2 = 1)
    (hb₁ : L 1 2 * bInv = 1) (hb₂ : bInv * L 1 2 = 1)
    (hI₂₁ : delta12_23 L * I2Inv = 1) (hI₂₂ : I2Inv * delta12_23 L = 1) :
    prodY L = (delta23_13 L * delta12_23 L - delta23_23 L * delta12_13 L) * L 0 2 := by
  rw [prodY_def, quasiI3_eq_right_div q L hL hc₁ hc₂ hb₁ hb₂ hI₂₁ hI₂₂,
    quasiI2_eq_delta12_23, quasiI1_eq, mul_assoc _ I2Inv (delta12_23 L), hI₂₂, mul_one]

/-- Display Eq. (`main.tex:331`): expanded formula for `Y` before eliminating `(b⁺)⁻¹`. -/
theorem prodY_eq_expanded (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A)
    (hL : L.IsReflectionMatrix q) {cInv bInv I2Inv : A}
    (hc₁ : L 0 2 * cInv = 1) (hc₂ : cInv * L 0 2 = 1)
    (hb₁ : L 1 2 * bInv = 1) (hb₂ : bInv * L 1 2 = 1)
    (hI₂₁ : delta12_23 L * I2Inv = 1) (hI₂₂ : I2Inv * delta12_23 L = 1) :
    prodY L =
      (L 2 0 - L 2 2 * bInv * L 1 0) * (L 1 1 * L 0 2 - ((q⁻¹ : R₀ˣ) : R₀) • (L 1 2 * L 0 1)) -
        (L 2 1 - L 2 2 * bInv * L 1 1) *
          (L 1 0 * L 0 2 - ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 1 2 * L 0 0)) := by
  rw [prodY_eq_sub_mul_cp q L hL hc₁ hc₂ hb₁ hb₂ hI₂₁ hI₂₂, sub_mul,
    mul_assoc (delta23_13 L) (delta12_23 L) (L 0 2),
    mul_assoc (delta23_23 L) (delta12_13 L) (L 0 2),
    delta12_23_eq_mul_cpInv q L hL hc₁ hc₂, delta12_13_eq_mul_cpInv q L hL hc₁ hc₂,
    delta23_13_eq L hb₁ hb₂, delta23_23_eq L hb₁ hb₂]
  simp only [mul_assoc, hc₂, mul_one]

/-- Upper-right `b⁺⁻¹`-free analogue of `main.tex:330`. -/
theorem prodY_eq_sub_mul_cp_upperRight (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A)
    (hL : L.IsReflectionMatrix q) (hcp : IsUnit (L 0 2)) (hI2 : IsUnit (quasiI2 L)) :
    prodY L =
      (flagDelta L 0 2 0 2 * delta12_23 L - flagDelta L 0 2 1 2 * delta12_13 L) * L 0 2 := by
  rw [prodY_def, quasiI3_eq_right_div_upperRight q L hL hcp hI2, quasiI1_eq,
    mul_assoc _ (Ring.inverse (quasiI2 L)) (quasiI2 L), Ring.inverse_mul_cancel _ hI2, mul_one]

/-- Upper-right `b⁺⁻¹`-free analogue of `main.tex:331`. -/
theorem prodY_eq_expanded_upperRight (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A)
    (hL : L.IsReflectionMatrix q) (hcp : IsUnit (L 0 2)) (hI2 : IsUnit (quasiI2 L)) :
    prodY L =
      (L 2 0 - L 2 2 * Ring.inverse (L 0 2) * L 0 0) *
          (L 1 1 * L 0 2 - ((q⁻¹ : R₀ˣ) : R₀) • (L 1 2 * L 0 1)) -
        (L 2 1 - L 2 2 * Ring.inverse (L 0 2) * L 0 1) *
          (L 1 0 * L 0 2 - ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 1 2 * L 0 0)) := by
  let cInv := Ring.inverse (L 0 2)
  have hc₁ : L 0 2 * cInv = 1 := Ring.mul_inverse_cancel _ hcp
  have hc₂ : cInv * L 0 2 = 1 := Ring.inverse_mul_cancel _ hcp
  rw [prodY_eq_sub_mul_cp_upperRight q L hL hcp hI2, sub_mul,
    mul_assoc (flagDelta L 0 2 0 2) (delta12_23 L) (L 0 2),
    mul_assoc (flagDelta L 0 2 1 2) (delta12_13 L) (L 0 2),
    delta12_23_eq_mul_cpInv q L hL hc₁ hc₂, delta12_13_eq_mul_cpInv q L hL hc₁ hc₂,
    flagDelta_eq L 0 2 0 2 hc₁ hc₂, flagDelta_eq L 0 2 1 2 hc₁ hc₂]
  simp only [mul_assoc, hc₂, mul_one, cInv]

/-- Fraction elimination identity (`main.tex:333`) for `(b⁺)⁻¹`. -/
theorem fracElim_with_bp (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A)
    (hL : L.IsReflectionMatrix q) :
    L 1 0 * (L 1 1 * L 0 2 - ((q⁻¹ : R₀ˣ) : R₀) • (L 1 2 * L 0 1)) -
        L 1 1 * (L 1 0 * L 0 2 - ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 1 2 * L 0 0)) =
      ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 1 2 * pyatovE2 q L) := by
  have hrules := pbw3_rules_of_isPyatovPBW3 q L
    ((Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL)
  have h := NCPoly9.eval_eq_zero_of_normPoly q (vars3 L) hrules 4
    fracElimWithBpPoly9 fracElimWithBp_norm
  rw [NCPoly9.eval_def, fracElimWithBpPoly9, eval_subPoly, eval_subPoly, eval_mulPoly,
    eval_mulPoly, eval_scalePoly, eval_mulPoly, eval_var, eval_var, eval_var,
    LPoly.eval_qPow_neg_two, eval_f4Poly9, eval_f2Poly9, eval_pyatovE2Poly9, sub_eq_zero] at h
  simpa [vars3_6, vars3_1, vars3_4] using h

/-- Fraction elimination identity without `(b⁺)⁻¹`, cancelling `(c⁺)⁻¹` directly. -/
theorem fracElim_without_bp (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A)
    (hL : L.IsReflectionMatrix q) :
    L 0 0 * (L 1 1 * L 0 2 - ((q⁻¹ : R₀ˣ) : R₀) • (L 1 2 * L 0 1)) -
        L 0 1 * (L 1 0 * L 0 2 - ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 1 2 * L 0 0)) =
      ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 0 2 * pyatovE2 q L) := by
  have hrules := pbw3_rules_of_isPyatovPBW3 q L
    ((Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL)
  have h := NCPoly9.eval_eq_zero_of_normPoly q (vars3 L) hrules 3
    fracElimWithoutBpPoly9 fracElimWithoutBp_norm
  rw [NCPoly9.eval_def, fracElimWithoutBpPoly9, eval_subPoly, eval_subPoly, eval_mulPoly,
    eval_mulPoly, eval_scalePoly, eval_mulPoly, eval_var, eval_var, eval_var,
    LPoly.eval_qPow_neg_two, eval_f4Poly9, eval_f2Poly9, eval_pyatovE2Poly9, sub_eq_zero] at h
  simpa [vars3_0, vars3_3, vars3_5] using h

/-- Fraction-free formula for `Y` (`main.tex:333`) proved using `(b⁺)⁻¹`. -/
theorem prodY_eq_fractionFree_of_units (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A)
    (hL : L.IsReflectionMatrix q) {cInv bInv I2Inv : A}
    (hc₁ : L 0 2 * cInv = 1) (hc₂ : cInv * L 0 2 = 1)
    (hb₁ : L 1 2 * bInv = 1) (hb₂ : bInv * L 1 2 = 1)
    (hI₂₁ : delta12_23 L * I2Inv = 1) (hI₂₂ : I2Inv * delta12_23 L = 1) :
    prodY L =
      L 2 0 * (L 1 1 * L 0 2 - ((q⁻¹ : R₀ˣ) : R₀) • (L 1 2 * L 0 1)) -
        L 2 1 * (L 1 0 * L 0 2 - ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 1 2 * L 0 0)) -
        ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 2 2 * pyatovE2 q L) := by
  rw [prodY_eq_expanded q L hL hc₁ hc₂ hb₁ hb₂ hI₂₁ hI₂₂, sub_mul, sub_mul]
  let T1 := L 1 1 * L 0 2 - ((q⁻¹ : R₀ˣ) : R₀) • (L 1 2 * L 0 1)
  let T2 := L 1 0 * L 0 2 - ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 1 2 * L 0 0)
  have helim : L 2 2 * bInv * L 1 0 * T1 - L 2 2 * bInv * L 1 1 * T2 =
      ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 2 2 * pyatovE2 q L) := by
    calc L 2 2 * bInv * L 1 0 * T1 - L 2 2 * bInv * L 1 1 * T2
        = L 2 2 * bInv * (L 1 0 * T1 - L 1 1 * T2) := by
          simp only [mul_sub, mul_assoc]
      _ = L 2 2 * bInv * (((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 1 2 * pyatovE2 q L)) := by
          rw [fracElim_with_bp q L hL]
      _ = ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 2 2 * (bInv * L 1 2) * pyatovE2 q L) := by
          simp only [mul_smul_comm, mul_assoc]
      _ = ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 2 2 * pyatovE2 q L) := by rw [hb₂, mul_one]
  calc L 2 0 * T1 - L 2 2 * bInv * L 1 0 * T1 - (L 2 1 * T2 - L 2 2 * bInv * L 1 1 * T2)
      = L 2 0 * T1 - L 2 1 * T2 - (L 2 2 * bInv * L 1 0 * T1 - L 2 2 * bInv * L 1 1 * T2) := by
        abel
    _ = L 2 0 * T1 - L 2 1 * T2 - ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 2 2 * pyatovE2 q L) := by
        rw [helim]

/-- Fraction-free formula for `Y` (`main.tex:333`) requiring only `IsUnit (L 0 2)` and
`IsUnit (quasiI2 L)`. -/
theorem prodY_eq_fractionFree (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A)
    (hL : L.IsReflectionMatrix q) (hcp : IsUnit (L 0 2)) (hI2 : IsUnit (quasiI2 L)) :
    prodY L =
      L 2 0 * (L 1 1 * L 0 2 - ((q⁻¹ : R₀ˣ) : R₀) • (L 1 2 * L 0 1)) -
        L 2 1 * (L 1 0 * L 0 2 - ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 1 2 * L 0 0)) -
        ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 2 2 * pyatovE2 q L) := by
  let cInv := Ring.inverse (L 0 2)
  have hc₂ : cInv * L 0 2 = 1 := Ring.inverse_mul_cancel _ hcp
  rw [prodY_eq_expanded_upperRight q L hL hcp hI2, sub_mul, sub_mul]
  let T1 := L 1 1 * L 0 2 - ((q⁻¹ : R₀ˣ) : R₀) • (L 1 2 * L 0 1)
  let T2 := L 1 0 * L 0 2 - ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 1 2 * L 0 0)
  have helim : L 2 2 * cInv * L 0 0 * T1 - L 2 2 * cInv * L 0 1 * T2 =
      ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 2 2 * pyatovE2 q L) := by
    calc L 2 2 * cInv * L 0 0 * T1 - L 2 2 * cInv * L 0 1 * T2
        = L 2 2 * cInv * (L 0 0 * T1 - L 0 1 * T2) := by
          simp only [mul_sub, mul_assoc]
      _ = L 2 2 * cInv * (((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 0 2 * pyatovE2 q L)) := by
          rw [fracElim_without_bp q L hL]
      _ = ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 2 2 * (cInv * L 0 2) * pyatovE2 q L) := by
          simp only [mul_smul_comm, mul_assoc]
      _ = ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 2 2 * pyatovE2 q L) := by rw [hc₂, mul_one]
  calc L 2 0 * T1 - L 2 2 * cInv * L 0 0 * T1 - (L 2 1 * T2 - L 2 2 * cInv * L 0 1 * T2)
      = L 2 0 * T1 - L 2 1 * T2 - (L 2 2 * cInv * L 0 0 * T1 - L 2 2 * cInv * L 0 1 * T2) := by
        abel
    _ = L 2 0 * T1 - L 2 1 * T2 - ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (L 2 2 * pyatovE2 q L) := by
        rw [helim]

/-- Identification `pyatovE2 q L = gpsElement2Sub q L`. -/
theorem pyatovE2_eq_gpsElement2Sub (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A) :
    pyatovE2 q L = gpsElement2Sub q L := by
  rw [pyatovE2_def, gpsElement2Sub_def, heckeLam_def, mul_sub, mul_smul_comm]
  abel

/-- Identification `pyatovE3 q L = gpsElement3 q L` (`main.tex:339–348`) for any `3 × 3`
reflection matrix `L`. -/
theorem pyatovE3_eq_gpsElement3 (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A)
    (hL : L.IsReflectionMatrix q) :
    pyatovE3 q L = gpsElement3 q L := by
  have hrules := pbw3_rules_of_isPyatovPBW3 q L
    ((Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL)
  have h := NCPoly9.eval_eq_zero_of_normPoly q (vars3 L) hrules 4
    (subPoly pyatovE3Poly9 gpsElement3Poly9) pyatovE3_sub_gps_norm
  rw [NCPoly9.eval_def, eval_subPoly, eval_pyatovE3Poly9, eval_gpsElement3Poly9,
    sub_eq_zero] at h
  exact h

/-- Identification `pyatovE3 q L = ReflectionEquation.quantumDet q L` (`main.tex:339–348`) for
any `3 × 3` reflection matrix `L`. -/
theorem pyatovE3_eq_quantumDet (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A)
    (hL : L.IsReflectionMatrix q) :
    pyatovE3 q L = quantumDet q L :=
  (pyatovE3_eq_gpsElement3 q L hL).trans (quantumDet_fin_three q L hL).symm

/-- **Lemma 2.4** (`\label{center}`, `main.tex:334–349`): `Y = -q² e₃^{(3)}` whenever `L 0 2`
and `quasiI2 L` are units (in particular, whenever `c⁺, b⁺, I₂` are units). -/
theorem prodY_eq_neg_q_sq_smul_pyatovE3 (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A)
    (hL : L.IsReflectionMatrix q) (hcp : IsUnit (L 0 2)) (hI2 : IsUnit (quasiI2 L)) :
    prodY L = -((q : R₀) ^ 2 • pyatovE3 q L) := by
  have hrules := pbw3_rules_of_isPyatovPBW3 q L
    ((Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL)
  have h := NCPoly9.eval_eq_zero_of_normPoly q (vars3 L) hrules 6
    (addPoly prodYFracFreePoly9 (scalePoly (qPow 2) pyatovE3Poly9))
    prodY_add_q2_pyatovE3_norm
  rw [NCPoly9.eval_def, eval_addPoly, eval_scalePoly, LPoly.eval_qPow_two,
    eval_pyatovE3Poly9] at h
  have hff : NCPoly.eval q (vars3 L) prodYFracFreePoly9 = prodY L := by
    rw [prodY_eq_fractionFree q L hL hcp hI2]
    simp only [prodYFracFreePoly9, eval_subPoly, eval_mulPoly, eval_scalePoly, eval_var,
      LPoly.eval_qPow_neg_two, eval_f4Poly9, eval_f2Poly9, eval_pyatovE2Poly9,
      vars3_2, vars3_7, vars3_8]
  rw [hff] at h
  exact eq_neg_of_add_eq_zero_left h

/-- **Lemma 2.4** (`main.tex:334–349`): `Y = -q² quantumDet q L`. -/
theorem prodY_eq_neg_q_sq_smul_quantumDet (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A)
    (hL : L.IsReflectionMatrix q) (hcp : IsUnit (L 0 2)) (hI2 : IsUnit (quasiI2 L)) :
    prodY L = -((q : R₀) ^ 2 • quantumDet q L) := by
  rw [prodY_eq_neg_q_sq_smul_pyatovE3 q L hL hcp hI2, pyatovE3_eq_quantumDet q L hL]

/-- Centrality of `-q² e₃^{(3)}` in the unlocalized algebra `REAlg3 q` (`main.tex:335–342`). -/
theorem neg_q_sq_smul_pyatovE3_mem_center (q : R₀ˣ) :
    -((q : R₀) ^ 2 • pyatovE3 q (genMat3 q)) ∈ Subalgebra.center R₀ (REAlg3 q) := by
  rw [pyatovE3_eq_gpsElement3 q (genMat3 q) (isReflectionMatrix_genMat3 q), genMat3_def]
  exact Subalgebra.neg_mem _ (Subalgebra.smul_mem _ (gpsElement3_mem_center q) _)

/-- Identification `locY q = locMap3 q (-q² e₃^{(3)})` in `LocREAlgebra3 q`. -/
theorem locY_eq_locMap3_pyatovE3 (q : R₀ˣ) :
    locY (R₀ := R₀) q = locMap3 q (-((q : R₀) ^ 2 • pyatovE3 q (genMat3 q))) := by
  rw [locY_def, prodY_eq_neg_q_sq_smul_pyatovE3 q (locMat3 q) (isReflectionMatrix_locMat3 q)
    (by simpa using isUnit_cp3 (R₀ := R₀) q)
    (by rw [← locI2_def]; exact isUnit_locI2 q)]
  rw [map_neg, map_smul, algHom_map_pyatovE3, locMap3_mapMatrix_genMat3]

/-- **Lemma 2.4** (`\label{center}`, `main.tex:334–349`): `locY q` lies in the center of
`LocREAlgebra3 q`. -/
theorem locY_mem_center (q : R₀ˣ) :
    locY (R₀ := R₀) q ∈ Subalgebra.center R₀ (LocREAlgebra3 q) := by
  rw [locY_eq_locMap3_pyatovE3]
  exact mem_center_locMap3 (neg_q_sq_smul_pyatovE3_mem_center q)

/-- Identification of `prodY` in `AntiDiagLocREAlgebra q 3` with the image of `-q² e₃^{(3)}`. -/
theorem antiDiag_prodY_eq_antiDiagLocMap_pyatovE3 (q : R₀ˣ) :
    prodY (antiDiagLocMat (R₀ := R₀) q 3) =
      antiDiagLocMap q 3 (-((q : R₀) ^ 2 • pyatovE3 q (genMat3 q))) := by
  rw [prodY_eq_neg_q_sq_smul_pyatovE3 q (antiDiagLocMat q 3)
    (isReflectionMatrix_antiDiagLocMat q 3)
    (isUnit_antiDiagLocMat_fin_three_cp q) (isUnit_antiDiag_quasiI2 q)]
  rw [map_neg, map_smul, algHom_map_pyatovE3, genMat3_def, antiDiagLocMat_def]

/-- **Lemma 2.4** in `AntiDiagLocREAlgebra q 3`: `prodY (antiDiagLocMat q 3)` lies in the
center. -/
theorem antiDiag_prodY_mem_center (q : R₀ˣ) :
    prodY (antiDiagLocMat (R₀ := R₀) q 3) ∈ Subalgebra.center R₀ (AntiDiagLocREAlgebra q 3) := by
  rw [antiDiag_prodY_eq_antiDiagLocMap_pyatovE3]
  exact mem_center_antiDiagLocMap (neg_q_sq_smul_pyatovE3_mem_center q)

end Lemma24

end Papers.arxiv_2406_07434

end
