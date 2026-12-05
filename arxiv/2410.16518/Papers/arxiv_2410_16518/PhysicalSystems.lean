module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Davide Tebaldi and Roberto Zanasi, "Residues in Partial Fraction Decomposition Applied to Pole
Sensitivity Analysis and Root Locus Construction", arXiv:2410.16518 (v1),
https://arxiv.org/abs/2410.16518 (DOI: 10.1109/LCSYS.2024.3511995). Original paper copyright
(c) 2024 Davide Tebaldi and Roberto Zanasi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2410_16518.PoleSensitivity
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Pole Sensitivity of Physical Systems to Their Own Parameters

This module formalizes Section V of Tebaldi and Zanasi (`arXiv:2410.16518v1`):

1. **Parameterized dynamical systems, Mason determinant, and Power-Oriented Graphs (POG)**:
   - `PoleSensitivity.ParamPlant`: a parameterized linear dynamical system `S(h)` specified by its
     characteristic polynomial `Δ(s, h)` and Mason determinant denominator `D_M(s, h)`.
   - `PoleSensitivity.PogNetwork`: an `m`-port Power-Oriented Graph impedance network
     `Z(s) = diag(L_i s + R_i) + J` with skew-symmetric interconnection matrix `Jᵀ = -J`,
     modeling energy-storing (`storage`), energy-dissipating (`dissipation`), and
     energy-converting (`interconn`) physical elements.
2. **Parametric structure of the characteristic polynomial (Property 2)**:
   - `PoleSensitivity.pogCharPoly_linear_in_dynamic` and
     `PoleSensitivity.pogCharPoly_linear_in_static`: every dynamic and static parameter enters
     `Δ(s, h)` affinely (degree `≤ 1`), unconditionally for any number of ports `m`.
   - `PoleSensitivity.pogCharPoly_linear_in_sq_of_signFlip` and
     `PoleSensitivity.pogCharPoly_linear_in_sq_fin3`: every connection parameter enters `Δ(s, h)`
     affinely through its square `k^2` whenever a diagonal sign involution reverses the coupling
     edge while preserving all remaining couplings (and unconditionally for `m = 3`).
   - `PoleSensitivity.errata_property2_cycle_counterexample`: explicit 4-port POG network with a
     4-cycle where `Δ(s, k) = (s + 1)^4 + (k^2 + 3)(s + 1)^2 + (k - 1)^2` contains a nonzero linear
     term `-2k`.
3. **General parametric pole sensitivity (Theorem 2)**:
   - `PoleSensitivity.poleSensitivity_param_general` and
     `PoleSensitivity.poleSensitivity_param_monic`: for any polynomial parameter dependence `P`,
     the pole velocity `dp_j / dh_i` equals `-simplePoleResidue (∂Δ / ∂h_i) Δ p_j`.
   - Specializations to linear parameters (`poleSensitivity_linearParam`), quadratic parameters
     (`poleSensitivity_quadraticParam`), and POG storage/dissipation/connection parameters.
4. **DC electric motor case study**:
   - `PoleSensitivity.DcMotorParams`, `PoleSensitivity.dcMotorPog_charPoly`,
     `PoleSensitivity.dcMotor_masonDet_eq`: exact characteristic polynomial
     `Δ(s) = (Ls + R)(Js + b) + K_e^2` and Mason determinant `1 + K_e^2 / ((Ls + R)(Js + b))`.
   - Exact formulas for all five sensitivity transfer functions `G₁, ..., G₅`, pole sensitivity
     theorems, the benchmark parameter set `(L, R, J, b, K_e) = (0.005, 1, 0.010, 0.002, 0.96)`,
     and `PoleSensitivity.errata_dcMotor_nonmonic_counterexample` illustrating the leading
     coefficient `L * J ≠ 1` in the cover-up formula.

## Main declarations

- `PoleSensitivity.ParamPlant`, `PoleSensitivity.PogNetwork`.
- `PoleSensitivity.pogCharPoly_linear_in_dynamic`, `PoleSensitivity.pogCharPoly_linear_in_static`,
  `PoleSensitivity.pogCharPoly_linear_in_sq_of_signFlip`,
  `PoleSensitivity.pogCharPoly_linear_in_sq_fin3`.
- `PoleSensitivity.poleSensitivity_param_general`, `PoleSensitivity.poleSensitivity_param_monic`,
  `PoleSensitivity.poleSensitivity_pog_storage`, `PoleSensitivity.poleSensitivity_pog_dissipation`,
  `PoleSensitivity.poleSensitivity_pog_connection`.
- `PoleSensitivity.DcMotorParams`, `PoleSensitivity.DcMotorParams.toPogNetwork_charPoly`,
  `PoleSensitivity.DcMotorParams.masonDet_eq`, `PoleSensitivity.dcMotorBenchmark`,
  `PoleSensitivity.dcMotorBenchmark_poles`.
- `PoleSensitivity.errata_property2_cycle_counterexample`,
  `PoleSensitivity.errata_dcMotor_nonmonic_counterexample`.
-/

@[expose] public section

open scoped BigOperators
open Polynomial Complex Matrix

namespace Papers.arxiv_2410_16518.PoleSensitivity

/-! ### 1. Parameterized Dynamical Systems and Power-Oriented Graph Networks -/

/-- A linear dynamical physical system parameterized by `h : ι → ℂ`, represented by its
characteristic polynomial `Δ(s, h)` and Mason determinant denominator `D_M(s, h)`. -/
@[ext]
structure ParamPlant (ι : Type*) where
  /-- Characteristic polynomial `Δ(s, h) ∈ ℂ[X]`. -/
  charPoly : (ι → ℂ) → ℂ[X]
  /-- Denominator polynomial `D_M(s, h) ∈ ℂ[X]` of the Mason determinant `M(s, h) = Δ / D_M`. -/
  masonDen : (ι → ℂ) → ℂ[X]

namespace ParamPlant

/-- Mason determinant `M(s, h) = Δ(s, h) / D_M(s, h)` of a parameterized block scheme. -/
noncomputable def masonDet {ι : Type*} (sys : ParamPlant ι) (h : ι → ℂ) (s : ℂ) : ℂ :=
  (sys.charPoly h).eval s / (sys.masonDen h).eval s

@[simp]
theorem masonDet_def {ι : Type*} (sys : ParamPlant ι) (h : ι → ℂ) (s : ℂ) :
    sys.masonDet h s = (sys.charPoly h).eval s / (sys.masonDen h).eval s :=
  rfl

/-- Characterization of the characteristic polynomial as the numerator of the Mason determinant. -/
theorem charPoly_eq_masonDet_mul {ι : Type*} (sys : ParamPlant ι) (h : ι → ℂ) (s : ℂ)
    (hDen : (sys.masonDen h).eval s ≠ 0) :
    (sys.charPoly h).eval s = sys.masonDet h s * (sys.masonDen h).eval s := by
  rw [masonDet_def, div_mul_cancel₀ _ hDen]

/-- Input-output transfer function `G_{ij}(s, h) = N_{ij}(s, h) / Δ(s, h)`. -/
noncomputable def ioTransfer {ι : Type*} (sys : ParamPlant ι) (N : (ι → ℂ) → ℂ[X])
    (h : ι → ℂ) (s : ℂ) : ℂ :=
  (N h).eval s / (sys.charPoly h).eval s

@[simp]
theorem ioTransfer_def {ι : Type*} (sys : ParamPlant ι) (N : (ι → ℂ) → ℂ[X])
    (h : ι → ℂ) (s : ℂ) :
    sys.ioTransfer N h s = (N h).eval s / (sys.charPoly h).eval s :=
  rfl

/-- Parameter sensitivity transfer function `G_i(s, h_i) = \bar{N}_i(s, h_i) / Δ(s, h_i)`. -/
noncomputable def sensitivityTF {ι : Type*} (sys : ParamPlant ι) (Nbar : ℂ[X])
    (h : ι → ℂ) (s : ℂ) : ℂ :=
  Nbar.eval s / (sys.charPoly h).eval s

@[simp]
theorem sensitivityTF_def {ι : Type*} (sys : ParamPlant ι) (Nbar : ℂ[X])
    (h : ι → ℂ) (s : ℂ) :
    sys.sensitivityTF Nbar h s = Nbar.eval s / (sys.charPoly h).eval s :=
  rfl

end ParamPlant

/-- Skew-symmetric matrix update replacing entry `(p, q)` by `k` and `(q, p)` by `-k`. -/
def skewUpdate {m : ℕ} (J : Matrix (Fin m) (Fin m) ℂ) (p q : Fin m) (k : ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦
    if i = p ∧ j = q then k else if i = q ∧ j = p then -k else J i j

@[simp]
theorem skewUpdate_apply {m : ℕ} (J : Matrix (Fin m) (Fin m) ℂ) (p q : Fin m) (k : ℂ)
    (i j : Fin m) :
    skewUpdate J p q k i j =
      if i = p ∧ j = q then k else if i = q ∧ j = p then -k else J i j :=
  rfl

theorem skewUpdate_transpose {m : ℕ} {J : Matrix (Fin m) (Fin m) ℂ} (hSkew : Jᵀ = -J)
    {p q : Fin m} (hpq : p ≠ q) (k : ℂ) :
    (skewUpdate J p q k)ᵀ = -skewUpdate J p q k := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewUpdate_apply]
  by_cases hij1 : j = p ∧ i = q
  · rcases hij1 with ⟨rfl, rfl⟩
    simp [hpq.symm]
  · by_cases hij2 : j = q ∧ i = p
    · rcases hij2 with ⟨rfl, rfl⟩
      simp [hpq]
    · have h1 : ¬ (i = p ∧ j = q) := fun h ↦ hij2 ⟨h.2, h.1⟩
      have h2 : ¬ (i = q ∧ j = p) := fun h ↦ hij1 ⟨h.2, h.1⟩
      have hJ : J j i = -J i j := by
        have h := congrFun (congrFun hSkew i) j
        simpa using h
      simp [hij1, hij2, h1, h2, hJ]

/-- An `m`-port Power-Oriented Graph (POG) linear physical system characterized by diagonal
energy-storage coefficients `storage`, diagonal energy-dissipation coefficients `dissipation`,
and a skew-symmetric energy-converting interconnection matrix `interconn`. -/
@[ext]
structure PogNetwork (m : ℕ) where
  /-- Dynamic energy-storage parameters `L_i` (e.g. inductances, inertias). -/
  storage : Fin m → ℂ
  /-- Static energy-dissipation parameters `R_i` (e.g. resistances, friction coefficients). -/
  dissipation : Fin m → ℂ
  /-- Energy-converting interconnection matrix `J` with `Jᵀ = -J`. -/
  interconn : Matrix (Fin m) (Fin m) ℂ
  /-- Skew-symmetry of the energy-converting interconnection matrix `Jᵀ = -J`. -/
  skew : interconnᵀ = -interconn

namespace PogNetwork

/-- The `m × m` polynomial impedance matrix `Z(s) = diag(L_i s + R_i) + J` of a POG network. -/
noncomputable def pogMatrix {m : ℕ} (P : PogNetwork m) : Matrix (Fin m) (Fin m) ℂ[X] :=
  Matrix.diagonal (fun i ↦ C (P.storage i) * X + C (P.dissipation i)) +
    P.interconn.map C

@[simp]
theorem pogMatrix_apply {m : ℕ} (P : PogNetwork m) (i j : Fin m) :
    P.pogMatrix i j =
      (if i = j then C (P.storage i) * X + C (P.dissipation i) else 0) +
        C (P.interconn i j) := by
  simp [pogMatrix, Matrix.diagonal_apply]

/-- Characteristic polynomial `Δ(s) = det(diag(L_i s + R_i) + J)` of a POG network. -/
noncomputable def pogCharPoly {m : ℕ} (P : PogNetwork m) : ℂ[X] :=
  P.pogMatrix.det

@[simp]
theorem pogCharPoly_def {m : ℕ} (P : PogNetwork m) :
    P.pogCharPoly = P.pogMatrix.det :=
  rfl

/-- Updates a single dynamic storage parameter `storage i` to `t : ℂ`. -/
def withStorage {m : ℕ} (P : PogNetwork m) (i : Fin m) (t : ℂ) : PogNetwork m where
  storage := Function.update P.storage i t
  dissipation := P.dissipation
  interconn := P.interconn
  skew := P.skew

/-- Updates a single static dissipation parameter `dissipation i` to `t : ℂ`. -/
def withDissipation {m : ℕ} (P : PogNetwork m) (i : Fin m) (t : ℂ) : PogNetwork m where
  storage := P.storage
  dissipation := Function.update P.dissipation i t
  interconn := P.interconn
  skew := P.skew

/-- Updates a single connection parameter on pair `(p, q)` (`p ≠ q`) to `k : ℂ`. -/
def withConnection {m : ℕ} (P : PogNetwork m) (p q : Fin m) (k : ℂ) (hpq : p ≠ q) :
    PogNetwork m where
  storage := P.storage
  dissipation := P.dissipation
  interconn := skewUpdate P.interconn p q k
  skew := skewUpdate_transpose P.skew hpq k

private theorem exists_affine_sum_univ {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ[X]) (hf : ∀ j ∈ s, ∃ a b : ℂ[X], ∀ t : ℂ, f j t = a + C t * b) :
    ∃ A B : ℂ[X], ∀ t : ℂ, (∑ j ∈ s, f j t) = A + C t * B := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨0, 0, fun _ ↦ by simp⟩
  | insert j s hj ih =>
    rcases hf j (Finset.mem_insert_self j s) with ⟨a, b, hab⟩
    rcases ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)) with ⟨A, B, hAB⟩
    refine ⟨a + A, b + B, fun t ↦ ?_⟩
    rw [Finset.sum_insert hj, hab t, hAB t, mul_add]
    ring

private theorem exists_quad_sum_univ {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ[X])
    (hf : ∀ j ∈ s, ∃ a b c : ℂ[X], ∀ t : ℂ, f j t = a + C t * b + C (t ^ 2) * c) :
    ∃ A B C' : ℂ[X], ∀ t : ℂ, (∑ j ∈ s, f j t) = A + C t * B + C (t ^ 2) * C' := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨0, 0, 0, fun _ ↦ by simp⟩
  | insert j s hj ih =>
    rcases hf j (Finset.mem_insert_self j s) with ⟨a, b, c, habc⟩
    rcases ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)) with ⟨A, B, C', hABC⟩
    refine ⟨a + A, b + B, c + C', fun t ↦ ?_⟩
    rw [Finset.sum_insert hj, habc t, hABC t, mul_add, mul_add]
    ring

/-! ### 2. Parametric Dependence of the Characteristic Polynomial (Property 2) -/

/-- Linearity of `pogCharPoly` in any single dynamic storage parameter `L_i`: for every
`P : PogNetwork m` and index `i : Fin m`, `Δ(s, L_i) = D_i(s) + L_i * N_i(s)`. -/
theorem pogCharPoly_linear_in_dynamic {m : ℕ} (P : PogNetwork m) (i : Fin m) :
    ∃ D N : ℂ[X], ∀ t : ℂ, (P.withStorage i t).pogCharPoly = D + C t * N := by
  cases m with
  | zero =>
    exact Fin.elim0 i
  | succ n =>
    simp only [pogCharPoly_def]
    have hDet : ∀ t : ℂ, (P.withStorage i t).pogMatrix.det =
        ∑ j : Fin (n + 1), (-1 : ℂ[X]) ^ (i.val + j.val) *
          (P.withStorage i t).pogMatrix i j *
          ((P.withStorage i t).pogMatrix.submatrix i.succAbove j.succAbove).det :=
      fun t ↦ Matrix.det_succ_row (P.withStorage i t).pogMatrix i
    have hTerm : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))),
        ∃ a b : ℂ[X], ∀ t : ℂ,
          (-1 : ℂ[X]) ^ (i.val + j.val) * (P.withStorage i t).pogMatrix i j *
            ((P.withStorage i t).pogMatrix.submatrix i.succAbove j.succAbove).det =
            a + C t * b := by
      intro j _
      have hSubConst : ∀ t : ℂ,
          (P.withStorage i t).pogMatrix.submatrix i.succAbove j.succAbove =
            P.pogMatrix.submatrix i.succAbove j.succAbove := by
        intro t
        ext r c
        have hri : i.succAbove r ≠ i := Fin.succAbove_ne i r
        simp [pogMatrix_apply, withStorage, hri]
      by_cases hji : i = j
      · subst hji
        refine ⟨(-1 : ℂ[X]) ^ (i.val + i.val) * (C (P.dissipation i) + C (P.interconn i i)) *
            (P.pogMatrix.submatrix i.succAbove i.succAbove).det,
          (-1 : ℂ[X]) ^ (i.val + i.val) * X *
            (P.pogMatrix.submatrix i.succAbove i.succAbove).det, fun t ↦ ?_⟩
        rw [hSubConst t]
        simp only [pogMatrix_apply, withStorage, Function.update_self, ↓reduceIte]
        ring
      · refine ⟨(-1 : ℂ[X]) ^ (i.val + j.val) * C (P.interconn i j) *
            (P.pogMatrix.submatrix i.succAbove j.succAbove).det, 0, fun t ↦ ?_⟩
        rw [hSubConst t]
        simp only [pogMatrix_apply, withStorage, hji, ↓reduceIte, zero_add, mul_zero, add_zero]
    rcases exists_affine_sum_univ Finset.univ _ hTerm with ⟨D, N, hDN⟩
    exact ⟨D, N, fun t ↦ (hDet t).trans (hDN t)⟩

/-- Linearity of `pogCharPoly` in any single static dissipation parameter `R_i`: for every
`P : PogNetwork m` and index `i : Fin m`, `Δ(s, R_i) = D_i(s) + R_i * N_i(s)`. -/
theorem pogCharPoly_linear_in_static {m : ℕ} (P : PogNetwork m) (i : Fin m) :
    ∃ D N : ℂ[X], ∀ t : ℂ, (P.withDissipation i t).pogCharPoly = D + C t * N := by
  cases m with
  | zero =>
    exact Fin.elim0 i
  | succ n =>
    simp only [pogCharPoly_def]
    have hDet : ∀ t : ℂ, (P.withDissipation i t).pogMatrix.det =
        ∑ j : Fin (n + 1), (-1 : ℂ[X]) ^ (i.val + j.val) *
          (P.withDissipation i t).pogMatrix i j *
          ((P.withDissipation i t).pogMatrix.submatrix i.succAbove j.succAbove).det :=
      fun t ↦ Matrix.det_succ_row (P.withDissipation i t).pogMatrix i
    have hTerm : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))),
        ∃ a b : ℂ[X], ∀ t : ℂ,
          (-1 : ℂ[X]) ^ (i.val + j.val) * (P.withDissipation i t).pogMatrix i j *
            ((P.withDissipation i t).pogMatrix.submatrix i.succAbove j.succAbove).det =
            a + C t * b := by
      intro j _
      have hSubConst : ∀ t : ℂ,
          (P.withDissipation i t).pogMatrix.submatrix i.succAbove j.succAbove =
            P.pogMatrix.submatrix i.succAbove j.succAbove := by
        intro t
        ext r c
        have hri : i.succAbove r ≠ i := Fin.succAbove_ne i r
        simp [pogMatrix_apply, withDissipation, hri]
      by_cases hji : i = j
      · subst hji
        refine ⟨(-1 : ℂ[X]) ^ (i.val + i.val) *
            (C (P.storage i) * X + C (P.interconn i i)) *
            (P.pogMatrix.submatrix i.succAbove i.succAbove).det,
          (-1 : ℂ[X]) ^ (i.val + i.val) *
            (P.pogMatrix.submatrix i.succAbove i.succAbove).det, fun t ↦ ?_⟩
        rw [hSubConst t]
        simp only [pogMatrix_apply, withDissipation, Function.update_self, ↓reduceIte]
        ring
      · refine ⟨(-1 : ℂ[X]) ^ (i.val + j.val) * C (P.interconn i j) *
            (P.pogMatrix.submatrix i.succAbove j.succAbove).det, 0, fun t ↦ ?_⟩
        rw [hSubConst t]
        simp only [pogMatrix_apply, withDissipation, hji, ↓reduceIte, zero_add, mul_zero,
          add_zero]
    rcases exists_affine_sum_univ Finset.univ _ hTerm with ⟨D, N, hDN⟩
    exact ⟨D, N, fun t ↦ (hDet t).trans (hDN t)⟩

private theorem pogCharPoly_withConnection_quad {m : ℕ} (P : PogNetwork m)
    (p q : Fin m) (hpq : p ≠ q) :
    ∃ A B C' : ℂ[X], ∀ k : ℂ,
      (P.withConnection p q k hpq).pogCharPoly = A + C k * B + C (k ^ 2) * C' := by
  classical
  simp only [pogCharPoly_def]
  have hDet : ∀ k : ℂ, (P.withConnection p q k hpq).pogMatrix.det =
      ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℂ[X]) *
        ∏ i : Fin m, (P.withConnection p q k hpq).pogMatrix (σ i) i :=
    fun k ↦ Matrix.det_apply' _
  let S : Finset (Fin m) := {p, q}
  have hSub : S ⊆ Finset.univ := Finset.subset_univ S
  have hPermTerm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))),
      ∃ a b c : ℂ[X], ∀ k : ℂ,
        (Equiv.Perm.sign σ : ℂ[X]) *
          ∏ i : Fin m, (P.withConnection p q k hpq).pogMatrix (σ i) i =
          a + C k * b + C (k ^ 2) * c := by
    intro σ _
    have hOther : ∀ k : ℂ,
        (∏ i ∈ Finset.univ \ S, (P.withConnection p q k hpq).pogMatrix (σ i) i) =
          ∏ i ∈ Finset.univ \ S, P.pogMatrix (σ i) i := by
      intro k
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hiNotS : i ∉ S := (Finset.mem_sdiff.mp hi).2
      have hip : i ≠ p := fun h ↦ hiNotS (by simp [S, h])
      have hiq : i ≠ q := fun h ↦ hiNotS (by simp [S, h])
      simp [pogMatrix_apply, withConnection, skewUpdate_apply, hip, hiq]
    have hEntryAffine : ∀ i : Fin m,
        ∃ u v : ℂ[X], ∀ k : ℂ,
          (P.withConnection p q k hpq).pogMatrix (σ i) i = u + C k * v := by
      intro i
      by_cases h1 : σ i = p ∧ i = q
      · rcases h1 with ⟨hσ, rfl⟩
        refine ⟨0, 1, fun k ↦ ?_⟩
        simp [pogMatrix_apply, withConnection, skewUpdate_apply, hσ, hpq]
      · by_cases h2 : σ i = q ∧ i = p
        · rcases h2 with ⟨hσ, rfl⟩
          refine ⟨0, -1, fun k ↦ ?_⟩
          simp [pogMatrix_apply, withConnection, skewUpdate_apply, hσ, hpq.symm]
        · refine ⟨(if σ i = i then C (P.storage (σ i)) * X + C (P.dissipation (σ i)) else 0) +
              C (P.interconn (σ i) i),
            0, fun k ↦ ?_⟩
          simp [pogMatrix_apply, withConnection, skewUpdate_apply, h1, h2]
    rcases hEntryAffine p with ⟨up, vp, hvp⟩
    rcases hEntryAffine q with ⟨uq, vq, hvq⟩
    let rest : ℂ[X] :=
      (Equiv.Perm.sign σ : ℂ[X]) * ∏ i ∈ Finset.univ \ S, P.pogMatrix (σ i) i
    refine ⟨rest * (up * uq), rest * (up * vq + vp * uq), rest * (vp * vq), fun k ↦ ?_⟩
    have hSplit : (∏ i : Fin m, (P.withConnection p q k hpq).pogMatrix (σ i) i) =
        ((P.withConnection p q k hpq).pogMatrix (σ p) p *
          (P.withConnection p q k hpq).pogMatrix (σ q) q) *
        ∏ i ∈ Finset.univ \ S, (P.withConnection p q k hpq).pogMatrix (σ i) i := by
      rw [← Finset.prod_sdiff hSub, Finset.prod_pair hpq, mul_comm]
    rw [hSplit, hOther k, hvp k, hvq k]
    simp only [map_pow]
    dsimp [rest]
    ring
  rcases exists_quad_sum_univ Finset.univ _ hPermTerm with ⟨A, B, C', hABC⟩
  exact ⟨A, B, C', fun k ↦ (hDet k).trans (hABC k)⟩

/-- Quadratic dependence of `pogCharPoly` on a connection parameter `k` between ports `(p, q)`
whenever there exists a diagonal sign involution `ε : Fin m → ℂ` (`ε i ^ 2 = 1`) reversing the
sign of `(p, q)` (`ε p * ε q = -1`) and preserving all remaining interconnection entries:
`Δ(s, k) = D(s) + k^2 * N(s)`. -/
theorem pogCharPoly_linear_in_sq_of_signFlip {m : ℕ} (P : PogNetwork m)
    (p q : Fin m) (hpq : p ≠ q) (ε : Fin m → ℂ)
    (hSq : ∀ i : Fin m, ε i ^ 2 = 1)
    (hFlip : ε p * ε q = -1)
    (hPres : ∀ i j : Fin m, ¬ (i = p ∧ j = q) → ¬ (i = q ∧ j = p) →
      ε i * P.interconn i j * ε j = P.interconn i j) :
    ∃ D N : ℂ[X], ∀ k : ℂ,
      (P.withConnection p q k hpq).pogCharPoly = D + C (k ^ 2) * N := by
  have hEven : ∀ k : ℂ,
      (P.withConnection p q (-k) hpq).pogCharPoly =
        (P.withConnection p q k hpq).pogCharPoly := by
    intro k
    let S : Matrix (Fin m) (Fin m) ℂ[X] := Matrix.diagonal (fun i ↦ C (ε i))
    have hMat : S * (P.withConnection p q k hpq).pogMatrix * S =
        (P.withConnection p q (-k) hpq).pogMatrix := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [S, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq,
        pogMatrix_apply, withConnection, skewUpdate_apply]
      by_cases hij : i = j
      · subst hij
        have h1 : ¬ (i = p ∧ i = q) := fun h ↦ hpq (h.1.symm.trans h.2)
        have h2 : ¬ (i = q ∧ i = p) := fun h ↦ hpq (h.2.symm.trans h.1)
        have hP := hPres i i h1 h2
        have hSqC : C (ε i) * C (ε i) = (1 : ℂ[X]) := by
          rw [← map_mul, ← sq, hSq i, map_one]
        have hPC : C (ε i) * C (P.interconn i i) * C (ε i) = C (P.interconn i i) := by
          rw [← map_mul, ← map_mul, hP]
        simp only [h1, h2, ↓reduceIte]
        calc
          C (ε i) * (C (P.storage i) * X + C (P.dissipation i) + C (P.interconn i i)) * C (ε i)
              = (C (ε i) * C (ε i)) * (C (P.storage i) * X + C (P.dissipation i)) +
                  C (ε i) * C (P.interconn i i) * C (ε i) := by ring
          _ = C (P.storage i) * X + C (P.dissipation i) + C (P.interconn i i) := by
                rw [hSqC, one_mul, hPC]
      · simp only [hij, ↓reduceIte, zero_add]
        by_cases h1 : i = p ∧ j = q
        · have h2 : ¬ (i = q ∧ j = p) := fun h ↦ hpq (h1.1.symm.trans h.1)
          simp only [h1.1, h1.2, and_self, ↓reduceIte]
          rw [← map_mul, ← map_mul, mul_right_comm, hFlip, neg_one_mul, map_neg]
        · by_cases h2 : i = q ∧ j = p
          · simp only [h1, ↓reduceIte]
            simp only [h2, and_self, ↓reduceIte]
            rw [← map_mul, ← map_mul, mul_comm (ε q * -k) (ε p), ← mul_assoc, hFlip,
              neg_one_mul, neg_neg]
          · have hP := hPres i j h1 h2
            simp only [h1, h2, ↓reduceIte]
            rw [← map_mul, ← map_mul, hP]
    have hDetS : S.det * S.det = (1 : ℂ[X]) := by
      have hTermSq : ∀ i : Fin m, C (ε i) * C (ε i) = (1 : ℂ[X]) :=
        fun i ↦ by rw [← map_mul, ← sq, hSq i, map_one]
      rw [Matrix.det_diagonal, ← Finset.prod_mul_distrib]
      simp [hTermSq]
    calc
      (P.withConnection p q (-k) hpq).pogCharPoly
          = (P.withConnection p q (-k) hpq).pogMatrix.det := rfl
      _ = (S * (P.withConnection p q k hpq).pogMatrix * S).det := by rw [hMat]
      _ = (S.det * S.det) * (P.withConnection p q k hpq).pogMatrix.det := by
            rw [Matrix.det_mul, Matrix.det_mul]
            ring
      _ = (P.withConnection p q k hpq).pogCharPoly := by rw [hDetS, one_mul, pogCharPoly_def]
  rcases pogCharPoly_withConnection_quad P p q hpq with ⟨A, B, C', hABC⟩
  have h1 := hABC 1
  have hm1 := hABC (-1)
  have hEq1 : (P.withConnection p q (-1) hpq).pogCharPoly =
      (P.withConnection p q 1 hpq).pogCharPoly := hEven 1
  rw [h1, hm1] at hEq1
  have h2B : (2 : ℂ[X]) * B = 0 := by
    have hDiff : (A + C (-1 : ℂ) * B + C ((-1 : ℂ) ^ 2) * C') -
        (A + C (1 : ℂ) * B + C ((1 : ℂ) ^ 2) * C') = 0 := sub_eq_zero.mpr hEq1
    have hSimp : (A + C (-1 : ℂ) * B + C ((-1 : ℂ) ^ 2) * C') -
        (A + C (1 : ℂ) * B + C ((1 : ℂ) ^ 2) * C') = -(2 * B) := by
      simp only [map_neg, neg_sq, one_pow, map_one]
      ring
    rw [hSimp, neg_eq_zero] at hDiff
    exact hDiff
  have hB0 : B = 0 := (mul_eq_zero.mp h2B).resolve_left (by norm_num)
  refine ⟨A, C', fun k ↦ ?_⟩
  rw [hABC k, hB0, mul_zero, add_zero]

private theorem skew_fin3_diag_zero {J : Matrix (Fin 3) (Fin 3) ℂ} (hSkew : Jᵀ = -J)
    (i : Fin 3) : J i i = 0 := by
  have h : J i i = -J i i := by
    have h1 := congrFun (congrFun hSkew i) i
    simpa using h1
  have h2 : (2 : ℂ) * J i i = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private theorem skew_fin3_symm {J : Matrix (Fin 3) (Fin 3) ℂ} (hSkew : Jᵀ = -J)
    (i j : Fin 3) : J j i = -J i j := by
  have h := congrFun (congrFun hSkew i) j
  simpa using h

/-- Closed-form characteristic polynomial of any 3-port POG network, showing that the two
3-cycles cancel identically and only the squared off-diagonal couplings `J_{12}^2`, `J_{02}^2`,
`J_{01}^2` appear. -/
theorem pogCharPoly_fin3_eq (P : PogNetwork 3) :
    P.pogCharPoly =
      (C (P.storage 0) * X + C (P.dissipation 0)) *
      (C (P.storage 1) * X + C (P.dissipation 1)) *
      (C (P.storage 2) * X + C (P.dissipation 2)) +
      C (P.interconn 1 2 ^ 2) * (C (P.storage 0) * X + C (P.dissipation 0)) +
      C (P.interconn 0 2 ^ 2) * (C (P.storage 1) * X + C (P.dissipation 1)) +
      C (P.interconn 0 1 ^ 2) * (C (P.storage 2) * X + C (P.dissipation 2)) := by
  rw [pogCharPoly_def, Matrix.det_fin_three]
  simp only [pogMatrix_apply, ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide, zero_add]
  rw [skew_fin3_diag_zero P.skew 0, skew_fin3_diag_zero P.skew 1, skew_fin3_diag_zero P.skew 2,
    skew_fin3_symm P.skew 0 1, skew_fin3_symm P.skew 0 2, skew_fin3_symm P.skew 1 2]
  simp only [map_zero, add_zero, map_neg, map_pow]
  ring

/-- Unconditional quadratic dependence of `pogCharPoly` on any single connection parameter for
every 3-port POG network `P : PogNetwork 3`. -/
theorem pogCharPoly_linear_in_sq_fin3 (P : PogNetwork 3) (p q : Fin 3) (hpq : p ≠ q) :
    ∃ D N : ℂ[X], ∀ k : ℂ,
      (P.withConnection p q k hpq).pogCharPoly = D + C (k ^ 2) * N := by
  let Z₀ := C (P.storage 0) * X + C (P.dissipation 0)
  let Z₁ := C (P.storage 1) * X + C (P.dissipation 1)
  let Z₂ := C (P.storage 2) * X + C (P.dissipation 2)
  fin_cases p <;> fin_cases q
  · exact False.elim (hpq rfl)
  · refine ⟨Z₀ * Z₁ * Z₂ + C (P.interconn 1 2 ^ 2) * Z₀ + C (P.interconn 0 2 ^ 2) * Z₁,
      Z₂, fun k ↦ ?_⟩
    rw [pogCharPoly_fin3_eq]
    simp [withConnection, skewUpdate_apply, Z₀, Z₁, Z₂]
  · refine ⟨Z₀ * Z₁ * Z₂ + C (P.interconn 1 2 ^ 2) * Z₀ + C (P.interconn 0 1 ^ 2) * Z₂,
      Z₁, fun k ↦ ?_⟩
    rw [pogCharPoly_fin3_eq]
    simp [withConnection, skewUpdate_apply, Z₀, Z₁, Z₂]
    ring
  · refine ⟨Z₀ * Z₁ * Z₂ + C (P.interconn 1 2 ^ 2) * Z₀ + C (P.interconn 0 2 ^ 2) * Z₁,
      Z₂, fun k ↦ ?_⟩
    rw [pogCharPoly_fin3_eq]
    simp [withConnection, skewUpdate_apply, Z₀, Z₁, Z₂]
  · exact False.elim (hpq rfl)
  · refine ⟨Z₀ * Z₁ * Z₂ + C (P.interconn 0 2 ^ 2) * Z₁ + C (P.interconn 0 1 ^ 2) * Z₂,
      Z₀, fun k ↦ ?_⟩
    rw [pogCharPoly_fin3_eq]
    simp [withConnection, skewUpdate_apply, Z₀, Z₁, Z₂]
    ring
  · refine ⟨Z₀ * Z₁ * Z₂ + C (P.interconn 1 2 ^ 2) * Z₀ + C (P.interconn 0 1 ^ 2) * Z₂,
      Z₁, fun k ↦ ?_⟩
    rw [pogCharPoly_fin3_eq]
    simp [withConnection, skewUpdate_apply, Z₀, Z₁, Z₂]
    ring
  · refine ⟨Z₀ * Z₁ * Z₂ + C (P.interconn 0 2 ^ 2) * Z₁ + C (P.interconn 0 1 ^ 2) * Z₂,
      Z₀, fun k ↦ ?_⟩
    rw [pogCharPoly_fin3_eq]
    simp [withConnection, skewUpdate_apply, Z₀, Z₁, Z₂]
    ring
  · exact False.elim (hpq rfl)

end PogNetwork

/-! ### 3. General Parametric Pole Sensitivity (Theorem 2) -/

/-- Characteristic polynomial `Δ(s, t) : ℂ[X]` obtained by evaluating a bivariate polynomial
`P : (ℂ[X])[X]` (in parameter `t` over Laplace polynomials in `s`) at `t : ℂ`. -/
noncomputable def paramCharPoly (P : Polynomial ℂ[X]) (t : ℂ) : ℂ[X] :=
  P.eval (C t)

@[simp]
theorem paramCharPoly_def (P : Polynomial ℂ[X]) (t : ℂ) :
    paramCharPoly P t = P.eval (C t) :=
  rfl

/-- Algebraic partial derivative `\bar{N}(s, t) = ∂Δ(s, t) / ∂t : ℂ[X]` of a bivariate
polynomial `P : (ℂ[X])[X]` with respect to parameter `t`. -/
noncomputable def paramPartialDeriv (P : Polynomial ℂ[X]) (t : ℂ) : ℂ[X] :=
  P.derivative.eval (C t)

@[simp]
theorem paramPartialDeriv_def (P : Polynomial ℂ[X]) (t : ℂ) :
    paramPartialDeriv P t = P.derivative.eval (C t) :=
  rfl

private theorem hasDerivAt_paramCharPoly_eval (P : Polynomial ℂ[X]) (h₀ : ℂ)
    (p : ℂ → ℂ) (v : ℂ) (hp : HasDerivAt p v h₀) :
    HasDerivAt (fun t ↦ (paramCharPoly P t).eval (p t))
      ((paramCharPoly P h₀).derivative.eval (p h₀) * v +
        (paramPartialDeriv P h₀).eval (p h₀)) h₀ := by
  induction P using Polynomial.induction_on with
  | C a =>
    simp only [paramCharPoly_def, paramPartialDeriv_def, eval_C, derivative_C, eval_zero]
    convert (a.hasDerivAt (p h₀)).comp h₀ hp using 1
    · rfl
    · ring
  | add P Q ihP ihQ =>
    have hFun : (fun t ↦ (paramCharPoly (P + Q) t).eval (p t)) =
        (fun t ↦ (paramCharPoly P t).eval (p t) + (paramCharPoly Q t).eval (p t)) := by
      ext t
      simp
    rw [hFun]
    convert ihP.add ihQ using 1
    simp only [paramCharPoly_def, paramPartialDeriv_def, eval_add, derivative_add]
    ring
  | monomial n a ih =>
    have hFun : (fun t ↦ (paramCharPoly (C a * X ^ (n + 1)) t).eval (p t)) =
        (fun t ↦ (paramCharPoly (C a * X ^ n) t).eval (p t) * t) := by
      ext t
      simp only [paramCharPoly_def, eval_mul, eval_C, eval_pow, eval_X]
      rw [pow_succ']
      ring
    rw [hFun]
    convert ih.mul (hasDerivAt_id h₀) using 1
    · rfl
    · have hCharN : paramCharPoly (C a * X ^ n) h₀ = a * C h₀ ^ n := by
        simp [paramCharPoly_def]
      have hCharSucc : paramCharPoly (C a * X ^ (n + 1)) h₀ = a * C h₀ ^ (n + 1) := by
        simp [paramCharPoly_def]
      have hPart1 : paramPartialDeriv (C a * X ^ (n + 1)) h₀ =
          ((n + 1 : ℕ) : ℂ[X]) * a * C h₀ ^ n := by
        have hDer : (C a * X ^ (n + 1)).derivative = C a * (((n + 1 : ℕ) : ℂ[X][X]) * X ^ n) := by
          simp
        rw [paramPartialDeriv_def, hDer, eval_mul, eval_mul, eval_C, eval_natCast, eval_pow, eval_X]
        ring
      have hPart2 : paramPartialDeriv (C a * X ^ n) h₀ =
          (n : ℂ[X]) * a * C h₀ ^ (n - 1) := by
        cases n with
        | zero => simp [paramPartialDeriv_def]
        | succ m =>
          have hDer : (C a * X ^ (m + 1)).derivative = C a * (((m + 1 : ℕ) : ℂ[X][X]) * X ^ m) := by
            simp
          rw [paramPartialDeriv_def, hDer, eval_mul, eval_mul, eval_C, eval_natCast, eval_pow,
            eval_X]
          simp only [Nat.add_sub_cancel]
          ring
      have hDerSucc : (a * C h₀ ^ (n + 1)).derivative = a.derivative * C h₀ ^ (n + 1) := by simp
      have hDerN : (a * C h₀ ^ n).derivative = a.derivative * C h₀ ^ n := by simp
      rw [hCharSucc, hCharN, hDerSucc, hDerN, hPart1, hPart2]
      simp only [eval_mul, eval_natCast, eval_pow, eval_C, id_eq]
      cases n with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, mul_one, pow_one]
        ring
      | succ m =>
        rw [Nat.add_sub_cancel, pow_succ' h₀ m]
        push_cast
        ring

/-- Pole sensitivity to a general parameter entering polynomially via `P : (ℂ[X])[X]`: along any
differentiable root branch `p` at `h₀` passing through a simple pole `p(h₀)`, the velocity
`dp / dh` equals `-simplePoleResidue (\bar{N}(·, h₀)) (Δ(·, h₀)) (p(h₀))` where
`\bar{N} = ∂Δ / ∂h`. -/
theorem poleSensitivity_param_general (P : Polynomial ℂ[X]) (h₀ : ℂ) (p : ℂ → ℂ) (v : ℂ)
    (hSens : HasPoleSensitivity (paramCharPoly P) h₀ p v)
    (hSimple : (paramCharPoly P h₀).derivative.eval (p h₀) ≠ 0) :
    v = -simplePoleResidue (paramPartialDeriv P h₀) (paramCharPoly P h₀) (p h₀) := by
  have hTotal := hasDerivAt_paramCharPoly_eval P h₀ p v hSens.hasDerivAt
  have hZero : HasDerivAt (fun t ↦ (paramCharPoly P t).eval (p t)) 0 h₀ :=
    (hasDerivAt_const h₀ (0 : ℂ)).congr_of_eventuallyEq hSens.eventually_root
  have hLin : (paramCharPoly P h₀).derivative.eval (p h₀) * v +
      (paramPartialDeriv P h₀).eval (p h₀) = 0 :=
    hTotal.unique hZero
  rw [simplePoleResidue_def, ← neg_div, eq_div_iff hSimple, mul_comm]
  exact eq_neg_of_add_eq_zero_left hLin

/-- Cover-up residue form of parametric pole sensitivity when `Δ(s, h₀)` is monic with distinct
poles `poles : Fin n → ℂ`: `dp_j / dh = -\tilde{k}_j = -coverUpResidue \bar{N} poles j`. -/
theorem poleSensitivity_param_monic (P : Polynomial ℂ[X]) (h₀ : ℂ) {n : ℕ}
    {poles : Fin n → ℂ} (hInj : Function.Injective poles)
    (hFact : paramCharPoly P h₀ = ∏ h : Fin n, (X - C (poles h))) (j : Fin n)
    (p : ℂ → ℂ) (v : ℂ) (hpj : p h₀ = poles j)
    (hSens : HasPoleSensitivity (paramCharPoly P) h₀ p v) :
    v = -coverUpResidue (paramPartialDeriv P h₀) poles j := by
  have hDerivNe : (paramCharPoly P h₀).derivative.eval (p h₀) ≠ 0 := by
    rw [hpj, hFact, derivative_prod_X_sub_eval]
    exact prod_erase_ne_zero hInj j
  have hv := poleSensitivity_param_general P h₀ p v hSens hDerivNe
  rw [hpj, hFact, simplePoleResidue_eq_coverUpResidue_of_monic] at hv
  exact hv

/-- Pole sensitivity for a parameter appearing linearly in `Δ(s, t) = D(s) + t * N(s)`. -/
theorem poleSensitivity_linearParam (D N : ℂ[X]) (h₀ : ℂ) (p : ℂ → ℂ) (v : ℂ)
    (hSens : HasPoleSensitivity (fun t ↦ D + C t * N) h₀ p v)
    (hSimple : (D + C h₀ * N).derivative.eval (p h₀) ≠ 0) :
    v = -simplePoleResidue N (D + C h₀ * N) (p h₀) := by
  let P : Polynomial ℂ[X] := C D + C N * X
  have hEq : paramCharPoly P = fun t ↦ D + C t * N := by
    funext t
    simp only [P, paramCharPoly_def, eval_add, eval_mul, eval_C, eval_X, mul_comm N (C t)]
  have hEqAt : paramCharPoly P h₀ = D + C h₀ * N := congrFun hEq h₀
  have hDeriv : paramPartialDeriv P h₀ = N := by
    simp only [P, paramPartialDeriv_def, derivative_add, derivative_C, zero_add,
      derivative_C_mul, derivative_X, mul_one, eval_C]
  rw [← hEq] at hSens
  rw [← hEqAt] at hSimple
  have hv := poleSensitivity_param_general P h₀ p v hSens hSimple
  rwa [hDeriv, hEqAt] at hv

/-- Pole sensitivity for a connection parameter appearing quadratically in
`Δ(s, k) = D(s) + k^2 * N(s)`, where `\bar{N}(s, k₀) = 2 * k₀ * N(s)`. -/
theorem poleSensitivity_quadraticParam (D N : ℂ[X]) (k₀ : ℂ) (p : ℂ → ℂ) (v : ℂ)
    (hSens : HasPoleSensitivity (fun k ↦ D + C (k ^ 2) * N) k₀ p v)
    (hSimple : (D + C (k₀ ^ 2) * N).derivative.eval (p k₀) ≠ 0) :
    v = -simplePoleResidue (C (2 * k₀) * N) (D + C (k₀ ^ 2) * N) (p k₀) := by
  let P : Polynomial ℂ[X] := C D + C N * X ^ 2
  have hEq : paramCharPoly P = fun k ↦ D + C (k ^ 2) * N := by
    funext k
    simp only [P, paramCharPoly_def, eval_add, eval_mul, eval_C, eval_pow, eval_X, ← map_pow,
      mul_comm N (C (k ^ 2))]
  have hEqAt : paramCharPoly P k₀ = D + C (k₀ ^ 2) * N := congrFun hEq k₀
  have hDeriv : paramPartialDeriv P k₀ = C (2 * k₀) * N := by
    have hDer : P.derivative = C N * (2 * X) := by
      simp [P]
      norm_num
    rw [paramPartialDeriv_def, hDer, eval_mul, eval_mul, eval_C, eval_ofNat, eval_X, map_mul,
      map_ofNat]
    ring
  rw [← hEq] at hSens
  rw [← hEqAt] at hSimple
  have hv := poleSensitivity_param_general P k₀ p v hSens hSimple
  rwa [hDeriv, hEqAt] at hv

/-- Pole sensitivity of a POG network to any dynamic storage parameter `storage i`. -/
theorem poleSensitivity_pog_storage {m : ℕ} (P : PogNetwork m) (i : Fin m) (h₀ : ℂ)
    (p : ℂ → ℂ) (v : ℂ)
    (hSens : HasPoleSensitivity (fun t ↦ (P.withStorage i t).pogCharPoly) h₀ p v)
    (hSimple : (P.withStorage i h₀).pogCharPoly.derivative.eval (p h₀) ≠ 0) :
    ∃ D N : ℂ[X],
      (∀ t : ℂ, (P.withStorage i t).pogCharPoly = D + C t * N) ∧
      v = -simplePoleResidue N (P.withStorage i h₀).pogCharPoly (p h₀) := by
  rcases P.pogCharPoly_linear_in_dynamic i with ⟨D, N, hDN⟩
  have hFun : (fun t ↦ (P.withStorage i t).pogCharPoly) = fun t ↦ D + C t * N := funext hDN
  rw [hFun] at hSens
  rw [hDN h₀] at hSimple ⊢
  exact ⟨D, N, hDN, poleSensitivity_linearParam D N h₀ p v hSens hSimple⟩

/-- Pole sensitivity of a POG network to any static dissipation parameter `dissipation i`. -/
theorem poleSensitivity_pog_dissipation {m : ℕ} (P : PogNetwork m) (i : Fin m) (h₀ : ℂ)
    (p : ℂ → ℂ) (v : ℂ)
    (hSens : HasPoleSensitivity (fun t ↦ (P.withDissipation i t).pogCharPoly) h₀ p v)
    (hSimple : (P.withDissipation i h₀).pogCharPoly.derivative.eval (p h₀) ≠ 0) :
    ∃ D N : ℂ[X],
      (∀ t : ℂ, (P.withDissipation i t).pogCharPoly = D + C t * N) ∧
      v = -simplePoleResidue N (P.withDissipation i h₀).pogCharPoly (p h₀) := by
  rcases P.pogCharPoly_linear_in_static i with ⟨D, N, hDN⟩
  have hFun : (fun t ↦ (P.withDissipation i t).pogCharPoly) = fun t ↦ D + C t * N := funext hDN
  rw [hFun] at hSens
  rw [hDN h₀] at hSimple ⊢
  exact ⟨D, N, hDN, poleSensitivity_linearParam D N h₀ p v hSens hSimple⟩

/-- Pole sensitivity of a POG network to a connection parameter on `(p, q)` admitting a diagonal
sign involution reversing `(p, q)`. -/
theorem poleSensitivity_pog_connection {m : ℕ} (P : PogNetwork m)
    (p q : Fin m) (hpq : p ≠ q) (ε : Fin m → ℂ)
    (hSq : ∀ i : Fin m, ε i ^ 2 = 1)
    (hFlip : ε p * ε q = -1)
    (hPres : ∀ i j : Fin m, ¬ (i = p ∧ j = q) → ¬ (i = q ∧ j = p) →
      ε i * P.interconn i j * ε j = P.interconn i j)
    (k₀ : ℂ) (branch : ℂ → ℂ) (v : ℂ)
    (hSens : HasPoleSensitivity (fun k ↦ (P.withConnection p q k hpq).pogCharPoly) k₀ branch v)
    (hSimple : (P.withConnection p q k₀ hpq).pogCharPoly.derivative.eval (branch k₀) ≠ 0) :
    ∃ D N : ℂ[X],
      (∀ k : ℂ, (P.withConnection p q k hpq).pogCharPoly = D + C (k ^ 2) * N) ∧
      v = -simplePoleResidue (C (2 * k₀) * N)
        (P.withConnection p q k₀ hpq).pogCharPoly (branch k₀) := by
  rcases P.pogCharPoly_linear_in_sq_of_signFlip p q hpq ε hSq hFlip hPres with ⟨D, N, hDN⟩
  have hFun : (fun k ↦ (P.withConnection p q k hpq).pogCharPoly) =
      fun k ↦ D + C (k ^ 2) * N := funext hDN
  rw [hFun] at hSens
  rw [hDN k₀] at hSimple ⊢
  exact ⟨D, N, hDN, poleSensitivity_quadraticParam D N k₀ branch v hSens hSimple⟩

/-! ### 4. Section V Case Study: DC Electric Motor and Cycle Counterexample -/

/-- Physical parameters `(L, R, J, b, K_e)` of a DC electric motor: armature inductance `L`,
armature resistance `R`, rotor inertia `J`, viscous friction `b`, and torque/back-EMF constant
`K_e`. -/
@[ext]
structure DcMotorParams where
  /-- Armature inductance `L` (dynamic parameter). -/
  inductance : ℂ
  /-- Armature resistance `R` (static parameter). -/
  resistance : ℂ
  /-- Rotor moment of inertia `J` (dynamic parameter). -/
  inertia : ℂ
  /-- Viscous friction coefficient `b` (static parameter). -/
  friction : ℂ
  /-- Torque and back-EMF constant `K_e` (connection parameter). -/
  torqueConst : ℂ

namespace DcMotorParams

/-- Parameter vector `[L, R, J, b, K_e]ᵀ : Fin 5 → ℂ` of a DC electric motor. -/
def toVec (m : DcMotorParams) : Fin 5 → ℂ
  | 0 => m.inductance
  | 1 => m.resistance
  | 2 => m.inertia
  | 3 => m.friction
  | 4 => m.torqueConst

/-- Constructs `DcMotorParams` from a 5-component parameter vector `h : Fin 5 → ℂ`. -/
def ofVec (h : Fin 5 → ℂ) : DcMotorParams where
  inductance := h 0
  resistance := h 1
  inertia := h 2
  friction := h 3
  torqueConst := h 4

@[simp]
theorem ofVec_toVec (m : DcMotorParams) : ofVec m.toVec = m := by
  ext <;> rfl

@[simp]
theorem toVec_ofVec (h : Fin 5 → ℂ) : (ofVec h).toVec = h := by
  ext i
  fin_cases i <;> rfl

/-- Two-port Power-Oriented Graph representation of the DC electric motor with electrical storage
`L`, mechanical storage `J`, electrical dissipation `R`, mechanical dissipation `b`, and
energy-converting coupling `K_e`. -/
def toPogNetwork (m : DcMotorParams) : PogNetwork 2 where
  storage := ![m.inductance, m.inertia]
  dissipation := ![m.resistance, m.friction]
  interconn := skewUpdate 0 0 1 m.torqueConst
  skew := skewUpdate_transpose (by ext i j; simp) (by decide) m.torqueConst

/-- Exact characteristic polynomial `Δ(s) = (L s + R)(J s + b) + K_e^2` of the DC electric motor
computed from its 2-port POG network. -/
theorem toPogNetwork_charPoly (m : DcMotorParams) :
    m.toPogNetwork.pogCharPoly =
      (C m.inductance * X + C m.resistance) * (C m.inertia * X + C m.friction) +
        C (m.torqueConst ^ 2) := by
  rw [PogNetwork.pogCharPoly_def, Matrix.det_fin_two]
  simp only [PogNetwork.pogMatrix_apply, toPogNetwork, Matrix.cons_val_zero, Matrix.cons_val_one,
    skewUpdate_apply, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
    and_self, and_false, and_true, ↓reduceIte, Matrix.zero_apply, add_zero, zero_add, map_zero,
    map_neg, map_pow]
  ring

/-- `ParamPlant (Fin 5)` model of the DC electric motor with Mason determinant denominator
`D_M(s) = (L s + R)(J s + b)`. -/
noncomputable def toParamPlant : ParamPlant (Fin 5) where
  charPoly := fun h ↦ (ofVec h).toPogNetwork.pogCharPoly
  masonDen := fun h ↦
    (C ((ofVec h).inductance) * X + C ((ofVec h).resistance)) *
      (C ((ofVec h).inertia) * X + C ((ofVec h).friction))

/-- Exact Mason determinant identity `M(s) = 1 + K_e^2 / ((L s + R)(J s + b))` for the DC motor
block diagram. -/
theorem masonDet_eq (m : DcMotorParams) (s : ℂ)
    (hElec : m.inductance * s + m.resistance ≠ 0)
    (hMech : m.inertia * s + m.friction ≠ 0) :
    toParamPlant.masonDet m.toVec s =
      1 + m.torqueConst ^ 2 /
        ((m.inductance * s + m.resistance) * (m.inertia * s + m.friction)) := by
  rw [ParamPlant.masonDet_def]
  simp only [toParamPlant, ofVec_toVec, toPogNetwork_charPoly]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  have hDen : (m.inductance * s + m.resistance) * (m.inertia * s + m.friction) ≠ 0 :=
    mul_ne_zero hElec hMech
  rw [add_div, div_self hDen]

/-- Numerator `s(J s + b)` of sensitivity transfer function `G₁(s, L) = (1/Δ)(∂Δ/∂L)`. -/
noncomputable def sensNumL (m : DcMotorParams) : ℂ[X] :=
  X * (C m.inertia * X + C m.friction)

/-- Numerator `J s + b` of sensitivity transfer function `G₂(s, R) = (1/Δ)(∂Δ/∂R)`. -/
noncomputable def sensNumR (m : DcMotorParams) : ℂ[X] :=
  C m.inertia * X + C m.friction

/-- Numerator `s(L s + R)` of sensitivity transfer function `G₃(s, J) = (1/Δ)(∂Δ/∂J)`. -/
noncomputable def sensNumJ (m : DcMotorParams) : ℂ[X] :=
  X * (C m.inductance * X + C m.resistance)

/-- Numerator `L s + R` of sensitivity transfer function `G₄(s, b) = (1/Δ)(∂Δ/∂b)`. -/
noncomputable def sensNumB (m : DcMotorParams) : ℂ[X] :=
  C m.inductance * X + C m.resistance

/-- Numerator `2 K_e` of sensitivity transfer function `G₅(s, K_e) = (1/Δ)(∂Δ/∂K_e)`. -/
noncomputable def sensNumKe (m : DcMotorParams) : ℂ[X] :=
  C (2 * m.torqueConst)

/-- Exact partial derivative `∂Δ / ∂L = s(J s + b)` for the DC motor characteristic polynomial. -/
theorem charPoly_as_linear_L (m : DcMotorParams) (L : ℂ) :
    ({ m with inductance := L }).toPogNetwork.pogCharPoly =
      (C m.resistance * (C m.inertia * X + C m.friction) + C (m.torqueConst ^ 2)) +
        C L * m.sensNumL := by
  rw [toPogNetwork_charPoly]
  simp only [sensNumL]
  ring

/-- Exact partial derivative `∂Δ / ∂R = J s + b` for the DC motor characteristic polynomial. -/
theorem charPoly_as_linear_R (m : DcMotorParams) (R : ℂ) :
    ({ m with resistance := R }).toPogNetwork.pogCharPoly =
      (C m.inductance * X * (C m.inertia * X + C m.friction) + C (m.torqueConst ^ 2)) +
        C R * m.sensNumR := by
  rw [toPogNetwork_charPoly]
  simp only [sensNumR]
  ring

/-- Exact partial derivative `∂Δ / ∂J = s(L s + R)` for the DC motor characteristic polynomial. -/
theorem charPoly_as_linear_J (m : DcMotorParams) (J : ℂ) :
    ({ m with inertia := J }).toPogNetwork.pogCharPoly =
      (C m.friction * (C m.inductance * X + C m.resistance) + C (m.torqueConst ^ 2)) +
        C J * m.sensNumJ := by
  rw [toPogNetwork_charPoly]
  simp only [sensNumJ]
  ring

/-- Exact partial derivative `∂Δ / ∂b = L s + R` for the DC motor characteristic polynomial. -/
theorem charPoly_as_linear_b (m : DcMotorParams) (b : ℂ) :
    ({ m with friction := b }).toPogNetwork.pogCharPoly =
      (C m.inertia * X * (C m.inductance * X + C m.resistance) + C (m.torqueConst ^ 2)) +
        C b * m.sensNumB := by
  rw [toPogNetwork_charPoly]
  simp only [sensNumB]
  ring

/-- Exact partial derivative `∂Δ / ∂K_e = 2 K_e` for the DC motor characteristic polynomial. -/
theorem charPoly_as_quadratic_Ke (m : DcMotorParams) (Ke : ℂ) :
    ({ m with torqueConst := Ke }).toPogNetwork.pogCharPoly =
      (C m.inductance * X + C m.resistance) * (C m.inertia * X + C m.friction) +
        C (Ke ^ 2) * (1 : ℂ[X]) := by
  rw [toPogNetwork_charPoly, mul_one]

/-- Pole sensitivity `dp / dL` of the DC electric motor with respect to armature inductance `L`. -/
theorem poleSensitivity_L (m : DcMotorParams) (p : ℂ → ℂ) (v : ℂ)
    (hSens : HasPoleSensitivity (fun L ↦ ({ m with inductance := L }).toPogNetwork.pogCharPoly)
      m.inductance p v)
    (hSimple : m.toPogNetwork.pogCharPoly.derivative.eval (p m.inductance) ≠ 0) :
    v = -simplePoleResidue m.sensNumL m.toPogNetwork.pogCharPoly (p m.inductance) := by
  have hFun : (fun L ↦ ({ m with inductance := L }).toPogNetwork.pogCharPoly) =
      fun L ↦ (C m.resistance * (C m.inertia * X + C m.friction) + C (m.torqueConst ^ 2)) +
        C L * m.sensNumL := funext (m.charPoly_as_linear_L)
  rw [hFun] at hSens
  have hChar : m.toPogNetwork.pogCharPoly =
      (C m.resistance * (C m.inertia * X + C m.friction) + C (m.torqueConst ^ 2)) +
        C m.inductance * m.sensNumL := m.charPoly_as_linear_L m.inductance
  rw [hChar] at hSimple ⊢
  exact poleSensitivity_linearParam _ m.sensNumL m.inductance p v hSens hSimple

/-- Pole sensitivity `dp / dR` of the DC electric motor with respect to armature resistance `R`. -/
theorem poleSensitivity_R (m : DcMotorParams) (p : ℂ → ℂ) (v : ℂ)
    (hSens : HasPoleSensitivity (fun R ↦ ({ m with resistance := R }).toPogNetwork.pogCharPoly)
      m.resistance p v)
    (hSimple : m.toPogNetwork.pogCharPoly.derivative.eval (p m.resistance) ≠ 0) :
    v = -simplePoleResidue m.sensNumR m.toPogNetwork.pogCharPoly (p m.resistance) := by
  have hFun : (fun R ↦ ({ m with resistance := R }).toPogNetwork.pogCharPoly) =
      fun R ↦ (C m.inductance * X * (C m.inertia * X + C m.friction) + C (m.torqueConst ^ 2)) +
        C R * m.sensNumR := funext (m.charPoly_as_linear_R)
  rw [hFun] at hSens
  have hChar : m.toPogNetwork.pogCharPoly =
      (C m.inductance * X * (C m.inertia * X + C m.friction) + C (m.torqueConst ^ 2)) +
        C m.resistance * m.sensNumR := m.charPoly_as_linear_R m.resistance
  rw [hChar] at hSimple ⊢
  exact poleSensitivity_linearParam _ m.sensNumR m.resistance p v hSens hSimple

/-- Pole sensitivity `dp / dJ` of the DC electric motor with respect to rotor inertia `J`. -/
theorem poleSensitivity_J (m : DcMotorParams) (p : ℂ → ℂ) (v : ℂ)
    (hSens : HasPoleSensitivity (fun J ↦ ({ m with inertia := J }).toPogNetwork.pogCharPoly)
      m.inertia p v)
    (hSimple : m.toPogNetwork.pogCharPoly.derivative.eval (p m.inertia) ≠ 0) :
    v = -simplePoleResidue m.sensNumJ m.toPogNetwork.pogCharPoly (p m.inertia) := by
  have hFun : (fun J ↦ ({ m with inertia := J }).toPogNetwork.pogCharPoly) =
      fun J ↦ (C m.friction * (C m.inductance * X + C m.resistance) + C (m.torqueConst ^ 2)) +
        C J * m.sensNumJ := funext (m.charPoly_as_linear_J)
  rw [hFun] at hSens
  have hChar : m.toPogNetwork.pogCharPoly =
      (C m.friction * (C m.inductance * X + C m.resistance) + C (m.torqueConst ^ 2)) +
        C m.inertia * m.sensNumJ := m.charPoly_as_linear_J m.inertia
  rw [hChar] at hSimple ⊢
  exact poleSensitivity_linearParam _ m.sensNumJ m.inertia p v hSens hSimple

/-- Pole sensitivity `dp / db` of the DC electric motor with respect to viscous friction `b`. -/
theorem poleSensitivity_b (m : DcMotorParams) (p : ℂ → ℂ) (v : ℂ)
    (hSens : HasPoleSensitivity (fun b ↦ ({ m with friction := b }).toPogNetwork.pogCharPoly)
      m.friction p v)
    (hSimple : m.toPogNetwork.pogCharPoly.derivative.eval (p m.friction) ≠ 0) :
    v = -simplePoleResidue m.sensNumB m.toPogNetwork.pogCharPoly (p m.friction) := by
  have hFun : (fun b ↦ ({ m with friction := b }).toPogNetwork.pogCharPoly) =
      fun b ↦ (C m.inertia * X * (C m.inductance * X + C m.resistance) + C (m.torqueConst ^ 2)) +
        C b * m.sensNumB := funext (m.charPoly_as_linear_b)
  rw [hFun] at hSens
  have hChar : m.toPogNetwork.pogCharPoly =
      (C m.inertia * X * (C m.inductance * X + C m.resistance) + C (m.torqueConst ^ 2)) +
        C m.friction * m.sensNumB := m.charPoly_as_linear_b m.friction
  rw [hChar] at hSimple ⊢
  exact poleSensitivity_linearParam _ m.sensNumB m.friction p v hSens hSimple

/-- Pole sensitivity `dp / dK_e` of the DC electric motor with respect to torque/back-EMF
constant `K_e`. -/
theorem poleSensitivity_Ke (m : DcMotorParams) (p : ℂ → ℂ) (v : ℂ)
    (hSens : HasPoleSensitivity (fun Ke ↦ ({ m with torqueConst := Ke }).toPogNetwork.pogCharPoly)
      m.torqueConst p v)
    (hSimple : m.toPogNetwork.pogCharPoly.derivative.eval (p m.torqueConst) ≠ 0) :
    v = -simplePoleResidue m.sensNumKe m.toPogNetwork.pogCharPoly (p m.torqueConst) := by
  have hFun : (fun Ke ↦ ({ m with torqueConst := Ke }).toPogNetwork.pogCharPoly) =
      fun Ke ↦ (C m.inductance * X + C m.resistance) * (C m.inertia * X + C m.friction) +
        C (Ke ^ 2) * (1 : ℂ[X]) := funext (m.charPoly_as_quadratic_Ke)
  rw [hFun] at hSens
  have hChar : m.toPogNetwork.pogCharPoly =
      (C m.inductance * X + C m.resistance) * (C m.inertia * X + C m.friction) +
        C (m.torqueConst ^ 2) * (1 : ℂ[X]) := m.charPoly_as_quadratic_Ke m.torqueConst
  have hNum : m.sensNumKe = C (2 * m.torqueConst) * (1 : ℂ[X]) := by
    simp [sensNumKe]
  rw [hChar] at hSimple ⊢
  rw [hNum]
  exact poleSensitivity_quadraticParam _ (1 : ℂ[X]) m.torqueConst p v hSens hSimple

end DcMotorParams

private theorem quad_pog_expand (a b c d e : ℂ) :
    (C a * X + C b) * (C c * X + C d) + C (e ^ 2) =
      C (a * c) * X ^ 2 + C (a * d + b * c) * X + C (b * d + e ^ 2) := by
  simp only [map_add, map_mul]
  ring

private theorem quad_roots_expand (a r₀ r₁ : ℂ) :
    C a * ((X - C r₀) * (X - C r₁)) =
      C a * X ^ 2 + C (-a * (r₀ + r₁)) * X + C (a * (r₀ * r₁)) := by
  simp only [map_add, map_mul, map_neg]
  ring

/-- Section V DC electric motor numerical benchmark with parameters
`L = 0.005`, `R = 1`, `J = 0.010`, `b = 0.002`, and `K_e = 0.96`. -/
noncomputable def dcMotorBenchmark : DcMotorParams where
  inductance := 1 / 200
  resistance := 1
  inertia := 1 / 100
  friction := 1 / 500
  torqueConst := 24 / 25

/-- Exact characteristic polynomial of `dcMotorBenchmark`. -/
theorem dcMotorBenchmark_charPoly :
    dcMotorBenchmark.toPogNetwork.pogCharPoly =
      C (1 / 20000 : ℂ) * X ^ 2 + C (1001 / 100000 : ℂ) * X + C (2309 / 2500 : ℂ) := by
  rw [DcMotorParams.toPogNetwork_charPoly, quad_pog_expand]
  simp only [dcMotorBenchmark]
  norm_num

/-- Exact complex conjugate poles `p₁, p₂ = -1001/10 ± i √(845199/100)` (`≈ -100.1 ± 91.93i`) of
`dcMotorBenchmark`, together with their linear factorization and simplicity. -/
theorem dcMotorBenchmark_poles :
    let ω : ℂ := ((Real.sqrt (845199 / 100) : ℝ) : ℂ)
    let p₁ : ℂ := -1001 / 10 + ω * I
    let p₂ : ℂ := -1001 / 10 - ω * I
    p₁ ≠ p₂ ∧
    dcMotorBenchmark.toPogNetwork.pogCharPoly =
      C (1 / 20000 : ℂ) * (X - C p₁) * (X - C p₂) ∧
    dcMotorBenchmark.toPogNetwork.pogCharPoly.derivative.eval p₁ ≠ 0 ∧
    dcMotorBenchmark.toPogNetwork.pogCharPoly.derivative.eval p₂ ≠ 0 := by
  intro ω p₁ p₂
  have hRealSq : (Real.sqrt (845199 / 100) : ℝ) ^ 2 = 845199 / 100 :=
    Real.sq_sqrt (by norm_num)
  have hωSq : ω ^ 2 = 845199 / 100 := by
    calc
      ω ^ 2 = (((Real.sqrt (845199 / 100) : ℝ) ^ 2 : ℝ) : ℂ) := by
        dsimp [ω]
        push_cast
        ring
      _ = (845199 / 100 : ℂ) := by rw [hRealSq]; norm_num
  have hωNe : ω ≠ 0 := by
    intro h0
    rw [h0] at hωSq
    norm_num at hωSq
  have hpNe : p₁ ≠ p₂ := by
    intro hEq
    have hSub : p₁ - p₂ = 0 := sub_eq_zero.mpr hEq
    have hDiff : p₁ - p₂ = 2 * ω * I := by dsimp [p₁, p₂]; ring
    rw [hDiff] at hSub
    rcases mul_eq_zero.mp hSub with h2ω | hI
    · exact hωNe ((mul_eq_zero.mp h2ω).resolve_left (by norm_num))
    · exact Complex.I_ne_zero hI
  have hFact : dcMotorBenchmark.toPogNetwork.pogCharPoly =
      C (1 / 20000 : ℂ) * (X - C p₁) * (X - C p₂) := by
    rw [dcMotorBenchmark_charPoly]
    have hProd : p₁ * p₂ = 18472 := by
      calc
        p₁ * p₂ = (-1001 / 10 : ℂ) ^ 2 - ω ^ 2 * I ^ 2 := by dsimp [p₁, p₂]; ring
        _ = 1002001 / 100 - (845199 / 100 : ℂ) * (-1) := by rw [hωSq, I_sq]; norm_num
        _ = 18472 := by norm_num
    have hSum : p₁ + p₂ = -1001 / 5 := by dsimp [p₁, p₂]; ring
    have hPoly : (X - C p₁) * (X - C p₂) = X ^ 2 - C (p₁ + p₂) * X + C (p₁ * p₂) := by
      simp only [map_add, map_mul]
      ring
    rw [mul_assoc, hPoly, hSum, hProd]
    ext n
    rcases n with _ | _ | _ | n <;> simp <;> norm_num
  have hD1 : dcMotorBenchmark.toPogNetwork.pogCharPoly.derivative.eval p₁ ≠ 0 := by
    rw [hFact, mul_assoc, derivative_C_mul, eval_mul, eval_C]
    have hDer : ((X - C p₁) * (X - C p₂)).derivative.eval p₁ = p₁ - p₂ := by
      simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
        mul_one, eval_add, eval_sub, eval_X, eval_C, sub_self, add_zero]
    rw [hDer]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hpNe)
  have hD2 : dcMotorBenchmark.toPogNetwork.pogCharPoly.derivative.eval p₂ ≠ 0 := by
    rw [hFact, mul_assoc, derivative_C_mul, eval_mul, eval_C]
    have hDer : ((X - C p₁) * (X - C p₂)).derivative.eval p₂ = p₂ - p₁ := by
      simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
        mul_one, eval_add, eval_sub, eval_X, eval_C, sub_self, zero_add]
    rw [hDer]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hpNe.symm)
  exact ⟨hpNe, hFact, hD1, hD2⟩

/-- Four-port Power-Oriented Graph network with a 4-cycle whose interconnection matrix places a
single connection parameter `k` on `(0, 1)` alongside unit couplings `(1, 2)`, `(2, 3)`, `(3, 0)`,
with unit storage `L_i = 1` and unit dissipation `R_i = 1` at every port. -/
def cyclePog4 (k : ℂ) : PogNetwork 4 where
  storage := fun _ ↦ 1
  dissipation := fun _ ↦ 1
  interconn := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 1 => k
    | 1, 0 => -k
    | 1, 2 => 1
    | 2, 1 => -1
    | 2, 3 => 1
    | 3, 2 => -1
    | 3, 0 => 1
    | 0, 3 => -1
    | _, _ => 0
  skew := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- Exact characteristic polynomial of `cyclePog4 k`, containing the odd linear term `-2k` from
the 4-cycle `(0 → 1 → 2 → 3 → 0)`. -/
theorem cyclePog4_charPoly (k : ℂ) :
    (cyclePog4 k).pogCharPoly =
      (X + 1) ^ 4 + C (k ^ 2 + 3) * (X + 1) ^ 2 + C ((k - 1) ^ 2) := by
  have h10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have h11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have h12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have h20 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have h30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have h31 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have h32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  have hs0 : Fin.succ (0 : Fin 3) = (1 : Fin 4) := rfl
  have hs1 : Fin.succ (1 : Fin 3) = (2 : Fin 4) := rfl
  have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  have hv0 : (0 : Fin 4).val = 0 := rfl
  have hv1 : (1 : Fin 4).val = 1 := rfl
  have hv2 : (2 : Fin 4).val = 2 := rfl
  have hv3 : (3 : Fin 4).val = 3 := rfl
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h12' : (1 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  rw [PogNetwork.pogCharPoly_def, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Fin.succAbove_zero, hs0, hs1, hs2,
    h10, h11, h12, h20, h21, h22, h30, h31, h32,
    PogNetwork.pogMatrix_apply, cyclePog4, Matrix.of_apply,
    hv0, hv1, hv2, hv3, h01, h01.symm, h02, h02.symm, h03, h03.symm,
    h12', h12'.symm, h13, h13.symm, h23, h23.symm, ↓reduceIte,
    zero_add, add_zero, map_one, one_mul, map_zero, map_neg, map_add, map_pow, map_sub,
    map_ofNat]
  ring

/-- Counterexample showing that in a 4-port skew-symmetric POG network with a 4-cycle, a single
connection parameter `k` can enter the characteristic polynomial with a nonzero linear term `-2k`,
so `Δ(s, k)` is not an affine function of `k^2`. -/
theorem errata_property2_cycle_counterexample :
    ∃ (P₀ : PogNetwork 4) (p q : Fin 4) (hpq : p ≠ q),
      ¬ ∃ D N : ℂ[X], ∀ k : ℂ,
        (P₀.withConnection p q k hpq).pogCharPoly = D + C (k ^ 2) * N := by
  refine ⟨cyclePog4 0, 0, 1, by decide, ?_⟩
  rintro ⟨D, N, hDN⟩
  have hConn : ∀ k : ℂ, (cyclePog4 0).withConnection 0 1 k (by decide) = cyclePog4 k := by
    intro k
    ext i j
    · rfl
    · rfl
    · fin_cases i <;> fin_cases j <;>
        simp [PogNetwork.withConnection, cyclePog4, skewUpdate_apply]
  have h1 : (cyclePog4 1).pogCharPoly.eval 0 = D.eval 0 + 1 ^ 2 * N.eval 0 := by
    have h := congrArg (eval 0) (hDN 1)
    rwa [hConn 1, eval_add, eval_mul, eval_C] at h
  have hm1 : (cyclePog4 (-1)).pogCharPoly.eval 0 = D.eval 0 + (-1 : ℂ) ^ 2 * N.eval 0 := by
    have h := congrArg (eval 0) (hDN (-1))
    rwa [hConn (-1), eval_add, eval_mul, eval_C] at h
  have hEq : (cyclePog4 1).pogCharPoly.eval 0 = (cyclePog4 (-1)).pogCharPoly.eval 0 := by
    rw [h1, hm1]
    ring
  rw [cyclePog4_charPoly 1, cyclePog4_charPoly (-1)] at hEq
  simp only [eval_add, eval_pow, eval_X, eval_one, eval_mul, eval_C] at hEq
  norm_num at hEq

/-- Counterexample on the DC electric motor (`Δ(s) = (Ls + R)(Js + b) + K_e^2`) showing that
when the leading coefficient `L * J ≠ 1`, the unscaled monic cover-up residue differs from the
true pole sensitivity `dp_j / dR` by the factor `1 / (L * J)`. -/
theorem errata_dcMotor_nonmonic_counterexample :
    ∃ (m : DcMotorParams) (poles : Fin 2 → ℂ) (p : ℂ → ℂ) (v : ℂ),
      Function.Injective poles ∧
      m.inductance * m.inertia ≠ 1 ∧
      m.toPogNetwork.pogCharPoly =
        C (m.inductance * m.inertia) * ∏ h : Fin 2, (X - C (poles h)) ∧
      p m.resistance = poles 0 ∧
      HasPoleSensitivity (fun R ↦ ({ m with resistance := R }).toPogNetwork.pogCharPoly)
        m.resistance p v ∧
      v = -coverUpResidue m.sensNumR poles 0 / (m.inductance * m.inertia) ∧
      v ≠ -coverUpResidue m.sensNumR poles 0 := by
  let m : DcMotorParams := ⟨2, 8, 1, 1, 2⟩
  let poles : Fin 2 → ℂ := ![-2, -3]
  have hpInj : Function.Injective poles := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [poles] at hij ⊢
  have hLead : m.inductance * m.inertia ≠ 1 := by
    dsimp [m]
    norm_num
  have hFact : m.toPogNetwork.pogCharPoly =
      C (m.inductance * m.inertia) * ∏ h : Fin 2, (X - C (poles h)) := by
    rw [DcMotorParams.toPogNetwork_charPoly, quad_pog_expand, Fin.prod_univ_two, quad_roots_expand]
    simp only [m, poles, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  let D : ℂ[X] := C m.inductance * X * (C m.inertia * X + C m.friction) + C (m.torqueConst ^ 2)
  have hAsPlant : (fun R ↦ ({ m with resistance := R }).toPogNetwork.pogCharPoly) =
      (FeedbackPlant.mk m.sensNumR D).charPoly := by
    funext R
    rw [FeedbackPlant.charPoly_def, m.charPoly_as_linear_R R]
  have hRoot0 : ((FeedbackPlant.mk m.sensNumR D).charPoly m.resistance).eval (poles 0) = 0 := by
    rw [← hAsPlant]
    dsimp only
    rw [hFact]
    simp
  have hSimple0 :
      ((FeedbackPlant.mk m.sensNumR D).charPoly m.resistance).derivative.eval (poles 0) ≠ 0 := by
    rw [← hAsPlant]
    dsimp only
    rw [hFact, derivative_C_mul, eval_mul, eval_C, derivative_prod_X_sub_eval]
    refine mul_ne_zero ?_ (prod_erase_ne_zero hpInj 0)
    dsimp [m]
    norm_num
  obtain ⟨p, hp0, hSensPlant⟩ :=
    exists_simplePoleBranch_closedLoop (FeedbackPlant.mk m.sensNumR D) m.resistance (poles 0)
      hRoot0 hSimple0
  rw [← hAsPlant] at hSensPlant
  have hSimpleM : m.toPogNetwork.pogCharPoly.derivative.eval (p m.resistance) ≠ 0 := by
    rw [hp0, hFact, derivative_C_mul, eval_mul, eval_C, derivative_prod_X_sub_eval]
    refine mul_ne_zero ?_ (prod_erase_ne_zero hpInj 0)
    dsimp [m]
    norm_num
  have hv1 := m.poleSensitivity_R p _ hSensPlant hSimpleM
  have hSensM : HasPoleSensitivity (fun R ↦ ({ m with resistance := R }).toPogNetwork.pogCharPoly)
      m.resistance p (-simplePoleResidue m.sensNumR m.toPogNetwork.pogCharPoly (p m.resistance)) :=
    hv1 ▸ hSensPlant
  have hv : -simplePoleResidue m.sensNumR m.toPogNetwork.pogCharPoly (p m.resistance) =
      -coverUpResidue m.sensNumR poles 0 / (m.inductance * m.inertia) := by
    rw [hp0, hFact, simplePoleResidue_eq_coverUpResidue_div]
    ring
  have hCovVal : coverUpResidue m.sensNumR poles 0 = -1 := by
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [coverUpResidue_def, herase, Finset.prod_singleton]
    simp only [DcMotorParams.sensNumR, m, poles, Matrix.cons_val_zero, Matrix.cons_val_one,
      eval_add, eval_mul, eval_C, eval_X]
    norm_num
  have hNe : -coverUpResidue m.sensNumR poles 0 / (m.inductance * m.inertia) ≠
      -coverUpResidue m.sensNumR poles 0 := by
    rw [hCovVal]
    dsimp [m]
    norm_num
  exact ⟨m, poles, p, -simplePoleResidue m.sensNumR m.toPogNetwork.pogCharPoly (p m.resistance),
    hpInj, hLead, hFact, hp0, hSensM, hv, hv ▸ hNe⟩

end Papers.arxiv_2410_16518.PoleSensitivity
