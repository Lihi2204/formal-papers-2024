module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. S. Chung, H. Hassanabadi, L. M. Nieto,
   S. Zarrinkamar, "Parity-deformed $sl(2,R)$, $su(2)$ and $so(3)$ Algebras: a Basis for Quantum
   Optics and Quantum Communications Applications", arXiv:2407.12157 (v3),
   https://arxiv.org/abs/2407.12157. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12157.DeformedNumbers
public import Papers.arxiv_2407_12157.JordanSchwinger
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Data.Complex.Basic

import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parity-Deformed `so_ν(3)` Algebra and Realizations

Basis change between the complexified parity-deformed algebras `sl_ν(2, R)` / `su_ν(2)` and
`so_ν(3)`, defining relations (`IsSoNu3`), two-mode Fock realization with Hermiticity of
`L_x, L_y, L_z`, `(2j + 1)`-dimensional spin-`j` Hermitian matrix realization, odd-`2j` and
even-`2j` reductions, and counterexamples to the missing `i / 2` factor in the `[L_x, L_y]`
commutator formulas (Section 6). All results use standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2407.12157».soLx`, `soLy`, `soLz`, `suJp`, `suJm`, `suJ0`, `soToSu`, `suToSo`,
  `soToSu_suToSo`, `suToSo_soToSu`: invertible basis change between `su_ν(2)` and `so_ν(3)` over
  any `ℂ`-algebra.
* `Papers.«arxiv-2407.12157».IsSoNu3`, `IsSoNu3.map`, `isSlNu2_iff_isSoNu3`: defining relations
  of `so_ν(3)` and equivalence with `IsSlNu2` over `ℂ`.
* `Papers.«arxiv-2407.12157».fock2Lx`, `fock2Ly`, `fock2Lz`, `fock2_isSoNu3`,
  `fock2Inner_fock2Lx_hermitian`, `fock2Inner_fock2Ly_hermitian`, `fock2Inner_fock2Lz_hermitian`:
  two-mode Fock representation of `so_ν(3)` and Hermiticity of all three angular momentum
  operators.
* `Papers.«arxiv-2407.12157».spinLx`, `spinLy`, `spinLz`, `spin_isSoNu3`,
  `spinLx_isHermitian`, `spinLy_isHermitian`, `spinLz_isHermitian`,
  `spin_odd_comm_Lx_Ly`, `spin_even_comm_Lx_Ly`: Hermitian spin-`j` matrix representation,
  odd-`2j` and even-`2j` reductions, and disproofs `erratum_soNu3_comm_false`,
  `erratum_odd_soNu3_comm_false`, `erratum_even_soNu3_comm_false`.

## Source correspondence

`main.tex` (`arXiv:2407.12157v3`), Section 6 (lines 617–655).

## Formalization notes

* Note 5 (`main.tex:627, 643, 653`): the `[L_x, L_y]` equations omit the factor `i / 2` (and
  `main.tex:643` also writes `j` for `2j`), yielding `2 L_z + ...` instead of `i (L_z + ...)` in
  `IsSoNu3`, `i (L_z + ν(2ν + 2j + 1) R_L)` in odd `2j` (`spin_odd_comm_Lx_Ly`), and
  `i L_z (1 + 2ν R_L)` in even `2j` (`spin_even_comm_Lx_Ly`). Disproved in
  `erratum_soNu3_comm_false`, `erratum_odd_soNu3_comm_false`, and `erratum_even_soNu3_comm_false`.
-/

public section

namespace Papers.arxiv_2407_12157

open scoped Matrix

section AbstractSoNu3

/-- Basis-change generator `L_z = J₀`. -/
def soLz {A : Type*} (J0 : A) : A := J0

/-- Definitional unfolding of `soLz`. -/
theorem soLz_def {A : Type*} (J0 : A) : soLz J0 = J0 := by rfl

/-- Basis-change generator `L_x = (1 / 2) • (J₊ + J₋)`. -/
noncomputable def soLx {A : Type*} [Add A] [SMul ℂ A] (Jp Jm : A) : A := (1 / 2 : ℂ) • (Jp + Jm)

/-- Definitional unfolding of `soLx`. -/
theorem soLx_def {A : Type*} [Add A] [SMul ℂ A] (Jp Jm : A) :
    soLx Jp Jm = (1 / 2 : ℂ) • (Jp + Jm) := by rfl

/-- Basis-change generator `L_y = (i / 2) • (J₋ - J₊)`. -/
noncomputable def soLy {A : Type*} [Sub A] [SMul ℂ A] (Jp Jm : A) : A :=
  (Complex.I / 2) • (Jm - Jp)

/-- Definitional unfolding of `soLy`. -/
theorem soLy_def {A : Type*} [Sub A] [SMul ℂ A] (Jp Jm : A) :
    soLy Jp Jm = (Complex.I / 2) • (Jm - Jp) := by rfl

/-- Inverse basis-change generator `J₀ = L_z`. -/
def suJ0 {A : Type*} (Lz : A) : A := Lz

/-- Definitional unfolding of `suJ0`. -/
theorem suJ0_def {A : Type*} (Lz : A) : suJ0 Lz = Lz := by rfl

/-- Inverse basis-change generator `J₊ = L_x + i • L_y`. -/
def suJp {A : Type*} [Add A] [SMul ℂ A] (Lx Ly : A) : A := Lx + Complex.I • Ly

/-- Definitional unfolding of `suJp`. -/
theorem suJp_def {A : Type*} [Add A] [SMul ℂ A] (Lx Ly : A) :
    suJp Lx Ly = Lx + Complex.I • Ly := by rfl

/-- Inverse basis-change generator `J₋ = L_x - i • L_y`. -/
def suJm {A : Type*} [Sub A] [SMul ℂ A] (Lx Ly : A) : A := Lx - Complex.I • Ly

/-- Definitional unfolding of `suJm`. -/
theorem suJm_def {A : Type*} [Sub A] [SMul ℂ A] (Lx Ly : A) :
    suJm Lx Ly = Lx - Complex.I • Ly := by rfl

@[simp]
theorem soLz_suJ0 {A : Type*} (Lz : A) : soLz (suJ0 Lz) = Lz := by rfl

@[simp]
theorem suJ0_soLz {A : Type*} (J0 : A) : suJ0 (soLz J0) = J0 := by rfl

@[simp]
theorem soLx_suJp_suJm {A : Type*} [AddCommGroup A] [Module ℂ A] (Lx Ly : A) :
    soLx (suJp Lx Ly) (suJm Lx Ly) = Lx := by
  rw [soLx_def, suJp_def, suJm_def, add_add_sub_cancel, ← two_smul ℂ Lx, smul_smul]
  norm_num

@[simp]
theorem soLy_suJp_suJm {A : Type*} [AddCommGroup A] [Module ℂ A] (Lx Ly : A) :
    soLy (suJp Lx Ly) (suJm Lx Ly) = Ly := by
  rw [soLy_def, suJp_def, suJm_def,
    show (Lx - Complex.I • Ly) - (Lx + Complex.I • Ly) = -(Complex.I • Ly + Complex.I • Ly)
      by abel,
    ← two_smul ℂ, smul_neg, ← neg_smul, smul_smul, smul_smul,
    show -(Complex.I / 2) * 2 * Complex.I = -(Complex.I * Complex.I) by ring,
    Complex.I_mul_I, neg_neg, one_smul]

private theorem I_mul_I_div_two : Complex.I * (Complex.I / 2) = -(1 / 2 : ℂ) := by
  calc
    Complex.I * (Complex.I / 2) = (Complex.I * Complex.I) / 2 := by ring
    _ = -(1 / 2 : ℂ) := by rw [Complex.I_mul_I]; ring

@[simp]
theorem suJp_soLx_soLy {A : Type*} [AddCommGroup A] [Module ℂ A] (Jp Jm : A) :
    suJp (soLx Jp Jm) (soLy Jp Jm) = Jp := by
  rw [suJp_def, soLx_def, soLy_def, smul_smul, I_mul_I_div_two, smul_add, smul_sub, neg_smul,
    neg_smul,
    show (1 / 2 : ℂ) • Jp + (1 / 2 : ℂ) • Jm + (-((1 / 2 : ℂ) • Jm) - -((1 / 2 : ℂ) • Jp)) =
      ((1 / 2 : ℂ) + (1 / 2 : ℂ)) • Jp by rw [add_smul]; abel]
  norm_num

@[simp]
theorem suJm_soLx_soLy {A : Type*} [AddCommGroup A] [Module ℂ A] (Jp Jm : A) :
    suJm (soLx Jp Jm) (soLy Jp Jm) = Jm := by
  rw [suJm_def, soLx_def, soLy_def, smul_smul, I_mul_I_div_two, smul_add, smul_sub, neg_smul,
    neg_smul,
    show (1 / 2 : ℂ) • Jp + (1 / 2 : ℂ) • Jm - (-((1 / 2 : ℂ) • Jm) - -((1 / 2 : ℂ) • Jp)) =
      ((1 / 2 : ℂ) + (1 / 2 : ℂ)) • Jm by rw [add_smul]; abel]
  norm_num

/-- Bundled basis-change map sending `(Lx, Ly, Lz)` to `(J0, Jp, Jm)`. -/
def soToSu {A : Type*} [Add A] [Sub A] [SMul ℂ A] (t : A × A × A) : A × A × A :=
  (suJ0 t.2.2, suJp t.1 t.2.1, suJm t.1 t.2.1)

/-- Definitional unfolding of `soToSu`. -/
theorem soToSu_def {A : Type*} [Add A] [Sub A] [SMul ℂ A] (t : A × A × A) :
    soToSu t = (suJ0 t.2.2, suJp t.1 t.2.1, suJm t.1 t.2.1) := by rfl

/-- Bundled basis-change map sending `(J0, Jp, Jm)` to `(Lx, Ly, Lz)`. -/
noncomputable def suToSo {A : Type*} [Add A] [Sub A] [SMul ℂ A] (t : A × A × A) : A × A × A :=
  (soLx t.2.1 t.2.2, soLy t.2.1 t.2.2, soLz t.1)

/-- Definitional unfolding of `suToSo`. -/
theorem suToSo_def {A : Type*} [Add A] [Sub A] [SMul ℂ A] (t : A × A × A) :
    suToSo t = (soLx t.2.1 t.2.2, soLy t.2.1 t.2.2, soLz t.1) := by rfl

/-- Round-trip `soToSu (suToSo t) = t`. -/
@[simp]
theorem soToSu_suToSo {A : Type*} [AddCommGroup A] [Module ℂ A] (t : A × A × A) :
    soToSu (suToSo t) = t := by
  rcases t with ⟨J0, Jp, Jm⟩
  simp [soToSu_def, suToSo_def]

/-- Round-trip `suToSo (soToSu t) = t`. -/
@[simp]
theorem suToSo_soToSu {A : Type*} [AddCommGroup A] [Module ℂ A] (t : A × A × A) :
    suToSo (soToSu t) = t := by
  rcases t with ⟨Lx, Ly, Lz⟩
  simp [soToSu_def, suToSo_def]

/-- Defining relations of the parity-deformed algebra `so_ν(3)` with parameter `ν : ℂ` in an
associative `ℂ`-algebra `A`, with the corrected `[L_x, L_y]` bracket. -/
structure IsSoNu3 {A : Type*} [Ring A] [Algebra ℂ A] (ν : ℂ) (Lx Ly Lz P Q K : A) : Prop where
  comm_Lz_Lx : Lz * Lx - Lx * Lz = Complex.I • Ly
  comm_Lz_Ly : Lz * Ly - Ly * Lz = -(Complex.I • Lx)
  comm_Lx_Ly : Lx * Ly - Ly * Lx = Complex.I • (Lz + ν • P + (ν * (2 * ν + 1)) • K)
  comm_K_Q : K * Q - Q * K = 0
  comm_K_P : K * P - P * K = 0
  comm_K_Lz : K * Lz - Lz * K = 0
  anticomm_K_Lx : K * Lx + Lx * K = 0
  anticomm_K_Ly : K * Ly + Ly * K = 0
  comm_Q_P : Q * P - P * Q = 0
  comm_Q_Lz : Q * Lz - Lz * Q = 0
  anticomm_Q_Lx : Q * Lx + Lx * Q = 0
  anticomm_Q_Ly : Q * Ly + Ly * Q = 0
  comm_P_Lz : P * Lz - Lz * P = 0
  anticomm_P_Lx : P * Lx + Lx * P = (2 * Complex.I) • (Q * Ly)
  anticomm_P_Ly : P * Ly + Ly * P = -((2 * Complex.I) • (Q * Lx))

/-- `IsSoNu3` is preserved under `ℂ`-algebra homomorphisms. -/
theorem IsSoNu3.map {A B : Type*} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    {ν : ℂ} {Lx Ly Lz P Q K : A} (h : IsSoNu3 ν Lx Ly Lz P Q K) (φ : A →ₐ[ℂ] B) :
    IsSoNu3 ν (φ Lx) (φ Ly) (φ Lz) (φ P) (φ Q) (φ K) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [← map_mul, ← map_sub, ← map_add]
  · rw [h.comm_Lz_Lx, map_smul]
  · rw [h.comm_Lz_Ly, map_neg, map_smul]
  · rw [h.comm_Lx_Ly, map_smul, map_add, map_add, map_smul, map_smul]
  · rw [h.comm_K_Q, map_zero]
  · rw [h.comm_K_P, map_zero]
  · rw [h.comm_K_Lz, map_zero]
  · rw [h.anticomm_K_Lx, map_zero]
  · rw [h.anticomm_K_Ly, map_zero]
  · rw [h.comm_Q_P, map_zero]
  · rw [h.comm_Q_Lz, map_zero]
  · rw [h.anticomm_Q_Lx, map_zero]
  · rw [h.anticomm_Q_Ly, map_zero]
  · rw [h.comm_P_Lz, map_zero]
  · rw [h.anticomm_P_Lx, map_smul, map_mul]
  · rw [h.anticomm_P_Ly, map_neg, map_smul, map_mul]

private theorem anticomm_smul_add {A : Type*} [Ring A] [Algebra ℂ A] {Z X Y : A} (c : ℂ)
    (hX : Z * X + X * Z = 0) (hY : Z * Y + Y * Z = 0) :
    Z * (c • (X + Y)) + (c • (X + Y)) * Z = 0 := by
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, mul_add, add_mul,
    show Z * X + Z * Y + (X * Z + Y * Z) = (Z * X + X * Z) + (Z * Y + Y * Z) by abel,
    hX, hY, add_zero, smul_zero]

private theorem anticomm_smul_sub {A : Type*} [Ring A] [Algebra ℂ A] {Z X Y : A} (c : ℂ)
    (hX : Z * X + X * Z = 0) (hY : Z * Y + Y * Z = 0) :
    Z * (c • (X - Y)) + (c • (X - Y)) * Z = 0 := by
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, mul_sub, sub_mul,
    show Z * X - Z * Y + (X * Z - Y * Z) = (Z * X + X * Z) - (Z * Y + Y * Z) by abel,
    hX, hY, sub_zero, smul_zero]

private theorem anticomm_add_smul {A : Type*} [Ring A] [Algebra ℂ A] {Z X Y : A} (c : ℂ)
    (hX : Z * X + X * Z = 0) (hY : Z * Y + Y * Z = 0) :
    Z * (X + c • Y) + (X + c • Y) * Z = 0 := by
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    show Z * X + c • (Z * Y) + (X * Z + c • (Y * Z)) =
      (Z * X + X * Z) + (c • (Z * Y) + c • (Y * Z)) by abel,
    ← smul_add, hX, hY, smul_zero, add_zero]

private theorem anticomm_sub_smul {A : Type*} [Ring A] [Algebra ℂ A] {Z X Y : A} (c : ℂ)
    (hX : Z * X + X * Z = 0) (hY : Z * Y + Y * Z = 0) :
    Z * (X - c • Y) + (X - c • Y) * Z = 0 := by
  rw [sub_eq_add_neg, ← neg_smul]
  exact anticomm_add_smul (-c) hX hY

/-- Forward equivalence: any `IsSlNu2` algebra yields an `IsSoNu3` algebra under `soLx`,
`soLy`, `soLz`. -/
theorem IsSlNu2.toIsSoNu3 {A : Type*} [Ring A] [Algebra ℂ A] {ν : ℂ} {J0 Jp Jm P Q K : A}
    (h : IsSlNu2 ν J0 Jp Jm P Q K) :
    IsSoNu3 ν (soLx Jp Jm) (soLy Jp Jm) (soLz J0) P Q K where
  comm_Lz_Lx := by
    rw [soLz_def, soLx_def, soLy_def, mul_smul_comm, smul_mul_assoc, ← smul_sub, mul_add, add_mul,
      show J0 * Jp + J0 * Jm - (Jp * J0 + Jm * J0) =
        (J0 * Jp - Jp * J0) + (J0 * Jm - Jm * J0) by abel,
      h.comm_J0_Jp, h.comm_J0_Jm, smul_smul, I_mul_I_div_two, neg_smul, ← smul_neg,
      show -(Jm - Jp) = Jp + -Jm by abel]
  comm_Lz_Ly := by
    rw [soLz_def, soLy_def, soLx_def, mul_smul_comm, smul_mul_assoc, ← smul_sub, mul_sub, sub_mul,
      show J0 * Jm - J0 * Jp - (Jm * J0 - Jp * J0) =
        (J0 * Jm - Jm * J0) - (J0 * Jp - Jp * J0) by abel,
      h.comm_J0_Jm, h.comm_J0_Jp, smul_smul,
      show -Jm - Jp = -(Jp + Jm) by abel, smul_neg, ← neg_smul,
      show -(Complex.I / 2) = -(Complex.I * (1 / 2 : ℂ)) by ring, neg_smul]
  comm_Lx_Ly := by
    rw [soLx_def, soLy_def, soLz_def, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      mul_smul_comm, smul_smul, smul_smul, mul_comm (Complex.I / 2), ← smul_sub,
      show (Jp + Jm) * (Jm - Jp) - (Jm - Jp) * (Jp + Jm) = (2 : ℂ) • (Jp * Jm - Jm * Jp) by
        rw [two_smul]; noncomm_ring,
      h.comm_Jp_Jm]
    simp only [smul_add, smul_smul]
    refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_ <;> (congr 1; ring)
  comm_K_Q := h.comm_K_Q
  comm_K_P := h.comm_K_P
  comm_K_Lz := by rw [soLz_def]; exact h.comm_K_J0
  anticomm_K_Lx := by rw [soLx_def]; exact anticomm_smul_add _ h.anticomm_K_Jp h.anticomm_K_Jm
  anticomm_K_Ly := by rw [soLy_def]; exact anticomm_smul_sub _ h.anticomm_K_Jm h.anticomm_K_Jp
  comm_Q_P := h.comm_Q_P
  comm_Q_Lz := by rw [soLz_def]; exact h.comm_Q_J0
  anticomm_Q_Lx := by rw [soLx_def]; exact anticomm_smul_add _ h.anticomm_Q_Jp h.anticomm_Q_Jm
  anticomm_Q_Ly := by rw [soLy_def]; exact anticomm_smul_sub _ h.anticomm_Q_Jm h.anticomm_Q_Jp
  comm_P_Lz := by rw [soLz_def]; exact h.comm_P_J0
  anticomm_P_Lx := by
    rw [soLx_def, soLy_def, mul_smul_comm, smul_mul_assoc, ← smul_add, mul_add, add_mul,
      show P * Jp + P * Jm + (Jp * P + Jm * P) =
        (P * Jp + Jp * P) + (P * Jm + Jm * P) by abel,
      h.anticomm_P_Jp, h.anticomm_P_Jm, mul_smul_comm, smul_smul,
      show (2 * Complex.I) * (Complex.I / 2) = -1 by
        rw [show (2 * Complex.I) * (Complex.I / 2) = Complex.I * Complex.I by ring,
          Complex.I_mul_I],
      neg_one_smul, ← sub_eq_add_neg, ← smul_sub, smul_smul,
      show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul, mul_sub, neg_sub]
  anticomm_P_Ly := by
    rw [soLy_def, soLx_def, mul_smul_comm, smul_mul_assoc, ← smul_add, mul_sub, sub_mul,
      show P * Jm - P * Jp + (Jm * P - Jp * P) =
        (P * Jm + Jm * P) - (P * Jp + Jp * P) by abel,
      h.anticomm_P_Jm, h.anticomm_P_Jp, mul_smul_comm, smul_smul,
      show -((2 : ℂ) • (Q * Jm)) - (2 : ℂ) • (Q * Jp) =
        -((2 : ℂ) • (Q * Jp) + (2 : ℂ) • (Q * Jm)) by abel,
      ← smul_add, smul_neg, ← neg_smul, smul_smul, ← neg_smul, ← mul_add]
    congr 1
    ring

/-- Backward equivalence: any `IsSoNu3` algebra yields an `IsSlNu2` algebra under `suJ0`,
`suJp`, `suJm`. -/
theorem IsSoNu3.toIsSlNu2 {A : Type*} [Ring A] [Algebra ℂ A] {ν : ℂ} {Lx Ly Lz P Q K : A}
    (h : IsSoNu3 ν Lx Ly Lz P Q K) :
    IsSlNu2 ν (suJ0 Lz) (suJp Lx Ly) (suJm Lx Ly) P Q K where
  comm_J0_Jp := by
    rw [suJ0_def, suJp_def, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      show Lz * Lx + Complex.I • (Lz * Ly) - (Lx * Lz + Complex.I • (Ly * Lz)) =
        (Lz * Lx - Lx * Lz) + Complex.I • (Lz * Ly - Ly * Lz) by rw [smul_sub]; abel,
      h.comm_Lz_Lx, h.comm_Lz_Ly, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg,
      add_comm]
  comm_J0_Jm := by
    rw [suJ0_def, suJm_def, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      show Lz * Lx - Complex.I • (Lz * Ly) - (Lx * Lz - Complex.I • (Ly * Lz)) =
        (Lz * Lx - Lx * Lz) - Complex.I • (Lz * Ly - Ly * Lz) by rw [smul_sub]; abel,
      h.comm_Lz_Lx, h.comm_Lz_Ly, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
    abel
  comm_Jp_Jm := by
    rw [suJp_def, suJm_def, suJ0_def]
    have hmul : (Lx + Complex.I • Ly) * (Lx - Complex.I • Ly) -
        (Lx - Complex.I • Ly) * (Lx + Complex.I • Ly) =
        (-(2 * Complex.I)) • (Lx * Ly - Ly * Lx) := by
      simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
        smul_sub, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
      rw [show (-(2 * Complex.I)) • (Lx * Ly) - (-(2 * Complex.I)) • (Ly * Lx) =
          -(Complex.I • (Lx * Ly) + Complex.I • (Lx * Ly)) +
            (Complex.I • (Ly * Lx) + Complex.I • (Ly * Lx)) by
        rw [neg_smul, neg_smul, ← two_smul ℂ, smul_smul, ← two_smul ℂ, smul_smul]; abel]
      abel
    rw [hmul, h.comm_Lx_Ly, smul_smul,
      show -(2 * Complex.I) * Complex.I = 2 by
        rw [neg_mul, mul_assoc, Complex.I_mul_I]; ring]
    simp only [smul_add, smul_smul, mul_assoc]
  comm_K_Q := h.comm_K_Q
  comm_K_P := h.comm_K_P
  comm_K_J0 := by rw [suJ0_def]; exact h.comm_K_Lz
  anticomm_K_Jp := by rw [suJp_def]; exact anticomm_add_smul _ h.anticomm_K_Lx h.anticomm_K_Ly
  anticomm_K_Jm := by rw [suJm_def]; exact anticomm_sub_smul _ h.anticomm_K_Lx h.anticomm_K_Ly
  comm_Q_P := h.comm_Q_P
  comm_Q_J0 := by rw [suJ0_def]; exact h.comm_Q_Lz
  anticomm_Q_Jp := by rw [suJp_def]; exact anticomm_add_smul _ h.anticomm_Q_Lx h.anticomm_Q_Ly
  anticomm_Q_Jm := by rw [suJm_def]; exact anticomm_sub_smul _ h.anticomm_Q_Lx h.anticomm_Q_Ly
  comm_P_J0 := by rw [suJ0_def]; exact h.comm_P_Lz
  anticomm_P_Jp := by
    rw [suJp_def, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      show P * Lx + Complex.I • (P * Ly) + (Lx * P + Complex.I • (Ly * P)) =
        (P * Lx + Lx * P) + Complex.I • (P * Ly + Ly * P) by rw [smul_add]; abel,
      h.anticomm_P_Lx, h.anticomm_P_Ly, smul_neg, smul_smul,
      show Complex.I * (2 * Complex.I) = -2 by rw [mul_left_comm, Complex.I_mul_I]; ring,
      show (-2 : ℂ) = -(2 : ℂ) by norm_num, neg_smul, neg_neg,
      mul_add, mul_smul_comm, smul_add, smul_smul]
    abel
  anticomm_P_Jm := by
    rw [suJm_def, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      show P * Lx - Complex.I • (P * Ly) + (Lx * P - Complex.I • (Ly * P)) =
        (P * Lx + Lx * P) - Complex.I • (P * Ly + Ly * P) by rw [smul_add]; abel,
      h.anticomm_P_Lx, h.anticomm_P_Ly, smul_neg, smul_smul,
      show Complex.I * (2 * Complex.I) = -2 by rw [mul_left_comm, Complex.I_mul_I]; ring,
      show (-2 : ℂ) = -(2 : ℂ) by norm_num, neg_smul, neg_neg,
      mul_sub, mul_smul_comm, smul_sub, smul_smul]
    abel

/-- Bijective equivalence between `IsSlNu2` and `IsSoNu3` under the forward basis change
`(soLx, soLy, soLz)`. -/
theorem isSlNu2_iff_isSoNu3 {A : Type*} [Ring A] [Algebra ℂ A] {ν : ℂ}
    {J0 Jp Jm P Q K : A} :
    IsSlNu2 ν J0 Jp Jm P Q K ↔
      IsSoNu3 ν (soLx Jp Jm) (soLy Jp Jm) (soLz J0) P Q K := by
  refine ⟨IsSlNu2.toIsSoNu3, fun h ↦ ?_⟩
  have h1 := h.toIsSlNu2
  simpa using h1

/-- Bijective equivalence between `IsSoNu3` and `IsSlNu2` under the inverse basis change
`(suJ0, suJp, suJm)`. -/
theorem isSoNu3_iff_isSlNu2 {A : Type*} [Ring A] [Algebra ℂ A] {ν : ℂ}
    {Lx Ly Lz P Q K : A} :
    IsSoNu3 ν Lx Ly Lz P Q K ↔
      IsSlNu2 ν (suJ0 Lz) (suJp Lx Ly) (suJm Lx Ly) P Q K := by
  refine ⟨IsSoNu3.toIsSlNu2, fun h ↦ ?_⟩
  have h1 := h.toIsSoNu3
  simpa using h1

end AbstractSoNu3

section Fock2SoNu3

/-- Two-mode Fock realization of `L_x = (1 / 2) • (J₊ + J₋)`. -/
noncomputable def fock2Lx (ν : ℝ) : Module.End ℂ Fock2 := soLx (fock2Jp ν) (fock2Jm ν)

/-- Definitional unfolding of `fock2Lx`. -/
theorem fock2Lx_def (ν : ℝ) : fock2Lx ν = soLx (fock2Jp ν) (fock2Jm ν) := by rfl

/-- Two-mode Fock realization of `L_y = (i / 2) • (J₋ - J₊)`. -/
noncomputable def fock2Ly (ν : ℝ) : Module.End ℂ Fock2 := soLy (fock2Jp ν) (fock2Jm ν)

/-- Definitional unfolding of `fock2Ly`. -/
theorem fock2Ly_def (ν : ℝ) : fock2Ly ν = soLy (fock2Jp ν) (fock2Jm ν) := by rfl

/-- Two-mode Fock realization of `L_z = J₀`. -/
noncomputable def fock2Lz : Module.End ℂ Fock2 := soLz fock2J0

/-- Definitional unfolding of `fock2Lz`. -/
theorem fock2Lz_def : fock2Lz = soLz fock2J0 := by rfl

/-- The two-mode Fock representation satisfies `IsSoNu3` for every `ν > -1 / 2`. -/
theorem fock2_isSoNu3 {ν : ℝ} (hν : -1 / 2 < ν) :
    IsSoNu3 (ν : ℂ) (fock2Lx ν) (fock2Ly ν) fock2Lz fock2P fock2Q fock2K :=
  (fock2_isSlNu2 hν).toIsSoNu3

private theorem fock2Inner_sub_left (u₁ u₂ v : Fock2) :
    fock2Inner (u₁ - u₂) v = fock2Inner u₁ v - fock2Inner u₂ v := by
  rw [sub_eq_add_neg, fock2Inner_add_left, ← neg_one_smul ℂ u₂, fock2Inner_smul_left]
  simp [sub_eq_add_neg]

private theorem fock2Inner_sub_right (u v₁ v₂ : Fock2) :
    fock2Inner u (v₁ - v₂) = fock2Inner u v₁ - fock2Inner u v₂ := by
  rw [sub_eq_add_neg, fock2Inner_add_right, ← neg_one_smul ℂ v₂, fock2Inner_smul_right]
  simp [sub_eq_add_neg]

private theorem fock2Inner_fock2Jm_eq_fock2Jp (ν : ℝ) (u v : Fock2) :
    fock2Inner (fock2Jm ν u) v = fock2Inner u (fock2Jp ν v) := by
  rw [← fock2Inner_conj_symm, ← fock2Inner_fock2Jp_eq_fock2Jm, fock2Inner_conj_symm]

/-- `fock2Lz` is Hermitian with respect to `fock2Inner`. -/
theorem fock2Inner_fock2Lz_hermitian (u v : Fock2) :
    fock2Inner (fock2Lz u) v = fock2Inner u (fock2Lz v) :=
  fock2Inner_fock2J0_hermitian u v

/-- `fock2Lx ν` is Hermitian with respect to `fock2Inner` for every `ν : ℝ`. -/
theorem fock2Inner_fock2Lx_hermitian (ν : ℝ) (u v : Fock2) :
    fock2Inner (fock2Lx ν u) v = fock2Inner u (fock2Lx ν v) := by
  rw [fock2Lx_def, soLx_def, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.add_apply, fock2Inner_smul_left, fock2Inner_smul_right,
    fock2Inner_add_left, fock2Inner_add_right, fock2Inner_fock2Jp_eq_fock2Jm,
    fock2Inner_fock2Jm_eq_fock2Jp, add_comm (fock2Inner u (fock2Jm ν v))]
  simp

/-- `fock2Ly ν` is Hermitian with respect to `fock2Inner` for every `ν : ℝ`. -/
theorem fock2Inner_fock2Ly_hermitian (ν : ℝ) (u v : Fock2) :
    fock2Inner (fock2Ly ν u) v = fock2Inner u (fock2Ly ν v) := by
  rw [fock2Ly_def, soLy_def, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.sub_apply, fock2Inner_smul_left, fock2Inner_smul_right,
    fock2Inner_sub_left, fock2Inner_sub_right, fock2Inner_fock2Jp_eq_fock2Jm,
    fock2Inner_fock2Jm_eq_fock2Jp,
    show star (Complex.I / 2) = -(Complex.I / 2) by simp [neg_div], neg_mul, ← mul_neg, neg_sub]

end Fock2SoNu3

section SpinSoNu3

/-- Spin-`j` matrix `L_x = (1 / 2) • (J₊ + J₋)`. -/
noncomputable def spinLx (twoJ : ℕ) (ν : ℝ) : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ :=
  soLx (spinJp twoJ ν) (spinJm twoJ ν)

/-- Definitional unfolding of `spinLx`. -/
theorem spinLx_def (twoJ : ℕ) (ν : ℝ) :
    spinLx twoJ ν = soLx (spinJp twoJ ν) (spinJm twoJ ν) := by rfl

/-- Spin-`j` matrix `L_y = (i / 2) • (J₋ - J₊)`. -/
noncomputable def spinLy (twoJ : ℕ) (ν : ℝ) : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ :=
  soLy (spinJp twoJ ν) (spinJm twoJ ν)

/-- Definitional unfolding of `spinLy`. -/
theorem spinLy_def (twoJ : ℕ) (ν : ℝ) :
    spinLy twoJ ν = soLy (spinJp twoJ ν) (spinJm twoJ ν) := by rfl

/-- Spin-`j` matrix `L_z = J₀`. -/
noncomputable def spinLz (twoJ : ℕ) : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ :=
  soLz (spinJ0 twoJ)

/-- Definitional unfolding of `spinLz`. -/
theorem spinLz_def (twoJ : ℕ) : spinLz twoJ = soLz (spinJ0 twoJ) := by rfl

/-- `spinEmbed twoJ` intertwines `spinLx twoJ ν` with `fock2Lx ν`. -/
theorem spinLx_intertwine (twoJ : ℕ) (ν : ℝ) (v : Fin (twoJ + 1) → ℂ) :
    spinEmbed twoJ (spinLx twoJ ν *ᵥ v) = fock2Lx ν (spinEmbed twoJ v) := by
  rw [spinLx_def, soLx_def, fock2Lx_def, soLx_def, Matrix.smul_mulVec, Matrix.add_mulVec,
    map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, spinJp_intertwine,
    spinJm_intertwine]

/-- `spinEmbed twoJ` intertwines `spinLy twoJ ν` with `fock2Ly ν`. -/
theorem spinLy_intertwine (twoJ : ℕ) (ν : ℝ) (v : Fin (twoJ + 1) → ℂ) :
    spinEmbed twoJ (spinLy twoJ ν *ᵥ v) = fock2Ly ν (spinEmbed twoJ v) := by
  rw [spinLy_def, soLy_def, fock2Ly_def, soLy_def, Matrix.smul_mulVec, Matrix.sub_mulVec,
    map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, spinJm_intertwine,
    spinJp_intertwine]

/-- `spinEmbed twoJ` intertwines `spinLz twoJ` with `fock2Lz`. -/
theorem spinLz_intertwine (twoJ : ℕ) (v : Fin (twoJ + 1) → ℂ) :
    spinEmbed twoJ (spinLz twoJ *ᵥ v) = fock2Lz (spinEmbed twoJ v) :=
  spinJ0_intertwine twoJ v

/-- The spin-`j` matrix representation satisfies `IsSoNu3` for every `twoJ : ℕ` and
`ν > -1 / 2`. -/
theorem spin_isSoNu3 {twoJ : ℕ} {ν : ℝ} (hν : -1 / 2 < ν) :
    IsSoNu3 (ν : ℂ) (spinLx twoJ ν) (spinLy twoJ ν) (spinLz twoJ)
      (spinP twoJ) (spinQ twoJ) (spinK twoJ) :=
  (spin_isSlNu2 hν).toIsSoNu3

/-- `spinLx twoJ ν` is a Hermitian matrix for every `twoJ : ℕ` and `ν : ℝ`. -/
theorem spinLx_isHermitian (twoJ : ℕ) (ν : ℝ) : (spinLx twoJ ν).IsHermitian := by
  rw [Matrix.IsHermitian, spinLx_def, soLx_def, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, spinJp_conjTranspose, spinJm_conjTranspose,
    add_comm (spinJm twoJ ν)]
  simp

/-- `spinLy twoJ ν` is a Hermitian matrix for every `twoJ : ℕ` and `ν : ℝ`. -/
theorem spinLy_isHermitian (twoJ : ℕ) (ν : ℝ) : (spinLy twoJ ν).IsHermitian := by
  rw [Matrix.IsHermitian, spinLy_def, soLy_def, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sub, spinJm_conjTranspose, spinJp_conjTranspose,
    show star (Complex.I / 2) = -(Complex.I / 2) by simp [neg_div], neg_smul, ← smul_neg,
    neg_sub]

/-- `spinLz twoJ` is a Hermitian matrix for every `twoJ : ℕ`. -/
theorem spinLz_isHermitian (twoJ : ℕ) : (spinLz twoJ).IsHermitian := by
  rw [Matrix.IsHermitian, spinLz_def, soLz_def, spinJ0_conjTranspose]

/-- `[R_L, L_z] = 0` for `R_L := spinRJ twoJ`. -/
theorem comm_spinRJ_spinLz (twoJ : ℕ) :
    spinRJ twoJ * spinLz twoJ - spinLz twoJ * spinRJ twoJ = 0 :=
  comm_spinRJ_spinJ0 twoJ

/-- `{R_L, L_x} = 0` for `R_L := spinRJ twoJ`. -/
theorem anticomm_spinRJ_spinLx (twoJ : ℕ) (ν : ℝ) :
    spinRJ twoJ * spinLx twoJ ν + spinLx twoJ ν * spinRJ twoJ = 0 := by
  rw [spinLx_def, soLx_def]
  exact anticomm_smul_add _ (anticomm_spinRJ_spinJp twoJ ν) (anticomm_spinRJ_spinJm twoJ ν)

/-- `{R_L, L_y} = 0` for `R_L := spinRJ twoJ`. -/
theorem anticomm_spinRJ_spinLy (twoJ : ℕ) (ν : ℝ) :
    spinRJ twoJ * spinLy twoJ ν + spinLy twoJ ν * spinRJ twoJ = 0 := by
  rw [spinLy_def, soLy_def]
  exact anticomm_smul_sub _ (anticomm_spinRJ_spinJm twoJ ν) (anticomm_spinRJ_spinJp twoJ ν)

/-- Commutator `[L_z, L_x] = i • L_y` in the spin-`j` representation for `ν > -1 / 2`. -/
theorem spin_comm_Lz_Lx (twoJ : ℕ) {ν : ℝ} (hν : -1 / 2 < ν) :
    spinLz twoJ * spinLx twoJ ν - spinLx twoJ ν * spinLz twoJ =
      Complex.I • spinLy twoJ ν :=
  (spin_isSoNu3 hν).comm_Lz_Lx

/-- Commutator `[L_z, L_y] = -(i • L_x)` in the spin-`j` representation for `ν > -1 / 2`. -/
theorem spin_comm_Lz_Ly (twoJ : ℕ) {ν : ℝ} (hν : -1 / 2 < ν) :
    spinLz twoJ * spinLy twoJ ν - spinLy twoJ ν * spinLz twoJ =
      -(Complex.I • spinLx twoJ ν) :=
  (spin_isSoNu3 hν).comm_Lz_Ly

/-- Sharp odd-`2j` commutator `[L_x, L_y] = i • (L_z + ν(2ν + twoJ + 1) R_L)`. -/
theorem spin_odd_comm_Lx_Ly {twoJ : ℕ} (h : Odd twoJ) {ν : ℝ} (hν : -1 / 2 < ν) :
    spinLx twoJ ν * spinLy twoJ ν - spinLy twoJ ν * spinLx twoJ ν =
      Complex.I • (spinLz twoJ + ((ν : ℂ) * (2 * ν + twoJ + 1)) • spinRJ twoJ) := by
  have hs := spin_isSoNu3 (twoJ := twoJ) hν
  rw [hs.comm_Lx_Ly, spinP_eq_twoJ_smul_spinRJ h, spinK_eq_spinRJ h, smul_smul,
    add_assoc, ← add_smul]
  congr 3
  ring

/-- Sharp even-`2j` commutator `[L_x, L_y] = i • (L_z * (1 + 2ν R_L))`. -/
theorem spin_even_comm_Lx_Ly {twoJ : ℕ} (h : Even twoJ) {ν : ℝ} (hν : -1 / 2 < ν) :
    spinLx twoJ ν * spinLy twoJ ν - spinLy twoJ ν * spinLx twoJ ν =
      Complex.I • (spinLz twoJ * (1 + (2 * (ν : ℂ)) • spinRJ twoJ)) := by
  have hs := spin_isSoNu3 (twoJ := twoJ) hν
  rw [hs.comm_Lx_Ly, spinP_eq_two_mul_J0_RJ h, spinK_eq_zero h, smul_zero, add_zero, smul_smul,
    spinLz_def, soLz_def, mul_add, mul_one, mul_smul_comm]
  congr 2
  ring

private theorem absurd_I_mul_pos_eq_real {x y : ℝ} (hx : 0 < x)
    (h : Complex.I * (x : ℂ) = (y : ℂ)) : False := by
  have him : x = 0 := by
    have him' := congrArg Complex.im h
    simpa using him'
  linarith

/-- On the spin-`j` representation (`1 ≤ twoJ`), the formula
`[L_x, L_y] = 2 L_z + 2ν P + 2ν(2ν + 1) K` is false for every `1 ≤ twoJ` and every
`ν > -1 / 2` (including `ν = 0`). -/
theorem erratum_soNu3_comm_false {twoJ : ℕ} (hJ : 1 ≤ twoJ) {ν : ℝ} (hν : -1 / 2 < ν) :
    spinLx twoJ ν * spinLy twoJ ν - spinLy twoJ ν * spinLx twoJ ν ≠
      (2 : ℂ) • spinLz twoJ + (2 * (ν : ℂ)) • spinP twoJ +
        (2 * (ν : ℂ) * (2 * ν + 1)) • spinK twoJ := by
  intro heq
  rw [(spin_isSoNu3 hν).comm_Lx_Ly] at heq
  have h00 := congrArg (fun M : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ ↦ M 0 0) heq
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, spinLz_def, soLz_def, spinJ0_def,
    spinP_def, spinK_def, Matrix.diagonal_apply_eq, Fin.val_zero, CharP.cast_eq_zero, sub_zero,
    pow_zero, mul_one, zero_mul, Nat.sub_zero] at h00
  rcases Nat.even_or_odd twoJ with he | ho
  · rw [he.neg_one_pow] at h00
    rw [show (twoJ : ℂ) / 2 + (ν : ℂ) * (twoJ : ℂ) +
        (ν : ℂ) * (2 * (ν : ℂ) + 1) * ((1 - 1) / 2) =
        (((twoJ : ℝ) * (ν + 1 / 2) : ℝ) : ℂ) by push_cast; ring,
      show (2 : ℂ) * ((twoJ : ℂ) / 2) + 2 * (ν : ℂ) * (twoJ : ℂ) +
        2 * (ν : ℂ) * (2 * (ν : ℂ) + 1) * ((1 - 1) / 2) =
        (((2 * ((twoJ : ℝ) * (ν + 1 / 2)) : ℝ) : ℂ)) by push_cast; ring] at h00
    exact absurd_I_mul_pos_eq_real
      (mul_pos (by exact_mod_cast (by omega : 0 < twoJ)) (by linarith)) h00
  · rw [ho.neg_one_pow] at h00
    rw [show (twoJ : ℂ) / 2 + (ν : ℂ) * (twoJ : ℂ) +
        (ν : ℂ) * (2 * (ν : ℂ) + 1) * ((1 - -1) / 2) =
        (((ν + 1 / 2) * (2 * ν + (twoJ : ℝ)) : ℝ) : ℂ) by push_cast; ring,
      show (2 : ℂ) * ((twoJ : ℂ) / 2) + 2 * (ν : ℂ) * (twoJ : ℂ) +
        2 * (ν : ℂ) * (2 * (ν : ℂ) + 1) * ((1 - -1) / 2) =
        (((2 * ((ν + 1 / 2) * (2 * ν + (twoJ : ℝ))) : ℝ) : ℂ)) by push_cast; ring] at h00
    have ht : (1 : ℝ) ≤ (twoJ : ℝ) := by exact_mod_cast hJ
    exact absurd_I_mul_pos_eq_real (mul_pos (by linarith) (by linarith)) h00

/-- Non-vacuous counterexample witness for `erratum_soNu3_comm_false` at `twoJ = 1`, `ν = 0`. -/
theorem erratum_soNu3_comm_witness :
    1 ≤ (1 : ℕ) ∧ (-1 / 2 : ℝ) < 0 ∧
      spinLx 1 0 * spinLy 1 0 - spinLy 1 0 * spinLx 1 0 ≠
        (2 : ℂ) • spinLz 1 + (2 * (0 : ℂ)) • spinP 1 +
          (2 * (0 : ℂ) * (2 * 0 + 1)) • spinK 1 :=
  ⟨le_rfl, by norm_num, by
    simpa using erratum_soNu3_comm_false (twoJ := 1) (ν := 0) le_rfl (by norm_num)⟩

/-- In the odd-`2j` sector, the formula `[L_x, L_y] = 2 L_z + 2ν(2ν + j + 1) R_L` (with
`j = twoJ / 2`) is false for every odd `twoJ` and every `ν > -1 / 2` (including `ν = 0`). -/
theorem erratum_odd_soNu3_comm_false {twoJ : ℕ} (h : Odd twoJ) {ν : ℝ} (hν : -1 / 2 < ν) :
    spinLx twoJ ν * spinLy twoJ ν - spinLy twoJ ν * spinLx twoJ ν ≠
      (2 : ℂ) • spinLz twoJ + (2 * (ν : ℂ) * (2 * ν + (twoJ : ℂ) / 2 + 1)) • spinRJ twoJ := by
  intro heq
  rw [spin_odd_comm_Lx_Ly h hν] at heq
  have h00 := congrArg (fun M : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ ↦ M 0 0) heq
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, spinLz_def, soLz_def, spinJ0_def,
    spinRJ_def, Matrix.diagonal_apply_eq, Fin.val_zero, CharP.cast_eq_zero, sub_zero, pow_zero,
    mul_one] at h00
  rw [show (twoJ : ℂ) / 2 + (ν : ℂ) * (2 * (ν : ℂ) + (twoJ : ℂ) + 1) =
      (((ν + 1 / 2) * (2 * ν + (twoJ : ℝ)) : ℝ) : ℂ) by push_cast; ring,
    show (2 : ℂ) * ((twoJ : ℂ) / 2) + 2 * (ν : ℂ) * (2 * (ν : ℂ) + (twoJ : ℂ) / 2 + 1) =
      ((((twoJ : ℝ) + 2 * ν * (2 * ν + (twoJ : ℝ) / 2 + 1) : ℝ) : ℂ)) by push_cast; ring] at h00
  have hJ : 1 ≤ twoJ := by rcases h with ⟨k, rfl⟩; omega
  have ht : (1 : ℝ) ≤ (twoJ : ℝ) := by exact_mod_cast hJ
  exact absurd_I_mul_pos_eq_real (mul_pos (by linarith) (by linarith)) h00

/-- Non-vacuous counterexample witness for `erratum_odd_soNu3_comm_false` at `twoJ = 1`,
`ν = 0`. -/
theorem erratum_odd_soNu3_comm_witness :
    Odd (1 : ℕ) ∧ (-1 / 2 : ℝ) < 0 ∧
      spinLx 1 0 * spinLy 1 0 - spinLy 1 0 * spinLx 1 0 ≠
        (2 : ℂ) • spinLz 1 + (2 * (0 : ℂ) * (2 * 0 + (1 : ℂ) / 2 + 1)) • spinRJ 1 :=
  ⟨⟨0, rfl⟩, by norm_num, by
    simpa using erratum_odd_soNu3_comm_false (twoJ := 1) (ν := 0) ⟨0, rfl⟩ (by norm_num)⟩

/-- In the even-`2j` sector with `2 ≤ twoJ` (`j ≥ 1`), the formula
`[L_x, L_y] = 2 L_z (1 + 2ν R_L)` is false for every `ν > -1 / 2` (including `ν = 0`). -/
theorem erratum_even_soNu3_comm_false {twoJ : ℕ} (h : Even twoJ) (hJ : 2 ≤ twoJ) {ν : ℝ}
    (hν : -1 / 2 < ν) :
    spinLx twoJ ν * spinLy twoJ ν - spinLy twoJ ν * spinLx twoJ ν ≠
      (2 : ℂ) • (spinLz twoJ * (1 + (2 * (ν : ℂ)) • spinRJ twoJ)) := by
  intro heq
  rw [spin_even_comm_Lx_Ly h hν] at heq
  have h00 := congrArg (fun M : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ ↦ M 0 0) heq
  simp only [mul_add, mul_one, mul_smul_comm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    spinLz_def, soLz_def, spinJ0_def, spinRJ_def, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply_eq, Fin.val_zero, CharP.cast_eq_zero, sub_zero, pow_zero,
    mul_one] at h00
  rw [← mul_add Complex.I, ← mul_add (2 : ℂ),
    show (twoJ : ℂ) / 2 + 2 * (ν : ℂ) * ((twoJ : ℂ) / 2) =
      (((twoJ : ℝ) * (ν + 1 / 2) : ℝ) : ℂ) by push_cast; ring,
    show (2 : ℂ) * (((twoJ : ℝ) * (ν + 1 / 2) : ℝ) : ℂ) =
      (((2 * ((twoJ : ℝ) * (ν + 1 / 2)) : ℝ) : ℂ)) by push_cast; ring] at h00
  exact absurd_I_mul_pos_eq_real
    (mul_pos (by exact_mod_cast (by omega : 0 < twoJ)) (by linarith)) h00

/-- Non-vacuous counterexample witness for `erratum_even_soNu3_comm_false` at `twoJ = 2`,
`ν = 0`. -/
theorem erratum_even_soNu3_comm_witness :
    Even (2 : ℕ) ∧ 2 ≤ (2 : ℕ) ∧ (-1 / 2 : ℝ) < 0 ∧
      spinLx 2 0 * spinLy 2 0 - spinLy 2 0 * spinLx 2 0 ≠
        (2 : ℂ) • (spinLz 2 * (1 + (2 * (0 : ℂ)) • spinRJ 2)) :=
  ⟨⟨1, rfl⟩, le_rfl, by norm_num, by
    simpa using erratum_even_soNu3_comm_false (twoJ := 2) (ν := 0) ⟨1, rfl⟩ le_rfl (by norm_num)⟩

end SpinSoNu3

end Papers.arxiv_2407_12157
