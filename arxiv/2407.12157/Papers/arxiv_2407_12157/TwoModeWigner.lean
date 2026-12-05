module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. S. Chung, H. Hassanabadi, L. M. Nieto,
   S. Zarrinkamar, "Parity-deformed $sl(2,R)$, $su(2)$ and $so(3)$ Algebras: a Basis for Quantum
   Optics and Quantum Communications Applications", arXiv:2407.12157 (v1),
   https://arxiv.org/abs/2407.12157. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12157.DeformedNumbers
public import Papers.arxiv_2407_12157.SingleModeWigner
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Complex.Basic

import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Mode Wigner Algebra and Fock Space Representation

Abstract defining relations of the two-mode Wigner (parity-deformed oscillator) algebra
(`IsTwoModeWigner`), the two-mode deformed number relation (`HasTwoModeNumberRelation`), and
their canonical realization on the two-mode Fock space `Fock2 := (ℕ × ℕ) →₀ ℂ`. All results are
proved using standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2407.12157».IsTwoModeWigner`: defining single-mode Wigner relations for both
  modes together with vanishing cross-mode commutators `[a₁, a₂] = 0`, `[a₁†, a₂†] = 0`,
  `[a₁, a₂†] = 0`, `[a₂, a₁†] = 0`, `[N_i, a_j] = [N_i, a_j†] = 0`,
  `[R_i, a_j] = [R_i, a_j†] = 0` (`i ≠ j`), `[N₁, N₂] = 0`, `[N_i, R_j] = 0`, and
  `[R₁, R₂] = 0`.
* `Papers.«arxiv-2407.12157».HasTwoModeNumberRelation`: number-operator identities
  `a₁† a₁ = N₁ + ν(1 - R₁)` and `a₂† a₂ = N₂ + ν(1 - R₂)`.
* `Papers.«arxiv-2407.12157».Fock2`, `fock2Ket`, `fock2Inner`, `fock2InnerCore`: two-mode Fock
  space with orthonormal number basis `|n₁, n₂⟩` and Hermitian pairing.
* `Papers.«arxiv-2407.12157».fock2Diag`, `fock2N₁`, `fock2N₂`, `fock2R₁`, `fock2R₂`, `fock2A₁`,
  `fock2Ad₁`, `fock2A₂`, `fock2Ad₂`: number, reflection, annihilation, and creation operators on
  `Fock2`, plus basis extensionality `fock2End_ext`.
* `Papers.«arxiv-2407.12157».fock2_hasNumberRelation`,
  `Papers.«arxiv-2407.12157».fock2_isTwoModeWigner`: verification of the two-mode number
  relations, Hermiticity of `N_i` and `R_i`, formal adjointness `⟪a_i u, v⟫ = ⟪u, a_i† v⟫`, and
  the full two-mode Wigner algebra on `Fock2` for `-1 / 2 < ν`.

## Source correspondence

`main.tex` (`arXiv:2407.12157v1`), Section 3 (lines 298–339,
eqs. `30-1`–`30` and Fock action equations).
-/

public section

namespace Papers.arxiv_2407_12157

open Polynomial

section AbstractTwoModeWigner

/-- Defining relations of the two-mode Wigner algebra with deformation parameter `ν : 𝕜` in a
`𝕜`-algebra `A`: single-mode Wigner relations on both modes plus mutual commutativity of distinct
modes `(a₁, a₁†, N₁, R₁)` and `(a₂, a₂†, N₂, R₂)`. -/
structure IsTwoModeWigner {𝕜 A : Type*} [CommRing 𝕜] [Ring A] [Algebra 𝕜 A]
    (ν : 𝕜) (a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂ : A) : Prop where
  mode1 : IsSingleModeWigner ν a₁ a₁d N₁ R₁
  mode2 : IsSingleModeWigner ν a₂ a₂d N₂ R₂
  comm_a1_a2 : a₁ * a₂ - a₂ * a₁ = 0
  comm_a1d_a2d : a₁d * a₂d - a₂d * a₁d = 0
  comm_a1_a2d : a₁ * a₂d - a₂d * a₁ = 0
  comm_a2_a1d : a₂ * a₁d - a₁d * a₂ = 0
  comm_N1_a2 : N₁ * a₂ - a₂ * N₁ = 0
  comm_N1_a2d : N₁ * a₂d - a₂d * N₁ = 0
  comm_N2_a1 : N₂ * a₁ - a₁ * N₂ = 0
  comm_N2_a1d : N₂ * a₁d - a₁d * N₂ = 0
  comm_R1_a2 : R₁ * a₂ - a₂ * R₁ = 0
  comm_R1_a2d : R₁ * a₂d - a₂d * R₁ = 0
  comm_R2_a1 : R₂ * a₁ - a₁ * R₂ = 0
  comm_R2_a1d : R₂ * a₁d - a₁d * R₂ = 0
  comm_N1_N2 : N₁ * N₂ - N₂ * N₁ = 0
  comm_N1_R2 : N₁ * R₂ - R₂ * N₁ = 0
  comm_N2_R1 : N₂ * R₁ - R₁ * N₂ = 0
  comm_R1_R2 : R₁ * R₂ - R₂ * R₁ = 0

section CommutationLemmas

variable {𝕜 A : Type*} [CommRing 𝕜] [Ring A] [Algebra 𝕜 A]
  {ν : 𝕜} {a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂ : A}

/-- `a₁ * a₂ = a₂ * a₁` in a two-mode Wigner algebra. -/
theorem IsTwoModeWigner.a₁_mul_a₂ (h : IsTwoModeWigner ν a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂) :
    a₁ * a₂ = a₂ * a₁ :=
  sub_eq_zero.mp h.comm_a1_a2

/-- `a₁† * a₂† = a₂† * a₁†` in a two-mode Wigner algebra. -/
theorem IsTwoModeWigner.a₁d_mul_a₂d (h : IsTwoModeWigner ν a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂) :
    a₁d * a₂d = a₂d * a₁d :=
  sub_eq_zero.mp h.comm_a1d_a2d

/-- `a₁ * a₂† = a₂† * a₁` in a two-mode Wigner algebra. -/
theorem IsTwoModeWigner.a₁_mul_a₂d (h : IsTwoModeWigner ν a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂) :
    a₁ * a₂d = a₂d * a₁ :=
  sub_eq_zero.mp h.comm_a1_a2d

/-- `a₂ * a₁† = a₁† * a₂` in a two-mode Wigner algebra. -/
theorem IsTwoModeWigner.a₂_mul_a₁d (h : IsTwoModeWigner ν a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂) :
    a₂ * a₁d = a₁d * a₂ :=
  sub_eq_zero.mp h.comm_a2_a1d

/-- `N₁ * a₂ = a₂ * N₁` in a two-mode Wigner algebra. -/
theorem IsTwoModeWigner.N₁_mul_a₂ (h : IsTwoModeWigner ν a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂) :
    N₁ * a₂ = a₂ * N₁ :=
  sub_eq_zero.mp h.comm_N1_a2

/-- `N₁ * a₂† = a₂† * N₁` in a two-mode Wigner algebra. -/
theorem IsTwoModeWigner.N₁_mul_a₂d (h : IsTwoModeWigner ν a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂) :
    N₁ * a₂d = a₂d * N₁ :=
  sub_eq_zero.mp h.comm_N1_a2d

/-- `N₂ * a₁ = a₁ * N₂` in a two-mode Wigner algebra. -/
theorem IsTwoModeWigner.N₂_mul_a₁ (h : IsTwoModeWigner ν a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂) :
    N₂ * a₁ = a₁ * N₂ :=
  sub_eq_zero.mp h.comm_N2_a1

/-- `N₂ * a₁† = a₁† * N₂` in a two-mode Wigner algebra. -/
theorem IsTwoModeWigner.N₂_mul_a₁d (h : IsTwoModeWigner ν a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂) :
    N₂ * a₁d = a₁d * N₂ :=
  sub_eq_zero.mp h.comm_N2_a1d

/-- `R₁ * a₂ = a₂ * R₁` in a two-mode Wigner algebra. -/
theorem IsTwoModeWigner.R₁_mul_a₂ (h : IsTwoModeWigner ν a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂) :
    R₁ * a₂ = a₂ * R₁ :=
  sub_eq_zero.mp h.comm_R1_a2

/-- `R₁ * a₂† = a₂† * R₁` in a two-mode Wigner algebra. -/
theorem IsTwoModeWigner.R₁_mul_a₂d (h : IsTwoModeWigner ν a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂) :
    R₁ * a₂d = a₂d * R₁ :=
  sub_eq_zero.mp h.comm_R1_a2d

/-- `R₂ * a₁ = a₁ * R₂` in a two-mode Wigner algebra. -/
theorem IsTwoModeWigner.R₂_mul_a₁ (h : IsTwoModeWigner ν a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂) :
    R₂ * a₁ = a₁ * R₂ :=
  sub_eq_zero.mp h.comm_R2_a1

/-- `R₂ * a₁† = a₁† * R₂` in a two-mode Wigner algebra. -/
theorem IsTwoModeWigner.R₂_mul_a₁d (h : IsTwoModeWigner ν a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂) :
    R₂ * a₁d = a₁d * R₂ :=
  sub_eq_zero.mp h.comm_R2_a1d

/-- `N₁ * N₂ = N₂ * N₁` in a two-mode Wigner algebra. -/
theorem IsTwoModeWigner.N₁_mul_N₂ (h : IsTwoModeWigner ν a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂) :
    N₁ * N₂ = N₂ * N₁ :=
  sub_eq_zero.mp h.comm_N1_N2

/-- `N₁ * R₂ = R₂ * N₁` in a two-mode Wigner algebra. -/
theorem IsTwoModeWigner.N₁_mul_R₂ (h : IsTwoModeWigner ν a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂) :
    N₁ * R₂ = R₂ * N₁ :=
  sub_eq_zero.mp h.comm_N1_R2

/-- `N₂ * R₁ = R₁ * N₂` in a two-mode Wigner algebra. -/
theorem IsTwoModeWigner.N₂_mul_R₁ (h : IsTwoModeWigner ν a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂) :
    N₂ * R₁ = R₁ * N₂ :=
  sub_eq_zero.mp h.comm_N2_R1

/-- `R₁ * R₂ = R₂ * R₁` in a two-mode Wigner algebra. -/
theorem IsTwoModeWigner.R₁_mul_R₂ (h : IsTwoModeWigner ν a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂) :
    R₁ * R₂ = R₂ * R₁ :=
  sub_eq_zero.mp h.comm_R1_R2

/-- `N₁ * R₁ = R₁ * N₁` in a two-mode Wigner algebra. -/
theorem IsTwoModeWigner.N₁_mul_R₁ (h : IsTwoModeWigner ν a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂) :
    N₁ * R₁ = R₁ * N₁ :=
  sub_eq_zero.mp h.mode1.comm_N_R

/-- `N₂ * R₂ = R₂ * N₂` in a two-mode Wigner algebra. -/
theorem IsTwoModeWigner.N₂_mul_R₂ (h : IsTwoModeWigner ν a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂) :
    N₂ * R₂ = R₂ * N₂ :=
  sub_eq_zero.mp h.mode2.comm_N_R

end CommutationLemmas

/-- `IsTwoModeWigner` is preserved under algebra homomorphisms. -/
theorem IsTwoModeWigner.map {𝕜 A B : Type*} [CommRing 𝕜] [Ring A] [Ring B]
    [Algebra 𝕜 A] [Algebra 𝕜 B] {ν : 𝕜} {a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂ : A}
    (h : IsTwoModeWigner ν a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂) (φ : A →ₐ[𝕜] B) :
    IsTwoModeWigner ν (φ a₁) (φ a₁d) (φ N₁) (φ R₁) (φ a₂) (φ a₂d) (φ N₂) (φ R₂) where
  mode1 := h.mode1.map φ
  mode2 := h.mode2.map φ
  comm_a1_a2 := by rw [← map_mul, ← map_mul, ← map_sub, h.comm_a1_a2, map_zero]
  comm_a1d_a2d := by rw [← map_mul, ← map_mul, ← map_sub, h.comm_a1d_a2d, map_zero]
  comm_a1_a2d := by rw [← map_mul, ← map_mul, ← map_sub, h.comm_a1_a2d, map_zero]
  comm_a2_a1d := by rw [← map_mul, ← map_mul, ← map_sub, h.comm_a2_a1d, map_zero]
  comm_N1_a2 := by rw [← map_mul, ← map_mul, ← map_sub, h.comm_N1_a2, map_zero]
  comm_N1_a2d := by rw [← map_mul, ← map_mul, ← map_sub, h.comm_N1_a2d, map_zero]
  comm_N2_a1 := by rw [← map_mul, ← map_mul, ← map_sub, h.comm_N2_a1, map_zero]
  comm_N2_a1d := by rw [← map_mul, ← map_mul, ← map_sub, h.comm_N2_a1d, map_zero]
  comm_R1_a2 := by rw [← map_mul, ← map_mul, ← map_sub, h.comm_R1_a2, map_zero]
  comm_R1_a2d := by rw [← map_mul, ← map_mul, ← map_sub, h.comm_R1_a2d, map_zero]
  comm_R2_a1 := by rw [← map_mul, ← map_mul, ← map_sub, h.comm_R2_a1, map_zero]
  comm_R2_a1d := by rw [← map_mul, ← map_mul, ← map_sub, h.comm_R2_a1d, map_zero]
  comm_N1_N2 := by rw [← map_mul, ← map_mul, ← map_sub, h.comm_N1_N2, map_zero]
  comm_N1_R2 := by rw [← map_mul, ← map_mul, ← map_sub, h.comm_N1_R2, map_zero]
  comm_N2_R1 := by rw [← map_mul, ← map_mul, ← map_sub, h.comm_N2_R1, map_zero]
  comm_R1_R2 := by rw [← map_mul, ← map_mul, ← map_sub, h.comm_R1_R2, map_zero]

/-- Two-mode number-operator relation `a_i† a_i = [N_i]_ν = N_i + ν(1 - R_i)` for `i = 1, 2`. -/
structure HasTwoModeNumberRelation {𝕜 A : Type*} [CommRing 𝕜] [Ring A] [Algebra 𝕜 A]
    (ν : 𝕜) (a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂ : A) : Prop where
  a1d_mul_a1 : a₁d * a₁ = N₁ + ν • (1 - R₁)
  a2d_mul_a2 : a₂d * a₂ = N₂ + ν • (1 - R₂)

/-- `HasTwoModeNumberRelation` is preserved under algebra homomorphisms. -/
theorem HasTwoModeNumberRelation.map {𝕜 A B : Type*} [CommRing 𝕜] [Ring A] [Ring B]
    [Algebra 𝕜 A] [Algebra 𝕜 B] {ν : 𝕜} {a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂ : A}
    (h : HasTwoModeNumberRelation ν a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂) (φ : A →ₐ[𝕜] B) :
    HasTwoModeNumberRelation ν (φ a₁) (φ a₁d) (φ N₁) (φ R₁)
      (φ a₂) (φ a₂d) (φ N₂) (φ R₂) where
  a1d_mul_a1 := by
    rw [← map_mul, h.a1d_mul_a1, map_add, map_smul, map_sub, map_one]
  a2d_mul_a2 := by
    rw [← map_mul, h.a2d_mul_a2, map_add, map_smul, map_sub, map_one]

/-- From `[a, a†] = 1 + 2νR` and `a† a = N + ν(1 - R)`, we obtain `a a† = N + 1 + ν(1 + R)`. -/
theorem IsSingleModeWigner.a_mul_ad_eq_of_ad_mul_a {𝕜 A : Type*} [CommRing 𝕜] [Ring A]
    [Algebra 𝕜 A] {ν : 𝕜} {a ad N R : A} (h : IsSingleModeWigner ν a ad N R)
    (had : ad * a = N + ν • (1 - R)) :
    a * ad = N + 1 + ν • (1 + R) := by
  have hsum : a * ad = ad * a + (1 + (2 * ν) • R) := by rw [← h.comm_a_ad]; abel
  rw [hsum, had, smul_sub, smul_add, two_mul, add_smul]
  abel

/-- Mode-1 identity `a₁ a₁† = N₁ + 1 + ν(1 + R₁)` from `IsTwoModeWigner` and
`HasTwoModeNumberRelation`. -/
theorem IsTwoModeWigner.a1_mul_a1d {𝕜 A : Type*} [CommRing 𝕜] [Ring A] [Algebra 𝕜 A]
    {ν : 𝕜} {a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂ : A}
    (h : IsTwoModeWigner ν a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂)
    (hnum : HasTwoModeNumberRelation ν a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂) :
    a₁ * a₁d = N₁ + 1 + ν • (1 + R₁) :=
  h.mode1.a_mul_ad_eq_of_ad_mul_a hnum.a1d_mul_a1

/-- Mode-2 identity `a₂ a₂† = N₂ + 1 + ν(1 + R₂)` from `IsTwoModeWigner` and
`HasTwoModeNumberRelation`. -/
theorem IsTwoModeWigner.a2_mul_a2d {𝕜 A : Type*} [CommRing 𝕜] [Ring A] [Algebra 𝕜 A]
    {ν : 𝕜} {a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂ : A}
    (h : IsTwoModeWigner ν a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂)
    (hnum : HasTwoModeNumberRelation ν a₁ a₁d N₁ R₁ a₂ a₂d N₂ R₂) :
    a₂ * a₂d = N₂ + 1 + ν • (1 + R₂) :=
  h.mode2.a_mul_ad_eq_of_ad_mul_a hnum.a2d_mul_a2

end AbstractTwoModeWigner

section Fock2Space

/-- Algebraic two-mode Fock space spanned by number states `|n₁, n₂⟩` (`n₁, n₂ : ℕ`). -/
abbrev Fock2 : Type := (ℕ × ℕ) →₀ ℂ

/-- The two-mode Fock basis vector `|n₁, n₂⟩`. -/
noncomputable def fock2Ket (n₁ n₂ : ℕ) : Fock2 := Finsupp.single (n₁, n₂) (1 : ℂ)

/-- Definitional unfolding of `fock2Ket`. -/
theorem fock2Ket_def (n₁ n₂ : ℕ) :
    fock2Ket n₁ n₂ = Finsupp.single (n₁, n₂) (1 : ℂ) := by rfl

/-- Evaluation of `fock2Ket n₁ n₂` at index `p : ℕ × ℕ`. -/
@[simp, grind =]
theorem fock2Ket_apply (n₁ n₂ : ℕ) (p : ℕ × ℕ) :
    fock2Ket n₁ n₂ p = if (n₁, n₂) = p then 1 else 0 := by
  rw [fock2Ket_def, Finsupp.single_apply]

/-- Hermitian inner product `⟪u, v⟫` on `Fock2`, conjugate-linear in `u` and linear in `v`. -/
noncomputable def fock2Inner (u v : Fock2) : ℂ :=
  u.sum fun p c ↦ star c * v p

/-- Definitional unfolding of `fock2Inner`. -/
theorem fock2Inner_def (u v : Fock2) :
    fock2Inner u v = u.sum fun p c ↦ star c * v p := by rfl

/-- `fock2Inner` at `0` on the left. -/
@[simp]
theorem fock2Inner_zero_left (v : Fock2) : fock2Inner 0 v = 0 := by
  simp [fock2Inner_def]

/-- `fock2Inner` at `0` on the right. -/
@[simp]
theorem fock2Inner_zero_right (u : Fock2) : fock2Inner u 0 = 0 := by
  simp [fock2Inner_def]

/-- `fock2Inner` evaluated against `fock2Ket n₁ n₂` on the left extracts `v (n₁, n₂)`. -/
@[simp]
theorem fock2Inner_ket_left (n₁ n₂ : ℕ) (v : Fock2) :
    fock2Inner (fock2Ket n₁ n₂) v = v (n₁, n₂) := by
  rw [fock2Inner_def, fock2Ket_def, Finsupp.sum_single_index] <;> simp

/-- `fock2Inner` evaluated against `fock2Ket n₁ n₂` on the right extracts
`star (u (n₁, n₂))`. -/
@[simp]
theorem fock2Inner_ket_right (u : Fock2) (n₁ n₂ : ℕ) :
    fock2Inner u (fock2Ket n₁ n₂) = star (u (n₁, n₂)) := by
  rw [fock2Inner_def, Finsupp.sum]
  by_cases hn : (n₁, n₂) ∈ u.support
  · rw [Finset.sum_eq_single (n₁, n₂)]
    · simp
    · intro p _ hp
      simp [fock2Ket_apply, hp.symm]
    · intro habs; exact absurd hn habs
  · have h0 : u (n₁, n₂) = 0 := Finsupp.notMem_support_iff.mp hn
    rw [h0, star_zero]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hne : p ≠ (n₁, n₂) := fun h ↦ hn (h ▸ hp)
    simp [fock2Ket_apply, hne.symm]

/-- Orthonormality of two-mode Fock states `⟪|m₁, m₂⟩, |n₁, n₂⟩⟫ = δ_{m₁ n₁} δ_{m₂ n₂}`. -/
theorem fock2Inner_ket_ket (m₁ m₂ n₁ n₂ : ℕ) :
    fock2Inner (fock2Ket m₁ m₂) (fock2Ket n₁ n₂) =
      if m₁ = n₁ ∧ m₂ = n₂ then 1 else 0 := by
  simp

/-- Additivity of `fock2Inner` in the left argument. -/
theorem fock2Inner_add_left (u₁ u₂ v : Fock2) :
    fock2Inner (u₁ + u₂) v = fock2Inner u₁ v + fock2Inner u₂ v := by
  simp only [fock2Inner_def]
  rw [Finsupp.sum_add_index'] <;> simp [add_mul]

/-- Conjugate-homogeneity of `fock2Inner` in the left argument. -/
theorem fock2Inner_smul_left (c : ℂ) (u v : Fock2) :
    fock2Inner (c • u) v = star c * fock2Inner u v := by
  simp only [fock2Inner_def]
  rw [Finsupp.sum_smul_index']
  · simp [Finsupp.mul_sum, mul_assoc]
  · simp

/-- Additivity of `fock2Inner` in the right argument. -/
theorem fock2Inner_add_right (u v₁ v₂ : Fock2) :
    fock2Inner u (v₁ + v₂) = fock2Inner u v₁ + fock2Inner u v₂ := by
  simp only [fock2Inner_def, Finsupp.coe_add, Pi.add_apply, mul_add, Finsupp.sum]
  rw [Finset.sum_add_distrib]

/-- Homogeneity of `fock2Inner` in the right argument. -/
theorem fock2Inner_smul_right (c : ℂ) (u v : Fock2) :
    fock2Inner u (c • v) = c * fock2Inner u v := by
  simp only [fock2Inner_def, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

/-- Conjugate-symmetry of `fock2Inner`. -/
theorem fock2Inner_conj_symm (u v : Fock2) :
    star (fock2Inner v u) = fock2Inner u v := by
  simp only [fock2Inner_def, Finsupp.sum]
  rw [star_sum]
  refine Finset.sum_bij_ne_zero (fun a _ _ ↦ a) ?_ ?_ ?_ ?_
  · intro a _ hnz
    have h2 : u a ≠ 0 := by
      intro h; apply hnz; simp [h]
    exact Finsupp.mem_support_iff.mpr h2
  · intro a₁ _ _ a₂ _ _ h; exact h
  · intro b hb hnz
    refine ⟨b, Finsupp.mem_support_iff.mpr ?_, ?_, rfl⟩
    · intro hv; apply hnz; simp [hv]
    · intro h; apply hnz
      simp only [mul_eq_zero, star_eq_zero] at h
      rcases h with h | h
      · simp [h]
      · exact absurd h (Finsupp.mem_support_iff.mp hb)
  · intro a _ _
    simp [mul_comm]

private theorem complex_star_mul_self_re (z : ℂ) :
    (star z * z).re = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem complex_star_mul_self_re_nonneg (z : ℂ) : 0 ≤ (star z * z).re := by
  rw [complex_star_mul_self_re]
  positivity

/-- Nonnegativity of `re ⟪u, u⟫` on `Fock2`. -/
theorem fock2Inner_self_nonneg (u : Fock2) : 0 ≤ (fock2Inner u u).re := by
  rw [fock2Inner_def, Finsupp.sum, Complex.re_sum]
  exact Finset.sum_nonneg fun p _ ↦ complex_star_mul_self_re_nonneg (u p)

/-- Definiteness of `fock2Inner`: `⟪u, u⟫ = 0 ↔ u = 0`. -/
theorem fock2Inner_eq_zero_iff (u : Fock2) : fock2Inner u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    ext p
    have hre : (fock2Inner u u).re = 0 := by rw [h, Complex.zero_re]
    rw [fock2Inner_def, Finsupp.sum, Complex.re_sum] at hre
    by_cases hp : p ∈ u.support
    · have hterm : (star (u p) * u p).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ complex_star_mul_self_re_nonneg (u q)).mp
          hre p hp
      rw [complex_star_mul_self_re] at hterm
      have hre0 : (u p).re = 0 := by nlinarith [sq_nonneg (u p).re, sq_nonneg (u p).im]
      have him0 : (u p).im = 0 := by nlinarith [sq_nonneg (u p).re, sq_nonneg (u p).im]
      exact Complex.ext hre0 him0
    · exact Finsupp.notMem_support_iff.mp hp
  · rintro rfl; simp

/-- Bundled `InnerProductSpace.Core ℂ Fock2` witness (defined as a `def`, avoiding orphan
global instances on `(ℕ × ℕ) →₀ ℂ`). -/
@[instance_reducible]
noncomputable def fock2InnerCore : InnerProductSpace.Core ℂ Fock2 where
  inner := fock2Inner
  conj_inner_symm := fock2Inner_conj_symm
  re_inner_nonneg := fock2Inner_self_nonneg
  definite x h := (fock2Inner_eq_zero_iff x).mp h
  add_left := fock2Inner_add_left
  smul_left x y c := fock2Inner_smul_left c x y

private noncomputable def fock2WeightedShift (w : ℕ × ℕ → ℂ) (t : ℕ × ℕ → ℕ × ℕ) :
    Module.End ℂ Fock2 where
  toFun u := u.sum fun p c ↦ (c * w p) • Finsupp.single (t p) 1
  map_add' u v := by
    rw [Finsupp.sum_add_index'] <;> simp [add_mul, add_smul]
  map_smul' r u := by
    rw [Finsupp.sum_smul_index']
    · rw [Finsupp.smul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [mul_assoc]
    · simp

private theorem fock2WeightedShift_ket (w : ℕ × ℕ → ℂ) (t : ℕ × ℕ → ℕ × ℕ) (n₁ n₂ : ℕ) :
    fock2WeightedShift w t (fock2Ket n₁ n₂) =
      w (n₁, n₂) • fock2Ket (t (n₁, n₂)).1 (t (n₁, n₂)).2 := by
  simp [fock2WeightedShift, fock2Ket_def, Finsupp.sum_single_index]

/-- Diagonal linear operator on `Fock2` with eigenvalues `d : ℕ × ℕ → ℂ`. -/
noncomputable def fock2Diag (d : ℕ × ℕ → ℂ) : Module.End ℂ Fock2 :=
  fock2WeightedShift d id

/-- Evaluation of `fock2Diag d` on arbitrary `u : Fock2`. -/
theorem fock2Diag_apply (d : ℕ × ℕ → ℂ) (u : Fock2) :
    fock2Diag d u = u.sum fun p c ↦ (c * d p) • Finsupp.single p 1 := by rfl

/-- Action of `fock2Diag d` on the number state `|n₁, n₂⟩`. -/
@[simp]
theorem fock2Diag_ket (d : ℕ × ℕ → ℂ) (n₁ n₂ : ℕ) :
    fock2Diag d (fock2Ket n₁ n₂) = d (n₁, n₂) • fock2Ket n₁ n₂ :=
  fock2WeightedShift_ket d id n₁ n₂

/-- Mode-1 number operator `N₁` on `Fock2`, acting by `N₁ |n₁, n₂⟩ = n₁ |n₁, n₂⟩`. -/
noncomputable def fock2N₁ : Module.End ℂ Fock2 :=
  fock2Diag (fun p ↦ (p.1 : ℂ))

/-- Definitional unfolding of `fock2N₁`. -/
theorem fock2N₁_def : fock2N₁ = fock2Diag (fun p ↦ (p.1 : ℂ)) := by rfl

/-- Action of `fock2N₁` on `|n₁, n₂⟩`. -/
@[simp]
theorem fock2N₁_ket (n₁ n₂ : ℕ) :
    fock2N₁ (fock2Ket n₁ n₂) = (n₁ : ℂ) • fock2Ket n₁ n₂ :=
  fock2Diag_ket _ n₁ n₂

/-- Mode-2 number operator `N₂` on `Fock2`, acting by `N₂ |n₁, n₂⟩ = n₂ |n₁, n₂⟩`. -/
noncomputable def fock2N₂ : Module.End ℂ Fock2 :=
  fock2Diag (fun p ↦ (p.2 : ℂ))

/-- Definitional unfolding of `fock2N₂`. -/
theorem fock2N₂_def : fock2N₂ = fock2Diag (fun p ↦ (p.2 : ℂ)) := by rfl

/-- Action of `fock2N₂` on `|n₁, n₂⟩`. -/
@[simp]
theorem fock2N₂_ket (n₁ n₂ : ℕ) :
    fock2N₂ (fock2Ket n₁ n₂) = (n₂ : ℂ) • fock2Ket n₁ n₂ :=
  fock2Diag_ket _ n₁ n₂

/-- Mode-1 reflection operator `R₁ = (-1)^{N₁}` on `Fock2`. -/
noncomputable def fock2R₁ : Module.End ℂ Fock2 :=
  fock2Diag (fun p ↦ (-1 : ℂ) ^ p.1)

/-- Definitional unfolding of `fock2R₁`. -/
theorem fock2R₁_def : fock2R₁ = fock2Diag (fun p ↦ (-1 : ℂ) ^ p.1) := by rfl

/-- Action of `fock2R₁` on `|n₁, n₂⟩`. -/
@[simp]
theorem fock2R₁_ket (n₁ n₂ : ℕ) :
    fock2R₁ (fock2Ket n₁ n₂) = (-1 : ℂ) ^ n₁ • fock2Ket n₁ n₂ :=
  fock2Diag_ket _ n₁ n₂

/-- Mode-2 reflection operator `R₂ = (-1)^{N₂}` on `Fock2`. -/
noncomputable def fock2R₂ : Module.End ℂ Fock2 :=
  fock2Diag (fun p ↦ (-1 : ℂ) ^ p.2)

/-- Definitional unfolding of `fock2R₂`. -/
theorem fock2R₂_def : fock2R₂ = fock2Diag (fun p ↦ (-1 : ℂ) ^ p.2) := by rfl

/-- Action of `fock2R₂` on `|n₁, n₂⟩`. -/
@[simp]
theorem fock2R₂_ket (n₁ n₂ : ℕ) :
    fock2R₂ (fock2Ket n₁ n₂) = (-1 : ℂ) ^ n₂ • fock2Ket n₁ n₂ :=
  fock2Diag_ket _ n₁ n₂

/-- Mode-1 annihilation operator `a₁` on `Fock2`: `a₁ |n₁, n₂⟩ = √[n₁]_ν |n₁ - 1, n₂⟩`. -/
noncomputable def fock2A₁ (ν : ℝ) : Module.End ℂ Fock2 :=
  fock2WeightedShift (fun p ↦ (Real.sqrt (dunklGamma ν p.1) : ℂ)) (fun p ↦ (p.1 - 1, p.2))

/-- Evaluation of `fock2A₁ ν` on arbitrary `u : Fock2`. -/
theorem fock2A₁_apply (ν : ℝ) (u : Fock2) :
    fock2A₁ ν u =
      u.sum fun p c ↦
        (c * (Real.sqrt (dunklGamma ν p.1) : ℂ)) • Finsupp.single (p.1 - 1, p.2) 1 := by rfl

/-- Action of `fock2A₁ ν` on `|n₁, n₂⟩`. -/
@[simp]
theorem fock2A₁_ket (ν : ℝ) (n₁ n₂ : ℕ) :
    fock2A₁ ν (fock2Ket n₁ n₂) = (Real.sqrt (dunklGamma ν n₁) : ℂ) • fock2Ket (n₁ - 1) n₂ :=
  fock2WeightedShift_ket _ _ n₁ n₂

/-- Ground state annihilation `a₁ |0, 0⟩ = 0`. -/
theorem fock2A₁_ket_zero (ν : ℝ) : fock2A₁ ν (fock2Ket 0 0) = 0 := by
  simp [dunklGamma_zero]

/-- Vacuum mode-1 annihilation `a₁ |0, n₂⟩ = 0`. -/
theorem fock2A₁_ket_zero_left (ν : ℝ) (n₂ : ℕ) : fock2A₁ ν (fock2Ket 0 n₂) = 0 := by
  simp [dunklGamma_zero]

/-- Mode-1 creation operator `a₁†` on `Fock2`: `a₁† |n₁, n₂⟩ = √[n₁ + 1]_ν |n₁ + 1, n₂⟩`. -/
noncomputable def fock2Ad₁ (ν : ℝ) : Module.End ℂ Fock2 :=
  fock2WeightedShift (fun p ↦ (Real.sqrt (dunklGamma ν (p.1 + 1)) : ℂ)) (fun p ↦ (p.1 + 1, p.2))

/-- Evaluation of `fock2Ad₁ ν` on arbitrary `u : Fock2`. -/
theorem fock2Ad₁_apply (ν : ℝ) (u : Fock2) :
    fock2Ad₁ ν u =
      u.sum fun p c ↦
        (c * (Real.sqrt (dunklGamma ν (p.1 + 1)) : ℂ)) • Finsupp.single (p.1 + 1, p.2) 1 := by
  rfl

/-- Action of `fock2Ad₁ ν` on `|n₁, n₂⟩`. -/
@[simp]
theorem fock2Ad₁_ket (ν : ℝ) (n₁ n₂ : ℕ) :
    fock2Ad₁ ν (fock2Ket n₁ n₂) =
      (Real.sqrt (dunklGamma ν (n₁ + 1)) : ℂ) • fock2Ket (n₁ + 1) n₂ :=
  fock2WeightedShift_ket _ _ n₁ n₂

/-- Mode-2 annihilation operator `a₂` on `Fock2`: `a₂ |n₁, n₂⟩ = √[n₂]_ν |n₁, n₂ - 1⟩`. -/
noncomputable def fock2A₂ (ν : ℝ) : Module.End ℂ Fock2 :=
  fock2WeightedShift (fun p ↦ (Real.sqrt (dunklGamma ν p.2) : ℂ)) (fun p ↦ (p.1, p.2 - 1))

/-- Evaluation of `fock2A₂ ν` on arbitrary `u : Fock2`. -/
theorem fock2A₂_apply (ν : ℝ) (u : Fock2) :
    fock2A₂ ν u =
      u.sum fun p c ↦
        (c * (Real.sqrt (dunklGamma ν p.2) : ℂ)) • Finsupp.single (p.1, p.2 - 1) 1 := by rfl

/-- Action of `fock2A₂ ν` on `|n₁, n₂⟩`. -/
@[simp]
theorem fock2A₂_ket (ν : ℝ) (n₁ n₂ : ℕ) :
    fock2A₂ ν (fock2Ket n₁ n₂) = (Real.sqrt (dunklGamma ν n₂) : ℂ) • fock2Ket n₁ (n₂ - 1) :=
  fock2WeightedShift_ket _ _ n₁ n₂

/-- Ground state annihilation `a₂ |0, 0⟩ = 0`. -/
theorem fock2A₂_ket_zero (ν : ℝ) : fock2A₂ ν (fock2Ket 0 0) = 0 := by
  simp [dunklGamma_zero]

/-- Vacuum mode-2 annihilation `a₂ |n₁, 0⟩ = 0`. -/
theorem fock2A₂_ket_zero_right (ν : ℝ) (n₁ : ℕ) : fock2A₂ ν (fock2Ket n₁ 0) = 0 := by
  simp [dunklGamma_zero]

/-- Mode-2 creation operator `a₂†` on `Fock2`: `a₂† |n₁, n₂⟩ = √[n₂ + 1]_ν |n₁, n₂ + 1⟩`. -/
noncomputable def fock2Ad₂ (ν : ℝ) : Module.End ℂ Fock2 :=
  fock2WeightedShift (fun p ↦ (Real.sqrt (dunklGamma ν (p.2 + 1)) : ℂ)) (fun p ↦ (p.1, p.2 + 1))

/-- Evaluation of `fock2Ad₂ ν` on arbitrary `u : Fock2`. -/
theorem fock2Ad₂_apply (ν : ℝ) (u : Fock2) :
    fock2Ad₂ ν u =
      u.sum fun p c ↦
        (c * (Real.sqrt (dunklGamma ν (p.2 + 1)) : ℂ)) • Finsupp.single (p.1, p.2 + 1) 1 := by
  rfl

/-- Action of `fock2Ad₂ ν` on `|n₁, n₂⟩`. -/
@[simp]
theorem fock2Ad₂_ket (ν : ℝ) (n₁ n₂ : ℕ) :
    fock2Ad₂ ν (fock2Ket n₁ n₂) =
      (Real.sqrt (dunklGamma ν (n₂ + 1)) : ℂ) • fock2Ket n₁ (n₂ + 1) :=
  fock2WeightedShift_ket _ _ n₁ n₂

/-- Extensionality for linear endomorphisms on `Fock2` via basis states `|n₁, n₂⟩`. -/
theorem fock2End_ext {T₁ T₂ : Module.End ℂ Fock2}
    (h : ∀ n₁ n₂ : ℕ, T₁ (fock2Ket n₁ n₂) = T₂ (fock2Ket n₁ n₂)) : T₁ = T₂ := by
  refine LinearMap.ext fun u ↦ ?_
  have hu : u = u.sum fun p c ↦ c • fock2Ket p.1 p.2 := by
    calc
      u = u.sum fun p c ↦ Finsupp.single p c := (Finsupp.sum_single u).symm
      _ = u.sum fun p c ↦ c • fock2Ket p.1 p.2 := by
        congr 1; ext p c
        rcases p with ⟨n₁, n₂⟩
        rw [fock2Ket_def, Finsupp.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [hu]
  conv_rhs => rw [hu]
  simp only [Finsupp.sum, map_sum, map_smul, h]

/-- Formal adjointness on `Fock2` reduces to matrix elements on number states `|n₁, n₂⟩`. -/
theorem fock2Inner_adjoint_of_ket {T₁ T₂ : Module.End ℂ Fock2}
    (h : ∀ m₁ m₂ n₁ n₂ : ℕ,
      fock2Inner (T₁ (fock2Ket m₁ m₂)) (fock2Ket n₁ n₂) =
        fock2Inner (fock2Ket m₁ m₂) (T₂ (fock2Ket n₁ n₂)))
    (u v : Fock2) :
    fock2Inner (T₁ u) v = fock2Inner u (T₂ v) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ ih₁ ih₂ => simp [fock2Inner_add_left, ih₁, ih₂]
  | single p c =>
    rcases p with ⟨m₁, m₂⟩
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v₁ v₂ ih₁ ih₂ => simp [fock2Inner_add_right, ih₁, ih₂]
    | single q d =>
      rcases q with ⟨n₁, n₂⟩
      have hsp : Finsupp.single (m₁, m₂) c = c • fock2Ket m₁ m₂ := by
        rw [fock2Ket_def, Finsupp.smul_single, smul_eq_mul, mul_one]
      have hsq : Finsupp.single (n₁, n₂) d = d • fock2Ket n₁ n₂ := by
        rw [fock2Ket_def, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsp, hsq, map_smul, map_smul, fock2Inner_smul_left, fock2Inner_smul_right,
        fock2Inner_smul_left, fock2Inner_smul_right, h m₁ m₂ n₁ n₂]

/-- Real-eigenvalue diagonal operators are Hermitian with respect to `fock2Inner`. -/
theorem fock2Inner_fock2Diag_hermitian {d : ℕ × ℕ → ℂ}
    (hd : ∀ n₁ n₂ : ℕ, star (d (n₁, n₂)) = d (n₁, n₂)) (u v : Fock2) :
    fock2Inner (fock2Diag d u) v = fock2Inner u (fock2Diag d v) := by
  refine fock2Inner_adjoint_of_ket (fun m₁ m₂ n₁ n₂ ↦ ?_) u v
  simp only [fock2Diag_ket, fock2Inner_smul_left, fock2Inner_smul_right, fock2Inner_ket_ket]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    simp [hd]
  · simp

/-- `N₁` is Hermitian with respect to `fock2Inner`. -/
theorem fock2Inner_fock2N₁_hermitian (u v : Fock2) :
    fock2Inner (fock2N₁ u) v = fock2Inner u (fock2N₁ v) :=
  fock2Inner_fock2Diag_hermitian (fun _ _ ↦ by simp) u v

/-- `N₂` is Hermitian with respect to `fock2Inner`. -/
theorem fock2Inner_fock2N₂_hermitian (u v : Fock2) :
    fock2Inner (fock2N₂ u) v = fock2Inner u (fock2N₂ v) :=
  fock2Inner_fock2Diag_hermitian (fun _ _ ↦ by simp) u v

/-- `R₁` is Hermitian with respect to `fock2Inner`. -/
theorem fock2Inner_fock2R₁_hermitian (u v : Fock2) :
    fock2Inner (fock2R₁ u) v = fock2Inner u (fock2R₁ v) :=
  fock2Inner_fock2Diag_hermitian (fun _ _ ↦ by simp) u v

/-- `R₂` is Hermitian with respect to `fock2Inner`. -/
theorem fock2Inner_fock2R₂_hermitian (u v : Fock2) :
    fock2Inner (fock2R₂ u) v = fock2Inner u (fock2R₂ v) :=
  fock2Inner_fock2Diag_hermitian (fun _ _ ↦ by simp) u v

/-- Formal adjointness `⟪a₁ u, v⟫ = ⟪u, a₁† v⟫` on `Fock2` for all `ν : ℝ`. -/
theorem fock2Inner_fock2A₁_eq_fock2Ad₁ (ν : ℝ) (u v : Fock2) :
    fock2Inner (fock2A₁ ν u) v = fock2Inner u (fock2Ad₁ ν v) := by
  refine fock2Inner_adjoint_of_ket (fun m₁ m₂ n₁ n₂ ↦ ?_) u v
  simp only [fock2A₁_ket, fock2Ad₁_ket, fock2Inner_smul_left, fock2Inner_smul_right,
    fock2Inner_ket_ket, Complex.star_def, Complex.conj_ofReal]
  cases m₁ with
  | zero => simp [dunklGamma_zero]
  | succ k =>
    simp only [Nat.add_sub_cancel]
    split_ifs with h1 h2
    · rcases h1 with ⟨rfl, rfl⟩; rfl
    · omega
    · omega
    · simp

/-- Formal adjointness `⟪a₂ u, v⟫ = ⟪u, a₂† v⟫` on `Fock2` for all `ν : ℝ`. -/
theorem fock2Inner_fock2A₂_eq_fock2Ad₂ (ν : ℝ) (u v : Fock2) :
    fock2Inner (fock2A₂ ν u) v = fock2Inner u (fock2Ad₂ ν v) := by
  refine fock2Inner_adjoint_of_ket (fun m₁ m₂ n₁ n₂ ↦ ?_) u v
  simp only [fock2A₂_ket, fock2Ad₂_ket, fock2Inner_smul_left, fock2Inner_smul_right,
    fock2Inner_ket_ket, Complex.star_def, Complex.conj_ofReal]
  cases m₂ with
  | zero => simp [dunklGamma_zero]
  | succ k =>
    simp only [Nat.add_sub_cancel]
    split_ifs with h1 h2
    · rcases h1 with ⟨rfl, rfl⟩; rfl
    · omega
    · omega
    · simp

/-- Involution property `R₁² = I` on `Fock2`. -/
theorem fock2R₁_mul_self : fock2R₁ * fock2R₁ = 1 := by
  refine fock2End_ext fun n₁ n₂ ↦ ?_
  simp only [mul_apply_eq_comp, fock2R₁_ket, map_smul, smul_smul, one_apply_eq_self]
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

/-- Involution property `R₂² = I` on `Fock2`. -/
theorem fock2R₂_mul_self : fock2R₂ * fock2R₂ = 1 := by
  refine fock2End_ext fun n₁ n₂ ↦ ?_
  simp only [mul_apply_eq_comp, fock2R₂_ket, map_smul, smul_smul, one_apply_eq_self]
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

private theorem ofReal_dunklGamma (ν : ℝ) (n : ℕ) :
    ((dunklGamma ν n : ℝ) : ℂ) = dunklGamma (ν : ℂ) n := by
  rw [dunklGamma_eq_pow, dunklGamma_eq_pow]
  push_cast
  rfl

private theorem fock2_ad_mul_a_ket_aux {ν : ℝ} (hν : -1 / 2 < ν)
    {A Ad : Module.End ℂ Fock2} (ket : ℕ → ℕ → Fock2)
    (hA : ∀ k j, A (ket k j) = (Real.sqrt (dunklGamma ν k) : ℂ) • ket (k - 1) j)
    (hAd : ∀ k j, Ad (ket k j) = (Real.sqrt (dunklGamma ν (k + 1)) : ℂ) • ket (k + 1) j)
    (k j : ℕ) :
    (Ad * A) (ket k j) = dunklGamma (ν : ℂ) k • ket k j := by
  cases k with
  | zero => simp [mul_apply_eq_comp, hA, dunklGamma_zero]
  | succ m =>
    rw [mul_apply_eq_comp, hA, map_smul, Nat.add_sub_cancel, hAd, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (dunklGamma_nonneg hν (m + 1)),
      Real.sqrt_mul_self (dunklGamma_nonneg hν _), ofReal_dunklGamma]

private theorem fock2_a_mul_ad_ket_aux {ν : ℝ} (hν : -1 / 2 < ν)
    {A Ad : Module.End ℂ Fock2} (ket : ℕ → ℕ → Fock2)
    (hA : ∀ k j, A (ket k j) = (Real.sqrt (dunklGamma ν k) : ℂ) • ket (k - 1) j)
    (hAd : ∀ k j, Ad (ket k j) = (Real.sqrt (dunklGamma ν (k + 1)) : ℂ) • ket (k + 1) j)
    (k j : ℕ) :
    (A * Ad) (ket k j) = dunklGamma (ν : ℂ) (k + 1) • ket k j := by
  rw [mul_apply_eq_comp, hAd, map_smul, hA, Nat.add_sub_cancel, smul_smul]
  congr 1
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul (dunklGamma_nonneg hν (k + 1)),
    Real.sqrt_mul_self (dunklGamma_nonneg hν _), ofReal_dunklGamma]

/-- `a₁† a₁ |n₁, n₂⟩ = [n₁]_ν |n₁, n₂⟩` for `-1 / 2 < ν`. -/
theorem fock2Ad₁_mul_fock2A₁_ket {ν : ℝ} (hν : -1 / 2 < ν) (n₁ n₂ : ℕ) :
    (fock2Ad₁ ν * fock2A₁ ν) (fock2Ket n₁ n₂) =
      dunklGamma (ν : ℂ) n₁ • fock2Ket n₁ n₂ :=
  fock2_ad_mul_a_ket_aux hν fock2Ket (fock2A₁_ket ν) (fock2Ad₁_ket ν) n₁ n₂

/-- `a₁ a₁† |n₁, n₂⟩ = [n₁ + 1]_ν |n₁, n₂⟩` for `-1 / 2 < ν`. -/
theorem fock2A₁_mul_fock2Ad₁_ket {ν : ℝ} (hν : -1 / 2 < ν) (n₁ n₂ : ℕ) :
    (fock2A₁ ν * fock2Ad₁ ν) (fock2Ket n₁ n₂) =
      dunklGamma (ν : ℂ) (n₁ + 1) • fock2Ket n₁ n₂ :=
  fock2_a_mul_ad_ket_aux hν fock2Ket (fock2A₁_ket ν) (fock2Ad₁_ket ν) n₁ n₂

/-- `a₂† a₂ |n₁, n₂⟩ = [n₂]_ν |n₁, n₂⟩` for `-1 / 2 < ν`. -/
theorem fock2Ad₂_mul_fock2A₂_ket {ν : ℝ} (hν : -1 / 2 < ν) (n₁ n₂ : ℕ) :
    (fock2Ad₂ ν * fock2A₂ ν) (fock2Ket n₁ n₂) =
      dunklGamma (ν : ℂ) n₂ • fock2Ket n₁ n₂ :=
  fock2_ad_mul_a_ket_aux hν (fun k j ↦ fock2Ket j k)
    (fun k j ↦ fock2A₂_ket ν j k) (fun k j ↦ fock2Ad₂_ket ν j k) n₂ n₁

/-- `a₂ a₂† |n₁, n₂⟩ = [n₂ + 1]_ν |n₁, n₂⟩` for `-1 / 2 < ν`. -/
theorem fock2A₂_mul_fock2Ad₂_ket {ν : ℝ} (hν : -1 / 2 < ν) (n₁ n₂ : ℕ) :
    (fock2A₂ ν * fock2Ad₂ ν) (fock2Ket n₁ n₂) =
      dunklGamma (ν : ℂ) (n₂ + 1) • fock2Ket n₁ n₂ :=
  fock2_a_mul_ad_ket_aux hν (fun k j ↦ fock2Ket j k)
    (fun k j ↦ fock2A₂_ket ν j k) (fun k j ↦ fock2Ad₂_ket ν j k) n₂ n₁

/-- Mode-1 operator identity `a₁† a₁ = N₁ + ν(1 - R₁)` on `Fock2` for `-1 / 2 < ν`. -/
theorem fock2Ad₁_mul_fock2A₁_eq {ν : ℝ} (hν : -1 / 2 < ν) :
    fock2Ad₁ ν * fock2A₁ ν = fock2N₁ + (ν : ℂ) • (1 - fock2R₁) := by
  refine fock2End_ext fun n₁ n₂ ↦ ?_
  rw [fock2Ad₁_mul_fock2A₁_ket hν n₁ n₂, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, one_apply_eq_self, fock2N₁_ket, fock2R₁_ket,
    dunklGamma_eq_pow (ν : ℂ) n₁, add_smul, mul_smul, sub_smul, one_smul, smul_sub, smul_smul]

/-- Mode-2 operator identity `a₂† a₂ = N₂ + ν(1 - R₂)` on `Fock2` for `-1 / 2 < ν`. -/
theorem fock2Ad₂_mul_fock2A₂_eq {ν : ℝ} (hν : -1 / 2 < ν) :
    fock2Ad₂ ν * fock2A₂ ν = fock2N₂ + (ν : ℂ) • (1 - fock2R₂) := by
  refine fock2End_ext fun n₁ n₂ ↦ ?_
  rw [fock2Ad₂_mul_fock2A₂_ket hν n₁ n₂, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, one_apply_eq_self, fock2N₂_ket, fock2R₂_ket,
    dunklGamma_eq_pow (ν : ℂ) n₂, add_smul, mul_smul, sub_smul, one_smul, smul_sub, smul_smul]

/-- The `Fock2` realization satisfies `HasTwoModeNumberRelation` for every `ν > -1 / 2`. -/
theorem fock2_hasNumberRelation {ν : ℝ} (hν : -1 / 2 < ν) :
    HasTwoModeNumberRelation (ν : ℂ) (fock2A₁ ν) (fock2Ad₁ ν) fock2N₁ fock2R₁
      (fock2A₂ ν) (fock2Ad₂ ν) fock2N₂ fock2R₂ where
  a1d_mul_a1 := fock2Ad₁_mul_fock2A₁_eq hν
  a2d_mul_a2 := fock2Ad₂_mul_fock2A₂_eq hν

private theorem fock2_isSingleModeWigner_aux {ν : ℝ} (hν : -1 / 2 < ν)
    {A Ad N R : Module.End ℂ Fock2} (ket : ℕ → ℕ → Fock2)
    (hext : ∀ T₁ T₂ : Module.End ℂ Fock2, (∀ k j, T₁ (ket k j) = T₂ (ket k j)) → T₁ = T₂)
    (hA : ∀ k j, A (ket k j) = (Real.sqrt (dunklGamma ν k) : ℂ) • ket (k - 1) j)
    (hAd : ∀ k j, Ad (ket k j) = (Real.sqrt (dunklGamma ν (k + 1)) : ℂ) • ket (k + 1) j)
    (hN : ∀ k j, N (ket k j) = (k : ℂ) • ket k j)
    (hR : ∀ k j, R (ket k j) = (-1 : ℂ) ^ k • ket k j) :
    IsSingleModeWigner (ν : ℂ) A Ad N R where
  comm_a_ad := by
    refine hext _ _ fun k j ↦ ?_
    rw [LinearMap.sub_apply, fock2_a_mul_ad_ket_aux hν ket hA hAd k j,
      fock2_ad_mul_a_ket_aux hν ket hA hAd k j, LinearMap.add_apply, one_apply_eq_self,
      LinearMap.smul_apply, hR, smul_smul, ← sub_smul]
    nth_rw 2 [← one_smul ℂ (ket k j)]
    rw [← add_smul]
    congr 1
    rw [dunklGamma_eq_pow, dunklGamma_eq_pow, pow_succ]
    push_cast
    ring
  comm_N_ad := by
    refine hext _ _ fun k j ↦ ?_
    rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hAd, map_smul, hN, hN,
      map_smul, hAd, smul_smul, smul_smul, ← sub_smul]
    congr 1
    push_cast
    ring
  comm_N_a := by
    refine hext _ _ fun k j ↦ ?_
    cases k with
    | zero => simp [mul_apply_eq_comp, hA, hN, dunklGamma_zero]
    | succ m =>
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, hA, Nat.add_sub_cancel, map_smul, hN,
        LinearMap.neg_apply, smul_smul, ← sub_smul, ← neg_smul]
      congr 1
      push_cast
      ring
  R_sq := by
    refine hext _ _ fun k j ↦ ?_
    simp only [mul_apply_eq_comp, hR, map_smul, smul_smul, one_apply_eq_self]
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  anticomm_R_a := by
    refine hext _ _ fun k j ↦ ?_
    cases k with
    | zero => simp [mul_apply_eq_comp, hA, hR, dunklGamma_zero]
    | succ m =>
      simp only [LinearMap.add_apply, mul_apply_eq_comp, hA, Nat.add_sub_cancel, map_smul, hR,
        smul_smul, ← add_smul, LinearMap.zero_apply]
      rw [← zero_smul ℂ (ket m j)]
      congr 1
      rw [pow_succ]
      ring
  anticomm_ad_R := by
    refine hext _ _ fun k j ↦ ?_
    simp only [LinearMap.add_apply, mul_apply_eq_comp, hAd, hR, map_smul, smul_smul, ← add_smul,
      LinearMap.zero_apply]
    rw [← zero_smul ℂ (ket (k + 1) j)]
    congr 1
    rw [pow_succ]
    ring
  comm_N_R := by
    refine hext _ _ fun k j ↦ ?_
    rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hR, hN, map_smul, map_smul, hN,
      hR, smul_smul, smul_smul, ← sub_smul, LinearMap.zero_apply, mul_comm, sub_self, zero_smul]

private theorem fock2_comm_mode1_mode2 {T₁ T₂ : Module.End ℂ Fock2}
    {c₁ : ℕ → ℂ} {s₁ : ℕ → ℕ} {c₂ : ℕ → ℂ} {s₂ : ℕ → ℕ}
    (h₁ : ∀ n₁ n₂, T₁ (fock2Ket n₁ n₂) = c₁ n₁ • fock2Ket (s₁ n₁) n₂)
    (h₂ : ∀ n₁ n₂, T₂ (fock2Ket n₁ n₂) = c₂ n₂ • fock2Ket n₁ (s₂ n₂)) :
    T₁ * T₂ - T₂ * T₁ = 0 := by
  refine fock2End_ext fun n₁ n₂ ↦ ?_
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, h₂, map_smul, h₁, h₁, map_smul,
    h₂, smul_smul, smul_smul, mul_comm, sub_self, LinearMap.zero_apply]

private theorem fock2_comm_mode2_mode1 {T₂ T₁ : Module.End ℂ Fock2}
    {c₁ : ℕ → ℂ} {s₁ : ℕ → ℕ} {c₂ : ℕ → ℂ} {s₂ : ℕ → ℕ}
    (h₁ : ∀ n₁ n₂, T₁ (fock2Ket n₁ n₂) = c₁ n₁ • fock2Ket (s₁ n₁) n₂)
    (h₂ : ∀ n₁ n₂, T₂ (fock2Ket n₁ n₂) = c₂ n₂ • fock2Ket n₁ (s₂ n₂)) :
    T₂ * T₁ - T₁ * T₂ = 0 := by
  rw [← neg_sub, fock2_comm_mode1_mode2 h₁ h₂, neg_zero]

/-- The Fock realization on `Fock2` satisfies `IsTwoModeWigner` for every `ν > -1 / 2`. -/
theorem fock2_isTwoModeWigner {ν : ℝ} (hν : -1 / 2 < ν) :
    IsTwoModeWigner (ν : ℂ) (fock2A₁ ν) (fock2Ad₁ ν) fock2N₁ fock2R₁
      (fock2A₂ ν) (fock2Ad₂ ν) fock2N₂ fock2R₂ where
  mode1 := fock2_isSingleModeWigner_aux hν fock2Ket (fun _ _ h ↦ fock2End_ext h)
    (fock2A₁_ket ν) (fock2Ad₁_ket ν) fock2N₁_ket fock2R₁_ket
  mode2 := fock2_isSingleModeWigner_aux hν (fun k j ↦ fock2Ket j k)
    (fun _ _ h ↦ fock2End_ext fun n₁ n₂ ↦ h n₂ n₁)
    (fun k j ↦ fock2A₂_ket ν j k) (fun k j ↦ fock2Ad₂_ket ν j k)
    (fun k j ↦ fock2N₂_ket j k) (fun k j ↦ fock2R₂_ket j k)
  comm_a1_a2 := fock2_comm_mode1_mode2 (fock2A₁_ket ν) (fock2A₂_ket ν)
  comm_a1d_a2d := fock2_comm_mode1_mode2 (fock2Ad₁_ket ν) (fock2Ad₂_ket ν)
  comm_a1_a2d := fock2_comm_mode1_mode2 (fock2A₁_ket ν) (fock2Ad₂_ket ν)
  comm_a2_a1d := fock2_comm_mode2_mode1 (fock2Ad₁_ket ν) (fock2A₂_ket ν)
  comm_N1_a2 := fock2_comm_mode1_mode2 fock2N₁_ket (fock2A₂_ket ν)
  comm_N1_a2d := fock2_comm_mode1_mode2 fock2N₁_ket (fock2Ad₂_ket ν)
  comm_N2_a1 := fock2_comm_mode2_mode1 (fock2A₁_ket ν) fock2N₂_ket
  comm_N2_a1d := fock2_comm_mode2_mode1 (fock2Ad₁_ket ν) fock2N₂_ket
  comm_R1_a2 := fock2_comm_mode1_mode2 fock2R₁_ket (fock2A₂_ket ν)
  comm_R1_a2d := fock2_comm_mode1_mode2 fock2R₁_ket (fock2Ad₂_ket ν)
  comm_R2_a1 := fock2_comm_mode2_mode1 (fock2A₁_ket ν) fock2R₂_ket
  comm_R2_a1d := fock2_comm_mode2_mode1 (fock2Ad₁_ket ν) fock2R₂_ket
  comm_N1_N2 := fock2_comm_mode1_mode2 fock2N₁_ket fock2N₂_ket
  comm_N1_R2 := fock2_comm_mode1_mode2 fock2N₁_ket fock2R₂_ket
  comm_N2_R1 := fock2_comm_mode2_mode1 fock2R₁_ket fock2N₂_ket
  comm_R1_R2 := fock2_comm_mode1_mode2 fock2R₁_ket fock2R₂_ket

end Fock2Space

end Papers.arxiv_2407_12157
