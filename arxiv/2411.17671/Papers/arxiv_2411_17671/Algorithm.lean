module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Camps, Thomas Mach, Raf Vandebril,
   David S. Watkins, "The RQR algorithm", arXiv:2411.17671, https://arxiv.org/abs/2411.17671.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17671.PoleChase

import Mathlib.Tactic.Ring

/-!
# The RQR Iteration, Pole-Queue Evolution, and Comparison with QR and QZ

This module formalizes under standard Lean axioms the single-shift rational QR (RQR) and RQZ
iterations, time-dependent and autonomous iteration sequences, Francis-type first-column
proportionality, input-only pole-queue evolution and the exact-shift bottom deflation dichotomy,
the structural comparison between QR/QZ and RQR, and concrete benchmarks on the `i + j` upper
Hessenberg test family of Camps, Mach, Vandebril, and Watkins (`arXiv:2411.17671`).

## Main declarations

* `Papers.arxiv_2411_17671.RQRStepResult`, `Papers.arxiv_2411_17671.rqrHomogStep`,
  `Papers.arxiv_2411_17671.rqrStep`, `Papers.arxiv_2411_17671.rqzInfStep`,
  `Papers.arxiv_2411_17671.rqrRayleighStep`, `Papers.arxiv_2411_17671.rqrWilkinsonStep`:
  single-shift homogeneous RQR/RQZ step, finite-pole RQR step, infinite-pole RQZ/QZ step, and
  Rayleigh-quotient and Wilkinson RQR steps, with unconditional unitary equivalence, generalized
  and standard eigenvalue conservation, and Francis-type first-column proportionality
  `(A - ρ U) e₁ = r • (Q e₁)`.
* `Papers.arxiv_2411_17671.rqrSeq`, `Papers.arxiv_2411_17671.rqzInfSeq`,
  `Papers.arxiv_2411_17671.rqrIterate`: time-dependent RQR shift/pole sequence, infinite-pole
  RQZ sequence, and autonomous step iteration, with unconditional unitary equivalence and spectral
  conservation for `rqrSeq`, `rqzInfSeq`, `rqrIterate rqrRayleighStep`, and
  `rqrIterate rqrWilkinsonStep`.
* `Papers.arxiv_2411_17671.rqrStep_pole_evolution`, `Papers.arxiv_2411_17671.rqrStep_dichotomy`:
  input-only pole-queue evolution (`k.succ ↦ k.castSucc` and bottom insertion of `τ` whenever `ρ`
  is not a generalized eigenvalue of `(A, U.toMatrix)`) and the exact-shift deflation dichotomy
  (either `rqrStep` inserts a regular finite pole `τ` at the bottom, or `ρ` is an exact generalized
  eigenvalue of `(A, U.toMatrix)` and `rqrStep` deflates the bottom subdiagonal completely with
  bottom Rayleigh quotient `ρ`).
* `Papers.arxiv_2411_17671.rqzInfStep_hessenbergTriangular_and_isDiag`,
  `Papers.arxiv_2411_17671.rqzInfStep_one_reduces_to_qr`,
  `Papers.arxiv_2411_17671.rqrStep_one_strictly_departs_from_qr`: preservation of upper-triangular
  and diagonal `U` under infinite bottom pole insertion, reduction of `rqzInfStep` on `(A, 1)` to a
  Francis implicit-Q QR similarity `Zᴴ * A * Z` via left phase normalization, and strict departure
  of `rqrStep` from QR/QZ (`U'` strictly non-triangular and non-diagonal with finite bottom pole).
* `Papers.arxiv_2411_17671.rqr_and_insertTopPoles_watkinsTestMatrix`,
  `Papers.arxiv_2411_17671.rqrRayleighStep_watkinsTestMatrix_three`: benchmarks on
  `watkinsTestMatrix`, including unconditional QR departure and spectral conservation on the
  `3 × 3` benchmark matrix.

## Source correspondence

* `rqr.tex`, Section 3 (`\label{sec:rqr}`, lines 545–595):
  `rqrHomogStep`, `rqrStep`, `rqrRayleighStep`, `rqrWilkinsonStep`, `rqrSeq`, `rqrIterate`,
  spectral conservation, `rqrStep_pole_evolution`, and `rqrStep_dichotomy`.
* `rqr.tex`, Section 4 (lines 596–614):
  `rqzInfStep`, `rqzInfSeq`, `rqzInfStep_hessenbergTriangular_and_isDiag`,
  `rqzInfStep_one_reduces_to_qr`, and `rqrStep_one_strictly_departs_from_qr`.
* `rqr.tex`, Section 5 (`\label{sec:results}`, line 633):
  `rqr_and_insertTopPoles_watkinsTestMatrix` and `rqrRayleighStep_watkinsTestMatrix_three`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2411_17671

/-! ### 1. Single-Shift RQR/RQZ Steps, Iteration Sequences, and First-Column Proportionality -/

section RQRStep

/-- Output of one complete single-shift RQR or RQZ iteration on an `(n + 2) × (n + 2)` pencil
`(A, U.toMatrix)`, bundling the updated matrix `A'`, updated descending core chain `U'`, and
cumulative unitary matrices `Q` and `Z` such that `A' = Qᴴ * A * Z` and
`U'.toMatrix = Qᴴ * U.toMatrix * Z`. -/
@[ext]
structure RQRStepResult (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] [StarRing 𝕜] where
  /-- Updated left pencil matrix `Qᴴ * A * Z`. -/
  A' : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜
  /-- Updated descending core chain satisfying `U'.toMatrix = Qᴴ * U.toMatrix * Z`. -/
  U' : DescendingCores (n + 1) 𝕜
  /-- Cumulative left unitary transformation `Q`. -/
  Q : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜
  /-- Cumulative right unitary transformation `Z`. -/
  Z : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜

section RQRStepDefs

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Unified single-shift RQR/RQZ iteration step inserting finite shift `ρ` at the top of
`(A, U.toMatrix)` via `typeOneTop`, chasing `ρ` to the bottom via `chasePoleDown`, and replacing
the bottom pole with homogeneous pole `(α, β)` via `typeOneBottomHomog`. -/
noncomputable def rqrHomogStep (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ α β : 𝕜) : RQRStepResult n 𝕜 :=
  let s₁ := typeOneTop A U ρ
  let s₂ := chasePoleDown s₁.A' s₁.U'
  let s₃ := typeOneBottomHomog s₂.A' s₂.U' α β
  { A' := s₃.A'
    U' := s₃.U'
    Q := coreMatrix 0 s₁.cQ s₁.sQ * s₂.Q
    Z := s₂.Z * coreMatrix (Fin.last n) s₃.cZ s₃.sZ }

/-- Standard single-shift RQR iteration step inserting shift `ρ` at the top, chasing it to the
bottom, and replacing it with finite pole `τ` (`(α, β) = (τ, 1)`). -/
noncomputable def rqrStep (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ τ : 𝕜) : RQRStepResult n 𝕜 :=
  rqrHomogStep A U ρ τ 1

/-- Single-shift RQZ/QZ iteration step inserting shift `ρ` at the top, chasing it to the bottom,
and replacing it with an infinite pole `(α, β) = (1, 0)` at the bottom to preserve
upper-triangular/diagonal structure of `U`. -/
noncomputable def rqzInfStep (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ : 𝕜) : RQRStepResult n 𝕜 :=
  rqrHomogStep A U ρ 1 0

/-- Single-shift RQR iteration with Rayleigh-quotient shift `ρ = rayleighShift A U.toMatrix` and
Rayleigh-quotient pole `τ = rayleighPole s₂.A' s₂.U'.toMatrix` computed after chasing `ρ` to the
bottom of the pencil. -/
noncomputable def rqrRayleighStep (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) : RQRStepResult n 𝕜 :=
  let ρ := rayleighShift A U.toMatrix
  let s₁ := typeOneTop A U ρ
  let s₂ := chasePoleDown s₁.A' s₁.U'
  rqrStep A U ρ (rayleighPole s₂.A' s₂.U'.toMatrix)

/-- Time-dependent RQR sequence generated from `(A, U)` by applying `rqrStep` with shift `ρ t` and
bottom pole `τ t` at step `t`. -/
noncomputable def rqrSeq (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ τ : ℕ → 𝕜) :
    ℕ → Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜 × DescendingCores (n + 1) 𝕜
  | 0 => (A, U)
  | t + 1 =>
    let prev := rqrSeq A U ρ τ t
    let res := rqrStep prev.1 prev.2 (ρ t) (τ t)
    (res.A', res.U')

/-- Time-dependent infinite-pole RQZ/QZ sequence generated from `(A, U)` by applying `rqzInfStep`
with shift `ρ t` at step `t`. -/
noncomputable def rqzInfSeq (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ : ℕ → 𝕜) :
    ℕ → Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜 × DescendingCores (n + 1) 𝕜
  | 0 => (A, U)
  | t + 1 =>
    let prev := rqzInfSeq A U ρ t
    let res := rqzInfStep prev.1 prev.2 (ρ t)
    (res.A', res.U')

/-- Autonomous iterated RQR/RQZ sequence generated from `(A, U)` by repeatedly applying `step`. -/
def rqrIterate {n : ℕ} {R : Type*} [CommRing R] [StarRing R]
    (step : Matrix (Fin (n + 2)) (Fin (n + 2)) R → DescendingCores (n + 1) R → RQRStepResult n R)
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (U : DescendingCores (n + 1) R) :
    ℕ → Matrix (Fin (n + 2)) (Fin (n + 2)) R × DescendingCores (n + 1) R
  | 0 => (A, U)
  | t + 1 =>
    let prev := rqrIterate step A U t
    let res := step prev.1 prev.2
    (res.A', res.U')

end RQRStepDefs

/-- Single-shift complex RQR iteration with Wilkinson shift `ρ = wilkinsonShift A U.toMatrix` and
Wilkinson pole `τ = wilkinsonPole s₂.A' s₂.U'.toMatrix` computed after chasing `ρ` to the bottom
of the pencil. -/
noncomputable def rqrWilkinsonStep {n : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)
    (U : DescendingCores (n + 1) ℂ) : RQRStepResult n ℂ :=
  let ρ := wilkinsonShift A U.toMatrix
  let s₁ := typeOneTop A U ρ
  let s₂ := chasePoleDown s₁.A' s₁.U'
  rqrStep A U ρ (wilkinsonPole s₂.A' s₂.U'.toMatrix)

section RQRStepAPI

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Definitional unfolding of `rqrHomogStep`. -/
theorem rqrHomogStep_def (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ α β : 𝕜) :
    rqrHomogStep A U ρ α β =
      let s₁ := typeOneTop A U ρ
      let s₂ := chasePoleDown s₁.A' s₁.U'
      let s₃ := typeOneBottomHomog s₂.A' s₂.U' α β
      { A' := s₃.A'
        U' := s₃.U'
        Q := coreMatrix 0 s₁.cQ s₁.sQ * s₂.Q
        Z := s₂.Z * coreMatrix (Fin.last n) s₃.cZ s₃.sZ } := rfl

/-- Definitional unfolding of `rqrStep`. -/
theorem rqrStep_def (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ τ : 𝕜) :
    rqrStep A U ρ τ = rqrHomogStep A U ρ τ 1 := rfl

/-- Definitional unfolding of `rqzInfStep`. -/
theorem rqzInfStep_def (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ : 𝕜) :
    rqzInfStep A U ρ = rqrHomogStep A U ρ 1 0 := rfl

/-- Definitional unfolding of `rqrRayleighStep`. -/
theorem rqrRayleighStep_def (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) :
    rqrRayleighStep A U =
      let ρ := rayleighShift A U.toMatrix
      let s₁ := typeOneTop A U ρ
      let s₂ := chasePoleDown s₁.A' s₁.U'
      rqrStep A U ρ (rayleighPole s₂.A' s₂.U'.toMatrix) := rfl

/-- Definitional unfolding of `rqrWilkinsonStep`. -/
theorem rqrWilkinsonStep_def (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)
    (U : DescendingCores (n + 1) ℂ) :
    rqrWilkinsonStep A U =
      let ρ := wilkinsonShift A U.toMatrix
      let s₁ := typeOneTop A U ρ
      let s₂ := chasePoleDown s₁.A' s₁.U'
      rqrStep A U ρ (wilkinsonPole s₂.A' s₂.U'.toMatrix) := rfl

/-- Base step `t = 0` of `rqrSeq`. -/
@[simp, grind =]
theorem rqrSeq_zero (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ τ : ℕ → 𝕜) :
    rqrSeq A U ρ τ 0 = (A, U) := rfl

/-- Step recursion `t + 1` of `rqrSeq`. -/
@[simp, grind =]
theorem rqrSeq_succ (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ τ : ℕ → 𝕜) (t : ℕ) :
    rqrSeq A U ρ τ (t + 1) =
      let prev := rqrSeq A U ρ τ t
      let res := rqrStep prev.1 prev.2 (ρ t) (τ t)
      (res.A', res.U') := rfl

/-- Base step `t = 0` of `rqzInfSeq`. -/
@[simp, grind =]
theorem rqzInfSeq_zero (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ : ℕ → 𝕜) :
    rqzInfSeq A U ρ 0 = (A, U) := rfl

/-- Step recursion `t + 1` of `rqzInfSeq`. -/
@[simp, grind =]
theorem rqzInfSeq_succ (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ : ℕ → 𝕜) (t : ℕ) :
    rqzInfSeq A U ρ (t + 1) =
      let prev := rqzInfSeq A U ρ t
      let res := rqzInfStep prev.1 prev.2 (ρ t)
      (res.A', res.U') := rfl

/-- Base step `t = 0` of `rqrIterate`. -/
@[simp, grind =]
theorem rqrIterate_zero {R : Type*} [CommRing R] [StarRing R]
    (step : Matrix (Fin (n + 2)) (Fin (n + 2)) R → DescendingCores (n + 1) R → RQRStepResult n R)
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (U : DescendingCores (n + 1) R) :
    rqrIterate step A U 0 = (A, U) := rfl

/-- Step recursion `t + 1` of `rqrIterate`. -/
@[simp, grind =]
theorem rqrIterate_succ {R : Type*} [CommRing R] [StarRing R]
    (step : Matrix (Fin (n + 2)) (Fin (n + 2)) R → DescendingCores (n + 1) R → RQRStepResult n R)
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (U : DescendingCores (n + 1) R) (t : ℕ) :
    rqrIterate step A U (t + 1) =
      let prev := rqrIterate step A U t
      ((step prev.1 prev.2).A', (step prev.1 prev.2).U') := rfl

/-- Cumulative left matrix `(rqrHomogStep A U ρ α β).Q` is unconditionally unitary. -/
theorem rqrHomogStep_Q_mem_unitaryGroup (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ α β : 𝕜) :
    (rqrHomogStep A U ρ α β).Q ∈ Matrix.unitaryGroup (Fin (n + 2)) 𝕜 :=
  Submonoid.mul_mem _ (typeOneTop_coreMatrix_mem_unitaryGroup A U ρ)
    (chasePoleDown_Q_mem_unitaryGroup _ _)

/-- Cumulative right matrix `(rqrHomogStep A U ρ α β).Z` is unconditionally unitary. -/
theorem rqrHomogStep_Z_mem_unitaryGroup (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ α β : 𝕜) :
    (rqrHomogStep A U ρ α β).Z ∈ Matrix.unitaryGroup (Fin (n + 2)) 𝕜 :=
  Submonoid.mul_mem _ (chasePoleDown_Z_mem_unitaryGroup _ _)
    (typeOneBottomHomog_coreMatrix_mem_unitaryGroup _ _ α β)

/-- Unconditional left-matrix transformation identity `res.A' = res.Qᴴ * A * res.Z` for
`rqrHomogStep`. -/
theorem rqrHomogStep_A' (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ α β : 𝕜) :
    (rqrHomogStep A U ρ α β).A' =
      (rqrHomogStep A U ρ α β).Qᴴ * A * (rqrHomogStep A U ρ α β).Z := by
  rw [rqrHomogStep_def]
  dsimp only
  rw [typeOneBottomHomog_A', chasePoleDown_A', typeOneTop_A', Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Unconditional right-matrix transformation identity `res.U'.toMatrix = res.Qᴴ * U.toMatrix * Z`
for `rqrHomogStep`. -/
theorem rqrHomogStep_U'_toMatrix (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ α β : 𝕜) :
    (rqrHomogStep A U ρ α β).U'.toMatrix =
      (rqrHomogStep A U ρ α β).Qᴴ * U.toMatrix * (rqrHomogStep A U ρ α β).Z := by
  rw [rqrHomogStep_def]
  dsimp only
  rw [typeOneBottomHomog_U'_toMatrix, chasePoleDown_U'_toMatrix, typeOneTop_U'_toMatrix,
    Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- `rqrHomogStep` unconditionally produces a pencil unitarily equivalent to `(A, U.toMatrix)`. -/
theorem rqrHomogStep_areUnitarilyEquiv (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ α β : 𝕜) :
    AreUnitarilyEquiv A U.toMatrix
      (rqrHomogStep A U ρ α β).A' (rqrHomogStep A U ρ α β).U'.toMatrix := by
  rw [rqrHomogStep_A', rqrHomogStep_U'_toMatrix]
  exact areUnitarilyEquiv_conjTranspose_mul_mul A U.toMatrix
    (rqrHomogStep_Q_mem_unitaryGroup A U ρ α β)
    (rqrHomogStep_Z_mem_unitaryGroup A U ρ α β)

/-- `rqrHomogStep` preserves finite generalized eigenvalues unconditionally. -/
theorem rqrHomogStep_isGenEigenvalue_iff (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ α β : 𝕜) {μ : 𝕜} :
    IsGenEigenvalue (rqrHomogStep A U ρ α β).A' (rqrHomogStep A U ρ α β).U'.toMatrix μ ↔
      IsGenEigenvalue A U.toMatrix μ :=
  (rqrHomogStep_areUnitarilyEquiv A U ρ α β).symm.isGenEigenvalue_iff

/-- `rqrHomogStep` preserves homogeneous generalized eigenvalues unconditionally. -/
theorem rqrHomogStep_isHomogEigenvalue_iff (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ α β : 𝕜) {γ δ : 𝕜} :
    IsHomogEigenvalue (rqrHomogStep A U ρ α β).A' (rqrHomogStep A U ρ α β).U'.toMatrix γ δ ↔
      IsHomogEigenvalue A U.toMatrix γ δ :=
  (rqrHomogStep_areUnitarilyEquiv A U ρ α β).symm.isHomogEigenvalue_iff

/-- Unitary group membership of `(rqrStep A U ρ τ).Q` and `(rqrStep A U ρ τ).Z`. -/
theorem rqrStep_Q_Z_mem_unitaryGroup (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ τ : 𝕜) :
    (rqrStep A U ρ τ).Q ∈ Matrix.unitaryGroup (Fin (n + 2)) 𝕜 ∧
      (rqrStep A U ρ τ).Z ∈ Matrix.unitaryGroup (Fin (n + 2)) 𝕜 :=
  ⟨rqrHomogStep_Q_mem_unitaryGroup A U ρ τ 1, rqrHomogStep_Z_mem_unitaryGroup A U ρ τ 1⟩

/-- Unconditional transformation formulas for `rqrStep`. -/
theorem rqrStep_A'_and_U'_toMatrix (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ τ : 𝕜) :
    (rqrStep A U ρ τ).A' = (rqrStep A U ρ τ).Qᴴ * A * (rqrStep A U ρ τ).Z ∧
      (rqrStep A U ρ τ).U'.toMatrix = (rqrStep A U ρ τ).Qᴴ * U.toMatrix * (rqrStep A U ρ τ).Z :=
  ⟨rqrHomogStep_A' A U ρ τ 1, rqrHomogStep_U'_toMatrix A U ρ τ 1⟩

/-- `rqrStep` unconditionally preserves unitary pencil equivalence. -/
theorem rqrStep_areUnitarilyEquiv (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ τ : 𝕜) :
    AreUnitarilyEquiv A U.toMatrix (rqrStep A U ρ τ).A' (rqrStep A U ρ τ).U'.toMatrix :=
  rqrHomogStep_areUnitarilyEquiv A U ρ τ 1

/-- `rqrStep` preserves finite generalized eigenvalues unconditionally. -/
theorem rqrStep_isGenEigenvalue_iff (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ τ : 𝕜) {μ : 𝕜} :
    IsGenEigenvalue (rqrStep A U ρ τ).A' (rqrStep A U ρ τ).U'.toMatrix μ ↔
      IsGenEigenvalue A U.toMatrix μ :=
  rqrHomogStep_isGenEigenvalue_iff A U ρ τ 1

/-- `rqrStep` preserves homogeneous generalized eigenvalues unconditionally. -/
theorem rqrStep_isHomogEigenvalue_iff (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ τ : 𝕜) {γ δ : 𝕜} :
    IsHomogEigenvalue (rqrStep A U ρ τ).A' (rqrStep A U ρ τ).U'.toMatrix γ δ ↔
      IsHomogEigenvalue A U.toMatrix γ δ :=
  rqrHomogStep_isHomogEigenvalue_iff A U ρ τ 1

/-- Starting at `DescendingCores.one (n + 1) 𝕜`, `rqrStep` characterizes standard eigenvalues of
`A`. -/
theorem rqrStep_one_hasEigenvalue_iff (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (ρ τ : 𝕜)
    {μ : 𝕜} :
    IsGenEigenvalue (rqrStep A (DescendingCores.one (n + 1) 𝕜) ρ τ).A'
        (rqrStep A (DescendingCores.one (n + 1) 𝕜) ρ τ).U'.toMatrix μ ↔
      Module.End.HasEigenvalue (Matrix.toLin' A) μ := by
  have heq := rqrStep_areUnitarilyEquiv A (DescendingCores.one (n + 1) 𝕜) ρ τ
  rw [DescendingCores.one_toMatrix] at heq
  exact heq.hasEigenvalue_iff_of_one_right

/-- Unitary group membership of `(rqzInfStep A U ρ).Q` and `(rqzInfStep A U ρ).Z`. -/
theorem rqzInfStep_Q_Z_mem_unitaryGroup (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ : 𝕜) :
    (rqzInfStep A U ρ).Q ∈ Matrix.unitaryGroup (Fin (n + 2)) 𝕜 ∧
      (rqzInfStep A U ρ).Z ∈ Matrix.unitaryGroup (Fin (n + 2)) 𝕜 :=
  ⟨rqrHomogStep_Q_mem_unitaryGroup A U ρ 1 0, rqrHomogStep_Z_mem_unitaryGroup A U ρ 1 0⟩

/-- Unconditional transformation formulas for `rqzInfStep`. -/
theorem rqzInfStep_A'_and_U'_toMatrix (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ : 𝕜) :
    (rqzInfStep A U ρ).A' = (rqzInfStep A U ρ).Qᴴ * A * (rqzInfStep A U ρ).Z ∧
      (rqzInfStep A U ρ).U'.toMatrix = (rqzInfStep A U ρ).Qᴴ * U.toMatrix * (rqzInfStep A U ρ).Z :=
  ⟨rqrHomogStep_A' A U ρ 1 0, rqrHomogStep_U'_toMatrix A U ρ 1 0⟩

/-- `rqzInfStep` unconditionally preserves unitary pencil equivalence. -/
theorem rqzInfStep_areUnitarilyEquiv (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ : 𝕜) :
    AreUnitarilyEquiv A U.toMatrix (rqzInfStep A U ρ).A' (rqzInfStep A U ρ).U'.toMatrix :=
  rqrHomogStep_areUnitarilyEquiv A U ρ 1 0

/-- `rqzInfStep` preserves finite generalized eigenvalues unconditionally. -/
theorem rqzInfStep_isGenEigenvalue_iff (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ : 𝕜) {μ : 𝕜} :
    IsGenEigenvalue (rqzInfStep A U ρ).A' (rqzInfStep A U ρ).U'.toMatrix μ ↔
      IsGenEigenvalue A U.toMatrix μ :=
  rqrHomogStep_isGenEigenvalue_iff A U ρ 1 0

/-- `rqzInfStep` preserves homogeneous generalized eigenvalues unconditionally. -/
theorem rqzInfStep_isHomogEigenvalue_iff (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ : 𝕜) {γ δ : 𝕜} :
    IsHomogEigenvalue (rqzInfStep A U ρ).A' (rqzInfStep A U ρ).U'.toMatrix γ δ ↔
      IsHomogEigenvalue A U.toMatrix γ δ :=
  rqrHomogStep_isHomogEigenvalue_iff A U ρ 1 0

/-- `rqrRayleighStep` unconditionally preserves unitary pencil equivalence. -/
theorem rqrRayleighStep_areUnitarilyEquiv (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) :
    AreUnitarilyEquiv A U.toMatrix (rqrRayleighStep A U).A' (rqrRayleighStep A U).U'.toMatrix :=
  rqrStep_areUnitarilyEquiv A U _ _

/-- `rqrRayleighStep` preserves finite generalized eigenvalues unconditionally. -/
theorem rqrRayleighStep_isGenEigenvalue_iff (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) {μ : 𝕜} :
    IsGenEigenvalue (rqrRayleighStep A U).A' (rqrRayleighStep A U).U'.toMatrix μ ↔
      IsGenEigenvalue A U.toMatrix μ :=
  rqrStep_isGenEigenvalue_iff A U _ _

/-- `rqrRayleighStep` preserves homogeneous generalized eigenvalues unconditionally. -/
theorem rqrRayleighStep_isHomogEigenvalue_iff (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) {γ δ : 𝕜} :
    IsHomogEigenvalue (rqrRayleighStep A U).A' (rqrRayleighStep A U).U'.toMatrix γ δ ↔
      IsHomogEigenvalue A U.toMatrix γ δ :=
  rqrStep_isHomogEigenvalue_iff A U _ _

/-- `rqrWilkinsonStep` unconditionally preserves unitary pencil equivalence. -/
theorem rqrWilkinsonStep_areUnitarilyEquiv (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)
    (U : DescendingCores (n + 1) ℂ) :
    AreUnitarilyEquiv A U.toMatrix (rqrWilkinsonStep A U).A' (rqrWilkinsonStep A U).U'.toMatrix :=
  rqrStep_areUnitarilyEquiv A U _ _

/-- `rqrWilkinsonStep` preserves finite generalized eigenvalues unconditionally. -/
theorem rqrWilkinsonStep_isGenEigenvalue_iff (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)
    (U : DescendingCores (n + 1) ℂ) {μ : ℂ} :
    IsGenEigenvalue (rqrWilkinsonStep A U).A' (rqrWilkinsonStep A U).U'.toMatrix μ ↔
      IsGenEigenvalue A U.toMatrix μ :=
  rqrStep_isGenEigenvalue_iff A U _ _

/-- `rqrWilkinsonStep` preserves homogeneous generalized eigenvalues unconditionally. -/
theorem rqrWilkinsonStep_isHomogEigenvalue_iff (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)
    (U : DescendingCores (n + 1) ℂ) {γ δ : ℂ} :
    IsHomogEigenvalue (rqrWilkinsonStep A U).A' (rqrWilkinsonStep A U).U'.toMatrix γ δ ↔
      IsHomogEigenvalue A U.toMatrix γ δ :=
  rqrStep_isHomogEigenvalue_iff A U _ _

/-- Every iterate of `rqrSeq` is unitarily equivalent to `(A, U.toMatrix)`. -/
theorem rqrSeq_areUnitarilyEquiv (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ τ : ℕ → 𝕜) (t : ℕ) :
    AreUnitarilyEquiv A U.toMatrix (rqrSeq A U ρ τ t).1 (rqrSeq A U ρ τ t).2.toMatrix := by
  induction t with
  | zero => exact areUnitarilyEquiv_refl A U.toMatrix
  | succ t ih => exact ih.trans (rqrStep_areUnitarilyEquiv _ _ (ρ t) (τ t))

/-- `rqrSeq` preserves finite generalized eigenvalues at every step `t`. -/
theorem rqrSeq_isGenEigenvalue_iff (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ τ : ℕ → 𝕜) (t : ℕ) {μ : 𝕜} :
    IsGenEigenvalue (rqrSeq A U ρ τ t).1 (rqrSeq A U ρ τ t).2.toMatrix μ ↔
      IsGenEigenvalue A U.toMatrix μ :=
  (rqrSeq_areUnitarilyEquiv A U ρ τ t).symm.isGenEigenvalue_iff

/-- `rqrSeq` preserves homogeneous generalized eigenvalues at every step `t`. -/
theorem rqrSeq_isHomogEigenvalue_iff (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ τ : ℕ → 𝕜) (t : ℕ) {γ δ : 𝕜} :
    IsHomogEigenvalue (rqrSeq A U ρ τ t).1 (rqrSeq A U ρ τ t).2.toMatrix γ δ ↔
      IsHomogEigenvalue A U.toMatrix γ δ :=
  (rqrSeq_areUnitarilyEquiv A U ρ τ t).symm.isHomogEigenvalue_iff

/-- Starting at `DescendingCores.one (n + 1) 𝕜`, every iterate of `rqrSeq` conserves all standard
eigenvalues of `A`. -/
theorem rqrSeq_one_hasEigenvalue_iff (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (ρ τ : ℕ → 𝕜) (t : ℕ) {μ : 𝕜} :
    IsGenEigenvalue (rqrSeq A (DescendingCores.one (n + 1) 𝕜) ρ τ t).1
        (rqrSeq A (DescendingCores.one (n + 1) 𝕜) ρ τ t).2.toMatrix μ ↔
      Module.End.HasEigenvalue (Matrix.toLin' A) μ := by
  have heq := rqrSeq_areUnitarilyEquiv A (DescendingCores.one (n + 1) 𝕜) ρ τ t
  rw [DescendingCores.one_toMatrix] at heq
  exact heq.hasEigenvalue_iff_of_one_right

/-- Every iterate of `rqzInfSeq` is unitarily equivalent to `(A, U.toMatrix)`. -/
theorem rqzInfSeq_areUnitarilyEquiv (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ : ℕ → 𝕜) (t : ℕ) :
    AreUnitarilyEquiv A U.toMatrix (rqzInfSeq A U ρ t).1 (rqzInfSeq A U ρ t).2.toMatrix := by
  induction t with
  | zero => exact areUnitarilyEquiv_refl A U.toMatrix
  | succ t ih => exact ih.trans (rqzInfStep_areUnitarilyEquiv _ _ (ρ t))

/-- `rqzInfSeq` preserves finite generalized eigenvalues at every step `t`. -/
theorem rqzInfSeq_isGenEigenvalue_iff (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ : ℕ → 𝕜) (t : ℕ) {μ : 𝕜} :
    IsGenEigenvalue (rqzInfSeq A U ρ t).1 (rqzInfSeq A U ρ t).2.toMatrix μ ↔
      IsGenEigenvalue A U.toMatrix μ :=
  (rqzInfSeq_areUnitarilyEquiv A U ρ t).symm.isGenEigenvalue_iff

/-- `rqzInfSeq` preserves homogeneous generalized eigenvalues at every step `t`. -/
theorem rqzInfSeq_isHomogEigenvalue_iff (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ : ℕ → 𝕜) (t : ℕ) {γ δ : 𝕜} :
    IsHomogEigenvalue (rqzInfSeq A U ρ t).1 (rqzInfSeq A U ρ t).2.toMatrix γ δ ↔
      IsHomogEigenvalue A U.toMatrix γ δ :=
  (rqzInfSeq_areUnitarilyEquiv A U ρ t).symm.isHomogEigenvalue_iff

/-- Starting at `DescendingCores.one (n + 1) 𝕜`, every iterate of `rqzInfSeq` conserves all standard
eigenvalues of `A`. -/
theorem rqzInfSeq_one_hasEigenvalue_iff (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (ρ : ℕ → 𝕜) (t : ℕ) {μ : 𝕜} :
    IsGenEigenvalue (rqzInfSeq A (DescendingCores.one (n + 1) 𝕜) ρ t).1
        (rqzInfSeq A (DescendingCores.one (n + 1) 𝕜) ρ t).2.toMatrix μ ↔
      Module.End.HasEigenvalue (Matrix.toLin' A) μ := by
  have heq := rqzInfSeq_areUnitarilyEquiv A (DescendingCores.one (n + 1) 𝕜) ρ t
  rw [DescendingCores.one_toMatrix] at heq
  exact heq.hasEigenvalue_iff_of_one_right

private lemma rqrIterate_areUnitarilyEquiv_aux {R : Type*} [CommRing R] [StarRing R]
    {step : Matrix (Fin (n + 2)) (Fin (n + 2)) R → DescendingCores (n + 1) R → RQRStepResult n R}
    (hstep : ∀ B V, AreUnitarilyEquiv B V.toMatrix (step B V).A' (step B V).U'.toMatrix)
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (U : DescendingCores (n + 1) R) (t : ℕ) :
    AreUnitarilyEquiv A U.toMatrix
      (rqrIterate step A U t).1 (rqrIterate step A U t).2.toMatrix := by
  induction t with
  | zero => exact areUnitarilyEquiv_refl A U.toMatrix
  | succ t ih => exact ih.trans (hstep _ _)

private lemma rqrIterate_one_hasEigenvalue_iff_aux
    {step : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜 → DescendingCores (n + 1) 𝕜 → RQRStepResult n 𝕜}
    (hstep : ∀ B V, AreUnitarilyEquiv B V.toMatrix (step B V).A' (step B V).U'.toMatrix)
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (t : ℕ) {μ : 𝕜} :
    IsGenEigenvalue (rqrIterate step A (DescendingCores.one (n + 1) 𝕜) t).1
        (rqrIterate step A (DescendingCores.one (n + 1) 𝕜) t).2.toMatrix μ ↔
      Module.End.HasEigenvalue (Matrix.toLin' A) μ := by
  have heq := rqrIterate_areUnitarilyEquiv_aux hstep A (DescendingCores.one (n + 1) 𝕜) t
  rw [DescendingCores.one_toMatrix] at heq
  exact heq.hasEigenvalue_iff_of_one_right

/-- Every iterate of `rqrIterate` has unitary right pencil matrix `U_t.toMatrix`. -/
theorem rqrIterate_mem_unitaryGroup {R : Type*} [CommRing R] [StarRing R]
    (step : Matrix (Fin (n + 2)) (Fin (n + 2)) R → DescendingCores (n + 1) R → RQRStepResult n R)
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (U : DescendingCores (n + 1) R) (t : ℕ) :
    (rqrIterate step A U t).2.toMatrix ∈ Matrix.unitaryGroup (Fin (n + 2)) R :=
  (rqrIterate step A U t).2.mem_unitaryGroup

/-- Unconditional unitary pencil equivalence for `rqrIterate rqrRayleighStep`. -/
theorem rqrIterate_rayleigh_areUnitarilyEquiv (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (t : ℕ) :
    AreUnitarilyEquiv A U.toMatrix
      (rqrIterate rqrRayleighStep A U t).1 (rqrIterate rqrRayleighStep A U t).2.toMatrix :=
  rqrIterate_areUnitarilyEquiv_aux rqrRayleighStep_areUnitarilyEquiv A U t

/-- Unconditional finite generalized eigenvalue conservation for `rqrIterate rqrRayleighStep`. -/
theorem rqrIterate_rayleigh_isGenEigenvalue_iff (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (t : ℕ) {μ : 𝕜} :
    IsGenEigenvalue (rqrIterate rqrRayleighStep A U t).1
        (rqrIterate rqrRayleighStep A U t).2.toMatrix μ ↔
      IsGenEigenvalue A U.toMatrix μ :=
  (rqrIterate_rayleigh_areUnitarilyEquiv A U t).symm.isGenEigenvalue_iff

/-- Unconditional homogeneous generalized eigenvalue conservation for
`rqrIterate rqrRayleighStep`. -/
theorem rqrIterate_rayleigh_isHomogEigenvalue_iff (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (t : ℕ) {γ δ : 𝕜} :
    IsHomogEigenvalue (rqrIterate rqrRayleighStep A U t).1
        (rqrIterate rqrRayleighStep A U t).2.toMatrix γ δ ↔
      IsHomogEigenvalue A U.toMatrix γ δ :=
  (rqrIterate_rayleigh_areUnitarilyEquiv A U t).symm.isHomogEigenvalue_iff

/-- Starting at `DescendingCores.one (n + 1) 𝕜`, `rqrIterate rqrRayleighStep` conserves all standard
eigenvalues of `A`. -/
theorem rqrIterate_rayleigh_one_hasEigenvalue_iff
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (t : ℕ) {μ : 𝕜} :
    IsGenEigenvalue (rqrIterate rqrRayleighStep A (DescendingCores.one (n + 1) 𝕜) t).1
        (rqrIterate rqrRayleighStep A (DescendingCores.one (n + 1) 𝕜) t).2.toMatrix μ ↔
      Module.End.HasEigenvalue (Matrix.toLin' A) μ :=
  rqrIterate_one_hasEigenvalue_iff_aux rqrRayleighStep_areUnitarilyEquiv A t

/-- Unconditional unitary pencil equivalence for `rqrIterate rqrWilkinsonStep`. -/
theorem rqrIterate_wilkinson_areUnitarilyEquiv (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)
    (U : DescendingCores (n + 1) ℂ) (t : ℕ) :
    AreUnitarilyEquiv A U.toMatrix
      (rqrIterate rqrWilkinsonStep A U t).1 (rqrIterate rqrWilkinsonStep A U t).2.toMatrix :=
  rqrIterate_areUnitarilyEquiv_aux rqrWilkinsonStep_areUnitarilyEquiv A U t

/-- Unconditional finite generalized eigenvalue conservation for `rqrIterate rqrWilkinsonStep`. -/
theorem rqrIterate_wilkinson_isGenEigenvalue_iff (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)
    (U : DescendingCores (n + 1) ℂ) (t : ℕ) {μ : ℂ} :
    IsGenEigenvalue (rqrIterate rqrWilkinsonStep A U t).1
        (rqrIterate rqrWilkinsonStep A U t).2.toMatrix μ ↔
      IsGenEigenvalue A U.toMatrix μ :=
  (rqrIterate_wilkinson_areUnitarilyEquiv A U t).symm.isGenEigenvalue_iff

/-- Unconditional homogeneous generalized eigenvalue conservation for
`rqrIterate rqrWilkinsonStep`. -/
theorem rqrIterate_wilkinson_isHomogEigenvalue_iff (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)
    (U : DescendingCores (n + 1) ℂ) (t : ℕ) {γ δ : ℂ} :
    IsHomogEigenvalue (rqrIterate rqrWilkinsonStep A U t).1
        (rqrIterate rqrWilkinsonStep A U t).2.toMatrix γ δ ↔
      IsHomogEigenvalue A U.toMatrix γ δ :=
  (rqrIterate_wilkinson_areUnitarilyEquiv A U t).symm.isHomogEigenvalue_iff

/-- Starting at `DescendingCores.one (n + 1) ℂ`, `rqrIterate rqrWilkinsonStep` conserves all
standard eigenvalues of `A`. -/
theorem rqrIterate_wilkinson_one_hasEigenvalue_iff
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) (t : ℕ) {μ : ℂ} :
    IsGenEigenvalue (rqrIterate rqrWilkinsonStep A (DescendingCores.one (n + 1) ℂ) t).1
        (rqrIterate rqrWilkinsonStep A (DescendingCores.one (n + 1) ℂ) t).2.toMatrix μ ↔
      Module.End.HasEigenvalue (Matrix.toLin' A) μ :=
  rqrIterate_one_hasEigenvalue_iff_aux rqrWilkinsonStep_areUnitarilyEquiv A t

/-- First-column identity for `(rqrHomogStep A U ρ α β).Q`: the cumulative left unitary agrees on
`Pi.single 0 1` with the initial Type I top core transformation. -/
theorem rqrHomogStep_Q_mulVec_single_zero (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ α β : 𝕜) :
    (rqrHomogStep A U ρ α β).Q *ᵥ Pi.single 0 1 =
      coreMatrix (0 : Fin (n + 1)) (typeOneTop A U ρ).cQ (typeOneTop A U ρ).sQ *ᵥ
        Pi.single 0 1 := by
  rw [rqrHomogStep_def]
  dsimp only
  rw [← Matrix.mulVec_mulVec, chasePoleDown_Q_mulVec_single_zero]

/-- First-column identity for `(rqrStep A U ρ τ).Q`. -/
theorem rqrStep_Q_mulVec_single_zero (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ τ : 𝕜) :
    (rqrStep A U ρ τ).Q *ᵥ Pi.single 0 1 =
      coreMatrix (0 : Fin (n + 1)) (typeOneTop A U ρ).cQ (typeOneTop A U ρ).sQ *ᵥ
        Pi.single 0 1 :=
  rqrHomogStep_Q_mulVec_single_zero A U ρ τ 1

/-- First-column identity for `(rqzInfStep A U ρ).Q`. -/
theorem rqzInfStep_Q_mulVec_single_zero (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ : 𝕜) :
    (rqzInfStep A U ρ).Q *ᵥ Pi.single 0 1 =
      coreMatrix (0 : Fin (n + 1)) (typeOneTop A U ρ).cQ (typeOneTop A U ρ).sQ *ᵥ
        Pi.single 0 1 :=
  rqrHomogStep_Q_mulVec_single_zero A U ρ 1 0

/-- Francis-type first-column proportionality for `rqrHomogStep`: when `A` is upper Hessenberg,
`evalPencil A U.toMatrix ρ *ᵥ Pi.single 0 1` equals `hypotNorm` times the first column of
`(rqrHomogStep A U ρ α β).Q`. -/
theorem evalPencil_mulVec_single_zero_eq_smul_rqrHomogStep_Q
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (ρ α β : 𝕜) :
    evalPencil A U.toMatrix ρ *ᵥ Pi.single 0 1 =
      (hypotNorm (A 0 0 - ρ * U.c 0) (A 1 0 - ρ * U.s 0) : 𝕜) •
        ((rqrHomogStep A U ρ α β).Q *ᵥ Pi.single 0 1) := by
  let Q₀ := coreMatrix (0 : Fin (n + 1)) (typeOneTop A U ρ).cQ (typeOneTop A U ρ).sQ
  have hQ₀_inv : Q₀ * Q₀ᴴ = 1 :=
    coreMatrix_mul_conjTranspose_self 0 (typeOneTop_unitary A U ρ)
  have hact := typeOneTop_conjTranspose_mulVec_typeOneTopVec hA U ρ
  rw [typeOneTopVec_zero, typeOneTopVec_one] at hact
  calc
    evalPencil A U.toMatrix ρ *ᵥ Pi.single 0 1 =
        (Q₀ * Q₀ᴴ) *ᵥ typeOneTopVec A U ρ := by
      rw [hQ₀_inv, Matrix.one_mulVec, typeOneTopVec_def]
    _ = Q₀ *ᵥ (Q₀ᴴ *ᵥ typeOneTopVec A U ρ) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = (hypotNorm (A 0 0 - ρ * U.c 0) (A 1 0 - ρ * U.s 0) : 𝕜) • (Q₀ *ᵥ Pi.single 0 1) := by
      rw [hact, Matrix.mulVec_smul]
    _ = (hypotNorm (A 0 0 - ρ * U.c 0) (A 1 0 - ρ * U.s 0) : 𝕜) •
          ((rqrHomogStep A U ρ α β).Q *ᵥ Pi.single 0 1) := by
      rw [rqrHomogStep_Q_mulVec_single_zero]

/-- Francis-type first-column proportionality for `rqrStep`. -/
theorem evalPencil_mulVec_single_zero_eq_smul_rqrStep_Q
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (ρ τ : 𝕜) :
    evalPencil A U.toMatrix ρ *ᵥ Pi.single 0 1 =
      (hypotNorm (A 0 0 - ρ * U.c 0) (A 1 0 - ρ * U.s 0) : 𝕜) •
        ((rqrStep A U ρ τ).Q *ᵥ Pi.single 0 1) :=
  evalPencil_mulVec_single_zero_eq_smul_rqrHomogStep_Q hA U ρ τ 1

end RQRStepAPI

end RQRStep

/-! ### 2. Input-Only Pole-Queue Evolution and Exact-Shift Deflation Dichotomy -/

section PoleEvolutionAndDichotomy

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Unconditionally, `rqrHomogStep A U ρ α β` inserts homogeneous pole `(α, β)` at `Fin.last n`. -/
theorem rqrHomogStep_hasHomogPole_last (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ α β : 𝕜) :
    HasHomogPole (rqrHomogStep A U ρ α β).A' (rqrHomogStep A U ρ α β).U'.toMatrix
      (Fin.last n) α β :=
  typeOneBottomHomog_hasHomogPole_last _ _ α β

/-- Unconditionally, `rqrStep A U ρ τ` inserts homogeneous pole `(τ, 1)` at `Fin.last n`. -/
theorem rqrStep_hasHomogPole_last (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ τ : 𝕜) :
    HasHomogPole (rqrStep A U ρ τ).A' (rqrStep A U ρ τ).U'.toMatrix (Fin.last n) τ 1 :=
  rqrHomogStep_hasHomogPole_last A U ρ τ 1

/-- Unconditionally, `(rqzInfStep A U ρ).U'.s (Fin.last n) = 0`. -/
@[simp, grind =]
theorem rqzInfStep_U'_s_last (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ : 𝕜) :
    (rqzInfStep A U ρ).U'.s (Fin.last n) = 0 := by
  rw [rqzInfStep_def, rqrHomogStep_def]
  dsimp only
  rw [← typeOneBottomInf_def]
  exact typeOneBottomInf_U'_s_last _ _

/-- Unconditionally, `rqzInfStep A U ρ` sets the bottom projective pole at `Fin.last n` to `⊤`. -/
theorem rqzInfStep_projPole_last (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (ρ : 𝕜) :
    projPole (rqzInfStep A U ρ).A' (rqzInfStep A U ρ).U'.toMatrix (Fin.last n) = ⊤ := by
  rw [rqzInfStep_def, rqrHomogStep_def]
  dsimp only
  rw [← typeOneBottomInf_def]
  exact typeOneBottomInf_projPole_last _ _

private lemma typeOneTop_all_regular
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} {U : DescendingCores (n + 1) 𝕜}
    (hnd : A 0 0 * U.s 0 ≠ A 1 0 * U.c 0)
    (hreg : ∀ k : Fin n, HasRegularSubdiag A U.toMatrix k.succ) (ρ : 𝕜) :
    ∀ p : Fin (n + 1), HasRegularSubdiag (typeOneTop A U ρ).A' (typeOneTop A U ρ).U'.toMatrix p :=
  fun p ↦ Fin.cases (typeOneTop_hasRegularSubdiag_zero_of_indep hnd ρ)
    (fun k ↦ (typeOneTop_hasRegularSubdiag_succ_iff A U ρ k).mpr (hreg k)) p

/-- Under upper Hessenberg `A`, top column independence `A 0 0 * U.s 0 ≠ A 1 0 * U.c 0`, and
regularity of all remaining poles `k.succ`, `rqrHomogStep` preserves upper Hessenberg structure. -/
theorem rqrHomogStep_isUpperHessenberg
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    {U : DescendingCores (n + 1) 𝕜} (hnd : A 0 0 * U.s 0 ≠ A 1 0 * U.c 0)
    (hreg : ∀ k : Fin n, HasRegularSubdiag A U.toMatrix k.succ) (ρ α β : 𝕜) :
    (rqrHomogStep A U ρ α β).A'.IsUpperHessenberg :=
  typeOneBottomHomog_isUpperHessenberg
    (chasePoleDown_isUpperHessenberg (typeOneTop_isUpperHessenberg hA U ρ) _
      (typeOneTop_all_regular hnd hreg ρ)) _ α β

/-- Under `hA`, `hnd`, and `hreg`, `rqrHomogStep` preserves `IsUnitaryHessenbergPencil`. -/
theorem rqrHomogStep_isUnitaryHessenbergPencil
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    {U : DescendingCores (n + 1) 𝕜} (hnd : A 0 0 * U.s 0 ≠ A 1 0 * U.c 0)
    (hreg : ∀ k : Fin n, HasRegularSubdiag A U.toMatrix k.succ) (ρ α β : 𝕜) :
    IsUnitaryHessenbergPencil
      (rqrHomogStep A U ρ α β).A' (rqrHomogStep A U ρ α β).U'.toMatrix :=
  typeOneBottomHomog_isUnitaryHessenbergPencil
    (chasePoleDown_isUpperHessenberg (typeOneTop_isUpperHessenberg hA U ρ) _
      (typeOneTop_all_regular hnd hreg ρ)) _ α β

/-- Complete upward pole-queue shift for `rqrHomogStep`: every pole originally at `k.succ` shifts
up to `k.castSucc` with preserved subdiagonal regularity. -/
theorem rqrHomogStep_poles_castSucc
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    {U : DescendingCores (n + 1) 𝕜} (hnd : A 0 0 * U.s 0 ≠ A 1 0 * U.c 0)
    (hreg : ∀ k : Fin n, HasRegularSubdiag A U.toMatrix k.succ) (ρ α β : 𝕜) (k : Fin n) :
    let res := rqrHomogStep A U ρ α β
    projPole res.A' res.U'.toMatrix k.castSucc = projPole A U.toMatrix k.succ ∧
      subdiagPole res.A' res.U'.toMatrix k.castSucc = subdiagPole A U.toMatrix k.succ ∧
      HasRegularSubdiag res.A' res.U'.toMatrix k.castSucc := by
  have hA₁ := typeOneTop_isUpperHessenberg hA U ρ
  have hreg₁ := typeOneTop_all_regular hnd hreg ρ
  rw [rqrHomogStep_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [typeOneBottomHomog_projPole_castSucc, chasePoleDown_projPole_castSucc hA₁ _ hreg₁,
      typeOneTop_projPole_succ]
  · rw [typeOneBottomHomog_subdiagPole_castSucc, chasePoleDown_subdiagPole_castSucc hA₁ _ hreg₁,
      typeOneTop_subdiagPole_succ]
  · rw [typeOneBottomHomog_hasRegularSubdiag_castSucc_iff]
    exact chasePoleDown_hasRegularSubdiag hA₁ _ hreg₁ k.castSucc

/-- Projective pole upward shift `k.succ ↦ k.castSucc` for `rqrHomogStep`. -/
theorem rqrHomogStep_projPole_castSucc
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    {U : DescendingCores (n + 1) 𝕜} (hnd : A 0 0 * U.s 0 ≠ A 1 0 * U.c 0)
    (hreg : ∀ k : Fin n, HasRegularSubdiag A U.toMatrix k.succ) (ρ α β : 𝕜) (k : Fin n) :
    projPole (rqrHomogStep A U ρ α β).A' (rqrHomogStep A U ρ α β).U'.toMatrix k.castSucc =
      projPole A U.toMatrix k.succ :=
  (rqrHomogStep_poles_castSucc hA hnd hreg ρ α β k).1

/-- Finite `subdiagPole` upward shift `k.succ ↦ k.castSucc` for `rqrHomogStep`. -/
theorem rqrHomogStep_subdiagPole_castSucc
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    {U : DescendingCores (n + 1) 𝕜} (hnd : A 0 0 * U.s 0 ≠ A 1 0 * U.c 0)
    (hreg : ∀ k : Fin n, HasRegularSubdiag A U.toMatrix k.succ) (ρ α β : 𝕜) (k : Fin n) :
    subdiagPole (rqrHomogStep A U ρ α β).A' (rqrHomogStep A U ρ α β).U'.toMatrix k.castSucc =
      subdiagPole A U.toMatrix k.succ :=
  (rqrHomogStep_poles_castSucc hA hnd hreg ρ α β k).2.1

/-- Regularity preservation at `k.castSucc` for `rqrHomogStep`. -/
theorem rqrHomogStep_hasRegularSubdiag_castSucc
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    {U : DescendingCores (n + 1) 𝕜} (hnd : A 0 0 * U.s 0 ≠ A 1 0 * U.c 0)
    (hreg : ∀ k : Fin n, HasRegularSubdiag A U.toMatrix k.succ) (ρ α β : 𝕜) (k : Fin n) :
    HasRegularSubdiag (rqrHomogStep A U ρ α β).A' (rqrHomogStep A U ρ α β).U'.toMatrix k.castSucc :=
  (rqrHomogStep_poles_castSucc hA hnd hreg ρ α β k).2.2

private lemma chased_bottom_pole_props
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    {U : DescendingCores (n + 1) 𝕜} (hnd : A 0 0 * U.s 0 ≠ A 1 0 * U.c 0)
    (hreg : ∀ k : Fin n, HasRegularSubdiag A U.toMatrix k.succ) (ρ : 𝕜) :
    let s₁ := typeOneTop A U ρ
    let s₂ := chasePoleDown s₁.A' s₁.U'
    s₂.A'.IsUpperHessenberg ∧
      s₂.U'.s (Fin.last n) ≠ 0 ∧
      s₂.A' (Fin.last (n + 1)) (Fin.last n).castSucc = ρ * s₂.U'.s (Fin.last n) := by
  let s₁ := typeOneTop A U ρ
  let s₂ := chasePoleDown s₁.A' s₁.U'
  have hA₁ : s₁.A'.IsUpperHessenberg := typeOneTop_isUpperHessenberg hA U ρ
  have hreg₁ := typeOneTop_all_regular hnd hreg ρ
  have hA₂ : s₂.A'.IsUpperHessenberg := chasePoleDown_isUpperHessenberg hA₁ s₁.U' hreg₁
  have hproj : projPole s₂.A' s₂.U'.toMatrix (Fin.last n) = ↑ρ := by
    rw [chasePoleDown_projPole_last hA₁ s₁.U' hreg₁]
    exact typeOneTop_projPole_zero_of_indep hnd ρ
  obtain ⟨hU_sub, hsd⟩ := (projPole_eq_coe_iff ρ).mp hproj
  have hs_ne : s₂.U'.s (Fin.last n) ≠ 0 := by
    rwa [s₂.U'.toMatrix_subdiag] at hU_sub
  have hA_sub : s₂.A' (Fin.last (n + 1)) (Fin.last n).castSucc = ρ * s₂.U'.s (Fin.last n) := by
    have h1 := (subdiagPole_eq_iff hU_sub).mp hsd
    rwa [s₂.U'.toMatrix_subdiag] at h1
  exact ⟨hA₂, hs_ne, hA_sub⟩

private lemma isGenEigenvalue_of_chased_bottom_dep
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    {U : DescendingCores (n + 1) 𝕜} (hnd : A 0 0 * U.s 0 ≠ A 1 0 * U.c 0)
    (hreg : ∀ k : Fin n, HasRegularSubdiag A U.toMatrix k.succ) {ρ : 𝕜}
    (hdep :
      (chasePoleDown (typeOneTop A U ρ).A' (typeOneTop A U ρ).U').A'
          (Fin.last (n + 1)) (Fin.last n).castSucc *
        star ((chasePoleDown (typeOneTop A U ρ).A' (typeOneTop A U ρ).U').U'.c (Fin.last n)) =
      (chasePoleDown (typeOneTop A U ρ).A' (typeOneTop A U ρ).U').A'
          (Fin.last (n + 1)) (Fin.last (n + 1)) *
        (chasePoleDown (typeOneTop A U ρ).A' (typeOneTop A U ρ).U').U'.s (Fin.last n)) :
    IsGenEigenvalue A U.toMatrix ρ ∧
      (chasePoleDown (typeOneTop A U ρ).A' (typeOneTop A U ρ).U').A'
          (Fin.last (n + 1)) (Fin.last (n + 1)) =
        ρ * star ((chasePoleDown (typeOneTop A U ρ).A' (typeOneTop A U ρ).U').U'.c (Fin.last n)) :=
  by
  let s₁ := typeOneTop A U ρ
  let s₂ := chasePoleDown s₁.A' s₁.U'
  obtain ⟨hA₂, hs_ne, hA_sub⟩ := chased_bottom_pole_props hA hnd hreg ρ
  have hA_last :
      s₂.A' (Fin.last (n + 1)) (Fin.last (n + 1)) = ρ * star (s₂.U'.c (Fin.last n)) := by
    apply mul_right_cancel₀ hs_ne
    calc
      s₂.A' (Fin.last (n + 1)) (Fin.last (n + 1)) * s₂.U'.s (Fin.last n) =
          (ρ * s₂.U'.s (Fin.last n)) * star (s₂.U'.c (Fin.last n)) := by
        rw [← hA_sub, hdep]
      _ = (ρ * star (s₂.U'.c (Fin.last n))) * s₂.U'.s (Fin.last n) := by ring
  have hHP : IsHessenbergPencil s₂.A' s₂.U'.toMatrix :=
    isHessenbergPencil_iff.mpr ⟨hA₂, s₂.U'.isUpperHessenberg⟩
  have hM_hess : (evalPencil s₂.A' s₂.U'.toMatrix ρ).IsUpperHessenberg :=
    hHP.evalPencil_isUpperHessenberg ρ
  have hM_sub : evalPencil s₂.A' s₂.U'.toMatrix ρ (Fin.last (n + 1)) (Fin.last n).castSucc = 0 := by
    have h1 : (Fin.last (n + 1) : Fin (n + 2)) = (Fin.last n).succ := rfl
    rw [evalPencil_apply, hA_sub, h1, s₂.U'.toMatrix_subdiag, sub_self]
  have hM_last : evalPencil s₂.A' s₂.U'.toMatrix ρ (Fin.last (n + 1)) (Fin.last (n + 1)) = 0 := by
    rw [evalPencil_apply, hA_last, s₂.U'.toMatrix_apply_last_last, sub_self]
  have hrow : ∀ j : Fin (n + 2), evalPencil s₂.A' s₂.U'.toMatrix ρ (Fin.last (n + 1)) j = 0 :=
    Fin.lastCases hM_last (row_last_castSucc_eq_zero_of_isUpperHessenberg hM_hess hM_sub)
  have heig₂ : IsGenEigenvalue s₂.A' s₂.U'.toMatrix ρ :=
    (isGenEigenvalue_def _ _ _).mpr (Matrix.det_eq_zero_of_row_eq_zero (Fin.last (n + 1)) hrow)
  have heig₁ : IsGenEigenvalue s₁.A' s₁.U'.toMatrix ρ :=
    (chasePoleDown_isGenEigenvalue_iff s₁.A' s₁.U').mp heig₂
  exact ⟨(typeOneTop_areUnitarilyEquiv A U ρ).isGenEigenvalue_iff.mpr heig₁, hA_last⟩

private lemma rqrStep_bottom_pole_of_indep
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} {U : DescendingCores (n + 1) 𝕜} {ρ : 𝕜}
    (hbot :
      (chasePoleDown (typeOneTop A U ρ).A' (typeOneTop A U ρ).U').A'
          (Fin.last (n + 1)) (Fin.last n).castSucc *
        star ((chasePoleDown (typeOneTop A U ρ).A' (typeOneTop A U ρ).U').U'.c (Fin.last n)) ≠
      (chasePoleDown (typeOneTop A U ρ).A' (typeOneTop A U ρ).U').A'
          (Fin.last (n + 1)) (Fin.last (n + 1)) *
        (chasePoleDown (typeOneTop A U ρ).A' (typeOneTop A U ρ).U').U'.s (Fin.last n))
    (τ : 𝕜) :
    let res := rqrStep A U ρ τ
    res.U'.s (Fin.last n) ≠ 0 ∧
      HasRegularSubdiag res.A' res.U'.toMatrix (Fin.last n) ∧
      subdiagPole res.A' res.U'.toMatrix (Fin.last n) = τ ∧
      projPole res.A' res.U'.toMatrix (Fin.last n) = ↑τ := by
  dsimp only [rqrStep, rqrHomogStep]
  rw [← typeOneBottom_def]
  exact ⟨typeOneBottom_s_last_ne_zero_of_indep hbot τ,
    typeOneBottom_hasRegularSubdiag_last_of_indep hbot τ,
    typeOneBottom_subdiagPole_last_of_indep hbot τ,
    typeOneBottom_projPole_last_of_indep hbot τ⟩

/-- Input-only pole-queue evolution theorem for `rqrStep A U ρ τ`: assuming only that `A` is upper
Hessenberg, the top column pair is nondegenerate (`A 0 0 * U.s 0 ≠ A 1 0 * U.c 0`), all interior/
lower poles `k.succ` are regular, and the shift `ρ` is not already an exact generalized eigenvalue
of `(A, U.toMatrix)`, one step of RQR preserves `IsUnitaryHessenbergPencil` and subdiagonal
regularity at all positions, shifts every pole `k.succ ↦ k.castSucc`, and inserts a finite regular
bottom pole `τ` (`res.U'.s (Fin.last n) ≠ 0`). -/
theorem rqrStep_pole_evolution
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    {U : DescendingCores (n + 1) 𝕜} (hnd : A 0 0 * U.s 0 ≠ A 1 0 * U.c 0)
    (hreg : ∀ k : Fin n, HasRegularSubdiag A U.toMatrix k.succ)
    {ρ : 𝕜} (hρ : ¬ IsGenEigenvalue A U.toMatrix ρ) (τ : 𝕜) :
    let res := rqrStep A U ρ τ
    IsUnitaryHessenbergPencil res.A' res.U'.toMatrix ∧
      (∀ p : Fin (n + 1), HasRegularSubdiag res.A' res.U'.toMatrix p) ∧
      (∀ k : Fin n,
        projPole res.A' res.U'.toMatrix k.castSucc = projPole A U.toMatrix k.succ ∧
          subdiagPole res.A' res.U'.toMatrix k.castSucc = subdiagPole A U.toMatrix k.succ) ∧
      subdiagPole res.A' res.U'.toMatrix (Fin.last n) = τ ∧
      projPole res.A' res.U'.toMatrix (Fin.last n) = ↑τ ∧
      res.U'.s (Fin.last n) ≠ 0 := by
  have hbot :
      (chasePoleDown (typeOneTop A U ρ).A' (typeOneTop A U ρ).U').A'
          (Fin.last (n + 1)) (Fin.last n).castSucc *
        star ((chasePoleDown (typeOneTop A U ρ).A' (typeOneTop A U ρ).U').U'.c (Fin.last n)) ≠
      (chasePoleDown (typeOneTop A U ρ).A' (typeOneTop A U ρ).U').A'
          (Fin.last (n + 1)) (Fin.last (n + 1)) *
        (chasePoleDown (typeOneTop A U ρ).A' (typeOneTop A U ρ).U').U'.s (Fin.last n) :=
    fun hdep ↦ hρ (isGenEigenvalue_of_chased_bottom_dep hA hnd hreg hdep).1
  obtain ⟨hs_last, hreg_last, hsd_last, hpr_last⟩ := rqrStep_bottom_pole_of_indep hbot τ
  refine ⟨rqrHomogStep_isUnitaryHessenbergPencil hA hnd hreg ρ τ 1,
    fun p ↦ Fin.lastCases hreg_last
      (fun k ↦ rqrHomogStep_hasRegularSubdiag_castSucc hA hnd hreg ρ τ 1 k) p,
    fun k ↦ ⟨rqrHomogStep_projPole_castSucc hA hnd hreg ρ τ 1 k,
      rqrHomogStep_subdiagPole_castSucc hA hnd hreg ρ τ 1 k⟩,
    hsd_last, hpr_last, hs_last⟩

/-- Exact-shift deflation dichotomy for `rqrStep A U ρ τ` (`τ ≠ ρ`): under only `hA`, `hnd`, and
`hreg` on the input pencil `(A, U.toMatrix)`, either `rqrStep A U ρ τ` inserts a regular finite
bottom pole `τ` with all conclusions of `rqrStep_pole_evolution`, or the shift `ρ` is an exact
generalized eigenvalue of `(A, U.toMatrix)` and `rqrStep A U ρ τ` deflates the bottom subdiagonal
completely (`A'_{n+1,n} = 0`, `U'_{n+1,n} = 0`, and `rayleighShift A' U' = ρ`). -/
theorem rqrStep_dichotomy
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    {U : DescendingCores (n + 1) 𝕜} (hnd : A 0 0 * U.s 0 ≠ A 1 0 * U.c 0)
    (hreg : ∀ k : Fin n, HasRegularSubdiag A U.toMatrix k.succ)
    {ρ τ : 𝕜} (hτρ : τ ≠ ρ) :
    let res := rqrStep A U ρ τ
    (res.U'.s (Fin.last n) ≠ 0 ∧
      IsUnitaryHessenbergPencil res.A' res.U'.toMatrix ∧
      (∀ p : Fin (n + 1), HasRegularSubdiag res.A' res.U'.toMatrix p) ∧
      (∀ k : Fin n,
        projPole res.A' res.U'.toMatrix k.castSucc = projPole A U.toMatrix k.succ ∧
          subdiagPole res.A' res.U'.toMatrix k.castSucc = subdiagPole A U.toMatrix k.succ) ∧
      subdiagPole res.A' res.U'.toMatrix (Fin.last n) = τ ∧
      projPole res.A' res.U'.toMatrix (Fin.last n) = ↑τ) ∨
    (IsGenEigenvalue A U.toMatrix ρ ∧
      IsUnitaryHessenbergPencil res.A' res.U'.toMatrix ∧
      (∀ k : Fin n,
        projPole res.A' res.U'.toMatrix k.castSucc = projPole A U.toMatrix k.succ ∧
          subdiagPole res.A' res.U'.toMatrix k.castSucc = subdiagPole A U.toMatrix k.succ ∧
          HasRegularSubdiag res.A' res.U'.toMatrix k.castSucc) ∧
      res.A' (Fin.last (n + 1)) (Fin.last n).castSucc = 0 ∧
      res.U'.toMatrix (Fin.last (n + 1)) (Fin.last n).castSucc = 0 ∧
      rayleighShift res.A' res.U'.toMatrix = ρ) := by
  let s₁ := typeOneTop A U ρ
  let s₂ := chasePoleDown s₁.A' s₁.U'
  by_cases hdep :
      s₂.A' (Fin.last (n + 1)) (Fin.last n).castSucc * star (s₂.U'.c (Fin.last n)) =
        s₂.A' (Fin.last (n + 1)) (Fin.last (n + 1)) * s₂.U'.s (Fin.last n)
  · right
    obtain ⟨heig, hA_last⟩ := isGenEigenvalue_of_chased_bottom_dep hA hnd hreg hdep
    obtain ⟨_, hs₂_ne, hA_sub⟩ := chased_bottom_pole_props hA hnd hreg ρ
    have hUHP : IsUnitaryHessenbergPencil (rqrStep A U ρ τ).A' (rqrStep A U ρ τ).U'.toMatrix :=
      rqrHomogStep_isUnitaryHessenbergPencil hA hnd hreg ρ τ 1
    have hprod := hypotNorm_mul_typeOneBottomHomog_s_last s₂.A' s₂.U' τ 1
    dsimp only at hprod
    have hrhs0 : (1 : 𝕜) * (s₂.A' (Fin.last (n + 1)) (Fin.last (n + 1)) * s₂.U'.s (Fin.last n) -
        s₂.A' (Fin.last (n + 1)) (Fin.last n).castSucc * star (s₂.U'.c (Fin.last n))) = 0 := by
      rw [one_mul, hdep, sub_self]
    rw [hrhs0] at hprod
    have hy0_ne : 1 * s₂.A' (Fin.last (n + 1)) (Fin.last n).castSucc -
        τ * s₂.U'.s (Fin.last n) ≠ 0 := by
      rw [one_mul, hA_sub, show ρ * s₂.U'.s (Fin.last n) - τ * s₂.U'.s (Fin.last n) =
        (ρ - τ) * s₂.U'.s (Fin.last n) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr hτρ.symm) hs₂_ne
    have hnorm_ne : (hypotNorm
        (1 * s₂.A' (Fin.last (n + 1)) (Fin.last n).castSucc - τ * s₂.U'.s (Fin.last n))
        (1 * s₂.A' (Fin.last (n + 1)) (Fin.last (n + 1)) - τ * star (s₂.U'.c (Fin.last n))) :
        𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr (hypotNorm_pos_of_ne (fun h ↦ hy0_ne h.1)).ne'
    have hs_res0 : (rqrStep A U ρ τ).U'.s (Fin.last n) = 0 :=
      (mul_eq_zero.mp hprod).resolve_left hnorm_ne
    have h1 : (Fin.last (n + 1) : Fin (n + 2)) = (Fin.last n).succ := rfl
    have hU_defl :
        (rqrStep A U ρ τ).U'.toMatrix (Fin.last (n + 1)) (Fin.last n).castSucc = 0 := by
      rw [h1, (rqrStep A U ρ τ).U'.toMatrix_subdiag, hs_res0]
    have hA_defl :
        (rqrStep A U ρ τ).A' (Fin.last (n + 1)) (Fin.last n).castSucc = 0 := by
      have hhp := (hasHomogPole_iff.mp (rqrStep_hasHomogPole_last A U ρ τ))
      rw [one_mul, ← h1, hU_defl, mul_zero] at hhp
      exact hhp
    have hray : rayleighShift (rqrStep A U ρ τ).A' (rqrStep A U ρ τ).U'.toMatrix = ρ := by
      have hU_last_ne :
          (rqrStep A U ρ τ).U'.toMatrix (Fin.last (n + 1)) (Fin.last (n + 1)) ≠ 0 :=
        left_ne_zero_of_mul_eq_one (hUHP.deflate_last_submatrix hU_defl).1
      rw [rayleighShift_def, div_eq_iff hU_last_ne]
      let s₃ := typeOneBottomHomog s₂.A' s₂.U' τ 1
      change s₃.A' (Fin.last (n + 1)) (Fin.last (n + 1)) =
        ρ * s₃.U'.toMatrix (Fin.last (n + 1)) (Fin.last (n + 1))
      rw [typeOneBottomHomog_A', typeOneBottomHomog_U'_toMatrix, h1,
        (isCoreAt_coreMatrix (Fin.last n) s₃.cZ s₃.sZ).apply_mul_succ,
        (isCoreAt_coreMatrix (Fin.last n) s₃.cZ s₃.sZ).apply_mul_succ,
        ← h1, hA_sub, hA_last, h1, s₂.U'.toMatrix_subdiag, ← h1, s₂.U'.toMatrix_apply_last_last]
      ring
    exact ⟨heig, hUHP, fun k ↦ rqrHomogStep_poles_castSucc hA hnd hreg ρ τ 1 k,
      hA_defl, hU_defl, hray⟩
  · left
    obtain ⟨hs_last, hreg_last, hsd_last, hpr_last⟩ := rqrStep_bottom_pole_of_indep hdep τ
    exact ⟨hs_last, rqrHomogStep_isUnitaryHessenbergPencil hA hnd hreg ρ τ 1,
      fun p ↦ Fin.lastCases hreg_last
        (fun k ↦ rqrHomogStep_hasRegularSubdiag_castSucc hA hnd hreg ρ τ 1 k) p,
      fun k ↦ ⟨rqrHomogStep_projPole_castSucc hA hnd hreg ρ τ 1 k,
        rqrHomogStep_subdiagPole_castSucc hA hnd hreg ρ τ 1 k⟩,
      hsd_last, hpr_last⟩

end PoleEvolutionAndDichotomy

/-! ### 3. Comparison of QR/QZ and RQR -/

section QRComparison

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- QZ/QR infinite-pole theorem for `rqzInfStep`: if all remaining sine parameters `U.s k.succ`
vanish (for example when `(A, U.toMatrix)` is Hessenberg-triangular), then `rqzInfStep A U ρ`
restores vanishing of all sine parameters of `U'`, so `U'.toMatrix` is upper triangular and
diagonal, `(A', U'.toMatrix)` is Hessenberg-triangular, and every projective pole is `⊤`. -/
theorem rqzInfStep_hessenbergTriangular_and_isDiag
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    {U : DescendingCores (n + 1) 𝕜} (hnd : A 0 0 * U.s 0 ≠ A 1 0 * U.c 0)
    (hreg : ∀ k : Fin n, HasRegularSubdiag A U.toMatrix k.succ)
    (hs : ∀ k : Fin n, U.s k.succ = 0) (ρ : 𝕜) :
    let res := rqzInfStep A U ρ
    (∀ p : Fin (n + 1), res.U'.s p = 0) ∧
      res.U'.toMatrix.IsUpperTriangular ∧
      res.U'.toMatrix.IsDiag ∧
      IsHessenbergTriangularPencil res.A' res.U'.toMatrix ∧
      (∀ p : Fin (n + 1), projPole res.A' res.U'.toMatrix p = ⊤) := by
  have hs_all : ∀ p : Fin (n + 1), (rqzInfStep A U ρ).U'.s p = 0 := by
    intro p
    refine Fin.lastCases (rqzInfStep_U'_s_last A U ρ) (fun k ↦ ?_) p
    have hp_top : projPole A U.toMatrix k.succ = ⊤ := by
      rw [projPole_eq_top_iff, U.toMatrix_subdiag]
      exact hs k
    have hp_cs : projPole (rqzInfStep A U ρ).A' (rqzInfStep A U ρ).U'.toMatrix k.castSucc = ⊤ := by
      rw [rqzInfStep_def, rqrHomogStep_projPole_castSucc hA hnd hreg ρ 1 0 k, hp_top]
    rwa [projPole_eq_top_iff, (rqzInfStep A U ρ).U'.toMatrix_subdiag] at hp_cs
  have htri : (rqzInfStep A U ρ).U'.toMatrix.IsUpperTriangular :=
    (rqzInfStep A U ρ).U'.isUpperTriangular_toMatrix_iff.mpr hs_all
  have hdiag : (rqzInfStep A U ρ).U'.toMatrix.IsDiag :=
    DescendingCores.isDiag_toMatrix_of_s_eq_zero hs_all
  have hHT : IsHessenbergTriangularPencil (rqzInfStep A U ρ).A' (rqzInfStep A U ρ).U'.toMatrix :=
    isHessenbergTriangularPencil_iff.mpr
      ⟨rqrHomogStep_isUpperHessenberg hA hnd hreg ρ 1 0, htri⟩
  exact ⟨hs_all, htri, hdiag, hHT, hHT.projPole_eq_top⟩

private lemma descendingCores_one_c_zero : (DescendingCores.one (n + 1) 𝕜).c 0 = 1 := by
  rw [← (DescendingCores.one (n + 1) 𝕜).toMatrix_apply_zero_zero, DescendingCores.one_toMatrix,
    Matrix.one_apply_eq]

private lemma descendingCores_one_s_eq_zero (p : Fin (n + 1)) :
    (DescendingCores.one (n + 1) 𝕜).s p = 0 := by
  rw [← (DescendingCores.one (n + 1) 𝕜).toMatrix_subdiag p, DescendingCores.one_toMatrix,
    Matrix.one_apply_ne Fin.castSucc_lt_succ.ne']

/-- Starting from `U = DescendingCores.one (n + 1) 𝕜` on an upper Hessenberg matrix `A` with
`A 1 0 ≠ 0` and regular interior subdiagonals, one step of infinite-pole RQZ (`rqzInfStep`) keeps
`res.U'.toMatrix` unitary and diagonal, its left-normalized matrix `(res.U'.toMatrix)ᴴ * res.A'` is
upper Hessenberg and equals the pure unitary similarity `res.Zᴴ * A * res.Z` (restoring `U = 1`),
and `res.Z *ᵥ Pi.single 0 1` satisfies Francis's implicit-Q QR proportionality with
`evalPencil A 1 ρ *ᵥ Pi.single 0 1`. -/
theorem rqzInfStep_one_reduces_to_qr
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (hA10 : A 1 0 ≠ 0) (hreg : ∀ k : Fin n, HasRegularSubdiag A 1 k.succ) (ρ : 𝕜) :
    let res := rqzInfStep A (DescendingCores.one (n + 1) 𝕜) ρ
    res.U'.toMatrix ∈ Matrix.unitaryGroup (Fin (n + 2)) 𝕜 ∧
      res.U'.toMatrix.IsDiag ∧
      res.Z ∈ Matrix.unitaryGroup (Fin (n + 2)) 𝕜 ∧
      ((res.U'.toMatrix)ᴴ * res.A').IsUpperHessenberg ∧
      (res.U'.toMatrix)ᴴ * res.A' = res.Zᴴ * A * res.Z ∧
      AreUnitarilyEquiv A 1 ((res.U'.toMatrix)ᴴ * res.A') 1 ∧
      evalPencil A 1 ρ *ᵥ Pi.single 0 1 =
        ((hypotNorm (A 0 0 - ρ) (A 1 0) : 𝕜) * star (res.U'.c 0)) •
          (res.Z *ᵥ Pi.single 0 1) := by
  let U₀ := DescendingCores.one (n + 1) 𝕜
  let res := rqzInfStep A U₀ ρ
  have hc0 : U₀.c 0 = 1 := descendingCores_one_c_zero
  have hs0 : U₀.s 0 = 0 := descendingCores_one_s_eq_zero 0
  have hnd : A 0 0 * U₀.s 0 ≠ A 1 0 * U₀.c 0 := by
    rw [hs0, hc0, mul_zero, mul_one]
    exact hA10.symm
  have hreg' : ∀ k : Fin n, HasRegularSubdiag A U₀.toMatrix k.succ := by
    intro k
    rw [DescendingCores.one_toMatrix]
    exact hreg k
  obtain ⟨hs_res, _, hdiag, hHT, _⟩ :=
    rqzInfStep_hessenbergTriangular_and_isDiag hA hnd hreg'
      (fun k ↦ descendingCores_one_s_eq_zero k.succ) ρ
  obtain ⟨hQ, hZ⟩ := rqzInfStep_Q_Z_mem_unitaryGroup A U₀ ρ
  obtain ⟨hA_eq, hU_eq⟩ := rqzInfStep_A'_and_U'_toMatrix A U₀ ρ
  rw [DescendingCores.one_toMatrix, Matrix.mul_one] at hU_eq
  have hQQ : res.Q * res.Qᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using hQ.2
  have hQU : res.Q * res.U'.toMatrix = res.Z := by
    change (rqzInfStep A U₀ ρ).Q * (rqzInfStep A U₀ ρ).U'.toMatrix = (rqzInfStep A U₀ ρ).Z
    rw [hU_eq, ← Matrix.mul_assoc, hQQ, Matrix.one_mul]
  have hsim : (res.U'.toMatrix)ᴴ * res.A' = res.Zᴴ * A * res.Z := by
    change (res.U'.toMatrix)ᴴ * (rqzInfStep A U₀ ρ).A' = res.Zᴴ * A * res.Z
    rw [hA_eq]
    calc
      (res.U'.toMatrix)ᴴ * (res.Qᴴ * A * res.Z) =
          (res.Q * res.U'.toMatrix)ᴴ * A * res.Z := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = res.Zᴴ * A * res.Z := by rw [hQU]
  have hnorm_hess : ((res.U'.toMatrix)ᴴ * res.A').IsUpperHessenberg :=
    IsUpperHessenberg.mul_left_of_isDiag hdiag.conjTranspose
      (isHessenbergTriangularPencil_iff.mp hHT).1
  have heq_one : AreUnitarilyEquiv A 1 ((res.U'.toMatrix)ᴴ * res.A') 1 := by
    rw [hsim]
    exact areUnitarilyEquiv_conj_one_right A hZ
  have hU_e0 : res.U'.toMatrix *ᵥ Pi.single 0 1 = res.U'.c 0 • Pi.single 0 1 := by
    ext i
    have hm : (res.U'.toMatrix *ᵥ Pi.single 0 1) i = res.U'.toMatrix i 0 := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hm]
    by_cases hi : i = 0
    · subst hi
      simp [res.U'.toMatrix_apply_zero_zero]
    · rw [hdiag hi]
      simp [hi]
  have hZ_e0 : res.Z *ᵥ Pi.single 0 1 = res.U'.c 0 • (res.Q *ᵥ Pi.single 0 1) := by
    rw [← hQU, ← Matrix.mulVec_mulVec, hU_e0, Matrix.mulVec_smul]
  have hc0_unit : star (res.U'.c 0) * res.U'.c 0 = 1 := by
    have hu := res.U'.unitary 0
    rw [hs_res 0, zero_mul, add_zero, mul_comm] at hu
    exact hu
  have hQ_from_Z : res.Q *ᵥ Pi.single 0 1 = star (res.U'.c 0) • (res.Z *ᵥ Pi.single 0 1) := by
    rw [hZ_e0, smul_smul, hc0_unit, one_smul]
  have hfrancis :
      evalPencil A 1 ρ *ᵥ Pi.single 0 1 =
        ((hypotNorm (A 0 0 - ρ) (A 1 0) : 𝕜) * star (res.U'.c 0)) •
          (res.Z *ᵥ Pi.single 0 1) := by
    have hf := evalPencil_mulVec_single_zero_eq_smul_rqrHomogStep_Q hA U₀ ρ 1 0
    rw [DescendingCores.one_toMatrix, hc0, hs0, mul_one, mul_zero, sub_zero, ← rqzInfStep_def] at hf
    change evalPencil A 1 ρ *ᵥ Pi.single 0 1 =
      (hypotNorm (A 0 0 - ρ) (A 1 0) : 𝕜) • (res.Q *ᵥ Pi.single 0 1) at hf
    rw [hf, hQ_from_Z, smul_smul]
  exact ⟨res.U'.mem_unitaryGroup, hdiag, hZ, hnorm_hess, hsim, heq_one, hfrancis⟩

/-- Strict departure of RQR from QR/QZ: starting from `U = DescendingCores.one (n + 1) 𝕜` on any
unreduced upper Hessenberg matrix `A` (`∀ p, A p.succ p.castSucc ≠ 0`) with any shift `ρ` that is
not already an exact eigenvalue of `A` and any finite bottom pole `τ`, one step of `rqrStep` makes
`res.U'.s (Fin.last n) ≠ 0`, so `res.U'.toMatrix` is neither upper triangular, nor diagonal, nor
`1`, while keeping earlier projective poles at `⊤` and placing `↑τ` at the bottom. -/
theorem rqrStep_one_strictly_departs_from_qr
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (hsub : ∀ p : Fin (n + 1), A p.succ p.castSucc ≠ 0)
    {ρ : 𝕜} (hρ : ¬ Module.End.HasEigenvalue (Matrix.toLin' A) ρ) (τ : 𝕜) :
    let res := rqrStep A (DescendingCores.one (n + 1) 𝕜) ρ τ
    res.U'.s (Fin.last n) ≠ 0 ∧
      ¬ res.U'.toMatrix.IsUpperTriangular ∧
      ¬ res.U'.toMatrix.IsDiag ∧
      res.U'.toMatrix ≠ 1 ∧
      (∀ k : Fin n, projPole res.A' res.U'.toMatrix k.castSucc = ⊤) ∧
      projPole res.A' res.U'.toMatrix (Fin.last n) = ↑τ := by
  let U₀ := DescendingCores.one (n + 1) 𝕜
  have hnd : A 0 0 * U₀.s 0 ≠ A 1 0 * U₀.c 0 := by
    rw [descendingCores_one_s_eq_zero 0, descendingCores_one_c_zero, mul_zero, mul_one]
    exact (hsub 0).symm
  have hreg : ∀ k : Fin n, HasRegularSubdiag A U₀.toMatrix k.succ :=
    fun k ↦ hasRegularSubdiag_iff.mpr (Or.inl (hsub k.succ))
  have hρ_gen : ¬ IsGenEigenvalue A U₀.toMatrix ρ := by
    rw [DescendingCores.one_toMatrix, isGenEigenvalue_one_iff_hasEigenvalue]
    exact hρ
  obtain ⟨_, _, hpoles, _, hpr_last, hs_last⟩ := rqrStep_pole_evolution hA hnd hreg hρ_gen τ
  have hnot_tri : ¬ (rqrStep A U₀ ρ τ).U'.toMatrix.IsUpperTriangular := fun hT ↦
    hs_last (((rqrStep A U₀ ρ τ).U'.isUpperTriangular_toMatrix_iff.mp hT) (Fin.last n))
  have hnot_diag : ¬ (rqrStep A U₀ ρ τ).U'.toMatrix.IsDiag := fun hD ↦ by
    have h0 : (rqrStep A U₀ ρ τ).U'.toMatrix (Fin.last n).succ (Fin.last n).castSucc = 0 :=
      hD Fin.castSucc_lt_succ.ne'
    rw [(rqrStep A U₀ ρ τ).U'.toMatrix_subdiag] at h0
    exact hs_last h0
  have hne_one : (rqrStep A U₀ ρ τ).U'.toMatrix ≠ 1 := fun h1 ↦
    hnot_diag (h1.symm ▸ Matrix.isDiag_one)
  refine ⟨hs_last, hnot_tri, hnot_diag, hne_one, fun k ↦ ?_, hpr_last⟩
  rw [(hpoles k).1, DescendingCores.one_toMatrix, projPole_one_right]

end QRComparison

/-! ### 4. Upper Hessenberg Benchmarks on `watkinsTestMatrix` -/

section WatkinsBenchmarks

/-- General-dimension benchmark instantiation on `watkinsTestMatrix (n + 2) ℂ` and
`DescendingCores.one (n + 1) ℂ`:
1. `rqrWilkinsonStep` preserves unitary Hessenberg pencil structure, shifts all interior poles
   (keeping them at `⊤`), and conserves all standard eigenvalues of `watkinsTestMatrix (n + 2) ℂ`;
2. `insertTopPoles` inserts any `m ≤ n + 1` shifts `ρ : Fin m → ℂ` as the first `m` finite regular
   poles while keeping the remaining `n + 1 - m` poles at `⊤`. -/
theorem rqr_and_insertTopPoles_watkinsTestMatrix (n : ℕ) (m : ℕ) (hm : m ≤ n + 1)
    (ρ : Fin m → ℂ) :
    let A := watkinsTestMatrix (n + 2) ℂ
    let U := DescendingCores.one (n + 1) ℂ
    let stepRes := rqrWilkinsonStep A U
    let multiRes := insertTopPoles A U m hm ρ
    IsUnitaryHessenbergPencil stepRes.A' stepRes.U'.toMatrix ∧
      (∀ μ : ℂ,
        IsGenEigenvalue stepRes.A' stepRes.U'.toMatrix μ ↔
          Module.End.HasEigenvalue (Matrix.toLin' A) μ) ∧
      (∀ k : Fin n, projPole stepRes.A' stepRes.U'.toMatrix k.castSucc = ⊤) ∧
      IsUnitaryHessenbergPencil multiRes.A' multiRes.U'.toMatrix ∧
      (∀ i : Fin m, projPole multiRes.A' multiRes.U'.toMatrix ⟨(i : ℕ), by omega⟩ = ↑(ρ i)) ∧
      (∀ p : Fin (n + 1), m ≤ (p : ℕ) → projPole multiRes.A' multiRes.U'.toMatrix p = ⊤) := by
  intro A U stepRes multiRes
  have hA : A.IsUpperHessenberg := isUpperHessenberg_watkinsTestMatrix (n + 2) ℂ
  have hsub : ∀ p : Fin (n + 1), A p.succ p.castSucc ≠ 0 := fun p ↦ by
    dsimp only [A]
    rw [watkinsTestMatrix_subdiag]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hnd : A 0 0 * U.s 0 ≠ A 1 0 * U.c 0 := by
    rw [descendingCores_one_s_eq_zero 0, descendingCores_one_c_zero, mul_zero, mul_one]
    exact (hsub 0).symm
  have hreg : ∀ k : Fin n, HasRegularSubdiag A U.toMatrix k.succ :=
    fun k ↦ hasRegularSubdiag_iff.mpr (Or.inl (hsub k.succ))
  obtain ⟨_, hUHP_m, _, hlt_m, hge_m⟩ := insertTopPoles_one_spec hA hsub m hm ρ
  have heig : ∀ μ : ℂ,
      IsGenEigenvalue stepRes.A' stepRes.U'.toMatrix μ ↔
        Module.End.HasEigenvalue (Matrix.toLin' A) μ := by
    intro μ
    have heq := rqrWilkinsonStep_areUnitarilyEquiv A U
    rw [DescendingCores.one_toMatrix] at heq
    exact heq.hasEigenvalue_iff_of_one_right
  refine ⟨rqrHomogStep_isUnitaryHessenbergPencil hA hnd hreg _ _ 1, heig, fun k ↦ ?_,
    hUHP_m, fun i ↦ (hlt_m i).1, hge_m⟩
  dsimp only [stepRes]
  rw [rqrWilkinsonStep_def, rqrStep_def, rqrHomogStep_projPole_castSucc hA hnd hreg,
    DescendingCores.one_toMatrix, projPole_one_right]

/-- Exact determinant `(evalPencil (watkinsTestMatrix 3 ℂ) 1 (rayleighShift ...)).det = 160`,
certifying that the initial Rayleigh-quotient shift `6` is not an eigenvalue of
`watkinsTestMatrix 3 ℂ`. -/
theorem det_evalPencil_watkinsTestMatrix_three_rayleighShift :
    (evalPencil (watkinsTestMatrix 3 ℂ) 1
      (rayleighShift (watkinsTestMatrix 3 ℂ) 1)).det = 160 := by
  have hray : rayleighShift (watkinsTestMatrix 3 ℂ) 1 = 6 := by
    rw [rayleighShift_def]
    have hlast : (Fin.last 2 : Fin 3) = 2 := rfl
    rw [hlast]
    norm_num [watkinsTestMatrix_apply]
  rw [hray, Matrix.det_fin_three]
  norm_num [evalPencil_apply, watkinsTestMatrix_apply, Matrix.one_apply, Fin.ext_iff]

/-- Concrete benchmark and QR-departure theorem on `watkinsTestMatrix 3 ℂ` and
`DescendingCores.one 2 ℂ`: `(evalPencil A 1 (rayleighShift A 1)).det = 160`, so the Rayleigh shift
is not an eigenvalue of `A`, and `rqrRayleighStep A U` unconditionally produces a regular unitary
Hessenberg pencil with `projPole 0 = ⊤`, finite bottom pole `projPole 1 ≠ ⊤`, strictly
non-triangular and non-diagonal `res.U'.toMatrix`, and exact conservation of all eigenvalues of
`watkinsTestMatrix 3 ℂ`. -/
theorem rqrRayleighStep_watkinsTestMatrix_three :
    let A := watkinsTestMatrix 3 ℂ
    let U := DescendingCores.one 2 ℂ
    let res := rqrRayleighStep A U
    (evalPencil A 1 (rayleighShift A 1)).det = 160 ∧
      ¬ Module.End.HasEigenvalue (Matrix.toLin' A) (rayleighShift A 1) ∧
      IsUnitaryHessenbergPencil res.A' res.U'.toMatrix ∧
      (∀ p : Fin 2, HasRegularSubdiag res.A' res.U'.toMatrix p) ∧
      projPole res.A' res.U'.toMatrix 0 = ⊤ ∧
      projPole res.A' res.U'.toMatrix 1 ≠ ⊤ ∧
      ¬ res.U'.toMatrix.IsUpperTriangular ∧
      ¬ res.U'.toMatrix.IsDiag ∧
      (∀ μ : ℂ,
        IsGenEigenvalue res.A' res.U'.toMatrix μ ↔
          Module.End.HasEigenvalue (Matrix.toLin' A) μ) := by
  let A := watkinsTestMatrix 3 ℂ
  let U := DescendingCores.one 2 ℂ
  have hdet : (evalPencil A 1 (rayleighShift A 1)).det = 160 :=
    det_evalPencil_watkinsTestMatrix_three_rayleighShift
  have hnot_eig : ¬ Module.End.HasEigenvalue (Matrix.toLin' A) (rayleighShift A 1) := by
    rw [← isGenEigenvalue_one_iff_hasEigenvalue, isGenEigenvalue_def, hdet]
    norm_num
  have hA : A.IsUpperHessenberg := isUpperHessenberg_watkinsTestMatrix 3 ℂ
  have hsub : ∀ p : Fin 2, A p.succ p.castSucc ≠ 0 := fun p ↦ by
    dsimp only [A]
    rw [watkinsTestMatrix_subdiag]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hnd : A 0 0 * U.s 0 ≠ A 1 0 * U.c 0 := by
    rw [descendingCores_one_s_eq_zero 0, descendingCores_one_c_zero, mul_zero, mul_one]
    exact (hsub 0).symm
  have hreg : ∀ k : Fin 1, HasRegularSubdiag A U.toMatrix k.succ :=
    fun k ↦ hasRegularSubdiag_iff.mpr (Or.inl (hsub k.succ))
  have hρ_gen : ¬ IsGenEigenvalue A U.toMatrix (rayleighShift A U.toMatrix) := by
    rw [DescendingCores.one_toMatrix, isGenEigenvalue_one_iff_hasEigenvalue]
    exact hnot_eig
  let ρ := rayleighShift A U.toMatrix
  let s₂ := chasePoleDown (typeOneTop A U ρ).A' (typeOneTop A U ρ).U'
  let τ := rayleighPole s₂.A' s₂.U'.toMatrix
  obtain ⟨hUHP, hreg_res, _, _, hpr_last, _⟩ :=
    rqrStep_pole_evolution hA hnd hreg hρ_gen τ
  have hρ_eq : ρ = rayleighShift A 1 := by
    dsimp only [ρ]
    rw [DescendingCores.one_toMatrix]
  obtain ⟨_, hnot_tri, hnot_diag, _, hpoles, _⟩ :=
    rqrStep_one_strictly_departs_from_qr hA hsub (hρ_eq ▸ hnot_eig) τ
  have hp0 : projPole (rqrRayleighStep A U).A' (rqrRayleighStep A U).U'.toMatrix 0 = ⊤ :=
    hpoles 0
  have hp1 : projPole (rqrRayleighStep A U).A' (rqrRayleighStep A U).U'.toMatrix 1 ≠ ⊤ := by
    have h1 : (1 : Fin 2) = Fin.last 1 := rfl
    rw [h1, rqrRayleighStep_def, hpr_last]
    exact WithTop.coe_ne_top
  refine ⟨hdet, hnot_eig, hUHP, hreg_res, hp0, hp1, hnot_tri, hnot_diag, fun μ ↦ ?_⟩
  exact rqrStep_one_hasEigenvalue_iff A ρ τ

end WatkinsBenchmarks

end Papers.arxiv_2411_17671
