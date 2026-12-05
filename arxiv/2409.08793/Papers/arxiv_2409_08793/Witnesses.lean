module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toby van Gastelen, Wouter Edeling, Benjamin
   Sanderse, "Modeling Advection-Dominated Flows with Space-Local Reduced-Order Models",
   arXiv:2409.08793, https://arxiv.org/abs/2409.08793. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08793.FOM
public import Papers.arxiv_2409_08793.GPOD
public import Papers.arxiv_2409_08793.LPOD
public import Papers.arxiv_2409_08793.LOPODKernel
public import Papers.arxiv_2409_08793.LOPODMatrix
public import Papers.arxiv_2409_08793.ROM
public import Papers.arxiv_2409_08793.SparsityAndError

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-!
# Concrete Non-Vacuity and Intended-Domain Witnesses

Concrete intended-domain witnesses verifying joint satisfiability and non-degeneracy across `FOM`,
`GPOD`, `LPOD`, `LOPODKernel`, `LOPODMatrix`, `ROM`, and `SparsityAndError` of Toby van Gastelen,
Wouter Edeling, and Benjamin Sanderse, *Modeling Advection-Dominated Flows with Space-Local
Reduced-Order Models* (`arXiv:2409.08793`), under standard Lean axioms:

1. **Strict-subspace overlapping LO-POD Galerkin ROM (`I = 3, m = 2, q = 1` on `ZMod 6`)**:
   Orthonormal local mode `witnessLocalBasis` in `ℝ⁴`, overlapping lift `witnessLOPODLift`
   (`r = 3 < 6`), non-identity Gram matrix with overlap `1 / 2`, full column rank and Gram
   invertibility, rank-3 projector (`P * P = P`, `P ≠ 0`, `P ≠ 1`), oscillatory ROM trajectory
   `witnessLOPODTrajectory` for `centralDiffMatrix (3 * 2) 1` conserving positive energy `1 / 2`,
   its identification with the closed-form matrix-exponential ROM solution `romExpSol` via global
   IVP uniqueness and closed-form energy conservation for arbitrary initial conditions, a
   non-stationary Crank–Nicolson discrete step preserving ROM energy, and a concrete nonzero
   purely imaginary complex eigenpair (`μ = (√3 / 4) i ≠ 0`) of `projectedFOMOperator`.
2. **Non-overlapping orthonormal L-POD and G-POD Galerkin ROM (`I = 2, J = 2, q = 1` on `ZMod 4`)**:
   Orthonormal Kronecker basis `witnessLPODBasis` (`r = 2 < 4`), $L^2([0, 4])$ orthogonality and
   Eckart–Young attainment, strict subspace projector (`P ≠ 0`, `P ≠ 1`), an oscillatory
   `IsROMSolution` conserving positive energy `1 / 2`, and its closed-form matrix-exponential
   `romExpSol` identification and energy conservation across arbitrary initial conditions.
3. **1D LO-POD sine-squared kernel partition of unity and post-processing (`I = 3, L = 2π`)**:
   Nonnegativity, exact partition of unity, strict interior two-subdomain overlap at `x = π / 3`,
   and exact midpoint and $L^2$ box-basis coefficient recovery for a non-constant grid state.

## Main declarations

* `Papers.arxiv_2409_08793.witnessLocalBasis`, `Papers.arxiv_2409_08793.witnessLOPODLift`,
  `Papers.arxiv_2409_08793.romGramMatrix_witnessLOPODLift_ne_one`,
  `Papers.arxiv_2409_08793.witnessLOPODLift_mulVec_injective`,
  `Papers.arxiv_2409_08793.isROMSolution_witnessLOPODTrajectory`,
  `Papers.arxiv_2409_08793.romEnergy_witnessLOPODTrajectory_conserved`,
  `Papers.arxiv_2409_08793.witnessLOPODTrajectory_eq_romExpSol`,
  `Papers.arxiv_2409_08793.isROMSolution_witnessLOPOD_romExpSol`,
  `Papers.arxiv_2409_08793.romEnergy_witnessLOPOD_romExpSol_conserved`,
  `Papers.arxiv_2409_08793.isCrankNicolsonROMStep_witnessLOPOD`,
  `Papers.arxiv_2409_08793.witnessLOPODProjectedEigenvector`,
  `Papers.arxiv_2409_08793.witnessLOPODProjectedEigenpair`,
  `Papers.arxiv_2409_08793.witnessLOPODProjectedEigenvalue_ne_zero`.
* `Papers.arxiv_2409_08793.witnessLPODBasis`,
  `Papers.arxiv_2409_08793.witnessLPODBasis_orthonormal`,
  `Papers.arxiv_2409_08793.isROMSolution_witnessLPODTrajectory`,
  `Papers.arxiv_2409_08793.romEnergy_witnessLPODTrajectory_conserved`,
  `Papers.arxiv_2409_08793.witnessLPODTrajectory_eq_romExpSol`,
  `Papers.arxiv_2409_08793.isROMSolution_witnessLPOD_romExpSol`,
  `Papers.arxiv_2409_08793.romEnergy_witnessLPOD_romExpSol_conserved`.
* `Papers.arxiv_2409_08793.witness_sum_lopodKernel1D_eq_one`,
  `Papers.arxiv_2409_08793.witness_lopodKernel1D_pi_div_three`,
  `Papers.arxiv_2409_08793.witness_sum_lopodMidpointCoeff_eq`,
  `Papers.arxiv_2409_08793.witness_sum_lopodPostProcessCoeff_fdBoxBasis_eq`.

## Source correspondence

* `main.tex`, Sections 2–5: non-vacuity and intended-domain
  instantiation of G-POD, L-POD, overlapping LO-POD, Galerkin ROM energy conservation,
  Crank–Nicolson discrete energy conservation, and nonzero purely imaginary `P D P` eigenvalues.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_08793

open Matrix Finset MeasureTheory
open scoped BigOperators Matrix

private lemma fin_one_eq_zero (a : Fin 1) : a = 0 := Subsingleton.elim a 0
private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma sum_zmod_three (f : ZMod 3 → ℝ) : ∑ i : ZMod 3, f i = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f
private lemma zmod3_val_zero : (0 : ZMod 3).val = 0 := rfl
private lemma zmod3_val_one : (1 : ZMod 3).val = 1 := rfl
private lemma zmod3_val_two : (2 : ZMod 3).val = 2 := rfl
private lemma zmod_eq_sub_iff {N : ℕ} (x y z : ZMod N) : (x = y - z) ↔ x + z = y :=
  eq_sub_iff_add_eq
private lemma zmod_zero_natCast (N : ℕ) : (0 : ZMod N) = ((0 : ℕ) : ZMod N) :=
  (Nat.cast_zero (R := ZMod N)).symm
private lemma zmod_one_natCast (N : ℕ) : (1 : ZMod N) = ((1 : ℕ) : ZMod N) :=
  (Nat.cast_one (R := ZMod N)).symm
private lemma zmod_ofNat_natCast (N n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : ZMod N) = ((n : ℕ) : ZMod N) := rfl
private lemma zmod_add_natCast (N a b : ℕ) :
    ((a : ZMod N) + (b : ZMod N)) = ((a + b : ℕ) : ZMod N) := (Nat.cast_add a b).symm
private lemma zmod_eq_natCast {N : ℕ} (a b : ℕ) :
    ((a : ZMod N) = (b : ZMod N)) ↔ a % N = b % N := ZMod.natCast_eq_natCast_iff' a b N

private lemma zmod_three_cases (i : ZMod 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have hlt : i.val < 3 := i.val_lt
  rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega) with h | h | h
  · exact Or.inl (ZMod.val_injective 3 h)
  · exact Or.inr (Or.inl (ZMod.val_injective 3 h))
  · exact Or.inr (Or.inr (ZMod.val_injective 3 h))

/-! ### 1. Overlapping LO-POD Strict-Subspace Galerkin ROM (`I = 3, m = 2, q = 1` on `ZMod 6`) -/

section LOPODWitness

/-- Unit-norm constant local mode in `ℝ⁴` (`2 * m = 4`, `q = 1`) with entries `1 / 2`. -/
noncomputable def witnessLocalBasis : Matrix (Fin (2 * 2)) (Fin 1) ℝ := fun _ _ ↦ 1 / 2

/-- Definitional expansion of `witnessLocalBasis`. -/
theorem witnessLocalBasis_def : witnessLocalBasis = fun _ _ ↦ (1 / 2 : ℝ) := rfl

private lemma witnessLocalBasis_apply (j : Fin (2 * 2)) (a : Fin 1) :
    witnessLocalBasis j a = 1 / 2 := rfl

/-- Orthonormality `witnessLocalBasisᵀ * witnessLocalBasis = 1` in `ℝ^{1 × 1}`. -/
theorem witnessLocalBasis_orthonormal : witnessLocalBasisᵀ * witnessLocalBasis = 1 := by
  ext a₁ a₂; rw [fin_one_eq_zero a₁, fin_one_eq_zero a₂, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, witnessLocalBasis_apply, Matrix.one_apply_eq]; norm_num

/-- Overlapping LO-POD lift matrix `Γ ∈ ℝ^{6 × 3}` (`I = 3, m = 2, q = 1`) on `ZMod (3 * 2)`. -/
noncomputable def witnessLOPODLift : Matrix (ZMod (3 * 2)) (ZMod 3 × Fin 1) ℝ :=
  lopodLiftMatrix 3 2 1 witnessLocalBasis

/-- Definitional expansion of `witnessLOPODLift`. -/
theorem witnessLOPODLift_def : witnessLOPODLift = lopodLiftMatrix 3 2 1 witnessLocalBasis := rfl

/-- Circulant Gram matrix entries of `witnessLOPODLift`: diagonal `1` and overlap `1 / 2`. -/
theorem romGramMatrix_witnessLOPODLift_apply (i₁ i₂ : ZMod 3) (a₁ a₂ : Fin 1) :
    romGramMatrix witnessLOPODLift (i₁, a₁) (i₂, a₂) = if i₁ = i₂ then 1 else 1 / 2 := by
  rw [fin_one_eq_zero a₁, fin_one_eq_zero a₂, romGramMatrix_def, witnessLOPODLift_def,
    lopodLiftMatrix_transpose_mul_self_apply (by decide : 2 ≤ 3), witnessLocalBasis_orthonormal]
  have hblk : lopodLocalLeftBlock witnessLocalBasis = lopodLocalRightBlock witnessLocalBasis := rfl
  have hcoup : ((lopodLocalRightBlock witnessLocalBasis)ᵀ *
      lopodLocalLeftBlock witnessLocalBasis) 0 0 = 1 / 2 := by
    rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply, lopodLocalRightBlock_apply,
      lopodLocalLeftBlock_apply, witnessLocalBasis_apply]; norm_num
  rw [Matrix.one_apply_eq, hcoup, hblk]; rw [hblk] at hcoup; rw [hcoup]
  rcases zmod_three_cases i₁ with rfl | rfl | rfl <;>
    rcases zmod_three_cases i₂ with rfl | rfl | rfl <;>
    simp only [zmod_zero_natCast, zmod_one_natCast, zmod_ofNat_natCast, zmod_add_natCast,
      zmod_eq_natCast] <;> norm_num

/-- The overlapping LO-POD Gram matrix `romGramMatrix witnessLOPODLift` has off-diagonal overlap
`1 / 2` and is not the identity. -/
theorem romGramMatrix_witnessLOPODLift_ne_one : romGramMatrix witnessLOPODLift ≠ 1 := by
  intro heq; have h01 := congrFun (congrFun heq (0, 0)) (1, 0)
  rw [romGramMatrix_witnessLOPODLift_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
    Matrix.one_apply_ne (by decide)] at h01
  norm_num at h01

/-- Full column rank (`Function.Injective witnessLOPODLift.mulVec`) of the `6 × 3` LO-POD basis. -/
theorem witnessLOPODLift_mulVec_injective : Function.Injective witnessLOPODLift.mulVec := by
  intro u v huv
  have hsub : witnessLOPODLift *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  have hgrid (i₀ : ZMod 3) :
      (1 / 2 : ℝ) * (u - v) (i₀, 0) + (1 / 2 : ℝ) * (u - v) (i₀ - 1, 0) = 0 := by
    have h0 := congrFun hsub (zmodGridEquiv 3 2 (i₀, 0))
    rw [witnessLOPODLift_def, lopodLiftMatrix_mulVec_apply (by decide : 2 ≤ 3)] at h0
    simpa [Fin.sum_univ_one, witnessLocalBasis_apply] using h0
  have h0 : (1 / 2 : ℝ) * (u - v) (0, 0) + (1 / 2 : ℝ) * (u - v) (2, 0) = 0 := hgrid 0
  have h1 : (1 / 2 : ℝ) * (u - v) (1, 0) + (1 / 2 : ℝ) * (u - v) (0, 0) = 0 := hgrid 1
  have h2 : (1 / 2 : ℝ) * (u - v) (2, 0) + (1 / 2 : ℝ) * (u - v) (1, 0) = 0 := hgrid 2
  ext ⟨i, a⟩; rw [fin_one_eq_zero a]
  rcases zmod_three_cases i with rfl | rfl | rfl <;>
    (simp only [Pi.sub_apply] at h0 h1 h2; linarith)

/-- Invertibility of the non-orthogonal Gram matrix `romGramMatrix witnessLOPODLift`. -/
theorem isUnit_romGramMatrix_witnessLOPODLift : IsUnit (romGramMatrix witnessLOPODLift) :=
  romGramMatrix_isUnit witnessLOPODLift_mulVec_injective

/-- Normal-equation projection onto `witnessLOPODLift` solves the least-squares problem. -/
theorem romPodCoeff_witnessLOPODLift_isLeastSquaresSol (c : ZMod (3 * 2) → ℝ) :
    witnessLOPODLift.IsLeastSquaresSol
      (WithLp.toLp 2 c) (WithLp.toLp 2 (romPodCoeff witnessLOPODLift c)) :=
  romPodCoeff_isLeastSquaresSol witnessLOPODLift_mulVec_injective c

/-- Idempotence of the `6 × 6` LO-POD reduced basis projector. -/
theorem romProjector_witnessLOPODLift_idem :
    romProjector witnessLOPODLift * romProjector witnessLOPODLift =
      romProjector witnessLOPODLift :=
  romProjector_idem witnessLOPODLift_mulVec_injective

/-- Non-triviality `romProjector witnessLOPODLift ≠ 0` of the LO-POD basis projector. -/
theorem romProjector_witnessLOPODLift_ne_zero : romProjector witnessLOPODLift ≠ 0 := by
  intro hzero; have hmul := romProjector_mul_basis witnessLOPODLift_mulVec_injective
  rw [hzero, Matrix.zero_mul] at hmul
  have hent := congrFun (congrFun hmul (zmodGridEquiv 3 2 (0, 0))) ((0 : ZMod 3), (0 : Fin 1))
  rw [zmodGridEquiv_apply, witnessLOPODLift_def, lopodLiftMatrix_apply_eq (by decide : 2 ≤ 3),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))] at hent
  simp only [Matrix.zero_apply, lopodLocalLeftBlock_apply, witnessLocalBasis_apply, add_zero]
    at hent
  norm_num at hent

/-- Proper-subspace property `romProjector witnessLOPODLift ≠ 1` (`r = 3 < 6`). -/
theorem romProjector_witnessLOPODLift_ne_one : romProjector witnessLOPODLift ≠ 1 := by
  intro hone
  let v : ZMod (3 * 2) → ℝ := fun g ↦
    if g = zmodGridEquiv 3 2 (0, 0) then 1 else if g = zmodGridEquiv 3 2 (0, 1) then -1 else 0
  have htrans : witnessLOPODLiftᵀ *ᵥ v = 0 := by
    ext ⟨i, a⟩
    rw [fin_one_eq_zero a, Pi.zero_apply, Matrix.mulVec, dotProduct,
      ← (zmodGridEquiv 3 2).sum_comp, Fintype.sum_prod_type]
    have hcell (i₀ : ZMod 3) (k₀ : Fin 2) :
        witnessLOPODLiftᵀ (i, 0) (zmodGridEquiv 3 2 (i₀, k₀)) =
          (if i = i₀ then (1 / 2 : ℝ) else 0) + (if i + 1 = i₀ then (1 / 2 : ℝ) else 0) := by
      rw [Matrix.transpose_apply, zmodGridEquiv_apply, witnessLOPODLift_def,
        lopodLiftMatrix_apply_eq (by decide : 2 ≤ 3), lopodLocalLeftBlock_apply,
        lopodLocalRightBlock_apply, witnessLocalBasis_apply, witnessLocalBasis_apply]
    simp_rw [hcell, v, (zmodGridEquiv 3 2).injective.eq_iff, Prod.mk.injEq]
    simp only [Fin.sum_univ_two, sum_zmod_three, Fin.val_injective.eq_iff.symm, Fin.val_zero,
      Fin.val_one, zmod_zero_natCast, zmod_one_natCast, zmod_ofNat_natCast, zmod_eq_natCast]
    norm_num
  have hproj : (romProjector witnessLOPODLift *ᵥ v) (zmodGridEquiv 3 2 (0, 0)) = 0 := by
    rw [romProjector_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, htrans,
      Matrix.mulVec_zero, Matrix.mulVec_zero]; rfl
  rw [hone, Matrix.one_mulVec] at hproj
  linarith [show v (zmodGridEquiv 3 2 (0, 0)) = 1 by simp [v]]

private lemma romReducedOperator_witnessLOPODLift_apply (i₁ i₂ : ZMod 3) (a₁ a₂ : Fin 1) :
    romReducedOperator witnessLOPODLift (centralDiffMatrix (3 * 2) 1) (i₁, a₁) (i₂, a₂) =
      if i₂ = i₁ + 1 then 1 / 8 else if i₁ = i₂ + 1 then -1 / 8 else 0 := by
  have hcol (i₀ : ZMod 3) (k₀ : Fin 2) (i : ZMod 3) (a : Fin 1) :
      witnessLOPODLift (zmodGridEquiv 3 2 (i₀, k₀)) (i, a) =
        (if i = i₀ then (1 / 2 : ℝ) else 0) + (if i + 1 = i₀ then (1 / 2 : ℝ) else 0) := by
    rw [zmodGridEquiv_apply, witnessLOPODLift_def, lopodLiftMatrix_apply_eq (by decide : 2 ≤ 3),
      lopodLocalLeftBlock_apply, lopodLocalRightBlock_apply, witnessLocalBasis_apply,
      witnessLocalBasis_apply]
  rw [fin_one_eq_zero a₁, fin_one_eq_zero a₂, romReducedOperator_def, Matrix.mul_assoc,
    Matrix.mul_apply, ← (zmodGridEquiv 3 2).sum_comp, Fintype.sum_prod_type]
  simp_rw [Matrix.transpose_apply, Matrix.mul_apply, ← (zmodGridEquiv 3 2).sum_comp,
    Fintype.sum_prod_type, hcol, zmodGridEquiv_apply, centralDiffMatrix_apply]
  simp only [sum_zmod_three, Fin.sum_univ_two, zmod3_val_zero, zmod3_val_one, zmod3_val_two,
    Fin.val_zero, Fin.val_one]
  rcases zmod_three_cases i₁ with rfl | rfl | rfl <;>
    rcases zmod_three_cases i₂ with rfl | rfl | rfl <;>
    simp only [zmod_eq_sub_iff, zmod_zero_natCast, zmod_one_natCast, zmod_ofNat_natCast,
      zmod_add_natCast, zmod_eq_natCast] <;> norm_num

private lemma romEvolutionMatrix_witnessLOPODLift_eq :
    romEvolutionMatrix 1 witnessLOPODLift (centralDiffMatrix (3 * 2) 1) =
      (-2 : ℝ) • romReducedOperator witnessLOPODLift (centralDiffMatrix (3 * 2) 1) := by
  set S := romGramMatrix witnessLOPODLift
  set A := romReducedOperator witnessLOPODLift (centralDiffMatrix (3 * 2) 1)
  have hSA : S * ((2 : ℝ) • A) = A := by
    ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
    rw [fin_one_eq_zero a₁, fin_one_eq_zero a₂, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_one, sum_zmod_three, Matrix.smul_apply, smul_eq_mul, S, A,
      romGramMatrix_witnessLOPODLift_apply, romReducedOperator_witnessLOPODLift_apply]
    rcases zmod_three_cases i₁ with rfl | rfl | rfl <;>
      rcases zmod_three_cases i₂ with rfl | rfl | rfl <;>
      simp only [zmod_zero_natCast, zmod_one_natCast, zmod_ofNat_natCast, zmod_add_natCast,
        zmod_eq_natCast] <;> norm_num
  have hinvA : S⁻¹ * A = (2 : ℝ) • A := by
    calc S⁻¹ * A = S⁻¹ * (S * ((2 : ℝ) • A)) := by rw [hSA]
      _ = (S⁻¹ * S) * ((2 : ℝ) • A) := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * ((2 : ℝ) • A) := by rw [romGramMatrix_inv_mul witnessLOPODLift_mulVec_injective]
      _ = (2 : ℝ) • A := Matrix.one_mul _
  rw [romEvolutionMatrix_def, hinvA, smul_smul]; norm_num

/-- Exact oscillatory Galerkin ROM trajectory on `ZMod 3 × Fin 1` (`ω = √3 / 4`). -/
noncomputable def witnessLOPODTrajectory (t : ℝ) (p : ZMod 3 × Fin 1) : ℝ :=
  let ω := Real.sqrt 3 / 4
  if p.1 = 0 then Real.cos (ω * t) + (1 / Real.sqrt 3) * Real.sin (ω * t)
  else if p.1 = 1 then -Real.cos (ω * t) + (1 / Real.sqrt 3) * Real.sin (ω * t)
  else -(2 / Real.sqrt 3) * Real.sin (ω * t)

/-- Definitional expansion of `witnessLOPODTrajectory`. -/
theorem witnessLOPODTrajectory_def (t : ℝ) (p : ZMod 3 × Fin 1) :
    witnessLOPODTrajectory t p =
      let ω := Real.sqrt 3 / 4
      if p.1 = 0 then Real.cos (ω * t) + (1 / Real.sqrt 3) * Real.sin (ω * t)
      else if p.1 = 1 then -Real.cos (ω * t) + (1 / Real.sqrt 3) * Real.sin (ω * t)
      else -(2 / Real.sqrt 3) * Real.sin (ω * t) := rfl

/-- `witnessLOPODTrajectory` is non-stationary in time. -/
theorem witnessLOPODTrajectory_nonconstant :
    witnessLOPODTrajectory (2 * Real.pi / Real.sqrt 3) ≠ witnessLOPODTrajectory 0 := by
  intro heq; have h2 := congrFun heq ((2 : ZMod 3), (0 : Fin 1))
  have h3ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have harg : (Real.sqrt 3 / 4) * (2 * Real.pi / Real.sqrt 3) = Real.pi / 2 := by
    field_simp [h3ne]; ring
  simp only [witnessLOPODTrajectory_def, show ((2 : ZMod 3) = 0) ↔ False by decide,
    show ((2 : ZMod 3) = 1) ↔ False by decide, ite_false, harg, Real.sin_pi_div_two,
    mul_zero, Real.sin_zero, mul_one] at h2
  linarith [show (0 : ℝ) < 2 / Real.sqrt 3 by positivity]

/-- `witnessLOPODTrajectory` is an exact solution of the overlapping LO-POD Galerkin ROM ODE. -/
theorem isROMSolution_witnessLOPODTrajectory :
    IsROMSolution 1 witnessLOPODLift (centralDiffMatrix (3 * 2) 1) witnessLOPODTrajectory := by
  rw [isROMSolution_iff]; intro t; rw [hasDerivAt_pi]; intro ⟨i, a⟩; rw [fin_one_eq_zero a]
  set ω : ℝ := Real.sqrt 3 / 4
  have h3ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have harg : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
  have hcos := (Real.hasDerivAt_cos (ω * t)).comp t harg
  have hsin := (Real.hasDerivAt_sin (ω * t)).comp t harg
  rw [romEvolutionMatrix_witnessLOPODLift_eq, Matrix.smul_mulVec]
  rcases zmod_three_cases i with rfl | rfl | rfl
  · rw [show (fun s ↦ witnessLOPODTrajectory s (0, 0)) =
        fun s ↦ Real.cos (ω * s) + (1 / Real.sqrt 3) * Real.sin (ω * s) from rfl]
    refine (hcos.fun_add (hsin.const_mul (1 / Real.sqrt 3))).congr_deriv ?_
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_one, sum_zmod_three, romReducedOperator_witnessLOPODLift_apply,
      witnessLOPODTrajectory_def, zmod_zero_natCast, zmod_one_natCast, zmod_ofNat_natCast,
      zmod_add_natCast, zmod_eq_natCast]
    norm_num; dsimp only [ω]; field_simp [h3ne]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  · rw [show (fun s ↦ witnessLOPODTrajectory s (1, 0)) =
        fun s ↦ -Real.cos (ω * s) + (1 / Real.sqrt 3) * Real.sin (ω * s) by
      ext s; simp [witnessLOPODTrajectory_def, show ((1 : ZMod 3) = 0) ↔ False by decide, ω]]
    refine (hcos.fun_neg.fun_add (hsin.const_mul (1 / Real.sqrt 3))).congr_deriv ?_
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_one, sum_zmod_three, romReducedOperator_witnessLOPODLift_apply,
      witnessLOPODTrajectory_def, zmod_zero_natCast, zmod_one_natCast, zmod_ofNat_natCast,
      zmod_add_natCast, zmod_eq_natCast]
    norm_num; dsimp only [ω]; field_simp [h3ne]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  · rw [show (fun s ↦ witnessLOPODTrajectory s (2, 0)) =
        fun s ↦ -(2 / Real.sqrt 3) * Real.sin (ω * s) by
      ext s; simp [witnessLOPODTrajectory_def, show ((2 : ZMod 3) = 0) ↔ False by decide,
        show ((2 : ZMod 3) = 1) ↔ False by decide, ω]]
    refine (hsin.const_mul (-(2 / Real.sqrt 3))).congr_deriv ?_
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_one, sum_zmod_three, romReducedOperator_witnessLOPODLift_apply,
      witnessLOPODTrajectory_def, zmod_zero_natCast, zmod_one_natCast, zmod_ofNat_natCast,
      zmod_add_natCast, zmod_eq_natCast]
    norm_num; dsimp only [ω]; field_simp [h3ne]; ring

/-- Strictly positive initial ROM energy (`1 / 2`) of `witnessLOPODTrajectory`. -/
theorem romEnergy_witnessLOPODTrajectory_pos :
    0 < romEnergy 1 witnessLOPODLift (witnessLOPODTrajectory 0) := by
  have h0 : romEnergy 1 witnessLOPODLift (witnessLOPODTrajectory 0) = 1 / 2 := by
    rw [romEnergy_eq_gram_quadraticForm]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_one, sum_zmod_three,
      romGramMatrix_witnessLOPODLift_apply, witnessLOPODTrajectory_def, mul_zero, Real.cos_zero,
      Real.sin_zero, zmod_zero_natCast, zmod_one_natCast, zmod_ofNat_natCast, zmod_eq_natCast]
    norm_num
  rw [h0]; norm_num

/-- Exact continuous-time energy conservation along `witnessLOPODTrajectory`. -/
theorem romEnergy_witnessLOPODTrajectory_conserved (t : ℝ) :
    romEnergy 1 witnessLOPODLift (witnessLOPODTrajectory t) =
      romEnergy 1 witnessLOPODLift (witnessLOPODTrajectory 0) :=
  romEnergy_conserved_centralDiff (3 * 2) 1 1 isUnit_romGramMatrix_witnessLOPODLift
    isROMSolution_witnessLOPODTrajectory t

/-- Global IVP uniqueness identifies `witnessLOPODTrajectory` with the closed-form
matrix-exponential ROM trajectory `romExpSol` starting at `witnessLOPODTrajectory 0`. -/
theorem witnessLOPODTrajectory_eq_romExpSol (t : ℝ) :
    witnessLOPODTrajectory t =
      romExpSol 1 witnessLOPODLift (centralDiffMatrix (3 * 2) 1) (witnessLOPODTrajectory 0) t :=
  isROMSolution_eq_romExpSol isROMSolution_witnessLOPODTrajectory t

/-- Closed-form matrix-exponential ROM trajectory instantiation on the overlapping LO-POD basis. -/
theorem isROMSolution_witnessLOPOD_romExpSol (a₀ : ZMod 3 × Fin 1 → ℝ) :
    IsROMSolution 1 witnessLOPODLift (centralDiffMatrix (3 * 2) 1)
      (romExpSol 1 witnessLOPODLift (centralDiffMatrix (3 * 2) 1) a₀) :=
  isROMSolution_romExpSol 1 witnessLOPODLift (centralDiffMatrix (3 * 2) 1) a₀

/-- Exact continuous-time ROM energy conservation along `romExpSol` on the overlapping LO-POD
basis for any initial reduced coordinates `a₀`. -/
theorem romEnergy_witnessLOPOD_romExpSol_conserved (a₀ : ZMod 3 × Fin 1 → ℝ) (t : ℝ) :
    romEnergy 1 witnessLOPODLift
        (romExpSol 1 witnessLOPODLift (centralDiffMatrix (3 * 2) 1) a₀ t) =
      romEnergy 1 witnessLOPODLift a₀ :=
  romEnergy_romExpSol_conserved_of_injective 1 1 witnessLOPODLift_mulVec_injective
    (centralDiffMatrix_transpose (3 * 2) 1) a₀ t

/-- Initial state `a₀ = [1, -1, 0]` for a discrete Crank–Nicolson LO-POD ROM step (`dt = 1`). -/
def witnessCNInit (p : ZMod 3 × Fin 1) : ℝ := if p.1 = 0 then 1 else if p.1 = 1 then -1 else 0

/-- Definitional expansion of `witnessCNInit`. -/
theorem witnessCNInit_def (p : ZMod 3 × Fin 1) :
    witnessCNInit p = if p.1 = 0 then 1 else if p.1 = 1 then -1 else 0 := rfl

/-- Next state `a₁ = [77 / 67, -45 / 67, -32 / 67]` of the Crank–Nicolson step (`dt = 1`). -/
noncomputable def witnessCNNext (p : ZMod 3 × Fin 1) : ℝ :=
  if p.1 = 0 then 77 / 67 else if p.1 = 1 then -45 / 67 else -32 / 67

/-- Definitional expansion of `witnessCNNext`. -/
theorem witnessCNNext_def (p : ZMod 3 × Fin 1) :
    witnessCNNext p = if p.1 = 0 then 77 / 67 else if p.1 = 1 then -45 / 67 else -32 / 67 := rfl

/-- The Crank–Nicolson step from `witnessCNInit` to `witnessCNNext` is non-stationary. -/
theorem witnessCNNext_ne_init : witnessCNNext ≠ witnessCNInit := by
  intro heq; have h0 := congrFun heq ((0 : ZMod 3), (0 : Fin 1))
  simp only [witnessCNNext_def, witnessCNInit_def, ite_true] at h0; norm_num at h0

/-- `(witnessCNInit, witnessCNNext)` satisfies `IsCrankNicolsonROMStep` (`c = 1, dt = 1`). -/
theorem isCrankNicolsonROMStep_witnessLOPOD :
    IsCrankNicolsonROMStep 1 1 witnessLOPODLift (centralDiffMatrix (3 * 2) 1)
      witnessCNInit witnessCNNext := by
  rw [isCrankNicolsonROMStep_iff, romEvolutionMatrix_witnessLOPODLift_eq]
  ext ⟨i, a⟩; rw [fin_one_eq_zero a]
  simp only [Pi.sub_apply, Pi.smul_apply, Matrix.smul_mulVec, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_one, sum_zmod_three, Pi.add_apply, smul_eq_mul,
    romReducedOperator_witnessLOPODLift_apply, witnessCNInit_def, witnessCNNext_def]
  rcases zmod_three_cases i with rfl | rfl | rfl <;>
    simp only [zmod_zero_natCast, zmod_one_natCast, zmod_ofNat_natCast, zmod_add_natCast,
      zmod_eq_natCast] <;> norm_num

/-- Exact discrete-time ROM energy conservation across the Crank–Nicolson step. -/
theorem romEnergy_witnessCN_conserved :
    romEnergy 1 witnessLOPODLift witnessCNNext = romEnergy 1 witnessLOPODLift witnessCNInit :=
  crankNicolson_romEnergy_conserved 1 1 1 isUnit_romGramMatrix_witnessLOPODLift
    (centralDiffMatrix_transpose (3 * 2) 1) isCrankNicolsonROMStep_witnessLOPOD

/-- Nonzero purely imaginary eigenvalue `μ = ((√3 / 4 : ℝ) : ℂ) * Complex.I` of
`projectedFOMOperator witnessLOPODLift (centralDiffMatrix (3 * 2) 1)`. -/
noncomputable def witnessLOPODProjectedEigenvalue : ℂ :=
  ((Real.sqrt 3 / 4 : ℝ) : ℂ) * Complex.I

/-- Definitional expansion of `witnessLOPODProjectedEigenvalue`. -/
theorem witnessLOPODProjectedEigenvalue_def :
    witnessLOPODProjectedEigenvalue = ((Real.sqrt 3 / 4 : ℝ) : ℂ) * Complex.I := rfl

/-- Nonzeroness `witnessLOPODProjectedEigenvalue ≠ 0` of the witness complex eigenvalue. -/
theorem witnessLOPODProjectedEigenvalue_ne_zero : witnessLOPODProjectedEigenvalue ≠ 0 := by
  rw [witnessLOPODProjectedEigenvalue_def]
  refine mul_ne_zero ?_ Complex.I_ne_zero
  exact Complex.ofReal_ne_zero.mpr (by positivity)

/-- Complex eigenvector in `ℂ⁶` lifted from `witnessLOPODTrajectory` at `t = 0` and quarter-period
`t = 2 * π / √3`. -/
noncomputable def witnessLOPODProjectedEigenvector (g : ZMod (3 * 2)) : ℂ :=
  let x := witnessLOPODLift *ᵥ witnessLOPODTrajectory 0
  let y := witnessLOPODLift *ᵥ witnessLOPODTrajectory (2 * Real.pi / Real.sqrt 3)
  ⟨x g, y g⟩

/-- Definitional expansion of `witnessLOPODProjectedEigenvector`. -/
theorem witnessLOPODProjectedEigenvector_def (g : ZMod (3 * 2)) :
    witnessLOPODProjectedEigenvector g =
      let x := witnessLOPODLift *ᵥ witnessLOPODTrajectory 0
      let y := witnessLOPODLift *ᵥ witnessLOPODTrajectory (2 * Real.pi / Real.sqrt 3)
      ⟨x g, y g⟩ := rfl

/-- Nonzeroness `witnessLOPODProjectedEigenvector ≠ 0` of the witness complex eigenvector. -/
theorem witnessLOPODProjectedEigenvector_ne_zero : witnessLOPODProjectedEigenvector ≠ 0 := by
  intro hv
  have hx : witnessLOPODLift *ᵥ witnessLOPODTrajectory 0 = 0 := by
    ext g
    have hg := congrArg Complex.re (congrFun hv g)
    simpa [witnessLOPODProjectedEigenvector_def] using hg
  have ha0 : witnessLOPODTrajectory 0 = 0 :=
    witnessLOPODLift_mulVec_injective (by simpa using hx)
  have h00 := congrFun ha0 ((0 : ZMod 3), (0 : Fin 1))
  simp [witnessLOPODTrajectory_def] at h00

private lemma map_ofReal_mulVec_mk {n : Type*} [Fintype n] (M : Matrix n n ℝ) (x y : n → ℝ) :
    M.map Complex.ofReal *ᵥ (fun g ↦ (⟨x g, y g⟩ : ℂ)) =
      fun g ↦ (⟨(M *ᵥ x) g, (M *ᵥ y) g⟩ : ℂ) := by
  ext g
  apply Complex.ext
  · simp [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re]
  · simp [Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im]

private lemma projectedFOMOperator_mulVec_basis_witness (a : ZMod 3 × Fin 1 → ℝ) :
    projectedFOMOperator witnessLOPODLift (centralDiffMatrix (3 * 2) 1) *ᵥ
        (witnessLOPODLift *ᵥ a) =
      -(witnessLOPODLift *ᵥ
        (romEvolutionMatrix 1 witnessLOPODLift (centralDiffMatrix (3 * 2) 1) *ᵥ a)) := by
  have hPΦ : romProjector witnessLOPODLift * witnessLOPODLift = witnessLOPODLift :=
    romProjector_mul_basis witnessLOPODLift_mulVec_injective
  have hmat :
      projectedFOMOperator witnessLOPODLift (centralDiffMatrix (3 * 2) 1) * witnessLOPODLift =
        -(witnessLOPODLift *
          romEvolutionMatrix 1 witnessLOPODLift (centralDiffMatrix (3 * 2) 1)) := by
    rw [projectedFOMOperator_def, Matrix.mul_assoc, hPΦ, romEvolutionMatrix_def,
      romReducedOperator_def, romProjector_def]
    simp [Matrix.mul_assoc]
  rw [Matrix.mulVec_mulVec, hmat, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]

/-- Exact complex eigenpair verification:
`(projectedFOMOperator witnessLOPODLift (centralDiffMatrix 6 1)).map Complex.ofReal *ᵥ v = μ • v`
for the nonzero purely imaginary eigenvalue `μ = (√3 / 4) i`. -/
theorem witnessLOPODProjectedEigenpair :
    (projectedFOMOperator witnessLOPODLift (centralDiffMatrix (3 * 2) 1)).map Complex.ofReal *ᵥ
        witnessLOPODProjectedEigenvector =
      witnessLOPODProjectedEigenvalue • witnessLOPODProjectedEigenvector := by
  set ω : ℝ := Real.sqrt 3 / 4
  have h3ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have harg_raw : (Real.sqrt 3 / 4) * (2 * Real.pi / Real.sqrt 3) = Real.pi / 2 := by
    field_simp [h3ne]; ring
  set a₀ := witnessLOPODTrajectory 0
  set b₀ := witnessLOPODTrajectory (2 * Real.pi / Real.sqrt 3)
  have hev_a :
      romEvolutionMatrix 1 witnessLOPODLift (centralDiffMatrix (3 * 2) 1) *ᵥ a₀ = ω • b₀ := by
    rw [romEvolutionMatrix_witnessLOPODLift_eq, Matrix.smul_mulVec]
    ext ⟨i, c⟩; rw [fin_one_eq_zero c]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_one, sum_zmod_three, romReducedOperator_witnessLOPODLift_apply, a₀, b₀,
      witnessLOPODTrajectory_def]
    dsimp only [ω]
    rw [mul_zero, harg_raw, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
    rcases zmod_three_cases i with rfl | rfl | rfl
    · simp only [zmod_zero_natCast, zmod_one_natCast, zmod_ofNat_natCast, zmod_add_natCast,
        zmod_eq_natCast]; norm_num; field_simp [h3ne]
    · simp only [zmod_zero_natCast, zmod_one_natCast, zmod_ofNat_natCast, zmod_add_natCast,
        zmod_eq_natCast]; norm_num; field_simp [h3ne]
    · simp only [zmod_zero_natCast, zmod_one_natCast, zmod_ofNat_natCast, zmod_add_natCast,
        zmod_eq_natCast]; norm_num
  have hev_b :
      romEvolutionMatrix 1 witnessLOPODLift (centralDiffMatrix (3 * 2) 1) *ᵥ b₀ = -ω • a₀ := by
    rw [romEvolutionMatrix_witnessLOPODLift_eq, Matrix.smul_mulVec]
    ext ⟨i, c⟩; rw [fin_one_eq_zero c]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_one, sum_zmod_three, romReducedOperator_witnessLOPODLift_apply, a₀, b₀,
      witnessLOPODTrajectory_def]
    dsimp only [ω]
    rw [mul_zero, harg_raw, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
    rcases zmod_three_cases i with rfl | rfl | rfl
    · simp only [zmod_zero_natCast, zmod_one_natCast, zmod_ofNat_natCast, zmod_add_natCast,
        zmod_eq_natCast]
      norm_num; field_simp [h3ne]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
    · simp only [zmod_zero_natCast, zmod_one_natCast, zmod_ofNat_natCast, zmod_add_natCast,
        zmod_eq_natCast]
      norm_num; field_simp [h3ne]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
    · simp only [zmod_zero_natCast, zmod_one_natCast, zmod_ofNat_natCast, zmod_add_natCast,
        zmod_eq_natCast]; norm_num
  have hx :
      projectedFOMOperator witnessLOPODLift (centralDiffMatrix (3 * 2) 1) *ᵥ
          (witnessLOPODLift *ᵥ a₀) =
        (-ω) • (witnessLOPODLift *ᵥ b₀) := by
    rw [projectedFOMOperator_mulVec_basis_witness, hev_a, Matrix.mulVec_smul, neg_smul]
  have hy :
      projectedFOMOperator witnessLOPODLift (centralDiffMatrix (3 * 2) 1) *ᵥ
          (witnessLOPODLift *ᵥ b₀) =
        ω • (witnessLOPODLift *ᵥ a₀) := by
    rw [projectedFOMOperator_mulVec_basis_witness, hev_b, neg_smul, Matrix.mulVec_neg,
      Matrix.mulVec_smul, neg_neg]
  change (projectedFOMOperator witnessLOPODLift (centralDiffMatrix (3 * 2) 1)).map Complex.ofReal *ᵥ
      (fun g ↦ (⟨(witnessLOPODLift *ᵥ a₀) g, (witnessLOPODLift *ᵥ b₀) g⟩ : ℂ)) = _
  rw [map_ofReal_mulVec_mk, hx, hy]
  ext g
  apply Complex.ext
  · simp [witnessLOPODProjectedEigenvalue_def, witnessLOPODProjectedEigenvector_def, b₀, ω,
      Complex.mul_re]
  · simp [witnessLOPODProjectedEigenvalue_def, witnessLOPODProjectedEigenvector_def, a₀, ω,
      Complex.mul_im]

/-- Instantiation of `re_complex_eigenvalue_projectedFOMOperator_eq_zero` on the concrete LO-POD
eigenpair witness. -/
theorem witnessLOPODProjectedEigenvalue_re_eq_zero :
    witnessLOPODProjectedEigenvalue.re = 0 :=
  re_complex_eigenvalue_projectedFOMOperator_eq_zero (centralDiffMatrix_transpose (3 * 2) 1)
    witnessLOPODProjectedEigenpair witnessLOPODProjectedEigenvector_ne_zero

end LOPODWitness

/-! ### 2. Non-Overlapping Orthonormal L-POD & G-POD Galerkin ROM (`I = 2, J = 2, q = 1`) -/

section LPODWitness

/-- Grid bijection `(i, j) ↦ 2 * i + j` between `Fin 2 × Fin 2` and `ZMod 4`. -/
def finTwoProdEquivZModFour : Fin 2 × Fin 2 ≃ ZMod 4 where
  toFun p := ((p.1.val * 2 + p.2.val : ℕ) : ZMod 4)
  invFun g := (⟨g.val / 2, by have := g.val_lt; omega⟩, ⟨g.val % 2, Nat.mod_lt _ (by omega)⟩)
  left_inv := fun ⟨i, j⟩ ↦ by
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;> decide
  right_inv g := by
    apply ZMod.val_injective 4
    have hsum : (g.val / 2) * 2 + g.val % 2 < 4 := by have := g.val_lt; omega
    dsimp only; rw [ZMod.val_natCast_of_lt hsum]; omega

/-- Definitional expansion of `finTwoProdEquivZModFour`. -/
theorem finTwoProdEquivZModFour_def (p : Fin 2 × Fin 2) :
    finTwoProdEquivZModFour p = ((p.1.val * 2 + p.2.val : ℕ) : ZMod 4) := rfl

/-- Unit-norm local L-POD mode `[3 / 5, 4 / 5]ᵀ` on `J = 2` subdomain grid points (`q = 1`). -/
noncomputable def witnessLPODLocal : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun j _ ↦ if j = 0 then 3 / 5 else 4 / 5

/-- Definitional expansion of `witnessLPODLocal`. -/
theorem witnessLPODLocal_def :
    witnessLPODLocal = Matrix.of fun j _ ↦ if j = 0 then (3 / 5 : ℝ) else 4 / 5 := rfl

private lemma witnessLPODLocal_apply (j : Fin 2) (b : Fin 1) :
    witnessLPODLocal j b = if j = 0 then 3 / 5 else 4 / 5 := rfl

/-- Orthonormality `witnessLPODLocalᵀ * witnessLPODLocal = 1`. -/
theorem witnessLPODLocal_orthonormal : witnessLPODLocalᵀ * witnessLPODLocal = 1 := by
  ext a₁ a₂; rw [fin_one_eq_zero a₁, fin_one_eq_zero a₂, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.transpose_apply, witnessLPODLocal_apply, Matrix.one_apply_eq,
    Fin.val_injective.eq_iff.symm, Fin.val_zero, Fin.val_one]; norm_num

/-- Non-overlapping L-POD basis `Γ ∈ ℝ^{4 × 2}` on `ZMod 4` (`I = 2, J = 2, q = 1, r = 2 < 4`),
constructed directly from `lpodLiftMatrix 2 witnessLPODLocal`. -/
noncomputable def witnessLPODBasis : Matrix (ZMod 4) (Fin 2 × Fin 1) ℝ :=
  Matrix.reindex finTwoProdEquivZModFour (Equiv.refl (Fin 2 × Fin 1))
    (lpodLiftMatrix 2 witnessLPODLocal)

/-- Definitional expansion of `witnessLPODBasis`. -/
theorem witnessLPODBasis_def :
    witnessLPODBasis = Matrix.reindex finTwoProdEquivZModFour (Equiv.refl (Fin 2 × Fin 1))
      (lpodLiftMatrix 2 witnessLPODLocal) := rfl

private lemma witnessLPODBasis_apply (p : Fin 2 × Fin 2) (q : Fin 2 × Fin 1) :
    witnessLPODBasis (finTwoProdEquivZModFour p) q =
      if p.1 = q.1 then (if p.2 = 0 then 3 / 5 else 4 / 5) else 0 := by
  change (lpodLiftMatrix 2 witnessLPODLocal) (finTwoProdEquivZModFour.symm
    (finTwoProdEquivZModFour p)) q = _
  rw [Equiv.symm_apply_apply, lpodLiftMatrix_apply, witnessLPODLocal_apply]

/-- Orthonormality `witnessLPODBasisᵀ * witnessLPODBasis = 1` of the `4 × 2` L-POD basis. -/
theorem witnessLPODBasis_orthonormal : witnessLPODBasisᵀ * witnessLPODBasis = 1 := by
  ext p₁ p₂; rw [witnessLPODBasis_def, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.reindex_apply, Equiv.refl_symm, Equiv.refl_apply,
    Matrix.submatrix_apply]
  rw [finTwoProdEquivZModFour.symm.sum_comp
    (fun q ↦ lpodLiftMatrix 2 witnessLPODLocal q p₁ * lpodLiftMatrix 2 witnessLPODLocal q p₂)]
  exact congrFun (congrFun (lpodLiftMatrix_orthonormal 2 witnessLPODLocal_orthonormal) p₁) p₂

/-- Exact $L^2([0, 4])$ orthogonality of the continuous L-POD box-basis functions (`h = 1`). -/
theorem witnessLPODBasisFn_orthogonality (i₁ i₂ : Fin 2) (b₁ b₂ : Fin 1) :
    ∫ x in (0 : ℝ)..((2 * 2 : ℕ) : ℝ) * 1,
        lpodBasisFn witnessLPODLocal (lpodBoxBasis 2 2 1) i₁ b₁ x *
          lpodBasisFn witnessLPODLocal (lpodBoxBasis 2 2 1) i₂ b₂ x =
      if (i₁, b₁) = (i₂, b₂) then 1 else 0 :=
  lpodBasisFn_orthogonality zero_lt_one witnessLPODLocal_orthonormal i₁ i₂ b₁ b₂

/-- Exact $L^2([0, 4])$ orthogonality of the flat G-POD basis functions (`h = 1`). -/
theorem witnessGPODBasisFn_orthogonality (j₁ j₂ : Fin (2 * 1)) :
    ∫ x in (0 : ℝ)..((2 * 2 : ℕ) : ℝ) * 1,
        gpodBasisFn (lpodLiftMatrixFlat 2 witnessLPODLocal) (fdBoxBasis (2 * 2) 1) j₁ x *
          gpodBasisFn (lpodLiftMatrixFlat 2 witnessLPODLocal) (fdBoxBasis (2 * 2) 1) j₂ x =
      if j₁ = j₂ then 1 else 0 :=
  gpodBasisFn_orthogonality zero_lt_one
    (lpodLiftMatrixFlat_orthonormal 2 witnessLPODLocal_orthonormal) j₁ j₂

/-- Concrete Eckart–Young G-POD basis attainment for snapshots in `ℝ⁴` (`r = 2 ≤ 4`). -/
theorem witness_exists_gpodBasis (c : Fin 3 → Fin 4 → ℝ) :
    ∃ Φ : Matrix (Fin 4) (Fin 2) ℝ,
      Φᵀ * Φ = 1 ∧ Φ * Φᵀ * gpodSnapshotMatrix c = (gpodSnapshotMatrix c).truncatedSVD 2 := by
  obtain ⟨Φ, h1, h2, _⟩ := exists_gpodBasis_eq_truncatedSVD (by decide : 2 ≤ 4)
    (gpodSnapshotMatrix c)
  exact ⟨Φ, h1, h2⟩

private lemma witnessLPODBasis_mulVec_injective : Function.Injective witnessLPODBasis.mulVec := by
  intro u v huv
  calc u = 1 *ᵥ u := (Matrix.one_mulVec u).symm
    _ = (witnessLPODBasisᵀ * witnessLPODBasis) *ᵥ u := by rw [witnessLPODBasis_orthonormal]
    _ = witnessLPODBasisᵀ *ᵥ (witnessLPODBasis *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = witnessLPODBasisᵀ *ᵥ (witnessLPODBasis *ᵥ v) := by rw [huv]
    _ = (witnessLPODBasisᵀ * witnessLPODBasis) *ᵥ v := Matrix.mulVec_mulVec _ _ _
    _ = 1 *ᵥ v := by rw [witnessLPODBasis_orthonormal]
    _ = v := Matrix.one_mulVec v

/-- Non-triviality `romProjector witnessLPODBasis ≠ 0` of the L-POD basis projector. -/
theorem romProjector_witnessLPODBasis_ne_zero : romProjector witnessLPODBasis ≠ 0 := by
  intro hzero; have hmul := romProjector_mul_basis witnessLPODBasis_mulVec_injective
  rw [hzero, Matrix.zero_mul] at hmul
  have hent :=
    congrFun (congrFun hmul (finTwoProdEquivZModFour (0, 0))) ((0 : Fin 2), (0 : Fin 1))
  rw [Matrix.zero_apply, witnessLPODBasis_apply] at hent; norm_num at hent

/-- Proper-subspace property `romProjector witnessLPODBasis ≠ 1` (`r = 2 < 4`). -/
theorem romProjector_witnessLPODBasis_ne_one : romProjector witnessLPODBasis ≠ 1 := by
  intro hone
  let v : ZMod 4 → ℝ := fun g ↦
    if g = finTwoProdEquivZModFour (0, 0) then 4
    else if g = finTwoProdEquivZModFour (0, 1) then -3 else 0
  have htrans : witnessLPODBasisᵀ *ᵥ v = 0 := by
    ext ⟨i, b⟩
    rw [fin_one_eq_zero b, Pi.zero_apply, Matrix.mulVec, dotProduct,
      ← finTwoProdEquivZModFour.sum_comp, Fintype.sum_prod_type]
    simp only [Matrix.transpose_apply, witnessLPODBasis_apply, v,
      finTwoProdEquivZModFour.injective.eq_iff, Prod.mk.injEq, Fin.sum_univ_two]
    rcases fin_two_cases i with rfl | rfl <;>
      simp only [Fin.val_injective.eq_iff.symm, Fin.val_zero, Fin.val_one] <;> norm_num
  have hproj : (romProjector witnessLPODBasis *ᵥ v) (finTwoProdEquivZModFour (0, 0)) = 0 := by
    rw [romProjector_eq_mul_transpose_of_orthonormal witnessLPODBasis_orthonormal,
      ← Matrix.mulVec_mulVec, htrans, Matrix.mulVec_zero]; rfl
  rw [hone, Matrix.one_mulVec] at hproj
  linarith [show v (finTwoProdEquivZModFour (0, 0)) = 4 by simp [v]]

/-- Positive periodic wave-speed profile `[2, 1, 1, 2]` on `ZMod 4`. -/
def witnessWaveWeight (g : ZMod 4) : ℝ := if g = 0 ∨ g = 3 then 2 else 1

/-- Definitional expansion of `witnessWaveWeight`. -/
theorem witnessWaveWeight_def (g : ZMod 4) :
    witnessWaveWeight g = if g = 0 ∨ g = 3 then 2 else 1 := rfl

/-- Skew-symmetric split-form variable-speed advection matrix on `ZMod 4`. -/
noncomputable def witnessLPODAdvection : Matrix (ZMod 4) (ZMod 4) ℝ :=
  (1 / 2 : ℝ) • (Matrix.diagonal witnessWaveWeight * centralDiffMatrix 4 1 +
    centralDiffMatrix 4 1 * Matrix.diagonal witnessWaveWeight)

/-- Definitional expansion of `witnessLPODAdvection`. -/
theorem witnessLPODAdvection_def :
    witnessLPODAdvection =
      (1 / 2 : ℝ) • (Matrix.diagonal witnessWaveWeight * centralDiffMatrix 4 1 +
        centralDiffMatrix 4 1 * Matrix.diagonal witnessWaveWeight) := rfl

private lemma witnessLPODAdvection_apply (i j : ZMod 4) :
    witnessLPODAdvection i j =
      (1 / 2 : ℝ) * (witnessWaveWeight i + witnessWaveWeight j) *
        centralDiffMatrix 4 1 i j := by
  have h1 : (Matrix.diagonal witnessWaveWeight * centralDiffMatrix 4 1) i j =
      witnessWaveWeight i * centralDiffMatrix 4 1 i j := by rw [Matrix.diagonal_mul]
  have h2 : (centralDiffMatrix 4 1 * Matrix.diagonal witnessWaveWeight) i j =
      centralDiffMatrix 4 1 i j * witnessWaveWeight j := by rw [Matrix.mul_diagonal]
  rw [witnessLPODAdvection_def, Matrix.smul_apply, Matrix.add_apply, h1, h2, smul_eq_mul]; ring

/-- Exact skew-symmetry `witnessLPODAdvectionᵀ = -witnessLPODAdvection`. -/
theorem witnessLPODAdvection_transpose : witnessLPODAdvectionᵀ = -witnessLPODAdvection := by
  rw [witnessLPODAdvection_def, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.diagonal_transpose, centralDiffMatrix_transpose, Matrix.neg_mul,
    Matrix.mul_neg, ← neg_add_rev, add_comm, smul_neg]

/-- Oscillatory L-POD Galerkin ROM trajectory on `Fin 2 × Fin 1` (`ω = 6 / 25`). -/
noncomputable def witnessLPODTrajectory (t : ℝ) (p : Fin 2 × Fin 1) : ℝ :=
  if p.1 = 0 then Real.cos (6 / 25 * t) else -Real.sin (6 / 25 * t)

/-- Definitional expansion of `witnessLPODTrajectory`. -/
theorem witnessLPODTrajectory_def (t : ℝ) (p : Fin 2 × Fin 1) :
    witnessLPODTrajectory t p =
      if p.1 = 0 then Real.cos (6 / 25 * t) else -Real.sin (6 / 25 * t) := rfl

/-- `witnessLPODTrajectory` is non-stationary in time. -/
theorem witnessLPODTrajectory_nonconstant :
    witnessLPODTrajectory (25 * Real.pi / 12) ≠ witnessLPODTrajectory 0 := by
  intro heq; have h1 := congrFun heq ((1 : Fin 2), (0 : Fin 1))
  have harg : (6 / 25 : ℝ) * (25 * Real.pi / 12) = Real.pi / 2 := by ring
  simp only [witnessLPODTrajectory_def, Fin.one_eq_zero_iff, harg, Real.sin_pi_div_two,
    mul_zero, Real.sin_zero, neg_zero] at h1; norm_num at h1

/-- `witnessLPODTrajectory` solves the orthonormal L-POD Galerkin ROM ODE for `c = 1`. -/
theorem isROMSolution_witnessLPODTrajectory :
    IsROMSolution 1 witnessLPODBasis witnessLPODAdvection witnessLPODTrajectory := by
  have hA (i₁ i₂ : Fin 2) :
      romReducedOperator witnessLPODBasis witnessLPODAdvection (i₁, 0) (i₂, 0) =
        if i₁ = 0 ∧ i₂ = 1 then -6 / 25 else if i₁ = 1 ∧ i₂ = 0 then 6 / 25 else 0 := by
    rw [romReducedOperator_def, Matrix.mul_assoc, Matrix.mul_apply,
      ← finTwoProdEquivZModFour.sum_comp, Fintype.sum_prod_type]
    simp_rw [Matrix.transpose_apply, Matrix.mul_apply, ← finTwoProdEquivZModFour.sum_comp,
      Fintype.sum_prod_type, witnessLPODBasis_apply, witnessLPODAdvection_apply,
      finTwoProdEquivZModFour_def, witnessWaveWeight_def, centralDiffMatrix_apply]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    rcases fin_two_cases i₁ with rfl | rfl <;> rcases fin_two_cases i₂ with rfl | rfl <;>
      simp only [Fin.val_injective.eq_iff.symm, Fin.val_zero, Fin.val_one, zmod_eq_sub_iff,
        zmod_zero_natCast, zmod_one_natCast, zmod_ofNat_natCast, zmod_add_natCast,
        zmod_eq_natCast] <;> norm_num
  rw [isROMSolution_iff]; intro t
  rw [romEvolutionMatrix_eq_of_orthonormal 1 witnessLPODBasis_orthonormal, hasDerivAt_pi]
  intro ⟨i, b⟩; rw [fin_one_eq_zero b]
  have harg : HasDerivAt (fun s : ℝ ↦ (6 / 25 : ℝ) * s) (6 / 25) t := by
    simpa using (hasDerivAt_id t).const_mul (6 / 25 : ℝ)
  rcases fin_two_cases i with rfl | rfl
  · rw [show (fun s ↦ witnessLPODTrajectory s (0, 0)) = fun s ↦ Real.cos (6 / 25 * s) from rfl]
    refine ((Real.hasDerivAt_cos (6 / 25 * t)).comp t harg).congr_deriv ?_
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type]
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, hA, witnessLPODTrajectory_def,
      Fin.val_injective.eq_iff.symm, Fin.val_zero, Fin.val_one]; norm_num; ring
  · rw [show (fun s ↦ witnessLPODTrajectory s (1, 0)) = fun s ↦ -Real.sin (6 / 25 * s) by
      ext s; simp [witnessLPODTrajectory_def]]
    refine ((Real.hasDerivAt_sin (6 / 25 * t)).comp t harg).fun_neg.congr_deriv ?_
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type]
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, hA, witnessLPODTrajectory_def,
      Fin.val_injective.eq_iff.symm, Fin.val_zero, Fin.val_one]; norm_num; ring

/-- Strictly positive initial energy (`1 / 2`) of `witnessLPODTrajectory`. -/
theorem romEnergy_witnessLPODTrajectory_pos :
    0 < romEnergy 1 witnessLPODBasis (witnessLPODTrajectory 0) := by
  have hval : romEnergy 1 witnessLPODBasis (witnessLPODTrajectory 0) = 1 / 2 := by
    rw [romEnergy_eq_gram_quadraticForm,
      romGramMatrix_eq_one_of_orthonormal witnessLPODBasis_orthonormal, Matrix.one_mulVec]
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
      witnessLPODTrajectory_def, mul_zero, Real.cos_zero, Real.sin_zero,
      Fin.val_injective.eq_iff.symm, Fin.val_zero, Fin.val_one]; norm_num
  rw [hval]; norm_num

/-- Exact ROM energy conservation along `witnessLPODTrajectory`. -/
theorem romEnergy_witnessLPODTrajectory_conserved (t : ℝ) :
    romEnergy 1 witnessLPODBasis (witnessLPODTrajectory t) =
      romEnergy 1 witnessLPODBasis (witnessLPODTrajectory 0) :=
  romEnergy_conserved_of_orthonormal 1 1 witnessLPODBasis_orthonormal
    witnessLPODAdvection_transpose isROMSolution_witnessLPODTrajectory t

/-- Global IVP uniqueness identifies `witnessLPODTrajectory` with the closed-form
matrix-exponential ROM trajectory `romExpSol` starting at `witnessLPODTrajectory 0`. -/
theorem witnessLPODTrajectory_eq_romExpSol (t : ℝ) :
    witnessLPODTrajectory t =
      romExpSol 1 witnessLPODBasis witnessLPODAdvection (witnessLPODTrajectory 0) t :=
  isROMSolution_eq_romExpSol isROMSolution_witnessLPODTrajectory t

/-- Closed-form matrix-exponential ROM trajectory instantiation on the non-overlapping L-POD
basis. -/
theorem isROMSolution_witnessLPOD_romExpSol (a₀ : Fin 2 × Fin 1 → ℝ) :
    IsROMSolution 1 witnessLPODBasis witnessLPODAdvection
      (romExpSol 1 witnessLPODBasis witnessLPODAdvection a₀) :=
  isROMSolution_romExpSol 1 witnessLPODBasis witnessLPODAdvection a₀

/-- Exact continuous-time ROM energy conservation along `romExpSol` on the non-overlapping L-POD
basis for any initial reduced coordinates `a₀`. -/
theorem romEnergy_witnessLPOD_romExpSol_conserved (a₀ : Fin 2 × Fin 1 → ℝ) (t : ℝ) :
    romEnergy 1 witnessLPODBasis
        (romExpSol 1 witnessLPODBasis witnessLPODAdvection a₀ t) =
      romEnergy 1 witnessLPODBasis a₀ :=
  romEnergy_romExpSol_conserved_of_orthonormal 1 1 witnessLPODBasis_orthonormal
    witnessLPODAdvection_transpose a₀ t

end LPODWitness

/-! ### 3. 1D LO-POD Sine-Squared Kernel Partition of Unity & Recovery (`I = 3, L = 2π`) -/

section LOPODKernelWitness

/-- Nonnegativity of the `I = 3` periodic sine-squared LO-POD kernel on `[0, 2π)`. -/
theorem witness_lopodKernel1D_nonneg (i : ZMod 3) (x : ℝ) :
    0 ≤ lopodKernel1D 3 (2 * Real.pi) i x :=
  lopodKernel1D_nonneg 3 (2 * Real.pi) i x

/-- Exact partition of unity `∑ i : ZMod 3, lopodKernel1D 3 (2π) i x = 1` for every `x : ℝ`. -/
theorem witness_sum_lopodKernel1D_eq_one (x : ℝ) :
    ∑ i : ZMod 3, lopodKernel1D 3 (2 * Real.pi) i x = 1 :=
  sum_lopodKernel1D_eq_one (by decide : 2 ≤ 3) (2 * Real.pi) x

/-- Strict interior overlap at `x = π / 3`: weights `1 / 2`, `0`, and `1 / 2` across `ZMod 3`. -/
theorem witness_lopodKernel1D_pi_div_three :
    lopodKernel1D 3 (2 * Real.pi) 0 (Real.pi / 3) = 1 / 2 ∧
      lopodKernel1D 3 (2 * Real.pi) 1 (Real.pi / 3) = 0 ∧
      lopodKernel1D 3 (2 * Real.pi) 2 (Real.pi / 3) = 1 / 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hquot : (Real.pi / 3) / (2 * Real.pi / (3 : ℝ)) = 1 / 2 := by field_simp [hpi]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [lopodKernel1D_def]; dsimp only; rw [zmod3_val_zero]; push_cast
    rw [hquot, show ((1 / 2 - 0) / (3 : ℝ)) = 1 / 6 by norm_num,
      Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩,
      show (1 / 6 : ℝ) * 3 = 1 / 2 by norm_num, unitSinKernel_eq_ite,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by norm_num, by norm_num⟩ h),
      show Real.pi * (1 / 2) / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four, div_pow, hsq]
    norm_num
  · rw [lopodKernel1D_def]; dsimp only; rw [zmod3_val_one]; push_cast
    rw [hquot, show ((1 / 2 - 1) / (3 : ℝ)) = 5 / 6 + ((-1 : ℤ) : ℝ) by norm_num,
      Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩,
      show (5 / 6 : ℝ) * 3 = 5 / 2 by norm_num, unitSinKernel_eq_ite,
      ite_eq_right_iff.mpr (fun h ↦ by exfalso; linarith [h.2])]
  · rw [lopodKernel1D_def]; dsimp only; rw [zmod3_val_two]; push_cast
    rw [hquot, show ((1 / 2 - 2) / (3 : ℝ)) = 1 / 2 + ((-1 : ℤ) : ℝ) by norm_num,
      Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩,
      show (1 / 2 : ℝ) * 3 = 3 / 2 by norm_num, unitSinKernel_eq_ite,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by norm_num, by norm_num⟩ h),
      show Real.pi * (3 / 2) / 2 = Real.pi / 4 + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two, Real.cos_pi_div_four, div_pow, hsq]
    norm_num

/-- Non-constant finite-difference state vector `c_g = g - 2` on `[0, 2π)`. -/
def witnessFDState (g : Fin 6) : ℝ := (g.val : ℝ) - 2

/-- Definitional expansion of `witnessFDState`. -/
theorem witnessFDState_def (g : Fin 6) : witnessFDState g = (g.val : ℝ) - 2 := rfl

/-- `witnessFDState` is genuinely non-constant across grid cells. -/
theorem witnessFDState_nonconstant : witnessFDState 0 ≠ witnessFDState 1 := by
  simp only [witnessFDState_def, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]; norm_num

/-- Cell midpoint `x_g = (g + 1 / 2) * h` on the 6-point uniform grid of `[0, 2π)`. -/
noncomputable def witnessMidpoint (g : Fin 6) : ℝ :=
  ((g.val : ℝ) + 1 / 2) * gridSpacing (2 * Real.pi) 6

/-- Definitional expansion of `witnessMidpoint`. -/
theorem witnessMidpoint_def (g : Fin 6) :
    witnessMidpoint g = ((g.val : ℝ) + 1 / 2) * gridSpacing (2 * Real.pi) 6 := rfl

/-- Exact midpoint-rule coefficient recovery for `witnessFDState` across `ZMod 3`. -/
theorem witness_sum_lopodMidpointCoeff_eq (g : Fin 6) :
    ∑ i : ZMod 3, lopodKernel1D 3 (2 * Real.pi) i (witnessMidpoint g) * witnessFDState g =
      witnessFDState g :=
  sum_lopodMidpointCoeff_eq (by decide : 2 ≤ 3) (2 * Real.pi)
    (witnessMidpoint g) (witnessFDState g)

/-- Exact $L^2([0, 2π])$ box-basis post-processing recovery for `witnessFDState`. -/
theorem witness_sum_lopodPostProcessCoeff_fdBoxBasis_eq (g : Fin 6) :
    ∑ i : ZMod 3,
        lopodPostProcessCoeff (2 * Real.pi)
          (fdBoxBasis 6 (gridSpacing (2 * Real.pi) 6) g)
          (lopodKernel1D 3 (2 * Real.pi) i)
          (fdExpansion 6 witnessFDState (fdBoxBasis 6 (gridSpacing (2 * Real.pi) 6))) =
      witnessFDState g := by
  have hh : 0 < gridSpacing (2 * Real.pi) 6 := gridSpacing_pos (by positivity) 6
  have hlen : ((6 : ℕ) : ℝ) * gridSpacing (2 * Real.pi) 6 = 2 * Real.pi := by
    rw [gridSpacing_def]; ring
  simpa only [hlen] using
    sum_lopodPostProcessCoeff_fdBoxBasis_eq (I := 3) (by decide : 2 ≤ 3) hh witnessFDState g

end LOPODKernelWitness

end Papers.arxiv_2409_08793
