module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basdouri Imed, Jean Lerbet, Bouzid Mosbahi,
   "Quasi-Centroids and Quasi-Derivations of low-dimensional Zinbiel algebras",
   arXiv:2411.09532, https://arxiv.org/abs/2411.09532. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09532.LowDimAlgebras

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Matrix Characterizations of Derivations and Quasi-Derivations in Dimensions 2 and 3

Formalization of the Section 5 coordinate matrix equations for derivations and quasi-derivations
and the exact `Der(Z)` / `QDer(Z)` characterizations for all 2-dimensional and 3-dimensional
complex Zinbiel algebras, together with Case-2 standard-axiom disproofs of the erroneous matrix
tables in Theorems 5.1 and 5.2.

## Main results

- `mem_zinbielDer_endMatrixEquiv_iff`, `mem_zinbielQuasiDer_endMatrixEquiv_iff`: general `Fin n`
  structure-constant matrix equations for `Der(Z)` and `QDer(Z)`.
- `single_mem_zinbielCentralDeriv_of_center`, `single_mem_zinbielQuasiDer_of_center`,
  `single_diag_mem_zinbielQuasiDer_of_center`: elementary matrices mapping into `C(Z)` belong to
  `C_d(Z)` and `QDer(Z)`.
- `mem_zinbielDer_z2Zero_iff`..`mem_zinbielQuasiDer_z3Seven_iff`: exact `↔` matrix
  characterizations of `Der` and `QDer` for `z2Zero ℂ`, `z2One ℂ`, and `z3One ℂ`–`z3Seven ℂ`.
- `thm_5_1_qder_disproof`, `thm_5_2_der_disproof`, `thm_5_2_qder_disproof`: Case-2 standard-axiom
  refutations of the erroneous `Der` and `QDer` tables in Theorems 5.1 and 5.2.

## Source correspondence

- `main.tex` (`arXiv:2411.09532`), Section 5 (L871–1021):
  - L873–874: coordinate equations for `QDer(Z)` (true).
  - L876–897 (Theorem 5.1): 2D `Der` (true) and `QDer` (refuted).
  - L899–1020 (Theorem 5.2): 3D `Der` (partially refuted) and `QDer` (all 8 rows refuted).

## Formalization notes

See `Papers/arxiv_2411_09532/README.md` (`## Refuted Key Results`) for Case-2 refutations of
Theorems 5.1 and 5.2.
-/

public section

namespace Papers.arxiv_2411_09532

section GeneralMatrixEquations

private theorem prec_mul_val {n : ℕ} {R : Type*} [CommRing R]
    {Z : ZinbielAlgebra R (Fin n → R)} {γ : Fin n → Fin n → Fin n → R}
    (hZ : ∀ x y : Fin n → R, Z.prec x y = structBil γ x y)
    (x y : algRing Z) : (x * y).val = structBil γ x.val y.val :=
  (LinearMap.BilinAlg.mul_val x y).trans (hZ x.val y.val)

private theorem algRing_sum_val {n : ℕ} {R : Type*} [CommRing R]
    (Z : ZinbielAlgebra R (Fin n → R)) (s : Finset (Fin n)) (f : Fin n → algRing Z) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, LinearMap.BilinAlg.add_val, ih]

private theorem structBasis_mul_eq_sum {n : ℕ} {R : Type*} [CommRing R]
    {Z : ZinbielAlgebra R (Fin n → R)} {γ : Fin n → Fin n → Fin n → R}
    (hZ : ∀ x y : Fin n → R, Z.prec x y = structBil γ x y) (i j : Fin n) :
    structBasis Z i * structBasis Z j = ∑ k : Fin n, γ i j k • structBasis Z k := by
  conv_lhs => rw [← (structBasis Z).sum_repr (structBasis Z i * structBasis Z j)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [structBasis_repr, prec_mul_val hZ, structBasis_val, structBasis_val, structBil_basis]

private theorem quasiDer_rel_iff_basis {n : ℕ} {R : Type*} [CommRing R]
    (Z : ZinbielAlgebra R (Fin n → R)) (d d' : Module.End R (algRing Z)) :
    (∀ p q : algRing Z, d p * q + p * d q = d' (p * q)) ↔
      ∀ i j : Fin n,
        d (structBasis Z i) * structBasis Z j + structBasis Z i * d (structBasis Z j) =
          d' (structBasis Z i * structBasis Z j) := by
  constructor
  · intro h i j
    exact h (structBasis Z i) (structBasis Z j)
  · intro h p q
    conv_lhs => rw [← (structBasis Z).sum_repr p, ← (structBasis Z).sum_repr q]
    conv_rhs => rw [← (structBasis Z).sum_repr p, ← (structBasis Z).sum_repr q]
    simp only [map_sum, map_smul]
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_add, ← smul_add, h i j]

private theorem basis_left_mul_coord {n : ℕ} {R : Type*} [CommRing R]
    {Z : ZinbielAlgebra R (Fin n → R)} {γ : Fin n → Fin n → Fin n → R}
    (hZ : ∀ x y : Fin n → R, Z.prec x y = structBil γ x y)
    (d : Module.End R (algRing Z)) (i j p : Fin n) :
    (d (structBasis Z i) * structBasis Z j).val p =
      ∑ k : Fin n, endMatrixEquiv Z d k i * γ k j p := by
  rw [prec_mul_val hZ, structBil_apply, structBasis_val]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp [endMatrixEquiv_apply]
  · intro b _ hbj; simp [hbj]
  · simp

private theorem basis_right_mul_coord {n : ℕ} {R : Type*} [CommRing R]
    {Z : ZinbielAlgebra R (Fin n → R)} {γ : Fin n → Fin n → Fin n → R}
    (hZ : ∀ x y : Fin n → R, Z.prec x y = structBil γ x y)
    (d : Module.End R (algRing Z)) (i j p : Fin n) :
    (structBasis Z i * d (structBasis Z j)).val p =
      ∑ k : Fin n, endMatrixEquiv Z d k j * γ i k p := by
  rw [prec_mul_val hZ, structBil_apply, structBasis_val, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [endMatrixEquiv_apply, mul_comm]
  · intro a _ hai; simp [hai]
  · simp

private theorem basis_target_mul_coord {n : ℕ} {R : Type*} [CommRing R]
    {Z : ZinbielAlgebra R (Fin n → R)} {γ : Fin n → Fin n → Fin n → R}
    (hZ : ∀ x y : Fin n → R, Z.prec x y = structBil γ x y)
    (d' : Module.End R (algRing Z)) (i j p : Fin n) :
    (d' (structBasis Z i * structBasis Z j)).val p =
      ∑ k : Fin n, γ i j k * endMatrixEquiv Z d' p k := by
  rw [structBasis_mul_eq_sum hZ, map_sum, algRing_sum_val, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, LinearMap.BilinAlg.smul_val, Pi.smul_apply, smul_eq_mul, endMatrixEquiv_apply]

private theorem quasiDer_rel_iff_matrix {n : ℕ} {R : Type*} [CommRing R]
    {Z : ZinbielAlgebra R (Fin n → R)} {γ : Fin n → Fin n → Fin n → R}
    (hZ : ∀ x y : Fin n → R, Z.prec x y = structBil γ x y)
    (d d' : Module.End R (algRing Z)) :
    (∀ p q : algRing Z, d p * q + p * d q = d' (p * q)) ↔
      ∀ i j p : Fin n,
        ∑ k : Fin n,
          (endMatrixEquiv Z d k i * γ k j p + endMatrixEquiv Z d k j * γ i k p -
            γ i j k * endMatrixEquiv Z d' p k) = 0 := by
  rw [quasiDer_rel_iff_basis Z d d']
  constructor
  · intro h i j p
    have hp := congrArg (fun x : algRing Z ↦ x.val p) (h i j)
    rw [LinearMap.BilinAlg.add_val, Pi.add_apply, basis_left_mul_coord hZ,
      basis_right_mul_coord hZ, basis_target_mul_coord hZ] at hp
    have hsub := sub_eq_zero.mpr hp
    simpa only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] using hsub
  · intro h i j
    ext p
    have hp := h i j p
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, sub_eq_zero] at hp
    rw [LinearMap.BilinAlg.add_val, Pi.add_apply, basis_left_mul_coord hZ,
      basis_right_mul_coord hZ, basis_target_mul_coord hZ]
    exact hp

private theorem mem_zinbielDer_of_prec {n : ℕ} {R : Type*} [CommRing R]
    (Z : ZinbielAlgebra R (Fin n → R)) (γ : Fin n → Fin n → Fin n → R)
    (hZ : ∀ x y : Fin n → R, Z.prec x y = structBil γ x y)
    (d : Module.End R (algRing Z)) :
    d ∈ zinbielDer Z ↔
      ∀ i j p : Fin n,
        ∑ k : Fin n,
          (endMatrixEquiv Z d k i * γ k j p + endMatrixEquiv Z d k j * γ i k p -
            γ i j k * endMatrixEquiv Z d p k) = 0 := by
  rw [mem_zinbielDer_iff]
  simpa only [eq_comm] using quasiDer_rel_iff_matrix hZ d d

private theorem mem_zinbielQuasiDer_of_prec {n : ℕ} {R : Type*} [CommRing R]
    (Z : ZinbielAlgebra R (Fin n → R)) (γ : Fin n → Fin n → Fin n → R)
    (hZ : ∀ x y : Fin n → R, Z.prec x y = structBil γ x y)
    (d : Module.End R (algRing Z)) :
    d ∈ zinbielQuasiDer Z ↔
      ∃ D' : Matrix (Fin n) (Fin n) R,
        ∀ i j p : Fin n,
          ∑ k : Fin n,
            (endMatrixEquiv Z d k i * γ k j p + endMatrixEquiv Z d k j * γ i k p -
              γ i j k * D' p k) = 0 := by
  rw [mem_zinbielQuasiDer_iff, isQuasiDeriv_iff]
  constructor
  · rintro ⟨d', hd'⟩
    exact ⟨endMatrixEquiv Z d', (quasiDer_rel_iff_matrix hZ d d').mp hd'⟩
  · rintro ⟨D', hD'⟩
    refine ⟨(endMatrixEquiv Z).symm D', (quasiDer_rel_iff_matrix hZ d _).mpr fun i j p ↦ ?_⟩
    simpa only [AlgEquiv.apply_symm_apply] using hD' i j p

/-- Matrix characterization of `Der(Z)` for a structure-constant Zinbiel algebra
`structZinbiel γ hγ`. -/
theorem mem_zinbielDer_endMatrixEquiv_iff {n : ℕ} {R : Type*} [CommRing R]
    {γ : Fin n → Fin n → Fin n → R} {hγ : IsZinbielOp (structBil γ)}
    (d : Module.End R (algRing (structZinbiel γ hγ))) :
    d ∈ zinbielDer (structZinbiel γ hγ) ↔
      ∀ i j p : Fin n,
        ∑ k : Fin n,
          (endMatrixEquiv (structZinbiel γ hγ) d k i * γ k j p +
            endMatrixEquiv (structZinbiel γ hγ) d k j * γ i k p -
            γ i j k * endMatrixEquiv (structZinbiel γ hγ) d p k) = 0 :=
  mem_zinbielDer_of_prec (structZinbiel γ hγ) γ
    (fun x y ↦ LinearMap.congr_fun (LinearMap.congr_fun (structZinbiel_prec γ hγ) x) y) d

/-- Matrix characterization of `QDer(Z)` for a structure-constant Zinbiel algebra
`structZinbiel γ hγ`, confirming the Section 5 defining linear system. -/
theorem mem_zinbielQuasiDer_endMatrixEquiv_iff {n : ℕ} {R : Type*} [CommRing R]
    {γ : Fin n → Fin n → Fin n → R} {hγ : IsZinbielOp (structBil γ)}
    (d : Module.End R (algRing (structZinbiel γ hγ))) :
    d ∈ zinbielQuasiDer (structZinbiel γ hγ) ↔
      ∃ D' : Matrix (Fin n) (Fin n) R,
        ∀ i j p : Fin n,
          ∑ k : Fin n,
            (endMatrixEquiv (structZinbiel γ hγ) d k i * γ k j p +
              endMatrixEquiv (structZinbiel γ hγ) d k j * γ i k p -
              γ i j k * D' p k) = 0 :=
  mem_zinbielQuasiDer_of_prec (structZinbiel γ hγ) γ
    (fun x y ↦ LinearMap.congr_fun (LinearMap.congr_fun (structZinbiel_prec γ hγ) x) y) d

/-- If the basis vector `e_r` lies in the annihilator center `C(Z)`, then every elementary matrix
`E_{r,s}` belongs to the central derivations `C_d(Z)`. -/
theorem single_mem_zinbielCentralDeriv_of_center {n : ℕ} {R : Type*} [CommRing R]
    (Z : ZinbielAlgebra R (Fin n → R)) {r : Fin n} (hr : structBasis Z r ∈ zinbielCenter Z)
    (s : Fin n) :
    (endMatrixEquiv Z).symm (Matrix.single r s (1 : R)) ∈ zinbielCentralDeriv Z := by
  rw [mem_zinbielCentralDeriv_iff_mem_center]
  intro x
  have hval : (endMatrixEquiv Z).symm (Matrix.single r s (1 : R)) x =
      x.val s • structBasis Z r := by
    ext i
    rw [endMatrixEquiv_symm_apply, LinearMap.BilinAlg.smul_val, Pi.smul_apply, smul_eq_mul,
      structBasis_val]
    by_cases hir : r = i
    · subst hir
      rw [Finset.sum_eq_single s]
      · simp
      · intro j _ hjs; simp [hjs.symm]
      · simp
    · simp only [Matrix.single_apply, hir, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      simp [Ne.symm hir]
  rw [hval]
  exact Submodule.smul_mem _ _ hr

/-- If the basis vector `e_r` lies in `C(Z)`, then every elementary matrix `E_{r,s}` belongs to
`QDer(Z)`. -/
theorem single_mem_zinbielQuasiDer_of_center {n : ℕ} {R : Type*} [CommRing R]
    (Z : ZinbielAlgebra R (Fin n → R)) {r : Fin n} (hr : structBasis Z r ∈ zinbielCenter Z)
    (s : Fin n) :
    (endMatrixEquiv Z).symm (Matrix.single r s (1 : R)) ∈ zinbielQuasiDer Z := by
  have hcd := (isCentralDeriv_iff Z).mp
    ((mem_zinbielCentralDeriv_iff Z).mp (single_mem_zinbielCentralDeriv_of_center Z hr s))
  rw [mem_zinbielQuasiDer_iff, isQuasiDeriv_iff]
  refine ⟨0, fun p q ↦ ?_⟩
  simp only [(hcd p q).1, (hcd p q).2, add_zero, LinearMap.zero_apply]

/-- Diagonal specialization: if `e_r ∈ C(Z)`, then `E_{r,r} ∈ C_d(Z)` and `E_{r,r} ∈ QDer(Z)`. -/
theorem single_diag_mem_zinbielQuasiDer_of_center {n : ℕ} {R : Type*} [CommRing R]
    (Z : ZinbielAlgebra R (Fin n → R)) {r : Fin n} (hr : structBasis Z r ∈ zinbielCenter Z) :
    (endMatrixEquiv Z).symm (Matrix.single r r (1 : R)) ∈ zinbielCentralDeriv Z ∧
      (endMatrixEquiv Z).symm (Matrix.single r r (1 : R)) ∈ zinbielQuasiDer Z :=
  ⟨single_mem_zinbielCentralDeriv_of_center Z hr r, single_mem_zinbielQuasiDer_of_center Z hr r⟩

end GeneralMatrixEquations

section TwoDimCharacterizations

/-- Exact characterization of `Der(Z₂⁰)`: every linear endomorphism is a derivation. -/
theorem mem_zinbielDer_z2Zero_iff (d : Module.End ℂ (algRing (z2Zero ℂ))) :
    d ∈ zinbielDer (z2Zero ℂ) ↔ True := by
  rw [mem_zinbielDer_of_prec (z2Zero ℂ) (z2ZeroStruct ℂ) (z2Zero_prec_apply ℂ)]
  simp

/-- Exact characterization of `QDer(Z₂⁰)`: every linear endomorphism is a quasi-derivation. -/
theorem mem_zinbielQuasiDer_z2Zero_iff (d : Module.End ℂ (algRing (z2Zero ℂ))) :
    d ∈ zinbielQuasiDer (z2Zero ℂ) ↔ True := by
  rw [mem_zinbielQuasiDer_of_prec (z2Zero ℂ) (z2ZeroStruct ℂ) (z2Zero_prec_apply ℂ)]
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨0, fun _ _ _ ↦ by simp⟩⟩

/-- Exact characterization of `Der(Z₂¹)`. -/
theorem mem_zinbielDer_z2One_iff (d : Module.End ℂ (algRing (z2One ℂ))) :
    d ∈ zinbielDer (z2One ℂ) ↔
      endMatrixEquiv (z2One ℂ) d 0 1 = 0 ∧
        endMatrixEquiv (z2One ℂ) d 1 1 = 2 * endMatrixEquiv (z2One ℂ) d 0 0 := by
  rw [mem_zinbielDer_of_prec (z2One ℂ) (z2OneStruct ℂ) (z2One_prec_apply ℂ)]
  constructor
  · intro h
    have h011 : endMatrixEquiv (z2One ℂ) d 0 1 = 0 := by
      simpa [-endMatrixEquiv_apply] using h 0 1 1
    have h001 : endMatrixEquiv (z2One ℂ) d 0 0 + endMatrixEquiv (z2One ℂ) d 0 0 -
        endMatrixEquiv (z2One ℂ) d 1 1 = 0 := by
      simpa [-endMatrixEquiv_apply, Fin.sum_univ_two] using h 0 0 1
    refine ⟨h011, ?_⟩
    linear_combination -h001
  · rintro ⟨h01, h11⟩ i j p
    fin_cases i <;> fin_cases j <;> fin_cases p <;>
      simp [-endMatrixEquiv_apply, Fin.sum_univ_two, h01, h11]; ring

/-- Exact characterization of `QDer(Z₂¹)`: only entry `(0, 1)` must vanish. -/
theorem mem_zinbielQuasiDer_z2One_iff (d : Module.End ℂ (algRing (z2One ℂ))) :
    d ∈ zinbielQuasiDer (z2One ℂ) ↔ endMatrixEquiv (z2One ℂ) d 0 1 = 0 := by
  rw [mem_zinbielQuasiDer_of_prec (z2One ℂ) (z2OneStruct ℂ) (z2One_prec_apply ℂ)]
  constructor
  · rintro ⟨D', h⟩
    simpa [-endMatrixEquiv_apply] using h 0 1 1
  · intro h01
    refine ⟨Matrix.single 1 1 (2 * endMatrixEquiv (z2One ℂ) d 0 0), fun i j p ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> fin_cases p <;>
      simp [-endMatrixEquiv_apply, Fin.sum_univ_two, h01]; ring

end TwoDimCharacterizations

section ThreeDimCharacterizations

/-- Exact characterization of `Der(Z₃¹)`: every linear endomorphism is a derivation. -/
theorem mem_zinbielDer_z3One_iff (d : Module.End ℂ (algRing (z3One ℂ))) :
    d ∈ zinbielDer (z3One ℂ) ↔ True := by
  rw [mem_zinbielDer_of_prec (z3One ℂ) (z3OneStruct ℂ) (z3One_prec_apply ℂ)]
  simp

/-- Exact characterization of `QDer(Z₃¹)`: every linear endomorphism is a quasi-derivation. -/
theorem mem_zinbielQuasiDer_z3One_iff (d : Module.End ℂ (algRing (z3One ℂ))) :
    d ∈ zinbielQuasiDer (z3One ℂ) ↔ True := by
  rw [mem_zinbielQuasiDer_of_prec (z3One ℂ) (z3OneStruct ℂ) (z3One_prec_apply ℂ)]
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨0, fun _ _ _ ↦ by simp⟩⟩

/-- Exact characterization of `Der(Z₃²)`. -/
theorem mem_zinbielDer_z3Two_iff (d : Module.End ℂ (algRing (z3Two ℂ))) :
    d ∈ zinbielDer (z3Two ℂ) ↔
      endMatrixEquiv (z3Two ℂ) d 0 1 = 0 ∧
        endMatrixEquiv (z3Two ℂ) d 0 2 = 0 ∧
        endMatrixEquiv (z3Two ℂ) d 1 2 = 0 ∧
        endMatrixEquiv (z3Two ℂ) d 2 2 = 2 * endMatrixEquiv (z3Two ℂ) d 0 0 := by
  rw [mem_zinbielDer_of_prec (z3Two ℂ) (z3TwoStruct ℂ) (z3Two_prec_apply ℂ)]
  constructor
  · intro h
    have h012 : endMatrixEquiv (z3Two ℂ) d 0 1 = 0 := by
      simpa [-endMatrixEquiv_apply] using h 0 1 2
    have h022 : endMatrixEquiv (z3Two ℂ) d 0 2 = 0 := by
      simpa [-endMatrixEquiv_apply] using h 0 2 2
    have h001 : endMatrixEquiv (z3Two ℂ) d 1 2 = 0 := by
      simpa [-endMatrixEquiv_apply] using h 0 0 1
    have h002 : endMatrixEquiv (z3Two ℂ) d 0 0 + endMatrixEquiv (z3Two ℂ) d 0 0 -
        endMatrixEquiv (z3Two ℂ) d 2 2 = 0 := by
      simpa [-endMatrixEquiv_apply, Fin.sum_univ_three] using h 0 0 2
    refine ⟨h012, h022, h001, ?_⟩
    linear_combination -h002
  · rintro ⟨h01, h02, h12, h22⟩ i j p
    fin_cases i <;> fin_cases j <;> fin_cases p <;>
      simp [-endMatrixEquiv_apply, Fin.sum_univ_three, h01, h02, h12, h22]; ring

/-- Exact characterization of `QDer(Z₃²)`. -/
theorem mem_zinbielQuasiDer_z3Two_iff (d : Module.End ℂ (algRing (z3Two ℂ))) :
    d ∈ zinbielQuasiDer (z3Two ℂ) ↔
      endMatrixEquiv (z3Two ℂ) d 0 1 = 0 ∧ endMatrixEquiv (z3Two ℂ) d 0 2 = 0 := by
  rw [mem_zinbielQuasiDer_of_prec (z3Two ℂ) (z3TwoStruct ℂ) (z3Two_prec_apply ℂ)]
  constructor
  · rintro ⟨D', h⟩
    have h012 : endMatrixEquiv (z3Two ℂ) d 0 1 = 0 := by
      simpa [-endMatrixEquiv_apply] using h 0 1 2
    have h022 : endMatrixEquiv (z3Two ℂ) d 0 2 = 0 := by
      simpa [-endMatrixEquiv_apply] using h 0 2 2
    exact ⟨h012, h022⟩
  · rintro ⟨h01, h02⟩
    refine ⟨Matrix.single 2 2 (2 * endMatrixEquiv (z3Two ℂ) d 0 0), fun i j p ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> fin_cases p <;>
      simp [-endMatrixEquiv_apply, Fin.sum_univ_three, h01, h02]; ring

/-- Exact characterization of `Der(Z₃³)`. -/
theorem mem_zinbielDer_z3Three_iff (d : Module.End ℂ (algRing (z3Three ℂ))) :
    d ∈ zinbielDer (z3Three ℂ) ↔
      endMatrixEquiv (z3Three ℂ) d 0 0 = endMatrixEquiv (z3Three ℂ) d 1 1 ∧
        endMatrixEquiv (z3Three ℂ) d 0 1 = -endMatrixEquiv (z3Three ℂ) d 1 0 ∧
        endMatrixEquiv (z3Three ℂ) d 0 2 = 0 ∧
        endMatrixEquiv (z3Three ℂ) d 1 2 = 0 ∧
        endMatrixEquiv (z3Three ℂ) d 2 2 = 2 * endMatrixEquiv (z3Three ℂ) d 1 1 := by
  rw [mem_zinbielDer_of_prec (z3Three ℂ) (z3ThreeStruct ℂ) (z3Three_prec_apply ℂ)]
  constructor
  · intro h
    have h002 : endMatrixEquiv (z3Three ℂ) d 0 0 + endMatrixEquiv (z3Three ℂ) d 0 0 -
        endMatrixEquiv (z3Three ℂ) d 2 2 = 0 := by
      simpa [-endMatrixEquiv_apply, Fin.sum_univ_three] using h 0 0 2
    have h112 : endMatrixEquiv (z3Three ℂ) d 1 1 + endMatrixEquiv (z3Three ℂ) d 1 1 -
        endMatrixEquiv (z3Three ℂ) d 2 2 = 0 := by
      simpa [-endMatrixEquiv_apply, Fin.sum_univ_three] using h 1 1 2
    have h012 : endMatrixEquiv (z3Three ℂ) d 0 1 + endMatrixEquiv (z3Three ℂ) d 1 0 = 0 := by
      simpa [-endMatrixEquiv_apply, Fin.sum_univ_three] using h 0 1 2
    have h022 : endMatrixEquiv (z3Three ℂ) d 0 2 = 0 := by
      simpa [-endMatrixEquiv_apply] using h 0 2 2
    have h122 : endMatrixEquiv (z3Three ℂ) d 1 2 = 0 := by
      simpa [-endMatrixEquiv_apply] using h 1 2 2
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have h00 : endMatrixEquiv (z3Three ℂ) d 0 0 = endMatrixEquiv (z3Three ℂ) d 1 1 := by
      have hd : (2 : ℂ) * (endMatrixEquiv (z3Three ℂ) d 0 0 -
          endMatrixEquiv (z3Three ℂ) d 1 1) = 0 := by
        linear_combination h002 - h112
      exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left h2)
    refine ⟨h00, ?_, h022, h122, ?_⟩
    · linear_combination h012
    · linear_combination -h112
  · rintro ⟨h00, h01, h02, h12, h22⟩ i j p
    fin_cases i <;> fin_cases j <;> fin_cases p <;>
      simp [-endMatrixEquiv_apply, Fin.sum_univ_three, h00, h01, h02, h12, h22] <;> ring

/-- Exact characterization of `QDer(Z₃³)`. -/
theorem mem_zinbielQuasiDer_z3Three_iff (d : Module.End ℂ (algRing (z3Three ℂ))) :
    d ∈ zinbielQuasiDer (z3Three ℂ) ↔
      endMatrixEquiv (z3Three ℂ) d 0 0 = endMatrixEquiv (z3Three ℂ) d 1 1 ∧
        endMatrixEquiv (z3Three ℂ) d 0 1 = -endMatrixEquiv (z3Three ℂ) d 1 0 ∧
        endMatrixEquiv (z3Three ℂ) d 0 2 = 0 ∧
        endMatrixEquiv (z3Three ℂ) d 1 2 = 0 := by
  rw [mem_zinbielQuasiDer_of_prec (z3Three ℂ) (z3ThreeStruct ℂ) (z3Three_prec_apply ℂ)]
  constructor
  · rintro ⟨D', h⟩
    have h002 : endMatrixEquiv (z3Three ℂ) d 0 0 + endMatrixEquiv (z3Three ℂ) d 0 0 -
        D' 2 2 = 0 := by
      simpa [-endMatrixEquiv_apply, Fin.sum_univ_three] using h 0 0 2
    have h112 : endMatrixEquiv (z3Three ℂ) d 1 1 + endMatrixEquiv (z3Three ℂ) d 1 1 -
        D' 2 2 = 0 := by
      simpa [-endMatrixEquiv_apply, Fin.sum_univ_three] using h 1 1 2
    have h012 : endMatrixEquiv (z3Three ℂ) d 0 1 + endMatrixEquiv (z3Three ℂ) d 1 0 = 0 := by
      simpa [-endMatrixEquiv_apply, Fin.sum_univ_three] using h 0 1 2
    have h022 : endMatrixEquiv (z3Three ℂ) d 0 2 = 0 := by
      simpa [-endMatrixEquiv_apply] using h 0 2 2
    have h122 : endMatrixEquiv (z3Three ℂ) d 1 2 = 0 := by
      simpa [-endMatrixEquiv_apply] using h 1 2 2
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have h00 : endMatrixEquiv (z3Three ℂ) d 0 0 = endMatrixEquiv (z3Three ℂ) d 1 1 := by
      have hd : (2 : ℂ) * (endMatrixEquiv (z3Three ℂ) d 0 0 -
          endMatrixEquiv (z3Three ℂ) d 1 1) = 0 := by
        linear_combination h002 - h112
      exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left h2)
    exact ⟨h00, by linear_combination h012, h022, h122⟩
  · rintro ⟨h00, h01, h02, h12⟩
    refine ⟨Matrix.single 2 2 (2 * endMatrixEquiv (z3Three ℂ) d 1 1), fun i j p ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> fin_cases p <;>
      simp [-endMatrixEquiv_apply, Fin.sum_univ_three, h00, h01, h02, h12] <;> ring

/-- Exact characterization of `Der(Z₃⁴)`. -/
theorem mem_zinbielDer_z3Four_iff (d : Module.End ℂ (algRing (z3Four ℂ))) :
    d ∈ zinbielDer (z3Four ℂ) ↔
      endMatrixEquiv (z3Four ℂ) d 0 0 + endMatrixEquiv (z3Four ℂ) d 1 1 =
          endMatrixEquiv (z3Four ℂ) d 2 2 ∧
        endMatrixEquiv (z3Four ℂ) d 0 2 = 0 ∧
        endMatrixEquiv (z3Four ℂ) d 1 2 = 0 := by
  rw [mem_zinbielDer_of_prec (z3Four ℂ) (z3FourStruct ℂ) (z3Four_prec_apply ℂ)]
  have h2inv : (2⁻¹ : ℂ) ≠ 0 := by norm_num
  constructor
  · intro h
    have h012 : endMatrixEquiv (z3Four ℂ) d 0 0 * 2⁻¹ +
        endMatrixEquiv (z3Four ℂ) d 1 1 * 2⁻¹ - 2⁻¹ * endMatrixEquiv (z3Four ℂ) d 2 2 = 0 := by
      simpa [-endMatrixEquiv_apply, Fin.sum_univ_three] using h 0 1 2
    have h02 : endMatrixEquiv (z3Four ℂ) d 0 2 = 0 := by
      simpa [-endMatrixEquiv_apply] using h 1 2 2
    have h12 : endMatrixEquiv (z3Four ℂ) d 1 2 = 0 := by
      simpa [-endMatrixEquiv_apply] using h 0 2 2
    have hdiag : (2⁻¹ : ℂ) * (endMatrixEquiv (z3Four ℂ) d 0 0 +
        endMatrixEquiv (z3Four ℂ) d 1 1 - endMatrixEquiv (z3Four ℂ) d 2 2) = 0 := by
      linear_combination h012
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hdiag).resolve_left h2inv), h02, h12⟩
  · rintro ⟨hdiag, h02, h12⟩ i j p
    fin_cases i <;> fin_cases j <;> fin_cases p <;>
      simp [-endMatrixEquiv_apply, Fin.sum_univ_three, h02, h12, ← hdiag] <;> ring

/-- Exact characterization of `QDer(Z₃⁴)`. -/
theorem mem_zinbielQuasiDer_z3Four_iff (d : Module.End ℂ (algRing (z3Four ℂ))) :
    d ∈ zinbielQuasiDer (z3Four ℂ) ↔
      endMatrixEquiv (z3Four ℂ) d 0 2 = 0 ∧ endMatrixEquiv (z3Four ℂ) d 1 2 = 0 := by
  rw [mem_zinbielQuasiDer_of_prec (z3Four ℂ) (z3FourStruct ℂ) (z3Four_prec_apply ℂ)]
  constructor
  · rintro ⟨D', h⟩
    have h02 : endMatrixEquiv (z3Four ℂ) d 0 2 = 0 := by
      simpa [-endMatrixEquiv_apply] using h 1 2 2
    have h12 : endMatrixEquiv (z3Four ℂ) d 1 2 = 0 := by
      simpa [-endMatrixEquiv_apply] using h 0 2 2
    exact ⟨h02, h12⟩
  · rintro ⟨h02, h12⟩
    refine ⟨Matrix.single 2 2
        (endMatrixEquiv (z3Four ℂ) d 0 0 + endMatrixEquiv (z3Four ℂ) d 1 1),
      fun i j p ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> fin_cases p <;>
      simp [-endMatrixEquiv_apply, Fin.sum_univ_three, h02, h12] <;> ring

/-- Exact characterization of `Der(Z₃⁵)`. -/
theorem mem_zinbielDer_z3Five_iff (d : Module.End ℂ (algRing (z3Five ℂ))) :
    d ∈ zinbielDer (z3Five ℂ) ↔
      endMatrixEquiv (z3Five ℂ) d 0 0 + endMatrixEquiv (z3Five ℂ) d 1 1 =
          endMatrixEquiv (z3Five ℂ) d 2 2 ∧
        endMatrixEquiv (z3Five ℂ) d 0 1 = 0 ∧
        endMatrixEquiv (z3Five ℂ) d 1 0 = 0 ∧
        endMatrixEquiv (z3Five ℂ) d 0 2 = 0 ∧
        endMatrixEquiv (z3Five ℂ) d 1 2 = 0 := by
  rw [mem_zinbielDer_of_prec (z3Five ℂ) (z3FiveStruct ℂ) (z3Five_prec_apply ℂ)]
  constructor
  · intro h
    have h102 : endMatrixEquiv (z3Five ℂ) d 0 0 + endMatrixEquiv (z3Five ℂ) d 1 1 -
        endMatrixEquiv (z3Five ℂ) d 2 2 = 0 := by
      simpa [-endMatrixEquiv_apply, Fin.sum_univ_three] using h 1 0 2
    have h112 : endMatrixEquiv (z3Five ℂ) d 0 1 = 0 := by
      simpa [-endMatrixEquiv_apply] using h 1 1 2
    have h002 : endMatrixEquiv (z3Five ℂ) d 1 0 = 0 := by
      simpa [-endMatrixEquiv_apply] using h 0 0 2
    have h122 : endMatrixEquiv (z3Five ℂ) d 0 2 = 0 := by
      simpa [-endMatrixEquiv_apply] using h 1 2 2
    have h202 : endMatrixEquiv (z3Five ℂ) d 1 2 = 0 := by
      simpa [-endMatrixEquiv_apply] using h 2 0 2
    exact ⟨by linear_combination h102, h112, h002, h122, h202⟩
  · rintro ⟨hdiag, h01, h10, h02, h12⟩ i j p
    fin_cases i <;> fin_cases j <;> fin_cases p <;>
      simp [-endMatrixEquiv_apply, Fin.sum_univ_three, h01, h10, h02, h12, ← hdiag]

/-- Exact characterization of `QDer(Z₃⁵)`. -/
theorem mem_zinbielQuasiDer_z3Five_iff (d : Module.End ℂ (algRing (z3Five ℂ))) :
    d ∈ zinbielQuasiDer (z3Five ℂ) ↔
      endMatrixEquiv (z3Five ℂ) d 0 1 = 0 ∧
        endMatrixEquiv (z3Five ℂ) d 1 0 = 0 ∧
        endMatrixEquiv (z3Five ℂ) d 0 2 = 0 ∧
        endMatrixEquiv (z3Five ℂ) d 1 2 = 0 := by
  rw [mem_zinbielQuasiDer_of_prec (z3Five ℂ) (z3FiveStruct ℂ) (z3Five_prec_apply ℂ)]
  constructor
  · rintro ⟨D', h⟩
    have h112 : endMatrixEquiv (z3Five ℂ) d 0 1 = 0 := by
      simpa [-endMatrixEquiv_apply] using h 1 1 2
    have h002 : endMatrixEquiv (z3Five ℂ) d 1 0 = 0 := by
      simpa [-endMatrixEquiv_apply] using h 0 0 2
    have h122 : endMatrixEquiv (z3Five ℂ) d 0 2 = 0 := by
      simpa [-endMatrixEquiv_apply] using h 1 2 2
    have h202 : endMatrixEquiv (z3Five ℂ) d 1 2 = 0 := by
      simpa [-endMatrixEquiv_apply] using h 2 0 2
    exact ⟨h112, h002, h122, h202⟩
  · rintro ⟨h01, h10, h02, h12⟩
    refine ⟨Matrix.single 2 2
        (endMatrixEquiv (z3Five ℂ) d 0 0 + endMatrixEquiv (z3Five ℂ) d 1 1),
      fun i j p ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> fin_cases p <;>
      simp [-endMatrixEquiv_apply, Fin.sum_univ_three, h01, h10, h02, h12]

/-- Exact characterization of `Der(Z₃⁶(λ))` for arbitrary `λ : ℂ`. -/
theorem mem_zinbielDer_z3Six_iff (lam : ℂ) (d : Module.End ℂ (algRing (z3Six ℂ lam))) :
    d ∈ zinbielDer (z3Six ℂ lam) ↔
      endMatrixEquiv (z3Six ℂ lam) d 0 0 =
          endMatrixEquiv (z3Six ℂ lam) d 2 2 - endMatrixEquiv (z3Six ℂ lam) d 1 1 ∧
        endMatrixEquiv (z3Six ℂ lam) d 0 1 =
          lam * (endMatrixEquiv (z3Six ℂ lam) d 2 2 -
            2 * endMatrixEquiv (z3Six ℂ lam) d 1 1) ∧
        endMatrixEquiv (z3Six ℂ lam) d 1 0 =
          -endMatrixEquiv (z3Six ℂ lam) d 2 2 + 2 * endMatrixEquiv (z3Six ℂ lam) d 1 1 ∧
        endMatrixEquiv (z3Six ℂ lam) d 0 2 = 0 ∧
        endMatrixEquiv (z3Six ℂ lam) d 1 2 = 0 := by
  rw [mem_zinbielDer_of_prec (z3Six ℂ lam) (z3SixStruct ℂ lam) (z3Six_prec_apply ℂ lam)]
  constructor
  · intro h
    have h202 : endMatrixEquiv (z3Six ℂ lam) d 0 2 = 0 := by
      simpa [-endMatrixEquiv_apply] using h 2 0 2
    have h022 : endMatrixEquiv (z3Six ℂ lam) d 0 2 + endMatrixEquiv (z3Six ℂ lam) d 1 2 = 0 := by
      simpa [-endMatrixEquiv_apply, Fin.sum_univ_three] using h 0 2 2
    have h102 : endMatrixEquiv (z3Six ℂ lam) d 0 1 +
        endMatrixEquiv (z3Six ℂ lam) d 1 0 * lam = 0 := by
      simpa [-endMatrixEquiv_apply, Fin.sum_univ_three] using h 1 0 2
    have h002 : endMatrixEquiv (z3Six ℂ lam) d 0 0 + endMatrixEquiv (z3Six ℂ lam) d 0 0 +
        endMatrixEquiv (z3Six ℂ lam) d 1 0 - endMatrixEquiv (z3Six ℂ lam) d 2 2 = 0 := by
      simpa [-endMatrixEquiv_apply, Fin.sum_univ_three] using h 0 0 2
    have h012 : endMatrixEquiv (z3Six ℂ lam) d 0 0 + endMatrixEquiv (z3Six ℂ lam) d 0 1 +
        (endMatrixEquiv (z3Six ℂ lam) d 1 0 * lam + endMatrixEquiv (z3Six ℂ lam) d 1 1) -
        endMatrixEquiv (z3Six ℂ lam) d 2 2 = 0 := by
      simpa [-endMatrixEquiv_apply, Fin.sum_univ_three] using h 0 1 2
    have h12 : endMatrixEquiv (z3Six ℂ lam) d 1 2 = 0 := by linear_combination h022 - h202
    have h01 : endMatrixEquiv (z3Six ℂ lam) d 0 1 =
        -lam * endMatrixEquiv (z3Six ℂ lam) d 1 0 := by
      linear_combination h102
    have h00 : endMatrixEquiv (z3Six ℂ lam) d 0 0 =
        endMatrixEquiv (z3Six ℂ lam) d 2 2 - endMatrixEquiv (z3Six ℂ lam) d 1 1 := by
      linear_combination h012 - h102
    have h10 : endMatrixEquiv (z3Six ℂ lam) d 1 0 =
        -endMatrixEquiv (z3Six ℂ lam) d 2 2 + 2 * endMatrixEquiv (z3Six ℂ lam) d 1 1 := by
      linear_combination h002 - 2 * h00
    refine ⟨h00, ?_, h10, h202, h12⟩
    rw [h01, h10]
    ring
  · rintro ⟨h00, h01, h10, h02, h12⟩ i j p
    fin_cases i <;> fin_cases j <;> fin_cases p <;>
      simp [-endMatrixEquiv_apply, Fin.sum_univ_three, h00, h01, h10, h02, h12] <;> ring

/-- Exact characterization of `Der(Z₃⁶(0))`. -/
theorem mem_zinbielDer_z3Six_zero_iff (d : Module.End ℂ (algRing (z3Six ℂ 0))) :
    d ∈ zinbielDer (z3Six ℂ 0) ↔
      endMatrixEquiv (z3Six ℂ 0) d 0 0 =
          endMatrixEquiv (z3Six ℂ 0) d 2 2 - endMatrixEquiv (z3Six ℂ 0) d 1 1 ∧
        endMatrixEquiv (z3Six ℂ 0) d 0 1 = 0 ∧
        endMatrixEquiv (z3Six ℂ 0) d 1 0 =
          -endMatrixEquiv (z3Six ℂ 0) d 2 2 + 2 * endMatrixEquiv (z3Six ℂ 0) d 1 1 ∧
        endMatrixEquiv (z3Six ℂ 0) d 0 2 = 0 ∧
        endMatrixEquiv (z3Six ℂ 0) d 1 2 = 0 := by
  simpa using mem_zinbielDer_z3Six_iff 0 d

/-- Exact characterization of `QDer(Z₃⁶(λ))` for arbitrary `λ : ℂ`. -/
theorem mem_zinbielQuasiDer_z3Six_iff (lam : ℂ) (d : Module.End ℂ (algRing (z3Six ℂ lam))) :
    d ∈ zinbielQuasiDer (z3Six ℂ lam) ↔
      endMatrixEquiv (z3Six ℂ lam) d 0 2 = 0 ∧
        endMatrixEquiv (z3Six ℂ lam) d 1 2 = 0 ∧
        endMatrixEquiv (z3Six ℂ lam) d 1 0 =
          endMatrixEquiv (z3Six ℂ lam) d 1 1 - endMatrixEquiv (z3Six ℂ lam) d 0 0 ∧
        endMatrixEquiv (z3Six ℂ lam) d 0 1 =
          -lam * (endMatrixEquiv (z3Six ℂ lam) d 1 1 - endMatrixEquiv (z3Six ℂ lam) d 0 0) := by
  rw [mem_zinbielQuasiDer_of_prec (z3Six ℂ lam) (z3SixStruct ℂ lam) (z3Six_prec_apply ℂ lam)]
  constructor
  · rintro ⟨D', h⟩
    have h202 : endMatrixEquiv (z3Six ℂ lam) d 0 2 = 0 := by
      simpa [-endMatrixEquiv_apply] using h 2 0 2
    have h022 : endMatrixEquiv (z3Six ℂ lam) d 0 2 + endMatrixEquiv (z3Six ℂ lam) d 1 2 = 0 := by
      simpa [-endMatrixEquiv_apply, Fin.sum_univ_three] using h 0 2 2
    have h102 : endMatrixEquiv (z3Six ℂ lam) d 0 1 +
        endMatrixEquiv (z3Six ℂ lam) d 1 0 * lam = 0 := by
      simpa [-endMatrixEquiv_apply, Fin.sum_univ_three] using h 1 0 2
    have h002 : endMatrixEquiv (z3Six ℂ lam) d 0 0 + endMatrixEquiv (z3Six ℂ lam) d 0 0 +
        endMatrixEquiv (z3Six ℂ lam) d 1 0 - D' 2 2 = 0 := by
      simpa [-endMatrixEquiv_apply, Fin.sum_univ_three] using h 0 0 2
    have h012 : endMatrixEquiv (z3Six ℂ lam) d 0 0 + endMatrixEquiv (z3Six ℂ lam) d 0 1 +
        (endMatrixEquiv (z3Six ℂ lam) d 1 0 * lam + endMatrixEquiv (z3Six ℂ lam) d 1 1) -
        D' 2 2 = 0 := by
      simpa [-endMatrixEquiv_apply, Fin.sum_univ_three] using h 0 1 2
    have h12 : endMatrixEquiv (z3Six ℂ lam) d 1 2 = 0 := by linear_combination h022 - h202
    have h01 : endMatrixEquiv (z3Six ℂ lam) d 0 1 =
        -lam * endMatrixEquiv (z3Six ℂ lam) d 1 0 := by
      linear_combination h102
    have h10 : endMatrixEquiv (z3Six ℂ lam) d 1 0 =
        endMatrixEquiv (z3Six ℂ lam) d 1 1 - endMatrixEquiv (z3Six ℂ lam) d 0 0 := by
      linear_combination h002 + h102 - h012
    refine ⟨h202, h12, h10, ?_⟩
    rw [h01, h10]
  · rintro ⟨h02, h12, h10, h01⟩
    refine ⟨Matrix.single 2 2
        (endMatrixEquiv (z3Six ℂ lam) d 0 0 + endMatrixEquiv (z3Six ℂ lam) d 1 1),
      fun i j p ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> fin_cases p <;>
      simp [-endMatrixEquiv_apply, Fin.sum_univ_three, h02, h12, h10, h01] <;> ring

/-- Exact characterization of `Der(Z₃⁷)`. -/
theorem mem_zinbielDer_z3Seven_iff (d : Module.End ℂ (algRing (z3Seven ℂ))) :
    d ∈ zinbielDer (z3Seven ℂ) ↔
      endMatrixEquiv (z3Seven ℂ) d 0 1 = 0 ∧
        endMatrixEquiv (z3Seven ℂ) d 0 2 = 0 ∧
        endMatrixEquiv (z3Seven ℂ) d 1 2 = 0 ∧
        endMatrixEquiv (z3Seven ℂ) d 1 1 = 2 * endMatrixEquiv (z3Seven ℂ) d 0 0 ∧
        endMatrixEquiv (z3Seven ℂ) d 2 1 = (3 / 2 : ℂ) * endMatrixEquiv (z3Seven ℂ) d 1 0 ∧
        endMatrixEquiv (z3Seven ℂ) d 2 2 = 3 * endMatrixEquiv (z3Seven ℂ) d 0 0 := by
  rw [mem_zinbielDer_of_prec (z3Seven ℂ) (z3SevenStruct ℂ) (z3Seven_prec_apply ℂ)]
  constructor
  · intro h
    have h021 : endMatrixEquiv (z3Seven ℂ) d 0 2 = 0 := by
      simpa [-endMatrixEquiv_apply] using h 0 2 1
    have h12 : endMatrixEquiv (z3Seven ℂ) d 1 2 = 0 := by
      simpa [-endMatrixEquiv_apply] using h 0 2 2
    have h112 : endMatrixEquiv (z3Seven ℂ) d 0 1 * 2⁻¹ +
        endMatrixEquiv (z3Seven ℂ) d 0 1 = 0 := by
      simpa [-endMatrixEquiv_apply, Fin.sum_univ_three] using h 1 1 2
    have h001 : endMatrixEquiv (z3Seven ℂ) d 0 0 + endMatrixEquiv (z3Seven ℂ) d 0 0 -
        endMatrixEquiv (z3Seven ℂ) d 1 1 = 0 := by
      simpa [-endMatrixEquiv_apply, Fin.sum_univ_three] using h 0 0 1
    have h002 : endMatrixEquiv (z3Seven ℂ) d 1 0 + endMatrixEquiv (z3Seven ℂ) d 1 0 * 2⁻¹ -
        endMatrixEquiv (z3Seven ℂ) d 2 1 = 0 := by
      simpa [-endMatrixEquiv_apply, Fin.sum_univ_three] using h 0 0 2
    have h102 : endMatrixEquiv (z3Seven ℂ) d 0 0 + endMatrixEquiv (z3Seven ℂ) d 1 1 -
        endMatrixEquiv (z3Seven ℂ) d 2 2 = 0 := by
      simpa [-endMatrixEquiv_apply, Fin.sum_univ_three] using h 1 0 2
    have h01 : endMatrixEquiv (z3Seven ℂ) d 0 1 = 0 := by
      have hmul : (3 / 2 : ℂ) * endMatrixEquiv (z3Seven ℂ) d 0 1 = 0 := by
        linear_combination h112
      exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
    have h11 : endMatrixEquiv (z3Seven ℂ) d 1 1 = 2 * endMatrixEquiv (z3Seven ℂ) d 0 0 := by
      linear_combination -h001
    have h21 : endMatrixEquiv (z3Seven ℂ) d 2 1 =
        (3 / 2 : ℂ) * endMatrixEquiv (z3Seven ℂ) d 1 0 := by
      linear_combination -h002
    have h22 : endMatrixEquiv (z3Seven ℂ) d 2 2 = 3 * endMatrixEquiv (z3Seven ℂ) d 0 0 := by
      linear_combination -h102 + h11
    exact ⟨h01, h021, h12, h11, h21, h22⟩
  · rintro ⟨h01, h02, h12, h11, h21, h22⟩ i j p
    fin_cases i <;> fin_cases j <;> fin_cases p <;>
      simp [-endMatrixEquiv_apply, Fin.sum_univ_three, h01, h02, h12, h11, h21, h22] <;> ring

/-- Exact characterization of `QDer(Z₃⁷)`: entries `(1, 1)`, `(2, 1)`, and `(2, 2)` are all
unconstrained. -/
theorem mem_zinbielQuasiDer_z3Seven_iff (d : Module.End ℂ (algRing (z3Seven ℂ))) :
    d ∈ zinbielQuasiDer (z3Seven ℂ) ↔
      endMatrixEquiv (z3Seven ℂ) d 0 1 = 0 ∧
        endMatrixEquiv (z3Seven ℂ) d 0 2 = 0 ∧
        endMatrixEquiv (z3Seven ℂ) d 1 2 = 0 := by
  rw [mem_zinbielQuasiDer_of_prec (z3Seven ℂ) (z3SevenStruct ℂ) (z3Seven_prec_apply ℂ)]
  constructor
  · rintro ⟨D', h⟩
    have h021 : endMatrixEquiv (z3Seven ℂ) d 0 2 = 0 := by
      simpa [-endMatrixEquiv_apply] using h 0 2 1
    have h12 : endMatrixEquiv (z3Seven ℂ) d 1 2 = 0 := by
      simpa [-endMatrixEquiv_apply] using h 0 2 2
    have h112 : endMatrixEquiv (z3Seven ℂ) d 0 1 * 2⁻¹ +
        endMatrixEquiv (z3Seven ℂ) d 0 1 = 0 := by
      simpa [-endMatrixEquiv_apply, Fin.sum_univ_three] using h 1 1 2
    have h01 : endMatrixEquiv (z3Seven ℂ) d 0 1 = 0 := by
      have hmul : (3 / 2 : ℂ) * endMatrixEquiv (z3Seven ℂ) d 0 1 = 0 := by
        linear_combination h112
      exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
    exact ⟨h01, h021, h12⟩
  · rintro ⟨h01, h02, h12⟩
    let D' : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun p k ↦
        if k = 1 then
          if p = 1 then 2 * endMatrixEquiv (z3Seven ℂ) d 0 0
          else if p = 2 then (3 / 2 : ℂ) * endMatrixEquiv (z3Seven ℂ) d 1 0
          else 0
        else if k = 2 ∧ p = 2 then
          endMatrixEquiv (z3Seven ℂ) d 0 0 + endMatrixEquiv (z3Seven ℂ) d 1 1
        else 0
    refine ⟨D', fun i j p ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> fin_cases p <;>
      simp [-endMatrixEquiv_apply, D', Fin.sum_univ_three, h01, h02, h12] <;> ring

end ThreeDimCharacterizations

section Disproofs

/-- Refutation of the `QDer(Z₂¹)` matrix formula in Theorem 5.1: `E₁₁` belongs to `QDer(Z₂¹)`,
yet its `(1, 1)` entry is `1 ≠ 2 * 0`. -/
theorem thm_5_1_qder_disproof :
    ¬ (∀ d ∈ zinbielQuasiDer (z2One ℂ),
      endMatrixEquiv (z2One ℂ) d 1 1 = 2 * endMatrixEquiv (z2One ℂ) d 0 0) := by
  intro hall
  let d := (endMatrixEquiv (z2One ℂ)).symm (Matrix.single 1 1 (1 : ℂ))
  have hd : d ∈ zinbielQuasiDer (z2One ℂ) := by
    rw [mem_zinbielQuasiDer_z2One_iff]
    simp [d]
  have heq := hall d hd
  simp [d] at heq

/-- Refutation of the two erroneous `Der` matrix entries in Theorem 5.2: `Der(Z₃¹)` does not force
`(0, 2) = (2, 2)`, and `Der(Z₃⁶(λ))` for `λ ≠ 0` does not force `(0, 1) = (2, 2) - 2(1, 1)`. -/
theorem thm_5_2_der_disproof :
    (¬ (∀ d ∈ zinbielDer (z3One ℂ),
      endMatrixEquiv (z3One ℂ) d 0 2 = endMatrixEquiv (z3One ℂ) d 2 2)) ∧
    (¬ (∀ lam : ℂ, lam ≠ 0 → ∀ d ∈ zinbielDer (z3Six ℂ lam),
      endMatrixEquiv (z3Six ℂ lam) d 0 1 =
        endMatrixEquiv (z3Six ℂ lam) d 2 2 -
          2 * endMatrixEquiv (z3Six ℂ lam) d 1 1)) := by
  refine ⟨?_, ?_⟩
  · intro hall
    let d := (endMatrixEquiv (z3One ℂ)).symm (Matrix.single 0 2 (1 : ℂ))
    have hd : d ∈ zinbielDer (z3One ℂ) := (mem_zinbielDer_z3One_iff d).mpr trivial
    have heq := hall d hd
    simp [d] at heq
  · intro hall
    let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![-1, -4, 0], ![2, 1, 0], ![0, 0, 0]]
    let d := (endMatrixEquiv (z3Six ℂ 2)).symm M
    have hd : d ∈ zinbielDer (z3Six ℂ 2) := by
      rw [mem_zinbielDer_z3Six_iff]
      simp [d, M]
      norm_num
    have heq := hall 2 (by norm_num) d hd
    simp [d, M] at heq

/-- Refutation of all eight `QDer` matrix descriptions in Theorem 5.2 (`Z₃¹`–`Z₃⁷`). -/
theorem thm_5_2_qder_disproof :
    (¬ (∀ d ∈ zinbielQuasiDer (z3One ℂ),
      endMatrixEquiv (z3One ℂ) d 0 2 = endMatrixEquiv (z3One ℂ) d 2 2)) ∧
    (¬ (∀ d ∈ zinbielQuasiDer (z3Two ℂ),
      endMatrixEquiv (z3Two ℂ) d 2 2 = 2 * endMatrixEquiv (z3Two ℂ) d 0 0)) ∧
    (¬ (∀ d ∈ zinbielQuasiDer (z3Two ℂ),
      endMatrixEquiv (z3Two ℂ) d 1 2 = 0)) ∧
    (¬ (∀ d ∈ zinbielQuasiDer (z3Three ℂ),
      endMatrixEquiv (z3Three ℂ) d 2 2 = 2 * endMatrixEquiv (z3Three ℂ) d 1 1)) ∧
    (¬ (∀ d ∈ zinbielQuasiDer (z3Four ℂ),
      endMatrixEquiv (z3Four ℂ) d 2 2 =
        endMatrixEquiv (z3Four ℂ) d 0 0 + endMatrixEquiv (z3Four ℂ) d 1 1)) ∧
    (¬ (∀ d ∈ zinbielQuasiDer (z3Five ℂ),
      endMatrixEquiv (z3Five ℂ) d 2 2 =
        endMatrixEquiv (z3Five ℂ) d 0 0 + endMatrixEquiv (z3Five ℂ) d 1 1)) ∧
    (∀ lam : ℂ, lam ≠ 0 → ¬ (∀ d ∈ zinbielQuasiDer (z3Six ℂ lam),
      endMatrixEquiv (z3Six ℂ lam) d 2 2 =
        -endMatrixEquiv (z3Six ℂ lam) d 1 0 +
          2 * endMatrixEquiv (z3Six ℂ lam) d 1 1)) ∧
    (¬ (∀ d ∈ zinbielQuasiDer (z3Six ℂ 0),
      endMatrixEquiv (z3Six ℂ 0) d 2 2 =
        -endMatrixEquiv (z3Six ℂ 0) d 1 0 +
          2 * endMatrixEquiv (z3Six ℂ 0) d 1 1)) ∧
    (¬ (∀ d ∈ zinbielQuasiDer (z3Seven ℂ),
      endMatrixEquiv (z3Seven ℂ) d 2 2 =
        endMatrixEquiv (z3Seven ℂ) d 0 0 + endMatrixEquiv (z3Seven ℂ) d 1 1)) ∧
    (¬ (∀ d ∈ zinbielQuasiDer (z3Seven ℂ),
      endMatrixEquiv (z3Seven ℂ) d 2 1 =
        (3 / 2 : ℂ) * endMatrixEquiv (z3Seven ℂ) d 1 0)) ∧
    (¬ (∀ d ∈ zinbielQuasiDer (z3Seven ℂ),
      endMatrixEquiv (z3Seven ℂ) d 1 1 =
        2 * endMatrixEquiv (z3Seven ℂ) d 0 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hall
    let d := (endMatrixEquiv (z3One ℂ)).symm (Matrix.single 0 2 (1 : ℂ))
    have hd : d ∈ zinbielQuasiDer (z3One ℂ) := (mem_zinbielQuasiDer_z3One_iff d).mpr trivial
    have heq := hall d hd
    simp [d] at heq
  · intro hall
    let d := (endMatrixEquiv (z3Two ℂ)).symm (Matrix.single 2 2 (1 : ℂ))
    have hd : d ∈ zinbielQuasiDer (z3Two ℂ) := by rw [mem_zinbielQuasiDer_z3Two_iff]; simp [d]
    have heq := hall d hd
    simp [d] at heq
  · intro hall
    let d := (endMatrixEquiv (z3Two ℂ)).symm (Matrix.single 1 2 (1 : ℂ))
    have hd : d ∈ zinbielQuasiDer (z3Two ℂ) := by rw [mem_zinbielQuasiDer_z3Two_iff]; simp [d]
    have heq := hall d hd
    simp [d] at heq
  · intro hall
    let d := (endMatrixEquiv (z3Three ℂ)).symm (Matrix.single 2 2 (1 : ℂ))
    have hd : d ∈ zinbielQuasiDer (z3Three ℂ) := by rw [mem_zinbielQuasiDer_z3Three_iff]; simp [d]
    have heq := hall d hd
    simp [d] at heq
  · intro hall
    let d := (endMatrixEquiv (z3Four ℂ)).symm (Matrix.single 2 2 (1 : ℂ))
    have hd : d ∈ zinbielQuasiDer (z3Four ℂ) := by rw [mem_zinbielQuasiDer_z3Four_iff]; simp [d]
    have heq := hall d hd
    simp [d] at heq
  · intro hall
    let d := (endMatrixEquiv (z3Five ℂ)).symm (Matrix.single 2 2 (1 : ℂ))
    have hd : d ∈ zinbielQuasiDer (z3Five ℂ) := by rw [mem_zinbielQuasiDer_z3Five_iff]; simp [d]
    have heq := hall d hd
    simp [d] at heq
  · intro lam _ hall
    let d := (endMatrixEquiv (z3Six ℂ lam)).symm (Matrix.single 2 2 (1 : ℂ))
    have hd : d ∈ zinbielQuasiDer (z3Six ℂ lam) := by
      rw [mem_zinbielQuasiDer_z3Six_iff]
      simp [d]
    have heq := hall d hd
    simp [d] at heq
  · intro hall
    let d := (endMatrixEquiv (z3Six ℂ 0)).symm (Matrix.single 2 2 (1 : ℂ))
    have hd : d ∈ zinbielQuasiDer (z3Six ℂ 0) := by
      rw [mem_zinbielQuasiDer_z3Six_iff]
      simp [d]
    have heq := hall d hd
    simp [d] at heq
  · intro hall
    let d := (endMatrixEquiv (z3Seven ℂ)).symm (Matrix.single 2 2 (1 : ℂ))
    have hd : d ∈ zinbielQuasiDer (z3Seven ℂ) := by
      rw [mem_zinbielQuasiDer_z3Seven_iff]
      simp [d]
    have heq := hall d hd
    simp [d] at heq
  · intro hall
    let d := (endMatrixEquiv (z3Seven ℂ)).symm (Matrix.single 2 1 (1 : ℂ))
    have hd : d ∈ zinbielQuasiDer (z3Seven ℂ) := by
      rw [mem_zinbielQuasiDer_z3Seven_iff]
      simp [d]
    have heq := hall d hd
    simp [d] at heq
  · intro hall
    let d := (endMatrixEquiv (z3Seven ℂ)).symm (Matrix.single 1 1 (1 : ℂ))
    have hd : d ∈ zinbielQuasiDer (z3Seven ℂ) := by
      rw [mem_zinbielQuasiDer_z3Seven_iff]
      simp [d]
    have heq := hall d hd
    simp [d] at heq

end Disproofs

end Papers.arxiv_2411_09532
