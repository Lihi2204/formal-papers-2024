module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biswadeep Karmakar, Deepanshi Saraf,
   Mahender Singh, "Generalized (co)homology of symmetric quandles over homogeneous Beck
   modules", arXiv:2401.14143 (arXiv:2401.14143v1), https://arxiv.org/abs/2401.14143, DOI:
   https://doi.org/10.1016/j.jpaa.2025.107956. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_14143.Algebra
public import Papers.arxiv_2401_14143.BracketCombinatorics
public import Mathlib.LinearAlgebra.Finsupp.LSum

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-!
# Free Symmetric Rack Chain Complex and `U_n` Degenerate Invariance

This module formalizes the free chain complex `(C_n(X, ρ_X), ∂_n)` over the symmetric rack algebra
`SymRackAlgebra X` (more generally, over any ring `R` receiving a ring homomorphism
`hR : SymRackAlgebra X →+* R`), proves `∂_n ∘ ∂_{n+1} = 0` under standard Lean axioms, defines the
symmetric rack degenerate generators `U_n` and `V_n` and degenerate submodule `D_n^{SR}(X, ρ_X)`,
and establishes boundary invariance on `U_n`, following Section 6 of Karmakar--Saraf--Singh
(`arXiv:2401.14143v1`).

## Main declarations

* `SymRack.FreeRackChain`, `SymRack.liftChain`, `SymRack.chainHom_ext`: the free left `R`-module
  `(Fin n → X) →₀ R` with basis `X^n` (`Fin 0 → X` is the singleton `{Fin.elim0}` representing
  `X^0 = {p}`).
* `SymRack.phiCoeff`, `SymRack.psiCoeff`, `SymRack.boundary`, `SymRack.boundarySuccSuccBasis`:
  the `R`-linear boundary map `∂_n : C_n →ₗ[R] C_{n-1}` parameterized by a basepoint `p : X` and
  ring homomorphism `hR : SymRackAlgebra X →+* R`, with explicit low-degree evaluation formulas
  `SymRack.boundary_one`, `SymRack.boundary_two`, and `SymRack.boundary_three`.
* `SymRack.boundary_comp_boundary`, `SymRack.boundarySuccSucc_comp_zero`: proof of
  `∂_n ∘ ∂_{n+1} = 0` for all `n : ℕ` (Andruskiewitsch--Graña) from relations (A2), (A3), and (A8).
* `SymRack.uGen`, `SymRack.vGen`, `SymRack.rackDegenU`, `SymRack.rackDegenV`,
  `SymRack.rackDegenSubmodule`: generators `U_n`, `V_n`, degenerate submodule `D_n^{SR}`, and
  low-degree kernel characterizations.
* `SymRack.boundary_mem_degen_of_mem_U`: invariance of `D_n^{SR}` on `U_n` under `∂_n`.

## Source correspondence

* `2024Jan25gencohomsymmetricracks.tex` (`arXiv:2401.14143v1`):
  - Section 6 (`lines 796--808`): `SymRack.FreeRackChain`, `SymRack.boundary`,
    `SymRack.boundary_one`, `SymRack.boundary_two`, `SymRack.boundary_three`,
    `SymRack.boundary_comp_boundary`.
  - Section 6 (`lines 811--817`): `SymRack.uGen`, `SymRack.vGen`, `SymRack.rackDegenU`,
    `SymRack.rackDegenV`, `SymRack.rackDegenSubmodule`.
  - Section 6, Lemma `\label{partI}` (`lines 819--866`): `SymRack.boundary_mem_degen_of_mem_U`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_14143

open Quandle
open scoped Quandles

universe u v w

namespace SymRack

/-! ### Combinatorial Sign and Cancellation Helpers -/

section AuxSums

private theorem sum_fin_succ_pair {M : Type*} [AddCommGroup M] :
    {n : ℕ} → (F : Fin (n + 2) → Fin (n + 1) → M) →
      (∀ j k : Fin (n + 1), j ≤ k → F k.succ j + F j.castSucc k = 0) →
      ∑ k : Fin (n + 2), ∑ j : Fin (n + 1), F k j = 0
  | 0, F, h => by
      rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one, add_comm]
      exact h 0 0 le_rfl
  | n + 1, F, h => by
      have ih : ∑ k : Fin (n + 2), ∑ j : Fin (n + 1), F k.castSucc j.castSucc = 0 :=
        sum_fin_succ_pair (fun k j ↦ F k.castSucc j.castSucc) fun j k hjk ↦
          h j.castSucc k.castSucc (Fin.castSucc_le_castSucc_iff.mpr hjk)
      have hpair : ∑ j : Fin (n + 1),
          (F (Fin.last (n + 1)).succ j.castSucc + F j.castSucc.castSucc (Fin.last (n + 1))) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ h j.castSucc (Fin.last (n + 1)) (Fin.le_last _)
      have hlast : F (Fin.last (n + 1)).succ (Fin.last (n + 1)) +
          F (Fin.last (n + 1)).castSucc (Fin.last (n + 1)) = 0 :=
        h (Fin.last (n + 1)) (Fin.last (n + 1)) le_rfl
      rw [Fin.sum_univ_castSucc (n := n + 2)]
      have hinner : ∀ k : Fin (n + 2), ∑ j : Fin (n + 2), F k.castSucc j =
          (∑ j : Fin (n + 1), F k.castSucc j.castSucc) + F k.castSucc (Fin.last (n + 1)) :=
        fun k ↦ Fin.sum_univ_castSucc (n := n + 1) (f := fun j ↦ F k.castSucc j)
      simp_rw [hinner]
      rw [Finset.sum_add_distrib, ih, zero_add, Fin.sum_univ_castSucc (n := n + 1),
        Fin.sum_univ_castSucc (n := n + 1)]
      rw [Finset.sum_add_distrib] at hpair
      have hsucc_last : Fin.last (n + 2) = (Fin.last (n + 1)).succ := rfl
      rw [hsucc_last]
      calc (∑ x : Fin (n + 1), F x.castSucc.castSucc (Fin.last (n + 1)) +
              F (Fin.last (n + 1)).castSucc (Fin.last (n + 1))) +
            (∑ x : Fin (n + 1), F (Fin.last (n + 1)).succ x.castSucc +
              F (Fin.last (n + 1)).succ (Fin.last (n + 1)))
          = (∑ x : Fin (n + 1), F (Fin.last (n + 1)).succ x.castSucc +
              ∑ x : Fin (n + 1), F x.castSucc.castSucc (Fin.last (n + 1))) +
            (F (Fin.last (n + 1)).succ (Fin.last (n + 1)) +
              F (Fin.last (n + 1)).castSucc (Fin.last (n + 1))) := by abel
        _ = 0 := by rw [hpair, hlast, add_zero]

private theorem sum_nine_cancel {M : Type*} [AddCommGroup M] {n : ℕ}
    (Fpp Fpa Fap Faa : Fin (n + 2) → Fin (n + 1) → M)
    (Gpq Gaq : Fin (n + 2) → M) (Hqp Hqa : Fin (n + 1) → M) (Tqq : M)
    (hpp : ∑ k, ∑ j, Fpp k j = 0) (haa : ∑ k, ∑ j, Faa k j = 0)
    (hpa : ∑ k, ∑ j, (Fpa k j + Fap k j) = 0) (hq0 : Gpq 0 - Gaq 0 + Tqq = 0)
    (hpq : ∀ j, Gpq j.succ + Hqp j = 0) (haq : ∀ j, Gaq j.succ + Hqa j = 0) :
    ((∑ k, ∑ j, Fpp k j - ∑ k, ∑ j, Fpa k j) + ∑ k, Gpq k) -
    ((∑ k, ∑ j, Fap k j - ∑ k, ∑ j, Faa k j) + ∑ k, Gaq k) +
    ((∑ j, Hqp j - ∑ j, Hqa j) + Tqq) = 0 := by
  rw [Fin.sum_univ_succ (f := Gpq), Fin.sum_univ_succ (f := Gaq)]
  have hsum1 : ∑ j : Fin (n + 1), Gpq j.succ + ∑ j : Fin (n + 1), Hqp j = 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun j _ ↦ hpq j
  have hsum2 : ∑ j : Fin (n + 1), Gaq j.succ + ∑ j : Fin (n + 1), Hqa j = 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun j _ ↦ haq j
  simp_rw [Finset.sum_add_distrib] at hpa
  calc ((∑ k, ∑ j, Fpp k j - ∑ k, ∑ j, Fpa k j) + (Gpq 0 + ∑ j : Fin (n + 1), Gpq j.succ)) -
        ((∑ k, ∑ j, Fap k j - ∑ k, ∑ j, Faa k j) + (Gaq 0 + ∑ j : Fin (n + 1), Gaq j.succ)) +
        ((∑ j, Hqp j - ∑ j, Hqa j) + Tqq)
      = (∑ k, ∑ j, Fpp k j) + (∑ k, ∑ j, Faa k j) -
        (∑ k, ∑ j, Fpa k j + ∑ k, ∑ j, Fap k j) + (Gpq 0 - Gaq 0 + Tqq) +
        (∑ j : Fin (n + 1), Gpq j.succ + ∑ j, Hqp j) -
        (∑ j : Fin (n + 1), Gaq j.succ + ∑ j, Hqa j) := by abel
    _ = 0 := by rw [hpp, haa, hpa, hq0, hsum1, hsum2]; abel

private theorem zsmul_neg_one_pow_succ {M : Type*} [AddCommGroup M] (k : ℕ) (v : M) :
    ((-1 : ℤ) ^ (k + 1)) • v = -(((-1 : ℤ) ^ k) • v) := by
  rw [pow_succ, mul_neg_one, neg_smul]

end AuxSums

/-! ### Free Chain Modules and Boundary Maps -/

section FreeChain

variable (R : Type v) [Ring R]

/-- The free left `R`-module `C_n(X) := R[X^n]` with canonical basis `X^n = (Fin n → X)`.
For `n = 0`, `Fin 0 → X` is the canonical singleton `{Fin.elim0}` corresponding to `X^0 = {p}`. -/
abbrev FreeRackChain (X : Type u) (n : ℕ) : Type (max u v) := (Fin n → X) →₀ R

variable {R} {X : Type u}

/-- Defines an `R`-linear map out of `FreeRackChain R X n` from its values on basis tuples
`x : Fin n → X`, valid over any (possibly non-commutative) ring `R`. -/
noncomputable def liftChain {M : Type w} [AddCommGroup M] [Module R M] {n : ℕ}
    (f : (Fin n → X) → M) : FreeRackChain R X n →ₗ[R] M :=
  Finsupp.lsum ℕ (fun x ↦ LinearMap.toSpanSingleton R M (f x))

@[simp] theorem liftChain_single {M : Type w} [AddCommGroup M] [Module R M] {n : ℕ}
    (f : (Fin n → X) → M) (x : Fin n → X) (r : R) :
    liftChain f (Finsupp.single x r) = r • f x := by simp [liftChain]

/-- Two `R`-linear maps out of `FreeRackChain R X n` agree iff they agree on all basis elements
`Finsupp.single x 1`. -/
theorem chainHom_ext {M : Type w} [AddCommGroup M] [Module R M] {n : ℕ}
    {f g : FreeRackChain R X n →ₗ[R] M}
    (h : ∀ x : Fin n → X, f (Finsupp.single x 1) = g (Finsupp.single x 1)) : f = g := by
  refine Finsupp.lhom_ext fun x r ↦ ?_
  have hr : Finsupp.single x r = r • Finsupp.single x (1 : R) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hr, map_smul, map_smul, h x]

end FreeChain

section ChainComplex

variable {R : Type v} [Ring R] {X : Type u} [SymmetricRack X]

/-- The `ϕ`-coefficient `hR (ϕ_{[x_1 ⋯ \widehat{x_{j+2}} ⋯ x_{m+2}], [x_{j+2} ⋯ x_{m+2}]})`
appearing in the `(j+2)`-nd summand of `∂_{m+2}` and in the generator `vGen` of `V_{m+2}`. -/
noncomputable def phiCoeff (hR : SymRackAlgebra X →+* R) {m : ℕ}
    (y : Fin (m + 2) → X) (j : Fin (m + 1)) : R :=
  hR (SymRackAlgebra.phi (bracket (omitFace j.succ y)) (bracketFrom y j.succ))

theorem phiCoeff_def (hR : SymRackAlgebra X →+* R) {m : ℕ}
    (y : Fin (m + 2) → X) (j : Fin (m + 1)) :
    phiCoeff hR y j =
      hR (SymRackAlgebra.phi (bracket (omitFace j.succ y)) (bracketFrom y j.succ)) := rfl

/-- The `ψ`-coefficient `hR (ψ_{[x_1 \widehat{x_2} x_3 ⋯ x_{m+2}], [x_2 x_3 ⋯ x_{m+2}]})`
appearing in the tail term of `∂_{m+2}`. -/
noncomputable def psiCoeff (hR : SymRackAlgebra X →+* R) {m : ℕ} (y : Fin (m + 2) → X) : R :=
  hR (SymRackAlgebra.psi (bracket (omitFace (0 : Fin (m + 1)).succ y))
    (bracketFrom y (0 : Fin (m + 1)).succ))

theorem psiCoeff_def (hR : SymRackAlgebra X →+* R) {m : ℕ} (y : Fin (m + 2) → X) :
    psiCoeff hR y = hR (SymRackAlgebra.psi (bracket (omitFace (0 : Fin (m + 1)).succ y))
      (bracketFrom y (0 : Fin (m + 1)).succ)) := rfl

/-- Basis formula for the boundary map `∂_{n+2}` on a basis tuple `x : Fin (n + 2) → X`. -/
noncomputable def boundarySuccSuccBasis (hR : SymRackAlgebra X →+* R) {n : ℕ}
    (x : Fin (n + 2) → X) : FreeRackChain R X (n + 1) :=
  (∑ j : Fin (n + 1), ((-1 : ℤ) ^ (j.val + n)) •
    (phiCoeff hR x j • Finsupp.single (omitFace j.succ x) (1 : R) -
      Finsupp.single (actFace j x) (1 : R))) +
  ((-1 : ℤ) ^ n) • (psiCoeff hR x • Finsupp.single (omitFace 0 x) (1 : R))

theorem boundarySuccSuccBasis_def (hR : SymRackAlgebra X →+* R) {n : ℕ} (x : Fin (n + 2) → X) :
    boundarySuccSuccBasis hR x =
      (∑ j : Fin (n + 1), ((-1 : ℤ) ^ (j.val + n)) •
        (phiCoeff hR x j • Finsupp.single (omitFace j.succ x) (1 : R) -
          Finsupp.single (actFace j x) (1 : R))) +
      ((-1 : ℤ) ^ n) • (psiCoeff hR x • Finsupp.single (omitFace 0 x) (1 : R)) := rfl

/-- The `R`-linear boundary map `∂_n : C_n →ₗ[R] C_{n-1}` associated to a symmetric rack `X`,
basepoint `p : X`, and ring homomorphism `hR : SymRackAlgebra X →+* R`. -/
noncomputable def boundary (hR : SymRackAlgebra X →+* R) (p : X) :
    (n : ℕ) → FreeRackChain R X n →ₗ[R] FreeRackChain R X (n - 1)
  | 0 => 0
  | 1 => liftChain fun x ↦
      (-hR (SymRackAlgebra.psi (p ◃⁻¹ x 0) p)) • Finsupp.single Fin.elim0 (1 : R)
  | _ + 2 => liftChain (boundarySuccSuccBasis hR)

@[simp] theorem boundary_zero (hR : SymRackAlgebra X →+* R) (p : X) :
    boundary hR p 0 = 0 := rfl

/-- Evaluation of `∂_1` on a basis 1-tuple `x : Fin 1 → X`. -/
@[simp] theorem boundary_one_single (hR : SymRackAlgebra X →+* R) (p : X) (x : Fin 1 → X) :
    boundary hR p 1 (Finsupp.single x (1 : R)) =
      (-hR (SymRackAlgebra.psi (p ◃⁻¹ x 0) p)) • Finsupp.single Fin.elim0 (1 : R) := by
  change liftChain (fun x : Fin 1 → X ↦
      (-hR (SymRackAlgebra.psi (p ◃⁻¹ x 0) p)) • Finsupp.single Fin.elim0 (1 : R))
    (Finsupp.single x 1) = _
  rw [liftChain_single, one_smul]

/-- Explicit formula for `∂_1` on `![x₀]`. -/
theorem boundary_one (hR : SymRackAlgebra X →+* R) (p x₀ : X) :
    boundary hR p 1 (Finsupp.single ![x₀] (1 : R)) =
      (-hR (SymRackAlgebra.psi (p ◃⁻¹ x₀) p)) • Finsupp.single Fin.elim0 (1 : R) :=
  boundary_one_single hR p ![x₀]

/-- Evaluation of `∂_{n+2}` on a basis `(n+2)`-tuple `x : Fin (n + 2) → X`. -/
theorem boundary_succ_succ_single (hR : SymRackAlgebra X →+* R) (p : X) {n : ℕ}
    (x : Fin (n + 2) → X) :
    boundary hR p (n + 2) (Finsupp.single x (1 : R)) = boundarySuccSuccBasis hR x := by
  change liftChain (boundarySuccSuccBasis hR) (Finsupp.single x 1) = _
  rw [liftChain_single, one_smul]

/-- Explicit formula for `∂_2` on `![x₀, x₁]`:
`∂_2(x₀, x₁) = ϕ_{x₀, x₁} (x₀) - (x₁ ◃ x₀) + ψ_{x₀, x₁} (x₁)`. -/
theorem boundary_two (hR : SymRackAlgebra X →+* R) (p x₀ x₁ : X) :
    boundary hR p 2 (Finsupp.single ![x₀, x₁] (1 : R)) =
      hR (SymRackAlgebra.phi x₀ x₁) • Finsupp.single ![x₀] (1 : R) -
      Finsupp.single ![x₁ ◃ x₀] (1 : R) +
      hR (SymRackAlgebra.psi x₀ x₁) • Finsupp.single ![x₁] (1 : R) := by
  rw [boundary_succ_succ_single (n := 0), boundarySuccSuccBasis, Fin.sum_univ_one]
  simp only [phiCoeff, psiCoeff, Fin.val_zero, zero_add, pow_zero, one_zsmul,
    Fin.succ_zero_eq_one, omitFace_one_pair, omitFace_zero_pair, actFace_zero_pair]
  rfl

/-- Explicit formula for `∂_3` on `![x₀, x₁, x₂]`:
`∂_3(x₀, x₁, x₂) = -ϕ_{x₂ ◃ x₀, x₂ ◃ x₁} (x₀, x₂) + ϕ_{x₁ ◃ x₀, x₂} (x₀, x₁) + (x₁ ◃ x₀, x₂)
  - (x₂ ◃ x₀, x₂ ◃ x₁) - ψ_{x₂ ◃ x₀, x₂ ◃ x₁} (x₁, x₂)`. -/
theorem boundary_three (hR : SymRackAlgebra X →+* R) (p x₀ x₁ x₂ : X) :
    boundary hR p 3 (Finsupp.single ![x₀, x₁, x₂] (1 : R)) =
      -(hR (SymRackAlgebra.phi (x₂ ◃ x₀) (x₂ ◃ x₁)) • Finsupp.single ![x₀, x₂] (1 : R)) +
      hR (SymRackAlgebra.phi (x₁ ◃ x₀) x₂) • Finsupp.single ![x₀, x₁] (1 : R) +
      Finsupp.single ![x₁ ◃ x₀, x₂] (1 : R) -
      Finsupp.single ![x₂ ◃ x₀, x₂ ◃ x₁] (1 : R) -
      hR (SymRackAlgebra.psi (x₂ ◃ x₀) (x₂ ◃ x₁)) • Finsupp.single ![x₁, x₂] (1 : R) := by
  rw [boundary_succ_succ_single (n := 1), boundarySuccSuccBasis, Fin.sum_univ_two]
  simp only [phiCoeff, psiCoeff, Fin.val_zero, Fin.val_one, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, omitFace_one_triple, omitFace_two_triple, omitFace_zero_triple,
    actFace_zero_triple, actFace_one_triple]
  have hb02 : bracket ![x₀, x₂] = x₂ ◃ x₀ := rfl
  have hb01 : bracket ![x₀, x₁] = x₁ ◃ x₀ := rfl
  have hbf1 : bracketFrom ![x₀, x₁, x₂] 1 = x₂ ◃ x₁ := rfl
  have hbf2 : bracketFrom ![x₀, x₁, x₂] 2 = x₂ := rfl
  rw [hb02, hb01, hbf1, hbf2]; norm_num; abel

/-! ### Proof of `∂_n ∘ ∂_{n+1} = 0` -/

private theorem invAct_self_distrib (p y x : X) : p ◃⁻¹ (y ◃ x) = (p ◃⁻¹ y) ◃ (p ◃⁻¹ x) := by
  rw [← Rack.left_cancel p, Rack.act_invAct_eq, Shelf.self_distrib,
    Rack.act_invAct_eq, Rack.act_invAct_eq]

private theorem boundary_one_comp_two (hR : SymRackAlgebra X →+* R) (p : X) :
    (boundary hR p 1).comp (boundary hR p 2) = 0 := by
  refine chainHom_ext fun x ↦ ?_
  have hx : x = ![x 0, x 1] := by funext k; fin_cases k <;> rfl
  rw [hx, LinearMap.comp_apply, LinearMap.zero_apply, boundary_two, map_add, map_sub, map_smul,
    map_smul, boundary_one, boundary_one, boundary_one, smul_smul, smul_smul, ← sub_smul,
    ← add_smul]
  have ha8 := congrArg hR (SymRackAlgebra.psi_act (p ◃⁻¹ x 0) (p ◃⁻¹ x 1) p)
  simp only [Rack.act_invAct_eq, ← invAct_self_distrib, map_add, map_mul] at ha8
  have hzero : hR (SymRackAlgebra.phi (x 0) (x 1)) * (-hR (SymRackAlgebra.psi (p ◃⁻¹ x 0) p)) -
      (-hR (SymRackAlgebra.psi (p ◃⁻¹ (x 1 ◃ x 0)) p)) +
      hR (SymRackAlgebra.psi (x 0) (x 1)) * (-hR (SymRackAlgebra.psi (p ◃⁻¹ x 1) p)) = 0 := by
    rw [ha8, mul_neg, mul_neg, sub_neg_eq_add]; abel
  rw [hzero, zero_smul]

/-- Commutation relation for `phiCoeff` products induced by defining relation (A2). -/
theorem phiCoeff_mul_phiCoeff_comm (hR : SymRackAlgebra X →+* R) {n : ℕ}
    {j k : Fin (n + 1)} (hjk : j ≤ k) (x : Fin (n + 3) → X) :
    phiCoeff hR x k.succ * phiCoeff hR (omitFace k.succ.succ x) j =
      phiCoeff hR x j.castSucc * phiCoeff hR (omitFace j.castSucc.succ x) k := by
  dsimp only [phiCoeff]
  set a := bracket (omitFace j.succ (omitFace k.succ.succ x))
  set b := bracketFrom (omitFace k.succ.succ x) j.succ
  set c := bracketFrom x k.succ.succ
  have hjk' : j.succ ≤ k.succ := Fin.succ_le_succ_iff.mpr hjk
  have hba : b ◃ a = bracket (omitFace k.succ.succ x) :=
    bracketFrom_act_bracket_omitFace j (omitFace k.succ.succ x)
  have ho : omitFace j.succ (omitFace k.succ.succ x) =
      omitFace k.succ (omitFace j.castSucc.succ x) := omitFace_omitFace_le hjk' x
  have hc : bracketFrom (omitFace j.castSucc.succ x) k.succ = c :=
    bracketFrom_omitFace_le (Fin.castSucc_le_castSucc_iff.mpr hjk') x
  have hca : c ◃ a = bracket (omitFace j.castSucc.succ x) := by
    rw [← hc, show a = bracket (omitFace k.succ (omitFace j.castSucc.succ x)) from
      congrArg bracket ho]
    exact bracketFrom_act_bracket_omitFace k (omitFace j.castSucc.succ x)
  have hcb : c ◃ b = bracketFrom x j.castSucc.succ :=
    bracketFrom_act_bracketFrom_omitFace hjk' x
  rw [← map_mul, ← map_mul, ← hba, ← hca, ← hcb, ← ho, hc, SymRackAlgebra.phi_act_mul_phi]

/-- Commutation relation between `phiCoeff` and `psiCoeff` induced by defining relation (A3). -/
theorem phiCoeff_mul_psiCoeff_comm (hR : SymRackAlgebra X →+* R) {n : ℕ}
    (j : Fin (n + 1)) (x : Fin (n + 3) → X) :
    phiCoeff hR x j.succ * psiCoeff hR (omitFace j.succ.succ x) =
      psiCoeff hR x * phiCoeff hR (omitFace 0 x) j := by
  dsimp only [phiCoeff, psiCoeff]
  set a := bracket (omitFace (0 : Fin (n + 1)).succ (omitFace j.succ.succ x))
  set b := bracketFrom (omitFace j.succ.succ x) (0 : Fin (n + 1)).succ
  set c := bracketFrom x j.succ.succ
  have h0j : (0 : Fin (n + 1)).succ ≤ j.succ := Fin.succ_le_succ_iff.mpr (Fin.zero_le j)
  have hba : b ◃ a = bracket (omitFace j.succ.succ x) :=
    bracketFrom_act_bracket_omitFace 0 (omitFace j.succ.succ x)
  have ho : omitFace (0 : Fin (n + 1)).succ (omitFace j.succ.succ x) =
      omitFace j.succ (omitFace (0 : Fin (n + 2)).succ x) := omitFace_omitFace_le h0j x
  have hc1 : bracketFrom (omitFace (0 : Fin (n + 2)).succ x) j.succ = c :=
    bracketFrom_omitFace_le (Fin.castSucc_le_castSucc_iff.mpr h0j) x
  have hca : c ◃ a = bracket (omitFace (0 : Fin (n + 2)).succ x) := by
    rw [← hc1, show a = bracket (omitFace j.succ (omitFace (0 : Fin (n + 2)).succ x)) from
      congrArg bracket ho]
    exact bracketFrom_act_bracket_omitFace j (omitFace (0 : Fin (n + 2)).succ x)
  have hcb : c ◃ b = bracketFrom x (0 : Fin (n + 2)).succ :=
    bracketFrom_act_bracketFrom_omitFace h0j x
  have hb : bracket (omitFace j.succ (omitFace 0 x)) = b := by
    have h0' : omitFace 0 (omitFace j.succ.succ x) = omitFace j.succ (omitFace 0 x) :=
      omitFace_omitFace_le (Fin.zero_le j.succ) x
    rw [← h0', bracket_omitFace_zero]
  have hc0 : bracketFrom (omitFace 0 x) j.succ = c :=
    bracketFrom_omitFace_le (Fin.zero_le j.succ.castSucc) x
  rw [← map_mul, ← map_mul, ← hba, ← hca, ← hcb, hb, hc0, SymRackAlgebra.phi_act_mul_psi]

private theorem psiCoeff_actFace_zero_eq (hR : SymRackAlgebra X →+* R) {n : ℕ}
    (x : Fin (n + 3) → X) :
    psiCoeff hR (actFace 0 x) =
      phiCoeff hR x 0 * psiCoeff hR (omitFace (0 : Fin (n + 2)).succ x) +
      psiCoeff hR x * psiCoeff hR (omitFace 0 x) := by
  dsimp only [phiCoeff, psiCoeff]
  set a := bracket (omitFace (0 : Fin (n + 1)).succ (omitFace (0 : Fin (n + 2)).succ x))
  set b := bracket (omitFace (0 : Fin (n + 1)).succ (omitFace 0 x))
  set c := bracketFrom x (0 : Fin (n + 1)).succ.succ
  have hc1 : bracketFrom (omitFace (0 : Fin (n + 2)).succ x) (0 : Fin (n + 1)).succ = c :=
    bracketFrom_omitFace_le le_rfl x
  have hc0 : bracketFrom (omitFace 0 x) (0 : Fin (n + 1)).succ = c :=
    bracketFrom_omitFace_le (Fin.zero_le _) x
  have hca : c ◃ a = bracket (omitFace (0 : Fin (n + 2)).succ x) := by
    rw [← hc1]; exact bracketFrom_act_bracket_omitFace 0 (omitFace (0 : Fin (n + 2)).succ x)
  have hcb : c ◃ b = bracketFrom x (0 : Fin (n + 2)).succ := by
    rw [← hc0, bracketFrom_act_bracket_omitFace 0 (omitFace 0 x), bracket_omitFace_zero]
  have hcact : bracketFrom (actFace 0 x) (0 : Fin (n + 1)).succ = c :=
    bracketFrom_actFace_lt (Fin.succ_pos 0) x
  have hba : bracket (omitFace (0 : Fin (n + 1)).succ (actFace 0 x)) = b ◃ a := by
    have h1 : omitFace (0 : Fin (n + 1)).succ (actFace 0 x) =
        actFace 0 (omitFace (0 : Fin (n + 1)).succ.succ x) :=
      (actFace_omitFace_le (j := 0) (k := 0) le_rfl x).symm
    rw [h1, bracket_actFace, ← bracketFrom_act_bracket_omitFace 0]
    have ha' : omitFace (0 : Fin (n + 1)).succ (omitFace (0 : Fin (n + 1)).succ.succ x) =
        omitFace (0 : Fin (n + 1)).succ (omitFace (0 : Fin (n + 2)).succ x) :=
      omitFace_omitFace_le le_rfl x
    have hb' : bracketFrom (omitFace (0 : Fin (n + 1)).succ.succ x) (0 : Fin (n + 1)).succ = b := by
      rw [← bracket_omitFace_zero, omitFace_omitFace_le (Fin.zero_le (0 : Fin (n + 1)).succ) x]; rfl
    rw [ha', hb']
  rw [hba, hcact, hc1, hc0, ← hca, ← hcb, ← map_mul, ← map_mul, ← map_add,
    SymRackAlgebra.psi_act a b c]

private theorem boundary_apply_rsmul_basis (hR : SymRackAlgebra X →+* R) {n : ℕ}
    (s : ℤ) (r : R) (y : Fin (n + 2) → X) :
    s • (r • boundarySuccSuccBasis hR y) =
      (∑ j : Fin (n + 1), s • (((-1 : ℤ) ^ (j.val + n)) •
        ((r * phiCoeff hR y j) • Finsupp.single (omitFace j.succ y) (1 : R)))) -
      (∑ j : Fin (n + 1), s • (((-1 : ℤ) ^ (j.val + n)) •
        (r • Finsupp.single (actFace j y) (1 : R)))) +
      s • (((-1 : ℤ) ^ n) • ((r * psiCoeff hR y) • Finsupp.single (omitFace 0 y) (1 : R))) := by
  rw [boundarySuccSuccBasis, smul_add, smul_add, Finset.smul_sum, Finset.smul_sum]
  congr 1
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_comm r, smul_sub, smul_sub, smul_sub, ← mul_smul r]
  · rw [smul_comm r, ← mul_smul r]

private theorem boundary_apply_basis (hR : SymRackAlgebra X →+* R) {n : ℕ}
    (s : ℤ) (y : Fin (n + 2) → X) :
    s • boundarySuccSuccBasis hR y =
      (∑ j : Fin (n + 1), s • (((-1 : ℤ) ^ (j.val + n)) •
        (phiCoeff hR y j • Finsupp.single (omitFace j.succ y) (1 : R)))) -
      (∑ j : Fin (n + 1), s • (((-1 : ℤ) ^ (j.val + n)) •
        Finsupp.single (actFace j y) (1 : R))) +
      s • (((-1 : ℤ) ^ n) • (psiCoeff hR y • Finsupp.single (omitFace 0 y) (1 : R))) := by
  simpa only [one_smul, one_mul] using boundary_apply_rsmul_basis hR s (1 : R) y

private theorem boundary_succ_comp_succ_succ (hR : SymRackAlgebra X →+* R) (p : X) (n : ℕ) :
    (boundary hR p (n + 2)).comp (boundary hR p (n + 3)) = 0 := by
  refine chainHom_ext fun x ↦ ?_
  let Fpp (k : Fin (n + 2)) (j : Fin (n + 1)) := ((-1 : ℤ) ^ (k.val + (n + 1))) •
    (((-1 : ℤ) ^ (j.val + n)) • ((phiCoeff hR x k * phiCoeff hR (omitFace k.succ x) j) •
      Finsupp.single (omitFace j.succ (omitFace k.succ x)) (1 : R)))
  let Fpa (k : Fin (n + 2)) (j : Fin (n + 1)) := ((-1 : ℤ) ^ (k.val + (n + 1))) •
    (((-1 : ℤ) ^ (j.val + n)) • (phiCoeff hR x k •
      Finsupp.single (actFace j (omitFace k.succ x)) (1 : R)))
  let Fap (k : Fin (n + 2)) (j : Fin (n + 1)) := ((-1 : ℤ) ^ (k.val + (n + 1))) •
    (((-1 : ℤ) ^ (j.val + n)) • (phiCoeff hR (actFace k x) j •
      Finsupp.single (omitFace j.succ (actFace k x)) (1 : R)))
  let Faa (k : Fin (n + 2)) (j : Fin (n + 1)) := ((-1 : ℤ) ^ (k.val + (n + 1))) •
    (((-1 : ℤ) ^ (j.val + n)) • Finsupp.single (actFace j (actFace k x)) (1 : R))
  let Gpq (k : Fin (n + 2)) := ((-1 : ℤ) ^ (k.val + (n + 1))) • (((-1 : ℤ) ^ n) •
    ((phiCoeff hR x k * psiCoeff hR (omitFace k.succ x)) •
      Finsupp.single (omitFace 0 (omitFace k.succ x)) (1 : R)))
  let Gaq (k : Fin (n + 2)) := ((-1 : ℤ) ^ (k.val + (n + 1))) • (((-1 : ℤ) ^ n) •
    (psiCoeff hR (actFace k x) • Finsupp.single (omitFace 0 (actFace k x)) (1 : R)))
  let Hqp (j : Fin (n + 1)) := ((-1 : ℤ) ^ (n + 1)) • (((-1 : ℤ) ^ (j.val + n)) •
    ((psiCoeff hR x * phiCoeff hR (omitFace 0 x) j) •
      Finsupp.single (omitFace j.succ (omitFace 0 x)) (1 : R)))
  let Hqa (j : Fin (n + 1)) := ((-1 : ℤ) ^ (n + 1)) • (((-1 : ℤ) ^ (j.val + n)) •
    (psiCoeff hR x • Finsupp.single (actFace j (omitFace 0 x)) (1 : R)))
  let Tqq := ((-1 : ℤ) ^ (n + 1)) • (((-1 : ℤ) ^ n) •
    ((psiCoeff hR x * psiCoeff hR (omitFace 0 x)) •
      Finsupp.single (omitFace 0 (omitFace 0 x)) (1 : R)))
  have hsign : ∀ (j k : Fin (n + 1)) (v : FreeRackChain R X (n + 1)),
      ((-1 : ℤ) ^ (k.succ.val + (n + 1))) • (((-1 : ℤ) ^ (j.val + n)) • v) +
      ((-1 : ℤ) ^ (j.castSucc.val + (n + 1))) • (((-1 : ℤ) ^ (k.val + n)) • v) = 0 := by
    intro j k v
    rw [← mul_smul, ← mul_smul, ← pow_add, ← pow_add, Fin.val_succ, Fin.val_castSucc,
      show k.val + 1 + (n + 1) + (j.val + n) = (j.val + (n + 1) + (k.val + n)) + 1 by omega,
      zsmul_neg_one_pow_succ, neg_add_cancel]
  have hexpand : (boundary hR p (n + 2)) ((boundary hR p (n + 3)) (Finsupp.single x 1)) =
      ((∑ k, ∑ j, Fpp k j - ∑ k, ∑ j, Fpa k j) + ∑ k, Gpq k) -
      ((∑ k, ∑ j, Fap k j - ∑ k, ∑ j, Faa k j) + ∑ k, Gaq k) +
      ((∑ j, Hqp j - ∑ j, Hqa j) + Tqq) := by
    rw [boundary_succ_succ_single, boundarySuccSuccBasis, map_add, map_sum, map_zsmul, map_smul,
      boundary_succ_succ_single]
    have hterm : ∀ k : Fin (n + 2), (boundary hR p (n + 2)) (((-1 : ℤ) ^ (k.val + (n + 1))) •
        (phiCoeff hR x k • Finsupp.single (omitFace k.succ x) (1 : R) -
          Finsupp.single (actFace k x) (1 : R))) =
        ((∑ j, Fpp k j - ∑ j, Fpa k j) + Gpq k) - ((∑ j, Fap k j - ∑ j, Faa k j) + Gaq k) := by
      intro k
      rw [map_zsmul, map_sub, map_smul, boundary_succ_succ_single, boundary_succ_succ_single,
        smul_sub, boundary_apply_rsmul_basis hR, boundary_apply_basis hR]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [boundary_apply_rsmul_basis hR]
  rw [LinearMap.comp_apply, LinearMap.zero_apply, hexpand]
  refine sum_nine_cancel Fpp Fpa Fap Faa Gpq Gaq Hqp Hqa Tqq ?_ ?_ ?_ ?_ ?_ ?_
  · refine sum_fin_succ_pair Fpp fun j k hjk ↦ ?_
    dsimp only [Fpp]
    rw [omitFace_omitFace_le (Fin.succ_le_succ_iff.mpr hjk) x, phiCoeff_mul_phiCoeff_comm hR hjk x]
    exact hsign j k _
  · refine sum_fin_succ_pair Faa fun j k hjk ↦ ?_
    dsimp only [Faa]; rw [actFace_actFace_le hjk x]; exact hsign j k _
  · refine sum_fin_succ_pair (fun k j ↦ Fpa k j + Fap k j) fun j k hjk ↦ ?_
    have h1 : Fpa k.succ j + Fap j.castSucc k = 0 := by
      have ho := actFace_omitFace_le hjk x
      have hc : phiCoeff hR (actFace j.castSucc x) k = phiCoeff hR x k.succ := by
        dsimp only [phiCoeff]
        rw [← ho, bracket_actFace, bracketFrom_actFace_lt (Fin.lt_def.mpr (Nat.lt_succ_of_le hjk))]
      dsimp only [Fpa, Fap]; rw [ho, hc]; exact hsign j k _
    have h2 : Fap k.succ j + Fpa j.castSucc k = 0 := by
      have ho := omitFace_actFace_le hjk x
      have hcs : j.castSucc.succ = j.succ.castSucc := rfl
      have hc : phiCoeff hR (actFace k.succ x) j = phiCoeff hR x j.castSucc := by
        dsimp only [phiCoeff]
        rw [ho, bracket_actFace, bracketFrom_actFace_ge (Fin.succ_le_succ_iff.mpr hjk), hcs]
      dsimp only [Fpa, Fap]; rw [ho, hc]; exact hsign j k _
    calc (Fpa k.succ j + Fap k.succ j) + (Fpa j.castSucc k + Fap j.castSucc k)
        = (Fpa k.succ j + Fap j.castSucc k) + (Fap k.succ j + Fpa j.castSucc k) := by abel
      _ = 0 := by rw [h1, h2, add_zero]
  · dsimp only [Gpq, Gaq, Tqq]
    rw [omitFace_omitFace_le (Fin.zero_le 0) x, Fin.castSucc_zero, omitFace_zero_actFace_zero x,
      psiCoeff_actFace_zero_eq hR x]
    simp only [Fin.val_zero, zero_add, add_smul, smul_add]; abel
  · intro j; dsimp only [Gpq, Hqp]
    rw [omitFace_omitFace_le (Fin.zero_le j.succ) x, Fin.castSucc_zero,
      phiCoeff_mul_psiCoeff_comm hR j x, Fin.val_succ, ← mul_smul, ← mul_smul, ← pow_add,
      ← pow_add, show j.val + 1 + (n + 1) + n = (n + 1 + (j.val + n)) + 1 by omega,
      zsmul_neg_one_pow_succ, neg_add_cancel]
  · intro j; dsimp only [Gaq, Hqa]
    have hc : psiCoeff hR (actFace j.succ x) = psiCoeff hR x := by
      dsimp only [psiCoeff]
      rw [omitFace_actFace_le (Fin.zero_le j) x, bracket_actFace,
        bracketFrom_actFace_ge (Fin.succ_le_succ_iff.mpr (Fin.zero_le j))]; rfl
    rw [omitFace_zero_actFace_succ j x, hc, Fin.val_succ, ← mul_smul, ← mul_smul, ← pow_add,
      ← pow_add, show j.val + 1 + (n + 1) + n = (n + 1 + (j.val + n)) + 1 by omega,
      zsmul_neg_one_pow_succ, neg_add_cancel]

/-- The free symmetric rack chain complex satisfies `∂_n ∘ ∂_{n+1} = 0` for every `n : ℕ`. -/
theorem boundary_comp_boundary (hR : SymRackAlgebra X →+* R) (p : X) (n : ℕ) :
    (boundary hR p n).comp (boundary hR p (n + 1)) = 0 := by
  match n with
  | 0 => simp [boundary]
  | 1 => exact boundary_one_comp_two hR p
  | n + 2 => exact boundary_succ_comp_succ_succ hR p n

/-- Basepoint-free vanishing `∂_{n+2} ∘ ∂_{n+3} = 0` on the free symmetric rack chain complex. -/
theorem boundarySuccSucc_comp_zero (hR : SymRackAlgebra X →+* R) (n : ℕ) :
    (liftChain (boundarySuccSuccBasis hR (n := n))).comp
      (liftChain (boundarySuccSuccBasis hR (n := n + 1))) = 0 := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨p⟩⟩
  · exact chainHom_ext fun x ↦ isEmptyElim (x 0)
  · exact boundary_comp_boundary hR p (n + 2)

/-! ### Symmetric Rack Degenerate Subcomplex `D_n^{SR}` and `U_n` Invariance -/

/-- Generator in `U_{n+1}` associated to `x : Fin (n + 1) → X`:
`η_{[x_1 ⋯ x_{n+1}]} • (x_1, …, x_{n+1}) - (ρ(x_1), x_2, …, x_{n+1})`. -/
noncomputable def uGen (hR : SymRackAlgebra X →+* R) {n : ℕ} (x : Fin (n + 1) → X) :
    FreeRackChain R X (n + 1) :=
  hR (SymRackAlgebra.eta (bracket x)) • Finsupp.single x (1 : R) -
    Finsupp.single (symmHead x) (1 : R)

theorem uGen_def (hR : SymRackAlgebra X →+* R) {n : ℕ} (x : Fin (n + 1) → X) :
    uGen hR x = hR (SymRackAlgebra.eta (bracket x)) • Finsupp.single x (1 : R) -
      Finsupp.single (symmHead x) (1 : R) := rfl

/-- Generator in `V_{n+2}` associated to `i : Fin (n + 1)` and `x : Fin (n + 2) → X`:
`ϕ_{[x_1 ⋯ \widehat{x_{i+2}} ⋯ x_{n+2}], [x_{i+2} ⋯ x_{n+2}]} • flipFace i x + x`. -/
noncomputable def vGen (hR : SymRackAlgebra X →+* R) {n : ℕ} (i : Fin (n + 1))
    (x : Fin (n + 2) → X) : FreeRackChain R X (n + 2) :=
  phiCoeff hR x i • Finsupp.single (flipFace i x) (1 : R) + Finsupp.single x (1 : R)

theorem vGen_def (hR : SymRackAlgebra X →+* R) {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 2) → X) :
    vGen hR i x =
      phiCoeff hR x i • Finsupp.single (flipFace i x) (1 : R) + Finsupp.single x (1 : R) := rfl

/-- Generating set `U_n` of the symmetric rack degenerate subcomplex `D_n^{SR}`. -/
noncomputable def rackDegenU (hR : SymRackAlgebra X →+* R) : (n : ℕ) → Set (FreeRackChain R X n)
  | 0 => ∅
  | n + 1 => Set.range (uGen hR (n := n))

@[simp] theorem rackDegenU_zero (hR : SymRackAlgebra X →+* R) : rackDegenU hR 0 = ∅ := rfl
@[simp] theorem rackDegenU_succ (hR : SymRackAlgebra X →+* R) (n : ℕ) :
    rackDegenU hR (n + 1) = Set.range (uGen hR (n := n)) := rfl

/-- Generating set `V_n` of the symmetric rack degenerate subcomplex `D_n^{SR}`. -/
def rackDegenV (hR : SymRackAlgebra X →+* R) : (n : ℕ) → Set (FreeRackChain R X n)
  | 0 => ∅
  | 1 => ∅
  | n + 2 => { c | ∃ (i : Fin (n + 1)) (x : Fin (n + 2) → X), c = vGen hR i x }

@[simp] theorem rackDegenV_zero (hR : SymRackAlgebra X →+* R) : rackDegenV hR 0 = ∅ := rfl
@[simp] theorem rackDegenV_one (hR : SymRackAlgebra X →+* R) : rackDegenV hR 1 = ∅ := rfl
theorem rackDegenV_succ_succ (hR : SymRackAlgebra X →+* R) (n : ℕ) :
    rackDegenV hR (n + 2) = { c | ∃ (i : Fin (n + 1)) (x : Fin (n + 2) → X), c = vGen hR i x } :=
  rfl

/-- Degenerate submodule `D_n^{SR}(X, ρ_X)` generated by `U_n ∪ V_n` over `R`. -/
noncomputable def rackDegenSubmodule (hR : SymRackAlgebra X →+* R) (n : ℕ) :
    Submodule R (FreeRackChain R X n) :=
  Submodule.span R (rackDegenU hR n ∪ rackDegenV hR n)

theorem rackDegenSubmodule_def (hR : SymRackAlgebra X →+* R) (n : ℕ) :
    rackDegenSubmodule hR n = Submodule.span R (rackDegenU hR n ∪ rackDegenV hR n) := rfl

@[simp] theorem rackDegenSubmodule_zero (hR : SymRackAlgebra X →+* R) :
    rackDegenSubmodule hR 0 = ⊥ := by
  simp [rackDegenSubmodule]

/-- Every `uGen hR x` lies in `rackDegenSubmodule hR (n + 1)`. -/
theorem uGen_mem_degen (hR : SymRackAlgebra X →+* R) {n : ℕ} (x : Fin (n + 1) → X) :
    uGen hR x ∈ rackDegenSubmodule hR (n + 1) := Submodule.subset_span (Or.inl ⟨x, rfl⟩)

/-- Every `vGen hR i x` lies in `rackDegenSubmodule hR (n + 2)`. -/
theorem vGen_mem_degen (hR : SymRackAlgebra X →+* R) {n : ℕ} (i : Fin (n + 1))
    (x : Fin (n + 2) → X) : vGen hR i x ∈ rackDegenSubmodule hR (n + 2) :=
  Submodule.subset_span (Or.inr ⟨i, x, rfl⟩)

/-- Characterization of linear maps vanishing on `rackDegenSubmodule hR 1`. -/
theorem rackDegenSubmodule_one_le_ker_iff {M : Type w} [AddCommGroup M] [Module R M]
    (hR : SymRackAlgebra X →+* R) (f : FreeRackChain R X 1 →ₗ[R] M) :
    rackDegenSubmodule hR 1 ≤ LinearMap.ker f ↔
      ∀ x : X, hR (SymRackAlgebra.eta x) • f (Finsupp.single ![x] 1) =
        f (Finsupp.single ![SymmetricRack.symm x] 1) := by
  rw [rackDegenSubmodule, Submodule.span_le]
  constructor
  · intro h x
    have hmem : uGen hR ![x] ∈ LinearMap.ker f := h (Or.inl ⟨![x], rfl⟩)
    rw [LinearMap.mem_ker, uGen, map_sub, map_smul, sub_eq_zero] at hmem
    simpa only [bracket_zero, Matrix.cons_val_zero, symmHead_singleton] using hmem
  · rintro h c (⟨y, rfl⟩ | hc)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, uGen, map_sub, map_smul, sub_eq_zero]
      have hy : y = ![y 0] := by funext k; fin_cases k; rfl
      rw [hy, bracket_zero, Matrix.cons_val_zero, symmHead_singleton]; exact h (y 0)
    · exact False.elim hc

/-- Characterization of linear maps vanishing on `rackDegenSubmodule hR (n + 2)`. -/
theorem rackDegenSubmodule_succ_succ_le_ker_iff {M : Type w} [AddCommGroup M] [Module R M]
    (hR : SymRackAlgebra X →+* R) {n : ℕ} (f : FreeRackChain R X (n + 2) →ₗ[R] M) :
    rackDegenSubmodule hR (n + 2) ≤ LinearMap.ker f ↔
      (∀ x : Fin (n + 2) → X, f (uGen hR x) = 0) ∧
      (∀ (i : Fin (n + 1)) (x : Fin (n + 2) → X), f (vGen hR i x) = 0) := by
  rw [rackDegenSubmodule, Submodule.span_le]
  exact ⟨fun h ↦ ⟨fun x ↦ h (Or.inl ⟨x, rfl⟩), fun i x ↦ h (Or.inr ⟨i, x, rfl⟩)⟩,
    fun ⟨hu, hv⟩ c hc ↦ hc.elim (fun ⟨x, hx⟩ ↦ hx ▸ hu x) (fun ⟨i, x, hx⟩ ↦ hx ▸ hv i x)⟩

/-- Explicit characterization of linear maps vanishing on `rackDegenSubmodule hR 2`. -/
theorem rackDegenSubmodule_two_le_ker_iff {M : Type w} [AddCommGroup M] [Module R M]
    (hR : SymRackAlgebra X →+* R) (f : FreeRackChain R X 2 →ₗ[R] M) :
    rackDegenSubmodule hR 2 ≤ LinearMap.ker f ↔
      (∀ x y : X, hR (SymRackAlgebra.eta (y ◃ x)) • f (Finsupp.single ![x, y] 1) =
        f (Finsupp.single ![SymmetricRack.symm x, y] 1)) ∧
      (∀ x y : X, hR (SymRackAlgebra.phi x y) •
        f (Finsupp.single ![y ◃ x, SymmetricRack.symm y] 1) +
        f (Finsupp.single ![x, y] 1) = 0) := by
  rw [rackDegenSubmodule_succ_succ_le_ker_iff]
  have hvec : ∀ z : Fin 2 → X, z = ![z 0, z 1] := fun z ↦ by funext k; fin_cases k <;> rfl
  have hphi2 : ∀ x y : X, phiCoeff hR ![x, y] 0 = hR (SymRackAlgebra.phi x y) := fun _ _ ↦ rfl
  constructor
  · rintro ⟨hu, hv⟩
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · have h := hu ![x, y]; rw [uGen, map_sub, map_smul, sub_eq_zero, symmHead_pair] at h; exact h
    · have h := hv 0 ![x, y]; rw [vGen, map_add, map_smul, flipFace_zero_pair, hphi2] at h; exact h
  · rintro ⟨hu, hv⟩
    refine ⟨fun z ↦ ?_, fun i z ↦ ?_⟩
    · rw [hvec z, uGen, map_sub, map_smul, sub_eq_zero, symmHead_pair]; exact hu (z 0) (z 1)
    · obtain rfl : i = 0 := Fin.eq_zero i
      rw [hvec z, vGen, map_add, map_smul, flipFace_zero_pair, hphi2]; exact hv (z 0) (z 1)

/-- Boundary invariance on `U_n`: for every `n ≥ 2` and `u ∈ rackDegenU hR n`,
`∂_n u ∈ rackDegenSubmodule hR (n - 1)`. -/
theorem boundary_mem_degen_of_mem_U (hR : SymRackAlgebra X →+* R) (p : X) {n : ℕ}
    (hn : 2 ≤ n) {u : FreeRackChain R X n} (hu : u ∈ rackDegenU hR n) :
    boundary hR p n u ∈ rackDegenSubmodule hR (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨x, rfl⟩ := hu
  have hpsi : hR (SymRackAlgebra.eta (bracket x)) * psiCoeff hR x = psiCoeff hR (symmHead x) := by
    dsimp only [psiCoeff]
    rw [← map_mul, ← bracketFrom_act_bracket_omitFace 0 x, ← SymRackAlgebra.psi_symm,
      ← symmHead_omitFace_succ 0 x, bracket_symmHead, bracketFrom_symmHead_succ]
  have heq : boundary hR p (m + 2) (uGen hR x) =
      ∑ j : Fin (m + 1), ((-1 : ℤ) ^ (j.val + m)) •
        (phiCoeff hR (symmHead x) j • uGen hR (omitFace j.succ x) - uGen hR (actFace j x)) := by
    rw [uGen, map_sub, map_smul, boundary_succ_succ_single, boundary_succ_succ_single,
      boundarySuccSuccBasis, boundarySuccSuccBasis, smul_add, Finset.smul_sum]
    have hpsiterm :
        hR (SymRackAlgebra.eta (bracket x)) • (((-1 : ℤ) ^ m) •
          (psiCoeff hR x • Finsupp.single (omitFace 0 x) (1 : R))) =
        ((-1 : ℤ) ^ m) •
          (psiCoeff hR (symmHead x) • Finsupp.single (omitFace 0 (symmHead x)) (1 : R)) := by
      rw [smul_comm (hR (SymRackAlgebra.eta (bracket x))), smul_smul, hpsi, omitFace_zero_symmHead]
    rw [hpsiterm, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_comm (hR (SymRackAlgebra.eta (bracket x))), ← smul_sub]
    congr 1
    have hphi : hR (SymRackAlgebra.eta (bracket x)) * phiCoeff hR x j =
        phiCoeff hR (symmHead x) j * hR (SymRackAlgebra.eta (bracket (omitFace j.succ x))) := by
      dsimp only [phiCoeff]
      rw [← map_mul, ← map_mul, ← bracketFrom_act_bracket_omitFace j x,
        ← SymRackAlgebra.phi_symm_mul_eta, ← symmHead_omitFace_succ j x, bracket_symmHead,
        bracketFrom_symmHead_succ]
    rw [smul_sub, ← mul_smul (hR (SymRackAlgebra.eta (bracket x))), hphi, uGen, uGen, smul_sub,
      ← mul_smul (phiCoeff hR (symmHead x) j), bracket_actFace, ← symmHead_omitFace_succ,
      ← symmHead_actFace]
    exact sub_sub_sub_comm _ _ _ _
  rw [heq]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_of_tower_mem _ _ ?_
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (uGen_mem_degen hR _)) (uGen_mem_degen hR _)

end ChainComplex

end SymRack

end Papers.arxiv_2401_14143
