module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. K. Kozlov, "A note on Jordan-Kronecker
   invariants of semi-direct sums of sl(n) with a commutative ideal", arXiv:2409.04454v1,
   https://arxiv.org/abs/2409.04454v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04454.CoadjointInvariants
public import TauCeti.LinearAlgebra.SymmetricAlgebra.LieModule

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation

/-!
# Coadjoint Invariance of Vorontsov Determinants

This module proves that every Vorontsov determinant `vorontsovDet K d hn cols` lies in
`TauCeti.SymmetricAlgebra.lieInvariants` for the semidirect sum Lie algebra
$\mathfrak{sl}_n(K) \ltimes (K^n)^k$ in characteristic zero, using first-order dual-number
perturbations in `TrivSqZeroExt K K` via the public `evalPairLinear` interface.

All results in this module are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2409_04454.vorontsovDet_mem_lieInvariants`: coadjoint invariance of
  `vorontsovDet K d hn cols` in `TauCeti.SymmetricAlgebra.lieInvariants`.

## Source correspondence

* Proof of Theorem 1.1 (`main.tex`, line 80, sentence 4):
  - Coadjoint invariance of $\det M_y$: `vorontsovDet_mem_lieInvariants`.
-/

public section

namespace Papers.arxiv_2409_04454

open LieAlgebra LieAlgebra.SpecialLinearSemidirect Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 4. Coadjoint Invariance via Dual Numbers `TrivSqZeroExt K K` -/

private theorem lift_derivation_eq_snd_trivSqZeroExt {K M : Type*} [CommRing K] [AddCommGroup M]
    [Module K M] (ξ η : M →ₗ[K] K)
    (D : Derivation K (SymmetricAlgebra K M) (SymmetricAlgebra K M))
    (hD : ∀ m : M, SymmetricAlgebra.lift ξ (D (SymmetricAlgebra.ι K M m)) = η m)
    (P : SymmetricAlgebra K M) :
    SymmetricAlgebra.lift ξ (D P) =
      (SymmetricAlgebra.lift
        ((TrivSqZeroExt.inlAlgHom K K K).toLinearMap ∘ₗ ξ +
          TrivSqZeroExt.inrHom K K ∘ₗ η) P).snd := by
  let ψ : SymmetricAlgebra K M →ₐ[K] TrivSqZeroExt K K :=
    SymmetricAlgebra.lift
      ((TrivSqZeroExt.inlAlgHom K K K).toLinearMap ∘ₗ ξ + TrivSqZeroExt.inrHom K K ∘ₗ η)
  let ψ' : SymmetricAlgebra K M →ₐ[K] TrivSqZeroExt K K :=
    { toFun := fun Q ↦
        TrivSqZeroExt.inl (SymmetricAlgebra.lift ξ Q) +
          TrivSqZeroExt.inr (SymmetricAlgebra.lift ξ (D Q))
      map_one' := by simp
      map_mul' := fun Q₁ Q₂ ↦ by
        refine TrivSqZeroExt.ext (by simp) ?_
        simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
          TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, zero_add, add_zero, Derivation.leibniz, smul_eq_mul,
          map_add, map_mul, op_smul_eq_smul]
      map_zero' := by simp
      map_add' := fun Q₁ Q₂ ↦ by refine TrivSqZeroExt.ext (by simp) (by simp)
      commutes' := fun c ↦ by
        refine TrivSqZeroExt.ext ?_ ?_ <;> simp [TrivSqZeroExt.algebraMap_eq_inl] }
  have hEq : ψ = ψ' := by
    apply SymmetricAlgebra.algHom_ext
    refine LinearMap.ext fun m ↦ TrivSqZeroExt.ext ?_ ?_ <;> simp [ψ, ψ', hD m]
  simpa [ψ, ψ'] using (congrArg TrivSqZeroExt.snd (AlgHom.congr_fun hEq P)).symm

private theorem lift_lieModuleDerivation_eq_snd {K : Type*} [Field K] [CharZero K]
    {n k r : ℕ} (d : ℕ) (hn : n = k * d + r) (cols : Fin r → Fin k)
    (Y : SpecialLinear.sl (Fin n) K) (l : Fin k → Fin n → K)
    (x : SpecialLinearSemidirect (Fin n) (Fin k) K)
    (Zε : Matrix (Fin n) (Fin n) (TrivSqZeroExt K K)) (hZε : Zε.trace = 0)
    (Lε : Matrix (Fin n) (Fin k) (TrivSqZeroExt K K))
    (hφ : (TrivSqZeroExt.inlAlgHom K K K).toLinearMap ∘ₗ dualPairing Y l +
        TrivSqZeroExt.inrHom K K ∘ₗ (dualPairing Y l).kirillovForm x =
      evalPairLinear Zε Lε) :
    SymmetricAlgebra.lift (dualPairing Y l)
      (TauCeti.SymmetricAlgebra.lieModuleDerivation K
        (SpecialLinearSemidirect (Fin n) (Fin k) K)
        (SpecialLinearSemidirect (Fin n) (Fin k) K)
        x (vorontsovDet K d hn cols)) =
      (krylovColumnMatrix d hn cols Zε Lε).det.snd := by
  let g := SpecialLinearSemidirect (Fin n) (Fin k) K
  let ξ : Module.Dual K g := dualPairing Y l
  let η : g →ₗ[K] K := ξ.kirillovForm x
  have hD : ∀ z : g,
      SymmetricAlgebra.lift ξ
        (TauCeti.SymmetricAlgebra.lieModuleDerivation K g g x (SymmetricAlgebra.ι K g z)) =
        η z := fun z ↦ by
    rw [TauCeti.SymmetricAlgebra.lieModuleDerivation_ι, SymmetricAlgebra.lift_ι_apply,
      Module.Dual.kirillovForm_apply]
  rw [lift_derivation_eq_snd_trivSqZeroExt ξ η _ hD, hφ,
    lift_evalPairLinear_vorontsovDet d hn cols Zε hZε Lε]

private theorem evalPairLinear_trivSqZeroExt_eq {K : Type*} [CommRing K] {n k : ℕ}
    (Y : SpecialLinear.sl (Fin n) K) (l : Fin k → Fin n → K)
    (Z₁ : Matrix (Fin n) (Fin n) K) (L₁ : Matrix (Fin n) (Fin k) K)
    (z : SpecialLinearSemidirect (Fin n) (Fin k) K) :
    evalPairLinear (Y.valᵀ.map (TrivSqZeroExt.inlHom K K) + Z₁.map TrivSqZeroExt.inr)
        ((colMatrix l).map (TrivSqZeroExt.inlHom K K) + L₁.map TrivSqZeroExt.inr) z =
      TrivSqZeroExt.inl (dualPairing Y l z) +
        TrivSqZeroExt.inr ((Z₁ᵀ * z.right.val).trace + (L₁ᵀ * colMatrix z.left).trace) := by
  rw [evalPairLinear_apply]
  refine TrivSqZeroExt.ext ?_ ?_
  · simp [dualPairing_apply, dotProduct, colMatrix_apply, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.algebraMap_eq_inl]
  · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
      Matrix.trace, Matrix.diag, TrivSqZeroExt.snd_sum, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.add_apply, Matrix.map_apply, TrivSqZeroExt.inlHom_apply,
      TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, op_smul_eq_smul,
      smul_eq_mul, colMatrix_apply]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private theorem trace_inl_add_inr_eq_zero {K : Type*} [CommRing K] {n : ℕ}
    (Z₀ Z₁ : Matrix (Fin n) (Fin n) K) (h₀ : Z₀.trace = 0) (h₁ : Z₁.trace = 0) :
    (Z₀.map (TrivSqZeroExt.inlHom K K) + Z₁.map TrivSqZeroExt.inr).trace = 0 := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [Matrix.trace, TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_zero]
    simpa [Matrix.trace, Matrix.diag] using h₀
  · rw [Matrix.trace, TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_zero]
    simpa [Matrix.trace, Matrix.diag] using h₁

private theorem prod_one_add_inr {K ι : Type*} [CommRing K] (s : Finset ι) (f : ι → K) :
    ∏ i ∈ s, (1 + TrivSqZeroExt.inr (f i) : TrivSqZeroExt K K) =
      1 + TrivSqZeroExt.inr (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.prod_cons, Finset.sum_cons, ih]
    refine TrivSqZeroExt.ext (by simp) (by simp [add_comm])

private theorem det_one_add_map_inr {K : Type*} [CommRing K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) :
    (1 + M.map (TrivSqZeroExt.inr (R := K))).det =
      1 + TrivSqZeroExt.inr M.trace := by
  let E : Matrix (Fin n) (Fin n) (TrivSqZeroExt K K) := M.map TrivSqZeroExt.inr
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    have hdiag : ∀ i : Fin n, (1 + E) i i = 1 + TrivSqZeroExt.inr (M i i) := fun i ↦ by
      rw [Matrix.add_apply, Matrix.one_apply_eq]; rfl
    have hcongr : ∏ i : Fin n, (1 + E) i i = ∏ i : Fin n, (1 + TrivSqZeroExt.inr (M i i)) :=
      Finset.prod_congr rfl fun i _ ↦ hdiag i
    rw [hcongr]
    exact prod_one_add_inr Finset.univ (fun i ↦ M i i)
  · intro σ _ hσ1
    have hex : ∃ i₁ : Fin n, σ i₁ ≠ i₁ := by
      by_contra! hall; exact hσ1 (Equiv.ext hall)
    obtain ⟨i₁, hi₁⟩ := hex
    let i₂ : Fin n := σ i₁
    have hi₂ : σ i₂ ≠ i₂ := fun h ↦ hi₁ (σ.injective h)
    have hprod : ∏ i : Fin n, (1 + E) (σ i) i = 0 := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (1 + E) (σ i) i) (Finset.mem_univ i₁)]
      have hi₂_mem : i₂ ∈ Finset.univ.erase i₁ :=
        Finset.mem_erase.mpr ⟨hi₁, Finset.mem_univ i₂⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i₁)
        (fun i ↦ (1 + E) (σ i) i) hi₂_mem, ← mul_assoc]
      have hv₁ : (1 + E) (σ i₁) i₁ = TrivSqZeroExt.inr (M (σ i₁) i₁) := by simp [E, hi₁]
      have hv₂ : (1 + E) (σ i₂) i₂ = TrivSqZeroExt.inr (M (σ i₂) i₂) := by simp [E, hi₂]
      rw [hv₁, hv₂, TrivSqZeroExt.inr_mul_inr, zero_mul]
    rw [hprod, smul_zero]
  · intro h1; exact (h1 (Finset.mem_univ _)).elim

private theorem map_inr_mul_map_inr {K : Type*} [CommRing K] {m n p : ℕ}
    (M : Matrix (Fin m) (Fin n) K) (N : Matrix (Fin n) (Fin p) K) :
    (M.map (TrivSqZeroExt.inr (R := K))) * (N.map (TrivSqZeroExt.inr (R := K))) = 0 := by
  apply Matrix.ext; intro i j; simp [Matrix.mul_apply]

private theorem map_inl_mul_map_inr {K : Type*} [CommRing K] {m n p : ℕ}
    (M : Matrix (Fin m) (Fin n) K) (N : Matrix (Fin n) (Fin p) K) :
    (M.map (TrivSqZeroExt.inlHom K K)) * (N.map (TrivSqZeroExt.inr (R := K))) =
      (M * N).map TrivSqZeroExt.inr := by
  apply Matrix.ext; intro i j
  simp only [Matrix.mul_apply, Matrix.map_apply, TrivSqZeroExt.inlHom_apply,
    TrivSqZeroExt.inl_mul_inr, smul_eq_mul, TrivSqZeroExt.inr_sum]

private theorem map_inr_mul_map_inl {K : Type*} [CommRing K] {m n p : ℕ}
    (M : Matrix (Fin m) (Fin n) K) (N : Matrix (Fin n) (Fin p) K) :
    (M.map (TrivSqZeroExt.inr (R := K))) * (N.map (TrivSqZeroExt.inlHom K K)) =
      (M * N).map TrivSqZeroExt.inr := by
  apply Matrix.ext; intro i j
  refine TrivSqZeroExt.ext (by simp [Matrix.mul_apply, TrivSqZeroExt.fst_sum]) ?_
  simp only [Matrix.mul_apply, Matrix.map_apply, TrivSqZeroExt.inlHom_apply,
    TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl,
    TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inr, op_smul_eq_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

private theorem lift_dualPairing_lieModuleDerivation_inr_eq_zero {K : Type*} [Field K]
    [CharZero K] {n k r : ℕ} (d : ℕ) (hn : n = k * d + r) (cols : Fin r → Fin k)
    (Y A : SpecialLinear.sl (Fin n) K) (l : Fin k → Fin n → K) :
    SymmetricAlgebra.lift (dualPairing Y l)
      (TauCeti.SymmetricAlgebra.lieModuleDerivation K
        (SpecialLinearSemidirect (Fin n) (Fin k) K)
        (SpecialLinearSemidirect (Fin n) (Fin k) K)
        (SpecialLinearSemidirect.inr (Fin n) (Fin k) K A)
        (vorontsovDet K d hn cols)) = 0 := by
  let Z₀ : Matrix (Fin n) (Fin n) K := Y.valᵀ
  let L₀ : Matrix (Fin n) (Fin k) K := colMatrix l
  let inlH := TrivSqZeroExt.inlHom K K
  let U : Matrix (Fin n) (Fin n) (TrivSqZeroExt K K) := 1 + A.valᵀ.map TrivSqZeroExt.inr
  let Uinv : Matrix (Fin n) (Fin n) (TrivSqZeroExt K K) := 1 - A.valᵀ.map TrivSqZeroExt.inr
  let Zε : Matrix (Fin n) (Fin n) (TrivSqZeroExt K K) :=
    Z₀.map inlH + (A.valᵀ * Z₀ - Z₀ * A.valᵀ).map TrivSqZeroExt.inr
  let Lε : Matrix (Fin n) (Fin k) (TrivSqZeroExt K K) :=
    L₀.map inlH + (A.valᵀ * L₀).map TrivSqZeroExt.inr
  have hφ_eq : (TrivSqZeroExt.inlAlgHom K K K).toLinearMap ∘ₗ dualPairing Y l +
      TrivSqZeroExt.inrHom K K ∘ₗ
        (dualPairing Y l).kirillovForm (SpecialLinearSemidirect.inr (Fin n) (Fin k) K A) =
      evalPairLinear Zε Lε := by
    refine LinearMap.ext fun z ↦ ?_
    change TrivSqZeroExt.inl (dualPairing Y l z) +
      TrivSqZeroExt.inr ((dualPairing Y l).kirillovForm
        (SpecialLinearSemidirect.inr (Fin n) (Fin k) K A) z) =
      evalPairLinear (Z₀.map inlH + (A.valᵀ * Z₀ - Z₀ * A.valᵀ).map TrivSqZeroExt.inr)
        (L₀.map inlH + (A.valᵀ * L₀).map TrivSqZeroExt.inr) z
    rw [evalPairLinear_trivSqZeroExt_eq Y l (A.valᵀ * Z₀ - Z₀ * A.valᵀ) (A.valᵀ * L₀) z]
    congr 2
    rw [kirillovForm_dualPairing_apply, inr_right, inr_left, colMatrix_zero, Matrix.zero_mul,
      sub_zero]
    have hZ₁t : (A.valᵀ * Z₀ - Z₀ * A.valᵀ)ᵀ = Y.val * A.val - A.val * Y.val := by
      dsimp only [Z₀]
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_transpose]
    have hL₁t : (A.valᵀ * L₀)ᵀ = (colMatrix l)ᵀ * A.val := by
      dsimp only [L₀]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hZ₁t, hL₁t]
  have hZε_tr : Zε.trace = 0 := trace_inl_add_inr_eq_zero Z₀ _
    (by rw [Matrix.trace_transpose]; exact Y.prop)
    (by rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self])
  rw [lift_lieModuleDerivation_eq_snd d hn cols Y l _ Zε hZε_tr Lε hφ_eq]
  have hUinvU : Uinv * U = 1 := by
    simp only [U, Uinv, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      map_inr_mul_map_inr]
    abel
  have hUL : U * L₀.map inlH = Lε := by
    dsimp only [U, Lε]; rw [Matrix.add_mul, Matrix.one_mul, map_inr_mul_map_inl]
  have hUZ : U * Z₀.map inlH * Uinv = Zε := by
    dsimp only [U, Uinv, Zε]
    rw [Matrix.add_mul, Matrix.one_mul, map_inr_mul_map_inl, Matrix.mul_sub, Matrix.mul_one,
      Matrix.add_mul, map_inl_mul_map_inr, map_inr_mul_map_inr, add_zero]
    have hsub : (A.valᵀ * Z₀).map (TrivSqZeroExt.inr (R := K)) -
        (Z₀ * A.valᵀ).map (TrivSqZeroExt.inr (R := K)) =
        (A.valᵀ * Z₀ - Z₀ * A.valᵀ).map TrivSqZeroExt.inr := by
      apply Matrix.ext; intro i j; simp
    rw [← hsub]; abel
  have hpow : ∀ m : ℕ, (Zε ^ m) * Lε = U * (((Z₀.map inlH) ^ m) * L₀.map inlH) := by
    intro m
    induction m with
    | zero => simp [hUL]
    | succ m ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, ← hUZ]
      calc (U * Z₀.map inlH * Uinv) * (U * ((Z₀.map inlH) ^ m * L₀.map inlH))
          = U * Z₀.map inlH * (Uinv * U) * ((Z₀.map inlH) ^ m * L₀.map inlH) := by
            simp only [Matrix.mul_assoc]
        _ = U * (((Z₀.map inlH) ^ (m + 1)) * L₀.map inlH) := by
            rw [hUinvU, Matrix.mul_one, pow_succ']; simp only [Matrix.mul_assoc]
  have hmat : krylovColumnMatrix d hn cols Zε Lε =
      U * krylovColumnMatrix d hn cols (Z₀.map inlH) (L₀.map inlH) := by
    apply Matrix.ext; intro i q
    rw [krylovColumnMatrix_apply, Matrix.mul_apply]
    split_ifs with hq
    · have hcol : ∀ p : Fin n,
          krylovColumnMatrix d hn cols (Z₀.map inlH) (L₀.map inlH) p q =
            (((Z₀.map inlH) ^ (q.1 / k)) * L₀.map inlH) p
              ⟨q.1 % k, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq)⟩ :=
        fun p ↦ by rw [krylovColumnMatrix_apply, dite_eq_left hq]
      simp_rw [hcol]; rw [hpow (q.1 / k), Matrix.mul_apply]
    · have hcol : ∀ p : Fin n,
          krylovColumnMatrix d hn cols (Z₀.map inlH) (L₀.map inlH) p q =
            (((Z₀.map inlH) ^ d) * L₀.map inlH) p (cols ⟨q.1 - k * d, by omega⟩) :=
        fun p ↦ by rw [krylovColumnMatrix_apply, dite_eq_right hq]
      simp_rw [hcol]; rw [hpow d, Matrix.mul_apply]
  have hdetU : U.det = 1 := by
    have hAtr : A.val.trace = 0 := A.prop
    dsimp only [U]
    rw [det_one_add_map_inr, Matrix.trace_transpose, hAtr, TrivSqZeroExt.inr_zero, add_zero]
  rw [hmat, Matrix.det_mul, hdetU, one_mul, ← map_det_krylovColumnMatrix]
  rfl

private theorem pow_perturbation_krylov {K : Type*} [CommRing K] {n k : ℕ}
    (Z₀ : Matrix (Fin n) (Fin n) K) (L₀ : Matrix (Fin n) (Fin k) K)
    (W : Matrix (Fin k) (Fin n) K) (μ : K) (m : ℕ) :
    ∃ C : ℕ → Matrix (Fin k) (Fin k) K,
      (((Z₀.map (TrivSqZeroExt.inlHom K K) +
          (L₀ * W + μ • (1 : Matrix (Fin n) (Fin n) K)).map TrivSqZeroExt.inr) ^ m) *
        (L₀.map (TrivSqZeroExt.inlHom K K))) =
      ((Z₀ ^ m) * L₀).map (TrivSqZeroExt.inlHom K K) +
        (∑ b ∈ Finset.range m, ((Z₀ ^ b) * L₀) * C b).map TrivSqZeroExt.inr := by
  induction m with
  | zero => refine ⟨fun _ ↦ 0, by apply Matrix.ext; intro i j; simp⟩
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih
    let C' : ℕ → Matrix (Fin k) (Fin k) K := fun b ↦
      (if b = 0 then W * ((Z₀ ^ m) * L₀) else 0) +
      (if b = m then μ • (1 : Matrix (Fin k) (Fin k) K) else 0) +
      (if b = 0 then 0 else C (b - 1))
    refine ⟨C', ?_⟩
    rw [pow_succ', Matrix.mul_assoc, hC, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      map_inr_mul_map_inr, add_zero, ← Matrix.map_mul, ← Matrix.mul_assoc Z₀, ← pow_succ',
      map_inl_mul_map_inr, map_inr_mul_map_inl, add_assoc]
    congr 1
    have hsum_eq :
        (L₀ * W + μ • 1) * ((Z₀ ^ m) * L₀) +
          Z₀ * ∑ b ∈ Finset.range m, ((Z₀ ^ b) * L₀) * C b =
          ∑ b ∈ Finset.range (m + 1), ((Z₀ ^ b) * L₀) * C' b := by
      have hΔ : (L₀ * W + μ • 1) * ((Z₀ ^ m) * L₀) =
          ((Z₀ ^ 0) * L₀) * (W * ((Z₀ ^ m) * L₀)) +
            ((Z₀ ^ m) * L₀) * (μ • (1 : Matrix (Fin k) (Fin k) K)) := by
        rw [pow_zero, Matrix.one_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.smul_mul,
          Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
      have hZsum : Z₀ * ∑ b ∈ Finset.range m, ((Z₀ ^ b) * L₀) * C b =
          ∑ b ∈ Finset.range m, ((Z₀ ^ (b + 1)) * L₀) * C b := by
        rw [Matrix.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← pow_succ']
      have hsplit : ∑ b ∈ Finset.range (m + 1), ((Z₀ ^ b) * L₀) * C' b =
          (∑ b ∈ Finset.range (m + 1), if b = 0 then ((Z₀ ^ 0) * L₀) * (W * ((Z₀ ^ m) * L₀))
            else 0) +
          (∑ b ∈ Finset.range (m + 1), if b = m then
            ((Z₀ ^ m) * L₀) * (μ • (1 : Matrix (Fin k) (Fin k) K)) else 0) +
          (∑ b ∈ Finset.range (m + 1), if b = 0 then 0 else ((Z₀ ^ b) * L₀) * C (b - 1)) := by
        simp only [C', Matrix.mul_add, Finset.sum_add_distrib]
        congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun b _ ↦ ?_; split_ifs with hb <;> simp [hb]
          · refine Finset.sum_congr rfl fun b _ ↦ ?_; split_ifs with hb <;> simp [hb]
        · refine Finset.sum_congr rfl fun b _ ↦ ?_; split_ifs with hb <;> simp [hb]
      have hs3 : ∑ b ∈ Finset.range (m + 1),
          (if b = 0 then 0 else ((Z₀ ^ b) * L₀) * C (b - 1)) =
          ∑ b ∈ Finset.range m, ((Z₀ ^ (b + 1)) * L₀) * C b := by
        rw [Finset.sum_range_succ']; simp [add_comm]
      rw [hΔ, hZsum, hsplit, Finset.sum_ite_eq', Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_range.mpr (Nat.zero_lt_succ m)),
        ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self m)), hs3, add_assoc]
    rw [← hsum_eq]
    apply Matrix.ext; intro i j
    simp [Matrix.add_apply, Matrix.map_apply]

private def krylovColEquiv {n k d r : ℕ} (hk : 0 < k) (hn : n = k * d + r) :
    (Fin d × Fin k) ⊕ Fin r ≃ Fin n where
  toFun
    | Sum.inl (m, j) => ⟨m.1 * k + j.1, by have := m.2; have := j.2; nlinarith⟩
    | Sum.inr t => ⟨k * d + t.1, by omega⟩
  invFun q :=
    if hq : q.1 < k * d then
      Sum.inl (⟨q.1 / k, (Nat.div_lt_iff_lt_mul hk).mpr (by rw [mul_comm]; exact hq)⟩,
        ⟨q.1 % k, Nat.mod_lt _ hk⟩)
    else
      Sum.inr ⟨q.1 - k * d, by omega⟩
  left_inv x := by
    rcases x with ⟨m, j⟩ | t
    · have hlt : m.1 * k + j.1 < k * d := by have := m.2; have := j.2; nlinarith
      simp only [dite_eq_left hlt]
      have hdiv : (m.1 * k + j.1) / k = m.1 := by
        rw [mul_comm m.1 k, Nat.mul_add_div hk, Nat.div_eq_of_lt j.2, add_zero]
      have hmod : (m.1 * k + j.1) % k = j.1 := by
        rw [mul_comm m.1 k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
      congr 1; ext <;> simp [hdiv, hmod]
    · have hlt : ¬ (k * d + t.1 < k * d) := by omega
      simp only [dite_eq_right hlt]; congr 1; ext; simp
  right_inv q := by
    dsimp only; split_ifs with hq
    · ext; dsimp only; have := Nat.div_add_mod q.1 k; linarith
    · ext; dsimp only; omega

private theorem lift_dualPairing_lieModuleDerivation_inl_eq_zero {K : Type*} [Field K]
    [CharZero K] {n k r : ℕ} (hn_pos : 0 < n) (d : ℕ) (hn : n = k * d + r)
    (cols : Fin r → Fin k) (Y : SpecialLinear.sl (Fin n) K) (l v : Fin k → Fin n → K) :
    SymmetricAlgebra.lift (dualPairing Y l)
      (TauCeti.SymmetricAlgebra.lieModuleDerivation K
        (SpecialLinearSemidirect (Fin n) (Fin k) K)
        (SpecialLinearSemidirect (Fin n) (Fin k) K)
        (SpecialLinearSemidirect.inl (Fin n) (Fin k) K v)
        (vorontsovDet K d hn cols)) = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact Fin.elim0 (cols ⟨0, by omega⟩)
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  let Z₀ : Matrix (Fin n) (Fin n) K := Y.valᵀ
  let L₀ : Matrix (Fin n) (Fin k) K := colMatrix l
  let V : Matrix (Fin n) (Fin k) K := colMatrix v
  let W : Matrix (Fin k) (Fin n) K := -Vᵀ
  let μ : K := (V * L₀ᵀ).trace / (n : K)
  let Δ : Matrix (Fin n) (Fin n) K := L₀ * W + μ • 1
  let inlH := TrivSqZeroExt.inlHom K K
  let Zε : Matrix (Fin n) (Fin n) (TrivSqZeroExt K K) := Z₀.map inlH + Δ.map TrivSqZeroExt.inr
  let Lε : Matrix (Fin n) (Fin k) (TrivSqZeroExt K K) := L₀.map inlH
  have hφ_eq : (TrivSqZeroExt.inlAlgHom K K K).toLinearMap ∘ₗ dualPairing Y l +
      TrivSqZeroExt.inrHom K K ∘ₗ
        (dualPairing Y l).kirillovForm (SpecialLinearSemidirect.inl (Fin n) (Fin k) K v) =
      evalPairLinear Zε Lε := by
    have hL0 : Lε = L₀.map inlH + (0 : Matrix (Fin n) (Fin k) K).map TrivSqZeroExt.inr := by
      apply Matrix.ext; intro i j; simp [Lε]
    refine LinearMap.ext fun z ↦ ?_
    rw [hL0]
    change TrivSqZeroExt.inl (dualPairing Y l z) +
      TrivSqZeroExt.inr ((dualPairing Y l).kirillovForm
        (SpecialLinearSemidirect.inl (Fin n) (Fin k) K v) z) =
      evalPairLinear (Z₀.map inlH + Δ.map TrivSqZeroExt.inr)
        (L₀.map inlH + (0 : Matrix (Fin n) (Fin k) K).map TrivSqZeroExt.inr) z
    rw [evalPairLinear_trivSqZeroExt_eq Y l Δ 0 z]
    congr 2
    rw [kirillovForm_dualPairing_apply, inl_right, inl_left, ZeroMemClass.coe_zero,
      Matrix.mul_zero, Matrix.zero_mul, sub_self, zero_sub, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.trace_zero, add_zero, Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero,
      add_zero]
    have hΔt : Δᵀ = -(V * L₀ᵀ) + μ • (1 : Matrix (Fin n) (Fin n) K) := by
      dsimp only [Δ, W]
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_neg,
        Matrix.transpose_transpose, Matrix.neg_mul, Matrix.transpose_smul, Matrix.transpose_one]
    have hz_tr : z.right.val.trace = 0 := z.right.prop
    rw [hΔt, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, hz_tr, smul_zero, add_zero]
  have hΔtr : Δ.trace = 0 := by
    dsimp only [Δ, W, μ]
    rw [Matrix.mul_neg, Matrix.trace_add, Matrix.trace_neg, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul, div_mul_cancel₀ _ hnK]
    have htr_eq : (L₀ * Vᵀ).trace = (V * L₀ᵀ).trace := by
      rw [← Matrix.trace_transpose (L₀ * Vᵀ), Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [htr_eq, neg_add_cancel]
  have hZε_tr : Zε.trace = 0 :=
    trace_inl_add_inr_eq_zero Z₀ Δ (by rw [Matrix.trace_transpose]; exact Y.prop) hΔtr
  rw [lift_lieModuleDerivation_eq_snd d hn cols Y l _ Zε hZε_tr Lε hφ_eq]
  choose C hC using pow_perturbation_krylov Z₀ L₀ W μ
  let M₀ : Matrix (Fin n) (Fin n) K := krylovColumnMatrix d hn cols Z₀ L₀
  let N : Matrix (Fin n) (Fin n) K := Matrix.of fun p q ↦
    if hp : p.1 < k * d then
      if hq : q.1 < k * d then
        if p.1 / k < q.1 / k then
          C (q.1 / k) (p.1 / k) ⟨p.1 % k, Nat.mod_lt _ hk_pos⟩ ⟨q.1 % k, Nat.mod_lt _ hk_pos⟩
        else 0
      else C d (p.1 / k) ⟨p.1 % k, Nat.mod_lt _ hk_pos⟩ (cols ⟨q.1 - k * d, by omega⟩)
    else 0
  have hN_upper : ∀ p q : Fin n, q ≤ p → N p q = 0 := by
    intro p q hqp
    dsimp only [N]; rw [Matrix.of_apply]
    split_ifs with hp hq hb
    · exfalso
      have hqp_val : q.1 ≤ p.1 := hqp
      have h1 : p.1 < k * (p.1 / k + 1) := by
        have hdm := Nat.div_add_mod p.1 k
        have hlt := Nat.mod_lt p.1 hk_pos
        rw [Nat.mul_add, mul_one]
        omega
      have h2 : k * (p.1 / k + 1) ≤ k * (q.1 / k) := Nat.mul_le_mul_left k hb
      have h3 : k * (q.1 / k) ≤ q.1 := Nat.mul_div_le q.1 k
      omega
    · rfl
    · exfalso; omega
    · rfl
  have hmat_eq : krylovColumnMatrix d hn cols Zε Lε =
      (M₀.map inlH) * (1 + N.map TrivSqZeroExt.inr) := by
    rw [Matrix.mul_add, Matrix.mul_one, map_inl_mul_map_inr]
    apply Matrix.ext; intro i q
    rw [Matrix.add_apply, krylovColumnMatrix_apply]
    have hMN : (M₀ * N) i q =
        if hq : q.1 < k * d then
          (∑ b ∈ Finset.range (q.1 / k), ((Z₀ ^ b) * L₀) * C (q.1 / k) b) i
            ⟨q.1 % k, Nat.mod_lt _ hk_pos⟩
        else
          (∑ b ∈ Finset.range d, ((Z₀ ^ b) * L₀) * C d b) i
            (cols ⟨q.1 - k * d, by omega⟩) := by
      rw [Matrix.mul_apply, ← Equiv.sum_comp (krylovColEquiv hk_pos hn), Fintype.sum_sum_type,
        Fintype.sum_prod_type]
      have hright_zero : ∑ t : Fin r,
          M₀ i (krylovColEquiv hk_pos hn (Sum.inr t)) *
            N (krylovColEquiv hk_pos hn (Sum.inr t)) q = 0 := by
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have hp : ¬ ((krylovColEquiv hk_pos hn (Sum.inr t)).1 < k * d) := by
          dsimp [krylovColEquiv]; omega
        simp [N, hp]
      rw [hright_zero, add_zero]
      have hleft_val : ∀ (m : Fin d) (s : Fin k),
          M₀ i (krylovColEquiv hk_pos hn (Sum.inl (m, s))) = ((Z₀ ^ m.1) * L₀) i s ∧
          N (krylovColEquiv hk_pos hn (Sum.inl (m, s))) q =
            if hq : q.1 < k * d then
              if m.1 < q.1 / k then C (q.1 / k) m.1 s ⟨q.1 % k, Nat.mod_lt _ hk_pos⟩ else 0
            else C d m.1 s (cols ⟨q.1 - k * d, by omega⟩) := by
        intro m s
        have hlt : m.1 * k + s.1 < k * d := by have := m.2; have := s.2; nlinarith
        have hdiv : (m.1 * k + s.1) / k = m.1 := by
          rw [mul_comm m.1 k, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt s.2, add_zero]
        have hmod : (m.1 * k + s.1) % k = s.1 := by
          rw [mul_comm m.1 k, Nat.mul_add_mod, Nat.mod_eq_of_lt s.2]
        constructor
        · dsimp only [M₀, krylovColEquiv, Equiv.coe_fn_mk]
          rw [krylovColumnMatrix_apply, dite_eq_left hlt]; simp [hdiv, hmod]
        · dsimp only [N, krylovColEquiv, Equiv.coe_fn_mk]
          rw [Matrix.of_apply, dite_eq_left hlt]; simp [hdiv, hmod]
      split_ifs with hq
      · have hq_lt_d : q.1 / k < d :=
          (Nat.div_lt_iff_lt_mul hk_pos).mpr (by rw [mul_comm]; exact hq)
        have lhs_eq : (∑ a : Fin d, ∑ s : Fin k,
            M₀ i (krylovColEquiv hk_pos hn (Sum.inl (a, s))) *
              N (krylovColEquiv hk_pos hn (Sum.inl (a, s))) q) =
            ∑ a : Fin d, if a.1 < q.1 / k then
              ∑ s : Fin k, ((Z₀ ^ a.1) * L₀) i s * C (q.1 / k) a.1 s ⟨q.1 % k, Nat.mod_lt _ hk_pos⟩
            else 0 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          split_ifs with ha
          · refine Finset.sum_congr rfl fun s _ ↦ ?_
            obtain ⟨hm₀, hn₀⟩ := hleft_val a s
            rw [hm₀, hn₀, dite_eq_left hq, ite_eq_left ha]
          · refine Finset.sum_eq_zero fun s _ ↦ ?_
            obtain ⟨_, hn₀⟩ := hleft_val a s
            rw [hn₀, dite_eq_left hq, ite_eq_right ha, mul_zero]
        rw [lhs_eq, Fin.sum_univ_eq_sum_range
          (fun b ↦ if b < q.1 / k then
            ∑ s : Fin k, ((Z₀ ^ b) * L₀) i s * C (q.1 / k) b s ⟨q.1 % k, Nat.mod_lt _ hk_pos⟩
          else 0) d]
        rw [← Finset.sum_subset (Finset.range_mono (le_of_lt hq_lt_d))]
        · simp only [Matrix.sum_apply, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun b hb ↦ ?_; rw [ite_eq_left (Finset.mem_range.mp hb)]
        · intro b _ hbn; rw [ite_eq_right (fun h ↦ hbn (Finset.mem_range.mpr h))]
      · have lhs_eq : (∑ a : Fin d, ∑ s : Fin k,
            M₀ i (krylovColEquiv hk_pos hn (Sum.inl (a, s))) *
              N (krylovColEquiv hk_pos hn (Sum.inl (a, s))) q) =
            ∑ a : Fin d, ∑ s : Fin k,
              ((Z₀ ^ a.1) * L₀) i s * C d a.1 s (cols ⟨q.1 - k * d, by omega⟩) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          obtain ⟨hm₀, hn₀⟩ := hleft_val a s; rw [hm₀, hn₀, dite_eq_right hq]
        rw [lhs_eq, Fin.sum_univ_eq_sum_range
          (fun b ↦ ∑ s : Fin k, ((Z₀ ^ b) * L₀) i s *
            C d b s (cols ⟨q.1 - k * d, by omega⟩)) d]
        simp only [Matrix.sum_apply, Matrix.mul_apply]
    split_ifs with hq
    · have hc_eq := congrFun (congrFun (hC (q.1 / k)) i) ⟨q.1 % k, Nat.mod_lt _ hk_pos⟩
      dsimp only [Zε, Lε, inlH] at hc_eq ⊢
      rw [hc_eq]
      simp only [M₀, Matrix.add_apply, Matrix.map_apply, krylovColumnMatrix_apply,
        dite_eq_left hq, hMN]
    · have hc_eq := congrFun (congrFun (hC d) i) (cols ⟨q.1 - k * d, by omega⟩)
      dsimp only [Zε, Lε, inlH] at hc_eq ⊢
      rw [hc_eq]
      simp only [M₀, Matrix.add_apply, Matrix.map_apply, krylovColumnMatrix_apply,
        dite_eq_right hq, hMN]
  have hT_ut : (1 + N.map (TrivSqZeroExt.inr (R := K))).IsUpperTriangular := by
    intro p q hqp
    have hneq : p ≠ q := ne_of_gt hqp
    simp [hneq, hN_upper p q (le_of_lt hqp)]
  have hT_det : (1 + N.map (TrivSqZeroExt.inr (R := K))).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hT_ut]
    exact Finset.prod_eq_one fun q _ ↦ by simp [hN_upper q q (le_refl q)]
  rw [hmat_eq, Matrix.det_mul, hT_det, mul_one, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rfl

/-- Every Vorontsov determinant `vorontsovDet K d hn cols` is a coadjoint invariant of
$\mathfrak{sl}_n(K) \ltimes (K^n)^k$ in characteristic zero. -/
theorem vorontsovDet_mem_lieInvariants (K : Type*) [Field K] [CharZero K] {n k r : ℕ} (d : ℕ)
    (hn : n = k * d + r) (cols : Fin r → Fin k) :
    vorontsovDet K d hn cols ∈
      TauCeti.SymmetricAlgebra.lieInvariants K
        (SpecialLinearSemidirect (Fin n) (Fin k) K)
        (SpecialLinearSemidirect (Fin n) (Fin k) K) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [vorontsovDet_def, Matrix.det_isEmpty]
    exact Subalgebra.one_mem _
  · have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    rw [TauCeti.SymmetricAlgebra.mem_lieInvariants]
    intro x
    apply TauCeti.SymmetricAlgebra.eq_of_forall_lift_apply_eq
    intro ξ
    obtain ⟨⟨Y, l⟩, rfl⟩ := (dualEquivCharZero (Fin n) (Fin k) K).surjective ξ
    rw [dualEquivCharZero_apply, map_zero, eq_inl_add_inr x, map_add, add_apply,
      map_add, lift_dualPairing_lieModuleDerivation_inl_eq_zero hn_pos d hn cols Y l x.left,
      lift_dualPairing_lieModuleDerivation_inr_eq_zero d hn cols Y x.right l, add_zero]

end Papers.arxiv_2409_04454
