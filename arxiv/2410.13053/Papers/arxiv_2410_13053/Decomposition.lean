module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toghrul Karimov, "Verification of Linear
   Dynamical Systems via O-Minimality of the Real Numbers", arXiv:2410.13053,
   https://arxiv.org/abs/2410.13053. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13053.RealAlgApprox

import PaperLib.LinearAlgebra.Matrix.Diagonalizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.JordanChevalley
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap

/-!
# Scaling–Rotation Matrix Decomposition (Section 3, Lemma L386)

This module formalizes existence and uniqueness of the canonical commuting scaling–rotation
decomposition `M = C D = D C` of Section 3 of Karimov (arXiv:2410.13053):

1. Every real matrix `M ∈ ℝ^{d × d}` admits a canonical decomposition `(C, D)` where `C` is a
   scaling matrix (all complex eigenvalues in `ℝ_{≥ 0}`), `D` is a rotation matrix
   (diagonalizable over `ℂ` with all eigenvalues on `𝕋`), `M = C D = D C`, and `D` acts as the
   identity on `ker (M^d)`.
2. This canonical decomposition is unique.

First-order algebraic characterizations and computable extraction of `(C, D)` in `langOR` are
developed in `Papers.arxiv_2410_13053.EffectiveDecomposition`.

## Main definitions

* `Papers.arxiv_2410_13053.IsCanonicalDecomposition`: commuting scaling–rotation decomposition
  with `D *ᵥ v = v` on `ker (M^d)`.

## Main results

* `Papers.arxiv_2410_13053.exists_canonicalDecomposition`: existence of a canonical
  decomposition for every `M : Matrix (Fin d) (Fin d) ℝ`.
* `Papers.arxiv_2410_13053.IsRotationMatrix.isUnit`: every rotation matrix is invertible.
* `Papers.arxiv_2410_13053.isCanonicalDecomposition_unique`: uniqueness of canonical `(C, D)`.
-/

namespace Papers.arxiv_2410_13053

open FirstOrder FirstOrder.Language Polynomial
open scoped Matrix

public section

/-! ### Canonical decomposition predicate -/

/-- A *canonical decomposition* of `M ∈ ℝ^{d × d}` is a decomposition `(C, D)` in which `D` acts
as the identity on the generalized zero eigenspace `ker (M^d)`. -/
@[expose] def IsCanonicalDecomposition {d : ℕ} (M C D : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  IsDecomposition M C D ∧ ∀ v : Fin d → ℝ, (M ^ d) *ᵥ v = 0 → D *ᵥ v = v

/-! ### Algebraic properties of spectrum, nilpotents, and semisimple matrices -/

/-- Conjugation by an invertible matrix preserves the spectrum. -/
theorem conj_matrix_spectrum {n : ℕ} {K : Type*} [Field K]
    (P : Matrix.GeneralLinearGroup (Fin n) K) (A : Matrix (Fin n) (Fin n) K) :
    spectrum K (P⁻¹.1 * A * P.1) = spectrum K A := by
  let e : Matrix (Fin n) (Fin n) K ≃ₐ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun X ↦ P⁻¹.1 * X * P.1
      invFun := fun X ↦ P.1 * X * P⁻¹.1
      left_inv := fun X ↦ by simp [Matrix.mul_assoc, ← Matrix.mul_assoc P.1]
      right_inv := fun X ↦ by
        calc P⁻¹.1 * (P.1 * X * P⁻¹.1) * P.1
            = (P⁻¹.1 * P.1) * X * (P⁻¹.1 * P.1) := by simp [Matrix.mul_assoc]
          _ = X := by simp
      map_mul' := fun X Y ↦ by
        calc P⁻¹.1 * (X * Y) * P.1
            = (P⁻¹.1 * X * (P.1 * P⁻¹.1)) * Y * P.1 := by simp [Matrix.mul_assoc]
          _ = (P⁻¹.1 * X * P.1) * (P⁻¹.1 * Y * P.1) := by simp [Matrix.mul_assoc]
      map_add' := fun X Y ↦ by simp [mul_add, add_mul]
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, mul_one,
          Units.inv_mul] }
  exact AlgEquiv.spectrum_eq e A

private theorem conj_matrix_spectrum_left {n : ℕ} {K : Type*} [Field K]
    (P : Matrix.GeneralLinearGroup (Fin n) K) (A : Matrix (Fin n) (Fin n) K) :
    spectrum K (P.1 * A * P⁻¹.1) = spectrum K A := by
  simpa using conj_matrix_spectrum P⁻¹ A

/-- Reindexing both row and column indices by an equivalence preserves the spectrum. -/
theorem reindex_matrix_spectrum {n m : ℕ} {K : Type*} [Field K]
    (e : Fin n ≃ Fin m) (A : Matrix (Fin n) (Fin n) K) :
    spectrum K (A.reindex e e) = spectrum K A := by
  let f : Matrix (Fin n) (Fin n) K ≃ₐ[K] Matrix (Fin m) (Fin m) K :=
    Matrix.reindexAlgEquiv K K e
  exact AlgEquiv.spectrum_eq f A

private theorem matrix_mulVecLin_pow {d : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin d) (Fin d) K) (k : ℕ) : (A ^ k).mulVecLin = A.mulVecLin ^ k := by
  induction k with
  | zero => exact Matrix.mulVecLin_one
  | succ k ih =>
    rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Matrix.mulVecLin_mul, ih]

private theorem matrix_commute_mulVecLin {d : ℕ} {K : Type*} [Field K]
    {A B : Matrix (Fin d) (Fin d) K} (h : Commute A B) : Commute A.mulVecLin B.mulVecLin := by
  rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, h.eq]

private theorem matrix_map_ofReal_pow {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    (A ^ k).map Complex.ofReal = A.map Complex.ofReal ^ k :=
  Complex.ofRealHom.mapMatrix.map_pow A k

private theorem matrix_map_ofReal_add {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    (A + B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal :=
  Complex.ofRealHom.mapMatrix.map_add A B

private theorem matrix_map_ofReal_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Complex.ofRealHom.mapMatrix.map_mul A B

private theorem matrix_reindex_one {n m : ℕ} (e : Fin n ≃ Fin m) :
    (1 : Matrix (Fin n) (Fin n) ℝ).reindex e e = 1 := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply]

private theorem spectrum_add_nilpotent_commute {n : ℕ} {K : Type*} [Field K]
    {A B : Matrix (Fin n) (Fin n) K} (hcomm : Commute A B) (hB : IsNilpotent B) :
    spectrum K (A + B) = spectrum K A := by
  have haux : ∀ {X Y : Matrix (Fin n) (Fin n) K}, Commute X Y → IsNilpotent Y →
      spectrum K (X + Y) ⊆ spectrum K X := by
    intro X Y hc hY μ hμ
    by_contra hnot
    rw [spectrum.mem_iff] at hμ hnot
    push Not at hnot
    obtain ⟨u, hu⟩ := hnot
    have hcomm_u : Commute u⁻¹.1 Y := by
      have hc' : Commute (algebraMap K (Matrix (Fin n) (Fin n) K) μ - X) Y :=
        (Algebra.commute_algebraMap_left μ Y).sub_left hc
      rw [← hu] at hc'
      exact hc'.units_inv_left
    have hnil : IsNilpotent (u⁻¹.1 * (-Y)) := by
      obtain ⟨k, hk⟩ := hY
      refine ⟨k, ?_⟩
      rw [(hcomm_u.neg_right).mul_pow, neg_pow, hk, mul_zero, mul_zero]
    have hunit_one : IsUnit (1 + u⁻¹.1 * (-Y)) := by
      simpa using hnil.isUnit_one_add
    have hfac : algebraMap K (Matrix (Fin n) (Fin n) K) μ - (X + Y) =
        u.1 * (1 + u⁻¹.1 * (-Y)) := by
      rw [mul_add, mul_one, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, hu]
      abel
    rw [hfac] at hμ
    exact hμ (u.isUnit.mul hunit_one)
  refine Set.Subset.antisymm (haux hcomm hB) ?_
  have h1 : A = (A + B) + (-B) := by abel
  have hc1 : Commute (A + B) (-B) := (hcomm.add_left (Commute.refl B)).neg_right
  have hB' : IsNilpotent (-B) := hB.neg
  have hsub := haux hc1 hB'
  rwa [← h1] at hsub

/-- Every nilpotent `d × d` matrix over a field satisfies `N ^ d = 0`. -/
theorem matrix_isNilpotent_pow_dim {d : ℕ} {K : Type*} [Field K]
    {N : Matrix (Fin d) (Fin d) K} (hN : IsNilpotent N) : N ^ d = 0 := by
  have hlin : IsNilpotent N.mulVecLin := by
    obtain ⟨k, hk⟩ := hN
    exact ⟨k, by rw [← matrix_mulVecLin_pow, hk]; simp⟩
  have hcp := hlin.charpoly_eq_X_pow_finrank
  have hfr : Module.finrank K (Fin d → K) = d := Module.finrank_fin_fun K
  rw [hfr, Matrix.charpoly_mulVecLin] at hcp
  have hch := Matrix.aeval_self_charpoly N
  rw [hcp, map_pow, Polynomial.aeval_X] at hch
  exact hch

/-- Entrywise coercion `ℝ → ℂ` on matrices is injective. -/
theorem matrix_map_ofReal_inj {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (h : A.map Complex.ofReal = B.map Complex.ofReal) : A = B := by
  ext i j
  have hij := congrFun (congrFun h i) j
  exact Complex.ofReal_injective hij

/-- Lift a real invertible matrix to `GL(d, ℂ)`. -/
theorem gl_map_ofReal {d : ℕ} (T : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    ∃ T' : Matrix.GeneralLinearGroup (Fin d) ℂ,
      T'.1 = T.1.map Complex.ofReal ∧ T'⁻¹.1 = T⁻¹.1.map Complex.ofReal := by
  let f := Complex.ofRealHom.mapMatrix (m := Fin d)
  refine ⟨Units.map f.toMonoidHom T, rfl, rfl⟩

/-! ### Existence of canonical scaling–rotation decomposition -/

/-- Every real matrix `M ∈ ℝ^{d × d}` admits a canonical scaling–rotation decomposition `(C, D)`.
-/
theorem exists_canonicalDecomposition {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    ∃ C D : Matrix (Fin d) (Fin d) ℝ, IsCanonicalDecomposition M C D := by
  -- Step 1: Additive Jordan-Chevalley M = S + N over ℝ
  obtain ⟨N_lin, hN_adj, S_lin, hS_adj, hN_nil, hS_ss, hMSN⟩ :=
    Module.End.exists_isNilpotent_isSemisimple (f := M.mulVecLin)
  let S : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix' S_lin
  let N : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix' N_lin
  have hS_lin : S.mulVecLin = S_lin := Matrix.toLin'_toMatrix' S_lin
  have hN_lin : N.mulVecLin = N_lin := Matrix.toLin'_toMatrix' N_lin
  have hM_eq : M = S + N := by
    apply Matrix.toLin'.injective
    change M.mulVecLin = (S + N).mulVecLin
    rw [Matrix.mulVecLin_add, hS_lin, hN_lin, hMSN, add_comm]
  have hcomm_SN : Commute S N := by
    have hcomm_lin : Commute S_lin N_lin := by
      have hcomm_sub : ∀ x ∈ Algebra.adjoin ℝ ({M.mulVecLin} : Set (Module.End ℝ (Fin d → ℝ))),
          ∀ y ∈ Algebra.adjoin ℝ ({M.mulVecLin} : Set (Module.End ℝ (Fin d → ℝ))),
          Commute x y := by
        intro x hx y hy
        have hM_mem : ∀ z ∈ Algebra.adjoin ℝ ({M.mulVecLin} : Set (Module.End ℝ (Fin d → ℝ))),
            Commute M.mulVecLin z := by
          intro z hz
          refine Algebra.adjoin_induction
            (fun a ha ↦ by rw [Set.mem_singleton_iff.mp ha])
            (fun r ↦ Algebra.commute_algebraMap_right r M.mulVecLin)
            (fun _ _ _ _ h₁ h₂ ↦ h₁.add_right h₂)
            (fun _ _ _ _ h₁ h₂ ↦ h₁.mul_right h₂) hz
        refine Algebra.adjoin_induction
          (fun a ha ↦ by rw [Set.mem_singleton_iff.mp ha]; exact hM_mem y hy)
          (fun r ↦ Algebra.commute_algebraMap_left r y)
          (fun _ _ _ _ h₁ h₂ ↦ h₁.add_left h₂)
          (fun _ _ _ _ h₁ h₂ ↦ h₁.mul_left h₂) hx
      exact hcomm_sub S_lin hS_adj N_lin hN_adj
    apply Matrix.toLin'.injective
    change (S * N).mulVecLin = (N * S).mulVecLin
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, hS_lin, hN_lin]
    exact hcomm_lin
  have hN_nil_mat : IsNilpotent N := by
    obtain ⟨k, hk⟩ := hN_nil
    refine ⟨k, ?_⟩
    apply Matrix.toLin'.injective
    change (N ^ k).mulVecLin = (0 : Matrix (Fin d) (Fin d) ℝ).mulVecLin
    rw [matrix_mulVecLin_pow, hN_lin, hk]; simp
  have hS_ss_mat : Module.End.IsSemisimple S.mulVecLin := by rwa [hS_lin]
  -- Step 2: Real Jordan canonical form of S
  obtain ⟨r, l, hrl, lam, α, ω, T, hω, hT⟩ :=
    Matrix.exists_realJordanFin_pos_of_isSemisimple hS_ss_mat
  let e : Fin (r + 2 * l) ≃ Fin d := finCongr hrl
  -- Build polar factors D_blk and C_blk in realJordanFin form
  let d_lam : Fin r → ℝ := fun i ↦ if lam i < 0 then -1 else 1
  let c_lam : Fin r → ℝ := fun i ↦ |lam i|
  let ρ : Fin l → ℝ := fun j ↦ Real.sqrt (α j ^ 2 + ω j ^ 2)
  have hρ_pos : ∀ j, 0 < ρ j := fun j ↦
    Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (α j), hω j])
  have hρ_sq : ∀ j, ρ j ^ 2 = α j ^ 2 + ω j ^ 2 := fun j ↦
    Real.sq_sqrt (by positivity)
  let d_α : Fin l → ℝ := fun j ↦ α j / ρ j
  let d_ω : Fin l → ℝ := fun j ↦ ω j / ρ j
  let c_α : Fin l → ℝ := ρ
  let c_ω : Fin l → ℝ := 0
  let D_blk : Matrix (Fin (r + 2 * l)) (Fin (r + 2 * l)) ℝ :=
    Matrix.realJordanFin d_lam d_α d_ω
  let C_blk : Matrix (Fin (r + 2 * l)) (Fin (r + 2 * l)) ℝ :=
    Matrix.realJordanFin c_lam c_α c_ω
  have hCD_blk : C_blk * D_blk = Matrix.realJordanFin lam α ω := by
    simp only [C_blk, D_blk, Matrix.realJordanFin_mul]
    congr 1
    · funext i
      simp only [Pi.mul_apply, c_lam, d_lam]
      split_ifs with h
      · rw [abs_of_neg h]; ring
      · rw [abs_of_nonneg (not_lt.mp h)]; ring
    · funext j
      have hne : ρ j ≠ 0 := (hρ_pos j).ne'
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.zero_apply, c_α, c_ω, d_α, d_ω, zero_mul,
        sub_zero]
      exact mul_div_cancel₀ (α j) hne
    · funext j
      have hne : ρ j ≠ 0 := (hρ_pos j).ne'
      simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply, c_α, c_ω, d_α, d_ω, zero_mul,
        add_zero]
      exact mul_div_cancel₀ (ω j) hne
  have hD_orth : D_blkᵀ * D_blk = 1 := by
    rw [Matrix.transpose_realJordanFin, Matrix.realJordanFin_mul]
    have h1 : Matrix.realJordanFin (1 : Fin r → ℝ) (1 : Fin l → ℝ) 0 = 1 := by
      ext p q
      simp only [Matrix.realJordanFin_def, Matrix.realJordanSum_def, Matrix.realJordanTwoBlock_def,
        Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
      have heq : (Matrix.realJordanIndexEquiv r l).symm p =
          (Matrix.realJordanIndexEquiv r l).symm q ↔ p = q :=
        (Matrix.realJordanIndexEquiv r l).symm.injective.eq_iff
      cases hp : (Matrix.realJordanIndexEquiv r l).symm p with
      | inl i₁ =>
        cases hq : (Matrix.realJordanIndexEquiv r l).symm q with
        | inl i₂ =>
          have : i₁ = i₂ ↔ p = q := by
            rw [← heq, hp, hq]
            simp
          simp [Matrix.one_apply, this]
        | inr jk₂ =>
          have : p ≠ q := by intro h; rw [h, hq] at hp; cases hp
          simp [this]
      | inr jk₁ =>
        cases hq : (Matrix.realJordanIndexEquiv r l).symm q with
        | inl i₂ =>
          have : p ≠ q := by intro h; rw [h, hq] at hp; cases hp
          simp [this]
        | inr jk₂ =>
          have : jk₁ = jk₂ ↔ p = q := by
            rw [← heq, hp, hq]
            simp
          rcases jk₁ with ⟨j₁, k₁⟩
          rcases jk₂ with ⟨j₂, k₂⟩
          by_cases hj : j₁ = j₂
          · subst hj
            fin_cases k₁ <;> fin_cases k₂ <;> simp_all
          · have hne : p ≠ q := fun h ↦ hj (by
              have := this.mpr h
              exact congrArg Prod.fst this)
            simp [Matrix.blockDiagonal_apply, hj, hne]
    rw [← h1]
    congr 1
    · funext i; simp only [Pi.mul_apply, Pi.one_apply, d_lam]; split_ifs <;> ring
    · funext j
      have hne : ρ j ≠ 0 := (hρ_pos j).ne'
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.one_apply, d_α, d_ω]
      field_simp [hne]
      linarith [hρ_sq j]
    · funext j
      simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.zero_apply, d_α, d_ω]
      ring
  have hD_orth_r : D_blk * D_blkᵀ = 1 := by
    rw [Matrix.transpose_realJordanFin, (Matrix.commute_realJordanFin _ _ _ _ _ _).eq,
      ← Matrix.transpose_realJordanFin, hD_orth]
  let D : Matrix (Fin d) (Fin d) ℝ := T.1 * (D_blk.reindex e e) * T⁻¹.1
  let D_inv : Matrix (Fin d) (Fin d) ℝ := T.1 * (D_blkᵀ.reindex e e) * T⁻¹.1
  let S_sc : Matrix (Fin d) (Fin d) ℝ := T.1 * (C_blk.reindex e e) * T⁻¹.1
  have hconj_mul : ∀ A B : Matrix (Fin (r + 2 * l)) (Fin (r + 2 * l)) ℝ,
      (T.1 * A.reindex e e * T⁻¹.1) * (T.1 * B.reindex e e * T⁻¹.1) =
        T.1 * ((A * B).reindex e e) * T⁻¹.1 := fun A B ↦ by
    calc (T.1 * A.reindex e e * T⁻¹.1) * (T.1 * B.reindex e e * T⁻¹.1)
        = T.1 * A.reindex e e * (T⁻¹.1 * T.1) * B.reindex e e * T⁻¹.1 := by
          simp only [Matrix.mul_assoc]
      _ = T.1 * (A.reindex e e * B.reindex e e) * T⁻¹.1 := by
          rw [Units.inv_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = T.1 * ((A * B).reindex e e) * T⁻¹.1 := by
          rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
            Matrix.reindex_apply]
  have hD_mul_inv : D * D_inv = 1 := by
    rw [hconj_mul, hD_orth_r, matrix_reindex_one, Matrix.mul_one, Units.mul_inv]
  have hD_inv_mul : D_inv * D = 1 := by
    rw [hconj_mul, hD_orth, matrix_reindex_one, Matrix.mul_one, Units.mul_inv]
  have hS_sc_D : S_sc * D = S := by
    have hS_eq : S = T.1 * ((Matrix.realJordanFin lam α ω).reindex e e) * T⁻¹.1 := by
      rw [← hT]
      simp [Matrix.mul_assoc, ← Matrix.mul_assoc T.1]
    rw [hS_eq, hconj_mul, hCD_blk]
  have hcomm_Ssc_D : Commute S_sc D := by
    have hcb : Commute C_blk D_blk := Matrix.commute_realJordanFin _ _ _ _ _ _
    simp only [Commute, SemiconjBy, S_sc, D, hconj_mul, hcb.eq]
  -- Step 3: Simultaneous complex diagonalization of S, D, S_sc to get commutation with N
  obtain ⟨Tc, hTc, hTc_inv⟩ := gl_map_ofReal T
  let U : Matrix.GeneralLinearGroup (Fin (r + 2 * l)) ℂ := Matrix.realJordanUnitaryGL r l
  let Ue : Matrix.GeneralLinearGroup (Fin d) ℂ :=
    Units.map (Matrix.reindexAlgEquiv ℂ ℂ e).toRingHom.toMonoidHom U
  let Q : Matrix.GeneralLinearGroup (Fin d) ℂ := Tc * Ue
  let μ : Fin d → ℂ := Matrix.realJordanEigenvalues lam α ω ∘ e.symm
  let d_eig : Fin d → ℂ := Matrix.realJordanEigenvalues d_lam d_α d_ω ∘ e.symm
  let c_eig : Fin d → ℂ := Matrix.realJordanEigenvalues c_lam c_α c_ω ∘ e.symm
  have hQ_conj : ∀ (A : Matrix (Fin (r + 2 * l)) (Fin (r + 2 * l)) ℝ)
      (ev : Fin (r + 2 * l) → ℂ),
      U⁻¹.1 * A.map Complex.ofReal * U.1 = Matrix.diagonal ev →
      Q⁻¹.1 * (T.1 * A.reindex e e * T⁻¹.1).map Complex.ofReal * Q.1 =
        Matrix.diagonal (ev ∘ e.symm) := by
    intro A ev hA
    have hmap : (T.1 * A.reindex e e * T⁻¹.1).map Complex.ofReal =
        Tc.1 * (A.map Complex.ofReal).reindex e e * Tc⁻¹.1 := by
      have hm := Complex.ofRealHom.mapMatrix.map_mul (T.1 * A.reindex e e) T⁻¹.1
      have hm2 := Complex.ofRealHom.mapMatrix.map_mul T.1 (A.reindex e e)
      change (T.1 * A.reindex e e * T⁻¹.1).map Complex.ofReal = _
      rw [show (T.1 * A.reindex e e * T⁻¹.1).map Complex.ofReal =
          Complex.ofRealHom.mapMatrix (T.1 * A.reindex e e * T⁻¹.1) from rfl, hm, hm2]
      rw [hTc, hTc_inv]
      rfl
    have hQinv : Q⁻¹.1 = Ue⁻¹.1 * Tc⁻¹.1 := by
      simp [Q, mul_inv_rev]
    have hQ1 : Q.1 = Tc.1 * Ue.1 := rfl
    rw [hmap, hQinv, hQ1]
    have hcancel : Ue⁻¹.1 * Tc⁻¹.1 * (Tc.1 * (A.map Complex.ofReal).reindex e e * Tc⁻¹.1) *
        (Tc.1 * Ue.1) = Ue⁻¹.1 * (A.map Complex.ofReal).reindex e e * Ue.1 := by
      calc Ue⁻¹.1 * Tc⁻¹.1 * (Tc.1 * (A.map Complex.ofReal).reindex e e * Tc⁻¹.1) * (Tc.1 * Ue.1)
          = Ue⁻¹.1 * (Tc⁻¹.1 * Tc.1) * (A.map Complex.ofReal).reindex e e *
              (Tc⁻¹.1 * Tc.1) * Ue.1 := by simp [Matrix.mul_assoc]
        _ = Ue⁻¹.1 * (A.map Complex.ofReal).reindex e e * Ue.1 := by simp
    rw [hcancel]
    have hUe1 : Ue.1 = U.1.reindex e e := rfl
    have hUeinv : Ue⁻¹.1 = U⁻¹.1.reindex e e := rfl
    rw [hUe1, hUeinv]
    calc U⁻¹.1.reindex e e * (A.map Complex.ofReal).reindex e e * U.1.reindex e e
        = (U⁻¹.1 * A.map Complex.ofReal * U.1).reindex e e := by
          simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
      _ = (Matrix.diagonal ev).reindex e e := by rw [hA]
      _ = Matrix.diagonal (ev ∘ e.symm) := by
          ext i j
          simp [Matrix.reindex_apply, Matrix.diagonal_apply]
  have hQ_S : Q⁻¹.1 * S.map Complex.ofReal * Q.1 = Matrix.diagonal μ := by
    have hS_eq : S = T.1 * (Matrix.realJordanFin lam α ω).reindex e e * T⁻¹.1 := by
      rw [← hT]; simp [Matrix.mul_assoc, ← Matrix.mul_assoc T.1]
    rw [hS_eq]
    exact hQ_conj _ _ (Matrix.inv_mul_realJordanFin_mul lam α ω)
  have hQ_D : Q⁻¹.1 * D.map Complex.ofReal * Q.1 = Matrix.diagonal d_eig :=
    hQ_conj _ _ (Matrix.inv_mul_realJordanFin_mul d_lam d_α d_ω)
  have hQ_Ssc : Q⁻¹.1 * S_sc.map Complex.ofReal * Q.1 = Matrix.diagonal c_eig :=
    hQ_conj _ _ (Matrix.inv_mul_realJordanFin_mul c_lam c_α c_ω)
  -- Express d_eig and c_eig purely as functions of μ
  have heig_rel : ∀ k : Fin d,
      d_eig k = (if μ k = 0 then 1 else μ k / (‖μ k‖ : ℂ)) ∧
        c_eig k = (‖μ k‖ : ℂ) := by
    intro k
    have hcomp : ∀ p : Fin r ⊕ (Fin l × Fin 2),
        Matrix.realJordanEigenvaluesSum d_lam d_α d_ω p =
          (if Matrix.realJordanEigenvaluesSum lam α ω p = 0 then 1
            else Matrix.realJordanEigenvaluesSum lam α ω p /
              (‖Matrix.realJordanEigenvaluesSum lam α ω p‖ : ℂ)) ∧
        Matrix.realJordanEigenvaluesSum c_lam c_α c_ω p =
          (‖Matrix.realJordanEigenvaluesSum lam α ω p‖ : ℂ) := by
      intro p
      cases p with
      | inl i =>
        simp only [Matrix.realJordanEigenvaluesSum_inl, d_lam, c_lam, Complex.norm_real,
          Real.norm_eq_abs, Complex.ofReal_eq_zero]
        refine ⟨?_, trivial⟩
        by_cases h0 : lam i = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte]
          split_ifs with hlt
          · rw [abs_of_neg hlt, Complex.ofReal_neg, Complex.ofReal_neg, div_neg,
              div_self (Complex.ofReal_ne_zero.mpr h0), Complex.ofReal_one]
          · rw [abs_of_nonneg (not_lt.mp hlt), div_self (Complex.ofReal_ne_zero.mpr h0),
              Complex.ofReal_one]
      | inr jk =>
        rcases jk with ⟨j, s⟩
        have hρp := hρ_pos j
        have hρne : ρ j ≠ 0 := hρp.ne'
        have hρneC : (ρ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρne
        have hnorm_sub : ‖(α j : ℂ) - Complex.I * ω j‖ = ρ j := by
          rw [Complex.norm_def, Complex.normSq_apply]
          simp [ρ]
          ring_nf
        have hnorm_add : ‖(α j : ℂ) + Complex.I * ω j‖ = ρ j := by
          rw [Complex.norm_def, Complex.normSq_apply]
          simp [ρ]
          ring_nf
        have hs : s = 0 ∨ s = 1 := by fin_cases s <;> simp
        rcases hs with rfl | rfl
        · have hnz : (α j : ℂ) - Complex.I * ω j ≠ 0 := by
            intro h0
            have := congrArg norm h0
            rw [hnorm_sub, norm_zero] at this
            exact hρne this
          simp only [Matrix.realJordanEigenvaluesSum_inr_zero, d_α, d_ω, c_α, c_ω, hnorm_sub,
            hnz, ↓reduceIte, Pi.zero_apply, Complex.ofReal_zero, mul_zero, sub_zero]
          refine ⟨?_, trivial⟩
          push_cast
          field_simp [hρneC]
        · have hnz : (α j : ℂ) + Complex.I * ω j ≠ 0 := by
            intro h0
            have := congrArg norm h0
            rw [hnorm_add, norm_zero] at this
            exact hρne this
          simp only [Matrix.realJordanEigenvaluesSum_inr_one, d_α, d_ω, c_α, c_ω, hnorm_add,
            hnz, ↓reduceIte, Pi.zero_apply, Complex.ofReal_zero, mul_zero, add_zero]
          refine ⟨?_, trivial⟩
          push_cast
          field_simp [hρneC]
    exact hcomp ((Matrix.realJordanIndexEquiv r l).symm (e.symm k))
  -- Commutation of D and S_sc with N
  let N' : Matrix (Fin d) (Fin d) ℂ := Q⁻¹.1 * N.map Complex.ofReal * Q.1
  have hcomm_SN' : Commute (Matrix.diagonal μ) N' := by
    have hcommC : Commute (S.map Complex.ofReal) (N.map Complex.ofReal) := by
      change Commute (Complex.ofRealHom.mapMatrix S) (Complex.ofRealHom.mapMatrix N)
      exact hcomm_SN.map Complex.ofRealHom.mapMatrix
    rw [← hQ_S]
    simp only [Commute, SemiconjBy, N']
    calc Q⁻¹.1 * S.map Complex.ofReal * Q.1 * (Q⁻¹.1 * N.map Complex.ofReal * Q.1)
        = Q⁻¹.1 * (S.map Complex.ofReal * ((Q.1 * Q⁻¹.1) * N.map Complex.ofReal)) * Q.1 := by
          simp [Matrix.mul_assoc]
      _ = Q⁻¹.1 * (S.map Complex.ofReal * N.map Complex.ofReal) * Q.1 := by simp
      _ = Q⁻¹.1 * (N.map Complex.ofReal * S.map Complex.ofReal) * Q.1 := by rw [hcommC.eq]
      _ = Q⁻¹.1 * N.map Complex.ofReal * Q.1 * (Q⁻¹.1 * S.map Complex.ofReal * Q.1) := by
          simp [Matrix.mul_assoc, ← Matrix.mul_assoc Q.1]
  have hN'_block : ∀ p q : Fin d, N' p q ≠ 0 → μ p = μ q := by
    intro p q hne
    have hpq := congrFun (congrFun hcomm_SN'.eq p) q
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hpq
    exact mul_right_cancel₀ hne (by rw [mul_comm (N' p q) (μ q)] at hpq; exact hpq)
  have hcomm_DN : Commute D N := by
    apply matrix_map_ofReal_inj
    have hmulL : (D * N).map Complex.ofReal = D.map Complex.ofReal * N.map Complex.ofReal :=
      Complex.ofRealHom.mapMatrix.map_mul D N
    have hmulR : (N * D).map Complex.ofReal = N.map Complex.ofReal * D.map Complex.ofReal :=
      Complex.ofRealHom.mapMatrix.map_mul N D
    rw [hmulL, hmulR]
    have hcomm_diag : Commute (Matrix.diagonal d_eig) N' := by
      ext p q
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases h0 : N' p q = 0
      · simp [h0]
      · have hμ : μ p = μ q := hN'_block p q h0
        have hd : d_eig p = d_eig q := by
          rw [(heig_rel p).1, (heig_rel q).1, hμ]
        rw [hd, mul_comm]
    calc D.map Complex.ofReal * N.map Complex.ofReal
        = Q.1 * (Matrix.diagonal d_eig * N') * Q⁻¹.1 := by
          rw [← hQ_D]
          simp [N', Matrix.mul_assoc, ← Matrix.mul_assoc Q.1]
      _ = Q.1 * (N' * Matrix.diagonal d_eig) * Q⁻¹.1 := by rw [hcomm_diag.eq]
      _ = N.map Complex.ofReal * D.map Complex.ofReal := by
          rw [← hQ_D]
          simp [N', Matrix.mul_assoc, ← Matrix.mul_assoc Q.1]
  have hcomm_SscN : Commute S_sc N := by
    apply matrix_map_ofReal_inj
    have hmulL : (S_sc * N).map Complex.ofReal = S_sc.map Complex.ofReal * N.map Complex.ofReal :=
      Complex.ofRealHom.mapMatrix.map_mul S_sc N
    have hmulR : (N * S_sc).map Complex.ofReal = N.map Complex.ofReal * S_sc.map Complex.ofReal :=
      Complex.ofRealHom.mapMatrix.map_mul N S_sc
    rw [hmulL, hmulR]
    have hcomm_diag : Commute (Matrix.diagonal c_eig) N' := by
      ext p q
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases h0 : N' p q = 0
      · simp [h0]
      · have hμ : μ p = μ q := hN'_block p q h0
        have hc : c_eig p = c_eig q := by
          rw [(heig_rel p).2, (heig_rel q).2, hμ]
        rw [hc, mul_comm]
    calc S_sc.map Complex.ofReal * N.map Complex.ofReal
        = Q.1 * (Matrix.diagonal c_eig * N') * Q⁻¹.1 := by
          rw [← hQ_Ssc]
          simp [N', Matrix.mul_assoc, ← Matrix.mul_assoc Q.1]
      _ = Q.1 * (N' * Matrix.diagonal c_eig) * Q⁻¹.1 := by rw [hcomm_diag.eq]
      _ = N.map Complex.ofReal * S_sc.map Complex.ofReal := by
          rw [← hQ_Ssc]
          simp [N', Matrix.mul_assoc, ← Matrix.mul_assoc Q.1]
  have hcomm_Dinv_N : Commute D_inv N := by
    have hD_unit : D * D_inv = 1 ∧ D_inv * D = 1 := ⟨hD_mul_inv, hD_inv_mul⟩
    calc D_inv * N = D_inv * (N * (D * D_inv)) := by rw [hD_unit.1, Matrix.mul_one]
      _ = D_inv * ((N * D) * D_inv) := by rw [← Matrix.mul_assoc N D D_inv]
      _ = D_inv * ((D * N) * D_inv) := by rw [hcomm_DN.symm.eq]
      _ = (D_inv * D) * (N * D_inv) := by simp [Matrix.mul_assoc]
      _ = N * D_inv := by rw [hD_unit.2, Matrix.one_mul]
  have hcomm_Ssc_Dinv : Commute S_sc D_inv := by
    calc S_sc * D_inv = (D_inv * D) * S_sc * D_inv := by rw [hD_inv_mul, Matrix.one_mul]
      _ = D_inv * (S_sc * D) * D_inv := by simp [Matrix.mul_assoc, hcomm_Ssc_D.eq]
      _ = D_inv * S_sc * (D * D_inv) := by simp [Matrix.mul_assoc]
      _ = D_inv * S_sc := by rw [hD_mul_inv, Matrix.mul_one]
  -- Step 4: Define C := S_sc + D_inv * N and check all properties
  let C : Matrix (Fin d) (Fin d) ℝ := S_sc + D_inv * N
  refine ⟨C, D, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · -- IsScalingMatrix C
    have hnil_DN : IsNilpotent ((D_inv * N).map Complex.ofReal) := by
      obtain ⟨k, hk⟩ := hN_nil_mat
      refine ⟨k, ?_⟩
      rw [← matrix_map_ofReal_pow, hcomm_Dinv_N.mul_pow, hk, Matrix.mul_zero]
      exact Complex.ofRealHom.mapMatrix.map_zero
    have hcomm_Cparts : Commute (S_sc.map Complex.ofReal) ((D_inv * N).map Complex.ofReal) := by
      have hc : Commute S_sc (D_inv * N) := hcomm_Ssc_Dinv.mul_right hcomm_SscN
      exact hc.map Complex.ofRealHom.mapMatrix
    have hmapC : C.map Complex.ofReal =
        S_sc.map Complex.ofReal + (D_inv * N).map Complex.ofReal :=
      Complex.ofRealHom.mapMatrix.map_add S_sc (D_inv * N)
    intro ν hν
    rw [hmapC, spectrum_add_nilpotent_commute hcomm_Cparts hnil_DN,
      ← conj_matrix_spectrum Q, hQ_Ssc] at hν
    have hspec_diag : ν ∈ Set.range c_eig := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_diagonal, Polynomial.IsRoot,
        Polynomial.eval_prod] at hν
      obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hν
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hk
      exact ⟨k, hk.symm⟩
    obtain ⟨k, rfl⟩ := hspec_diag
    rw [(heig_rel k).2]
    exact ⟨Complex.ofReal_im _, by simp⟩
  · -- IsRotationMatrix D
    refine ⟨?_, ?_⟩
    · exact Matrix.isComplexificationDiagonalizable_iff.mpr ⟨Q, d_eig, hQ_D⟩
    · intro ν hν
      rw [← conj_matrix_spectrum Q, hQ_D] at hν
      have hspec_diag : ν ∈ Set.range d_eig := by
        rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_diagonal, Polynomial.IsRoot,
          Polynomial.eval_prod] at hν
        obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hν
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hk
        exact ⟨k, hk.symm⟩
      obtain ⟨k, rfl⟩ := hspec_diag
      rw [(heig_rel k).1]
      split_ifs with h0
      · simp
      · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr h0)]
  · -- M = C * D
    simp only [C, add_mul, hS_sc_D, hM_eq]
    congr 1
    calc N = (D_inv * D) * N := by rw [hD_inv_mul, Matrix.one_mul]
      _ = D_inv * (D * N) := by rw [Matrix.mul_assoc]
      _ = D_inv * (N * D) := by rw [hcomm_DN.eq]
      _ = D_inv * N * D := by rw [← Matrix.mul_assoc]
  · -- C * D = D * C
    have h1 : Commute C D := by
      refine hcomm_Ssc_D.add_left ?_
      have hD_Dinv : Commute D_inv D := by rw [Commute, SemiconjBy, hD_inv_mul, hD_mul_inv]
      exact hD_Dinv.mul_left hcomm_DN.symm
    exact h1.eq
  · -- Canonical condition: M^d *ᵥ v = 0 → D *ᵥ v = v
    intro v hv
    have hNd : N ^ d = 0 := matrix_isNilpotent_pow_dim hN_nil_mat
    have hS_pow : (S ^ (2 * d)) *ᵥ v = 0 := by
      have hS_sub : S = M + (-N) := by rw [hM_eq]; abel
      have hcomm_MN : Commute M (-N) := by
        rw [hM_eq]
        exact (hcomm_SN.add_left (Commute.refl N)).neg_right
      rw [hS_sub, hcomm_MN.add_pow, Matrix.sum_mulVec]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkle : k ≤ 2 * d := Finset.mem_range_succ_iff.mp hk
      have hc_nat : Commute (M ^ k * (-N) ^ (2 * d - k))
          (((2 * d).choose k : ℕ) : Matrix (Fin d) (Fin d) ℝ) :=
        Nat.commute_cast _ _
      rw [hc_nat.eq, ← Matrix.mulVec_mulVec]
      by_cases hkd : d ≤ k
      · have hsplit : M ^ k = M ^ (k - d) * M ^ d := by
          rw [← pow_add, Nat.sub_add_cancel hkd]
        rw [(hcomm_MN.pow_left k |>.pow_right _).eq, ← Matrix.mulVec_mulVec, hsplit,
          ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
      · have hge : d ≤ 2 * d - k := by omega
        have hsplit : (-N) ^ (2 * d - k) = (-N) ^ (2 * d - k - d) * (-N) ^ d := by
          rw [← pow_add, Nat.sub_add_cancel hge]
        have hnegNd : (-N) ^ d = 0 := by rw [neg_pow, hNd, mul_zero]
        rw [hsplit, hnegNd, Matrix.mul_zero, Matrix.mul_zero, Matrix.zero_mulVec,
          Matrix.mulVec_zero]
    let vc : Fin d → ℂ := fun i ↦ (v i : ℂ)
    let w : Fin d → ℂ := Q⁻¹.1 *ᵥ vc
    have hSc_pow : (S.map Complex.ofReal ^ (2 * d)) *ᵥ vc = 0 := by
      ext i
      have hi := congrFun hS_pow i
      rw [← matrix_map_ofReal_pow]
      change ((S ^ (2 * d)).map Complex.ofReal *ᵥ (fun j ↦ (v j : ℂ))) i = 0
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      have hsum : ∑ j, ((S ^ (2 * d)) i j : ℂ) * (v j : ℂ) =
          (((S ^ (2 * d)) *ᵥ v) i : ℂ) := by
        simp [Matrix.mulVec, dotProduct]
      rw [hsum, hi]
      simp
    have hdiag_pow : (Matrix.diagonal μ ^ (2 * d)) *ᵥ w = 0 := by
      have hpow : Matrix.diagonal μ ^ (2 * d) = Q⁻¹.1 * (S.map Complex.ofReal ^ (2 * d)) * Q.1 := by
        rw [← hQ_S]
        induction (2 * d) with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, pow_succ, ih]
          calc Q⁻¹.1 * S.map Complex.ofReal ^ m * Q.1 * (Q⁻¹.1 * S.map Complex.ofReal * Q.1)
              = Q⁻¹.1 * (S.map Complex.ofReal ^ m * ((Q.1 * Q⁻¹.1) * S.map Complex.ofReal)) *
                  Q.1 := by simp [Matrix.mul_assoc]
            _ = Q⁻¹.1 * (S.map Complex.ofReal ^ m * S.map Complex.ofReal) * Q.1 := by simp
      rw [hpow]
      simp only [w, Matrix.mulVec_mulVec, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      rw [← Matrix.mulVec_mulVec, hSc_pow, Matrix.mulVec_zero]
    have hw_fix : Matrix.diagonal d_eig *ᵥ w = w := by
      ext k
      have hk := congrFun hdiag_pow k
      rw [Matrix.diagonal_pow, Matrix.mulVec_diagonal] at hk
      rw [Matrix.mulVec_diagonal]
      by_cases hwk : w k = 0
      · simp [hwk]
      · have hμ0 : μ k = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hk).resolve_right hwk)
        rw [(heig_rel k).1, hμ0]
        simp
    have hDc_fix : D.map Complex.ofReal *ᵥ vc = vc := by
      have hD_eq : D.map Complex.ofReal = Q.1 * Matrix.diagonal d_eig * Q⁻¹.1 := by
        rw [← hQ_D]
        simp [Matrix.mul_assoc, ← Matrix.mul_assoc Q.1]
      rw [hD_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change Q.1 *ᵥ (Matrix.diagonal d_eig *ᵥ w) = vc
      rw [hw_fix]
      simp [w, Matrix.mulVec_mulVec]
    ext i
    have hi := congrFun hDc_fix i
    apply Complex.ofReal_injective
    have hsum : (D.map Complex.ofReal *ᵥ vc) i = ((D *ᵥ v) i : ℂ) := by
      simp [vc, Matrix.mulVec, dotProduct]
    rwa [hsum] at hi

/-! ### Uniqueness of canonical scaling–rotation decomposition -/

/-- A rotation matrix is invertible (`IsUnit`). -/
theorem IsRotationMatrix.isUnit {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    (hD : IsRotationMatrix D) : IsUnit D := by
  have hdetC : (D.map Complex.ofReal).det ≠ 0 := by
    intro h0
    have h0_mem : (0 : ℂ) ∈ spectrum ℂ (D.map Complex.ofReal) := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly]
      simp [Matrix.det_neg, h0]
    have hnorm := hD.2 0 h0_mem
    simp at hnorm
  have hdetR : D.det ≠ 0 := by
    intro h0
    apply hdetC
    rw [show (D.map Complex.ofReal).det = (Complex.ofRealHom.mapMatrix D).det from rfl,
      ← RingHom.map_det, h0, map_zero]
  exact (Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr hdetR)

private theorem isSemisimple_mul_of_commute_real {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : Module.End.IsSemisimple A.mulVecLin) (hB : Module.End.IsSemisimple B.mulVecLin)
    (hcomm : Commute A B) : Module.End.IsSemisimple (A * B).mulVecLin := by
  rw [← Matrix.isComplexificationDiagonalizable_iff_isSemisimple] at hA hB ⊢
  have hA_diag : (A.map Complex.ofReal).IsDiagonalizable :=
    Matrix.isDiagonalizable_iff.mpr (Matrix.isComplexificationDiagonalizable_iff.mp hA)
  have hB_diag : (B.map Complex.ofReal).IsDiagonalizable :=
    Matrix.isDiagonalizable_iff.mpr (Matrix.isComplexificationDiagonalizable_iff.mp hB)
  have hA_ss : Module.End.IsSemisimple (A.map Complex.ofReal).mulVecLin :=
    (Matrix.isDiagonalizable_iff_isSemisimple_and_splits_minpoly.mp hA_diag).1
  have hB_ss : Module.End.IsSemisimple (B.map Complex.ofReal).mulVecLin :=
    (Matrix.isDiagonalizable_iff_isSemisimple_and_splits_minpoly.mp hB_diag).1
  have hcomm_lin : Commute (A.map Complex.ofReal).mulVecLin (B.map Complex.ofReal).mulVecLin :=
    matrix_commute_mulVecLin (hcomm.map Complex.ofRealHom.mapMatrix)
  have hAB_ss : Module.End.IsSemisimple ((A * B).map Complex.ofReal).mulVecLin := by
    rw [matrix_map_ofReal_mul, Matrix.mulVecLin_mul, ← Module.End.mul_eq_comp]
    exact hA_ss.mul_of_commute hcomm_lin hB_ss
  have hAB_diag : ((A * B).map Complex.ofReal).IsDiagonalizable :=
    Matrix.isDiagonalizable_iff_isSemisimple_and_splits_minpoly.mpr
      ⟨hAB_ss, IsAlgClosed.splits _⟩
  exact Matrix.isComplexificationDiagonalizable_iff.mpr (Matrix.isDiagonalizable_iff.mp hAB_diag)

/-- Uniqueness of the canonical scaling–rotation decomposition `(C, D)`. -/
theorem isCanonicalDecomposition_unique {d : ℕ} {M C₁ D₁ C₂ D₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : IsCanonicalDecomposition M C₁ D₁) (h₂ : IsCanonicalDecomposition M C₂ D₂) :
    C₁ = C₂ ∧ D₁ = D₂ := by
  -- Helper: show any canonical decomposition has the same D_ℂ on every generalized eigenspace
  have hD_eq : ∀ {C D : Matrix (Fin d) (Fin d) ℝ}, IsCanonicalDecomposition M C D →
      ∃ S N : Matrix (Fin d) (Fin d) ℝ,
        M = S + N ∧ Commute S N ∧ Module.End.IsSemisimple S.mulVecLin ∧ IsNilpotent N ∧
        ∀ (v : Fin d → ℂ) (μ : ℂ), S.map Complex.ofReal *ᵥ v = μ • v →
          D.map Complex.ofReal *ᵥ v = (if μ = 0 then 1 else μ / (‖μ‖ : ℂ)) • v := by
    intro C D ⟨⟨hC_sc, hD_rot, hM_CD, hcomm_CD⟩, hcanon⟩
    -- Additive Jordan-Chevalley of C
    obtain ⟨NC_lin, hNC_adj, SC_lin, hSC_adj, hNC_nil, hSC_ss, hC_SN⟩ :=
      Module.End.exists_isNilpotent_isSemisimple (f := C.mulVecLin)
    let SC : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix' SC_lin
    let NC : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix' NC_lin
    have hSC_lin : SC.mulVecLin = SC_lin := Matrix.toLin'_toMatrix' SC_lin
    have hNC_lin : NC.mulVecLin = NC_lin := Matrix.toLin'_toMatrix' NC_lin
    have hC_eq : C = SC + NC := by
      apply Matrix.toLin'.injective
      change C.mulVecLin = (SC + NC).mulVecLin
      rw [Matrix.mulVecLin_add, hSC_lin, hNC_lin, hC_SN, add_comm]
    have hcomm_with_C : ∀ X : Matrix (Fin d) (Fin d) ℝ, Commute C X →
        Commute SC X ∧ Commute NC X := by
      intro X hCX
      have hlin_comm : ∀ f ∈ Algebra.adjoin ℝ ({C.mulVecLin} : Set (Module.End ℝ (Fin d → ℝ))),
          Commute f X.mulVecLin := by
        intro f hf
        refine Algebra.adjoin_induction
          (fun a ha ↦ by
            rw [Set.mem_singleton_iff.mp ha]
            exact matrix_commute_mulVecLin hCX)
          (fun r ↦ Algebra.commute_algebraMap_left r X.mulVecLin)
          (fun _ _ _ _ h1 h2 ↦ h1.add_left h2)
          (fun _ _ _ _ h1 h2 ↦ h1.mul_left h2) hf
      refine ⟨?_, ?_⟩
      · apply Matrix.toLin'.injective
        change (SC * X).mulVecLin = (X * SC).mulVecLin
        rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, hSC_lin]
        exact hlin_comm SC_lin hSC_adj
      · apply Matrix.toLin'.injective
        change (NC * X).mulVecLin = (X * NC).mulVecLin
        rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, hNC_lin]
        exact hlin_comm NC_lin hNC_adj
    have hcomm_SCD : Commute SC D := (hcomm_with_C D hcomm_CD).1
    have hcomm_NCD : Commute NC D := (hcomm_with_C D hcomm_CD).2
    have hcomm_SCNC : Commute SC NC := by
      have h1 : Commute C NC := by
        apply Matrix.toLin'.injective
        change (C * NC).mulVecLin = (NC * C).mulVecLin
        rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, hNC_lin]
        have hcomm_lin : Commute C.mulVecLin NC_lin :=
          Algebra.adjoin_induction
            (fun a ha ↦ by rw [Set.mem_singleton_iff.mp ha])
            (fun r ↦ Algebra.commute_algebraMap_right r C.mulVecLin)
            (fun _ _ _ _ h1 h2 ↦ h1.add_right h2)
            (fun _ _ _ _ h1 h2 ↦ h1.mul_right h2) hNC_adj
        exact hcomm_lin.eq
      exact (hcomm_with_C NC h1).1
    have hNC_nil_mat : IsNilpotent NC := by
      obtain ⟨k, hk⟩ := hNC_nil
      refine ⟨k, ?_⟩
      apply Matrix.toLin'.injective
      change (NC ^ k).mulVecLin = (0 : Matrix (Fin d) (Fin d) ℝ).mulVecLin
      rw [matrix_mulVecLin_pow, hNC_lin, hk]; simp
    let S := SC * D
    let N := NC * D
    have hM_SN : M = S + N := by rw [hM_CD, hC_eq, add_mul]
    have hcomm_SN : Commute S N :=
      (hcomm_SCNC.mul_right hcomm_SCD).mul_left (hcomm_NCD.symm.mul_right (Commute.refl D))
    have hD_ss : Module.End.IsSemisimple D.mulVecLin :=
      Matrix.isComplexificationDiagonalizable_iff_isSemisimple.mp hD_rot.1
    have hSC_ss_mat : Module.End.IsSemisimple SC.mulVecLin := by rwa [hSC_lin]
    have hS_ss : Module.End.IsSemisimple S.mulVecLin :=
      isSemisimple_mul_of_commute_real hSC_ss_mat hD_ss hcomm_SCD
    have hN_nil : IsNilpotent N := by
      obtain ⟨k, hk⟩ := hNC_nil_mat
      exact ⟨k, by rw [hcomm_NCD.mul_pow, hk, Matrix.zero_mul]⟩
    -- Spectrum of SC equals spectrum of C, hence in ℝ_{≥ 0}
    have hSC_spec : ∀ r ∈ spectrum ℂ (SC.map Complex.ofReal), r.im = 0 ∧ 0 ≤ r.re := by
      intro r hr
      have hNCc : IsNilpotent (NC.map Complex.ofReal) := by
        obtain ⟨k, hk⟩ := hNC_nil_mat
        exact ⟨k, by rw [← matrix_map_ofReal_pow, hk]; exact Matrix.map_zero _ Complex.ofReal_zero⟩
      have hC_map : C.map Complex.ofReal = SC.map Complex.ofReal + NC.map Complex.ofReal := by
        rw [hC_eq, matrix_map_ofReal_add]
      have hcommC_SCNC : Commute (SC.map Complex.ofReal) (NC.map Complex.ofReal) :=
        hcomm_SCNC.map Complex.ofRealHom.mapMatrix
      have hrC : r ∈ spectrum ℂ (C.map Complex.ofReal) := by
        rw [hC_map, spectrum_add_nilpotent_commute hcommC_SCNC hNCc]
        exact hr
      exact hC_sc r hrC
    refine ⟨S, N, hM_SN, hcomm_SN, hS_ss, hN_nil, ?_⟩
    intro v μ hv
    by_cases hμ0 : μ = 0
    · subst hμ0
      simp only [↓reduceIte, one_smul]
      rw [zero_smul] at hv
      have hMv : (M.map Complex.ofReal ^ d) *ᵥ v = 0 := by
        have hM_map : M.map Complex.ofReal = S.map Complex.ofReal + N.map Complex.ofReal := by
          rw [hM_SN, matrix_map_ofReal_add]
        have hcommC : Commute (S.map Complex.ofReal) (N.map Complex.ofReal) :=
          hcomm_SN.map Complex.ofRealHom.mapMatrix
        have hNd : N.map Complex.ofReal ^ d = 0 := by
          rw [← matrix_map_ofReal_pow, matrix_isNilpotent_pow_dim hN_nil]
          exact Complex.ofRealHom.mapMatrix.map_zero
        rw [hM_map, hcommC.add_pow, Matrix.sum_mulVec]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hc_nat : Commute (S.map Complex.ofReal ^ k * N.map Complex.ofReal ^ (d - k))
            ((d.choose k : ℕ) : Matrix (Fin d) (Fin d) ℂ) :=
          Nat.commute_cast _ _
        rw [hc_nat.eq, ← Matrix.mulVec_mulVec]
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
        · simp [hNd]
        · have hS_k : (S.map Complex.ofReal ^ k) *ᵥ v = 0 := by
            have hk1 : k = (k - 1) + 1 := by omega
            rw [hk1, pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
          rw [(hcommC.pow_left k |>.pow_right _).eq, ← Matrix.mulVec_mulVec, hS_k,
            Matrix.mulVec_zero, Matrix.mulVec_zero]
      have hre : (M ^ d) *ᵥ (fun i ↦ (v i).re) = 0 := by
        ext i
        have hi := congrArg Complex.re (congrFun hMv i)
        have hpow_map : M.map Complex.ofReal ^ d = (M ^ d).map Complex.ofReal :=
          (Complex.ofRealHom.mapMatrix.map_pow M d).symm
        rw [hpow_map] at hi
        simpa [Matrix.mulVec, dotProduct] using hi
      have him : (M ^ d) *ᵥ (fun i ↦ (v i).im) = 0 := by
        ext i
        have hi := congrArg Complex.im (congrFun hMv i)
        have hpow_map : M.map Complex.ofReal ^ d = (M ^ d).map Complex.ofReal :=
          (Complex.ofRealHom.mapMatrix.map_pow M d).symm
        rw [hpow_map] at hi
        simpa [Matrix.mulVec, dotProduct] using hi
      have hDre := hcanon _ hre
      have hDim := hcanon _ him
      ext i
      apply Complex.ext
      · simpa [Matrix.mulVec, dotProduct] using congrFun hDre i
      · simpa [Matrix.mulVec, dotProduct] using congrFun hDim i
    · -- μ ≠ 0: expand v in the column eigenbasis of D_ℂ
      simp only [hμ0, ↓reduceIte]
      obtain ⟨PD, uD, hPD⟩ := Matrix.isComplexificationDiagonalizable_iff.mp hD_rot.1
      have hDP_eq : D.map Complex.ofReal * PD.1 = PD.1 * Matrix.diagonal uD := by
        calc D.map Complex.ofReal * PD.1
            = PD.1 * (PD⁻¹.1 * D.map Complex.ofReal * PD.1) := by
              simp [Matrix.mul_assoc, ← Matrix.mul_assoc PD.1]
          _ = PD.1 * Matrix.diagonal uD := by rw [hPD]
      let bD : Fin d → (Fin d → ℂ) := fun k i ↦ PD.1 i k
      have hbD : ∀ k : Fin d, D.map Complex.ofReal *ᵥ bD k = uD k • bD k := by
        intro k
        ext i
        have hik := congrFun (congrFun hDP_eq i) k
        rw [Matrix.mul_diagonal] at hik
        simpa [bD, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hik
      have hjoint : ∀ w : Fin d → ℂ, S.map Complex.ofReal *ᵥ w = μ • w →
          ∀ u : ℂ, D.map Complex.ofReal *ᵥ w = u • w → w ≠ 0 → u = μ / (‖μ‖ : ℂ) := by
        intro w hw u hu hw0
        have hu_spec : u ∈ spectrum ℂ (D.map Complex.ofReal) := by
          rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly]
          by_contra hdet
          have hunit : IsUnit (Matrix.scalar (Fin d) u - D.map Complex.ofReal) :=
            (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
          obtain ⟨Umat, hUmat⟩ := hunit
          have h0 : (Matrix.scalar (Fin d) u - D.map Complex.ofReal) *ᵥ w = 0 := by
            simp [Matrix.sub_mulVec, Matrix.scalar_apply, hu]
          have : w = 0 := by
            calc w = (Umat⁻¹.1 * Umat.1) *ᵥ w := by simp
              _ = Umat⁻¹.1 *ᵥ ((Matrix.scalar (Fin d) u - D.map Complex.ofReal) *ᵥ w) := by
                rw [hUmat, Matrix.mulVec_mulVec]
              _ = 0 := by rw [h0, Matrix.mulVec_zero]
          exact hw0 this
        have hu_norm : ‖u‖ = 1 := hD_rot.2 u hu_spec
        have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
        have hSCw : SC.map Complex.ofReal *ᵥ w = (μ / u) • w := by
          have hS_mul : S.map Complex.ofReal = SC.map Complex.ofReal * D.map Complex.ofReal :=
            Complex.ofRealHom.mapMatrix.map_mul SC D
          rw [hS_mul, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_smul] at hw
          have := congrArg (u⁻¹ • ·) hw
          simp only [smul_smul, inv_mul_cancel₀ hu_ne, one_smul] at this
          rwa [div_eq_inv_mul]
        have hr_spec : μ / u ∈ spectrum ℂ (SC.map Complex.ofReal) := by
          rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly]
          by_contra hdet
          have hunit : IsUnit (Matrix.scalar (Fin d) (μ / u) - SC.map Complex.ofReal) :=
            (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
          obtain ⟨Umat, hUmat⟩ := hunit
          have h0 : (Matrix.scalar (Fin d) (μ / u) - SC.map Complex.ofReal) *ᵥ w = 0 := by
            simp [Matrix.sub_mulVec, Matrix.scalar_apply, hSCw]
          have : w = 0 := by
            calc w = (Umat⁻¹.1 * Umat.1) *ᵥ w := by simp
              _ = Umat⁻¹.1 *ᵥ ((Matrix.scalar (Fin d) (μ / u) - SC.map Complex.ofReal) *ᵥ w) := by
                rw [hUmat, Matrix.mulVec_mulVec]
              _ = 0 := by rw [h0, Matrix.mulVec_zero]
          exact hw0 this
        have hr_nonneg := hSC_spec (μ / u) hr_spec
        have hr_eq_norm : μ / u = (‖μ‖ : ℂ) := by
          have h1 : (μ / u) = ((μ / u).re : ℂ) := by
            apply Complex.ext <;> simp [hr_nonneg.1]
          have h2 : ‖μ / u‖ = ‖μ‖ := by rw [norm_div, hu_norm, div_one]
          have h3 : ‖((μ / u).re : ℂ)‖ = (μ / u).re := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr_nonneg.2]
          rw [h1, ← h3, ← h1, h2]
        have hnorm_ne : (‖μ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hμ0)
        calc u = μ / (μ / u) := by field_simp [hμ0, hu_ne]
          _ = μ / (‖μ‖ : ℂ) := by rw [hr_eq_norm]
      -- Expand v = ∑ k, (PD⁻¹ *ᵥ v) k • bD k, grouped by eigenvalue u
      let coords : Fin d → ℂ := PD⁻¹.1 *ᵥ v
      have hv_exp : v = ∑ k : Fin d, coords k • bD k := by
        ext i
        have hi : (PD.1 *ᵥ coords) i = v i := by
          simp [coords, Matrix.mulVec_mulVec]
        rw [← hi]
        simp [bD, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      let E (u : ℂ) : Fin d → ℂ :=
        ∑ k ∈ Finset.univ.filter (fun k ↦ uD k = u), coords k • bD k
      have hEv_sum : v = ∑ u ∈ Finset.univ.image uD, E u := by
        calc v = ∑ k : Fin d, coords k • bD k := hv_exp
          _ = ∑ u ∈ Finset.univ.image uD, E u := by
            rw [← Finset.sum_fiberwise_of_maps_to (fun k _ ↦ Finset.mem_image_of_mem uD
              (Finset.mem_univ k))]
      have hDE : ∀ u, D.map Complex.ofReal *ᵥ E u = u • E u := fun u ↦ by
        simp only [E, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hku : uD k = u := (Finset.mem_filter.mp hk).2
        have hbk : D.map Complex.ofReal *ᵥ bD k = u • bD k := by
          simpa [hku] using hbD k
        rw [hbk, smul_comm]
      have hSE : ∀ u, S.map Complex.ofReal *ᵥ E u = μ • E u := by
        -- S_ℂ preserves each D_ℂ-eigenspace (since S_ℂ commutes with D_ℂ)!
        have hcomm_SDc : Commute (S.map Complex.ofReal) (D.map Complex.ofReal) := by
          have : Commute S D := hcomm_SCD.mul_left (Commute.refl D)
          exact this.map Complex.ofRealHom.mapMatrix
        have hpres : ∀ u, D.map Complex.ofReal *ᵥ (S.map Complex.ofReal *ᵥ E u - μ • E u) =
            u • (S.map Complex.ofReal *ᵥ E u - μ • E u) := fun u ↦ by
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hDE u, Matrix.mulVec_mulVec, ← hcomm_SDc.eq,
            ← Matrix.mulVec_mulVec, hDE u, Matrix.mulVec_smul, smul_sub, smul_comm]
        have hsum0 : ∑ u ∈ Finset.univ.image uD, (S.map Complex.ofReal *ᵥ E u - μ • E u) = 0 := by
          rw [Finset.sum_sub_distrib, ← Matrix.mulVec_sum, ← Finset.smul_sum, ← hEv_sum, hv,
            sub_self]
        -- Linear independence of eigenvectors with distinct eigenvalues!
        have hind : ∀ (s : Finset ℂ) (f : ℂ → (Fin d → ℂ)),
            (∀ u ∈ s, D.map Complex.ofReal *ᵥ f u = u • f u) →
            ∑ u ∈ s, f u = 0 → ∀ u ∈ s, f u = 0 := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _ _ _ _ hu; simp at hu
          | @insert u₀ s hu₀ ih =>
            intro f hf hsum u hu
            have hdiff : ∑ u' ∈ s, (u' - u₀) • f u' = 0 := by
              have h1 : D.map Complex.ofReal *ᵥ (∑ u' ∈ insert u₀ s, f u') -
                  u₀ • (∑ u' ∈ insert u₀ s, f u') = 0 := by
                rw [hsum, Matrix.mulVec_zero, smul_zero, sub_self]
              rw [Matrix.mulVec_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
                Finset.sum_insert hu₀, hf u₀ (Finset.mem_insert_self _ _), sub_self, zero_add] at h1
              rw [← h1]
              refine Finset.sum_congr rfl fun u' hu' ↦ ?_
              rw [hf u' (Finset.mem_insert_of_mem hu'), sub_smul]
            have hzero_s : ∀ u' ∈ s, f u' = 0 := by
              intro u' hu'
              have hscaled := ih (fun x ↦ (x - u₀) • f x) (fun x hx ↦ by
                rw [Matrix.mulVec_smul, hf x (Finset.mem_insert_of_mem hx), smul_comm]) hdiff u' hu'
              have hne : u' - u₀ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hu₀ (h ▸ hu'))
              exact (smul_eq_zero.mp hscaled).resolve_left hne
            rcases Finset.mem_insert.mp hu with rfl | hus
            · rw [Finset.sum_insert hu₀, Finset.sum_eq_zero hzero_s, add_zero] at hsum
              exact hsum
            · exact hzero_s u hus
        intro u
        by_cases hu : u ∈ Finset.univ.image uD
        · exact sub_eq_zero.mp (hind _ (fun x ↦ S.map Complex.ofReal *ᵥ E x - μ • E x)
            (fun x _ ↦ hpres x) hsum0 u hu)
        · have hE0 : E u = 0 := Finset.sum_eq_zero fun k hk ↦ by
            exfalso
            exact hu (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, (Finset.mem_filter.mp hk).2⟩)
          simp [hE0]
      calc D.map Complex.ofReal *ᵥ v
          = ∑ u ∈ Finset.univ.image uD, D.map Complex.ofReal *ᵥ E u := by
            conv_lhs => rw [hEv_sum]
            rw [Matrix.mulVec_sum]
        _ = ∑ u ∈ Finset.univ.image uD, (μ / (‖μ‖ : ℂ)) • E u := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [hDE u]
            by_cases hE0 : E u = 0
            · simp [hE0]
            · rw [hjoint (E u) (hSE u) u (hDE u) hE0]
        _ = (μ / (‖μ‖ : ℂ)) • v := by rw [← Finset.smul_sum, ← hEv_sum]
  -- Apply hD_eq to both decompositions and use Jordan-Chevalley uniqueness
  obtain ⟨S₁, N₁, hM₁, hcomm₁, hS₁_ss, hN₁_nil, hD₁_eig⟩ := hD_eq h₁
  obtain ⟨S₂, N₂, hM₂, hcomm₂, hS₂_ss, hN₂_nil, hD₂_eig⟩ := hD_eq h₂
  have hS_eq : S₁ = S₂ := by
    have hN₁_lin : IsNilpotent N₁.mulVecLin := by
      obtain ⟨k, hk⟩ := hN₁_nil
      exact ⟨k, by rw [← matrix_mulVecLin_pow, hk]; simp⟩
    have hN₂_lin : IsNilpotent N₂.mulVecLin := by
      obtain ⟨k, hk⟩ := hN₂_nil
      exact ⟨k, by rw [← matrix_mulVecLin_pow, hk]; simp⟩
    have huniq := Module.End.isNilpotent_isSemisimple_unique hN₁_lin hS₁_ss hN₂_lin hS₂_ss
      (matrix_commute_mulVecLin hcomm₁.symm)
      (matrix_commute_mulVecLin hcomm₂.symm)
      (by
        rw [← Matrix.mulVecLin_add, ← Matrix.mulVecLin_add, add_comm N₁ S₁, add_comm N₂ S₂,
          ← hM₁, ← hM₂])
    apply Matrix.toLin'.injective
    exact huniq.2
  subst hS_eq
  -- Since S₁ is complexification-diagonalizable, D₁_ℂ and D₂_ℂ agree on an eigenbasis of S₁_ℂ
  have hD_eq_final : D₁ = D₂ := by
    obtain ⟨P, ev, hP⟩ := Matrix.isComplexificationDiagonalizable_iff.mp
      (Matrix.isComplexificationDiagonalizable_iff_isSemisimple.mpr hS₁_ss)
    have hS_eq_P : S₁.map Complex.ofReal * P.1 = P.1 * Matrix.diagonal ev := by
      calc S₁.map Complex.ofReal * P.1
          = P.1 * (P⁻¹.1 * S₁.map Complex.ofReal * P.1) := by
            simp [Matrix.mul_assoc, ← Matrix.mul_assoc P.1]
        _ = P.1 * Matrix.diagonal ev := by rw [hP]
    have hcol : ∀ j : Fin d, S₁.map Complex.ofReal *ᵥ (fun i ↦ P.1 i j) =
        ev j • (fun i ↦ P.1 i j) := by
      intro j
      ext i
      have hij := congrFun (congrFun hS_eq_P i) j
      rw [Matrix.mul_diagonal] at hij
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hij
    have hDc_mul : D₁.map Complex.ofReal * P.1 = D₂.map Complex.ofReal * P.1 := by
      ext i j
      have h1 := hD₁_eig (fun k ↦ P.1 k j) (ev j) (hcol j)
      have h2 := hD₂_eig (fun k ↦ P.1 k j) (ev j) (hcol j)
      have heq : (D₁.map Complex.ofReal *ᵥ (fun k ↦ P.1 k j)) i =
          (D₂.map Complex.ofReal *ᵥ (fun k ↦ P.1 k j)) i := by rw [h1, h2]
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using heq
    have hDc_eq : D₁.map Complex.ofReal = D₂.map Complex.ofReal := by
      calc D₁.map Complex.ofReal = (D₁.map Complex.ofReal * P.1) * P⁻¹.1 := by
            simp [Matrix.mul_assoc]
        _ = (D₂.map Complex.ofReal * P.1) * P⁻¹.1 := by rw [hDc_mul]
        _ = D₂.map Complex.ofReal := by simp [Matrix.mul_assoc]
    exact matrix_map_ofReal_inj hDc_eq
  refine ⟨?_, hD_eq_final⟩
  obtain ⟨U, hU⟩ := h₁.1.2.1.isUnit
  have hCD : C₁ * D₁ = C₂ * D₁ := by rw [← h₁.1.2.2.1, hD_eq_final, h₂.1.2.2.1]
  calc C₁ = C₁ * D₁ * U⁻¹.1 := by rw [Matrix.mul_assoc, ← hU, Units.mul_inv, Matrix.mul_one]
    _ = C₂ * D₁ * U⁻¹.1 := by rw [hCD]
    _ = C₂ := by rw [Matrix.mul_assoc, ← hU, Units.mul_inv, Matrix.mul_one]

end

end Papers.arxiv_2410_13053
