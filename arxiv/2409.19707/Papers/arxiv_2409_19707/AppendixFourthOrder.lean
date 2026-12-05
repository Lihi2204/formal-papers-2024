module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrizio Neff, Sebastian Holthause, Sergey
   N. Korobeynikov, Ionel-Dumitrel Ghiba, Robert J. Martin, "A natural requirement for objective
   corotational rates -- on structure preserving corotational rates", arXiv:2409.19707 (v1),
   https://arxiv.org/abs/2409.19707. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19707.Defs

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Fourth-Order Symmetric Operators, Cyclic Voigt Coordinates, and Appendix A Conventions

Formalization of the Appendix A conventions for fourth-order symmetric operators
(`pos_cor_1_2509.tex`, lines 2060–2098) of `arXiv:2409.19707v1`, proved under standard Lean axioms:

- **General 9D fourth-order symmetries and minor symmetrization**: `minorSym4`,
  `isMinorSymmetric_minorSym4`, `isMinorSymmetric_iff_minorSym4_eq`, `minorSym4_idempotent`,
  `isMinorSymmetric_iff_index`, `IsMajorSymmetric9`, `isMajorSymmetric9_iff_index`,
  `IsPosDefMat9`, `IsPosSemidefMat9`, `InSym4PosDef9`, `InSym4PosSemidef9`, the repaired
  characterizations `inSym4PosDef9_iff_forall` and `inSym4PosSemidef9_iff_forall`, and the
  restriction `restrictSym3 : (Mat3 →ₗ[ℝ] Mat3) → (Sym3 →ₗ[ℝ] Sym3)` together with
  `not_isPosDefMat9_of_isMinorSymmetric`.
- **Cyclic Voigt convention**: `sym6Vec`, `sym6VecInv`, `sym6VecEquiv`,
  `sym6Vec_eq_sym6Coord_comp_swap`, `sym6VecMat`, `dotProduct_mulVec_sym6VecMat_coord`,
  `dotProduct_mulVec_sym6VecMat`, `sym3Adjoint`, `bfsym4`, `sym6VecMat_bfsym4`,
  `isMajorSymmetric_bfsym4`, `inner_bfsym4_self`, `isMajorSymmetric_iff_isSymm_sym6VecMat`,
  `inSym4PosDef_iff_posDef_sym6VecMat`, and `inSym4PosSemidef_iff_posSemidef_sym6VecMat`.

## Formalization Notes

1. Equation `\eqref{eqposdef1}` (`pos_cor_1_2509.tex:2089-2090`) omits both the restriction
   `H ≠ 0` (at `H = 0`, `⟨C H, H⟩ = 0 ≯ 0`; `errata_eqposdef1_zero_disproof`) and major symmetry
   on the left-hand side (`C = id + K₀ * ·` satisfies `⟨C H, H⟩ = ‖H‖² > 0` for `H ≠ 0` yet
   lacks major symmetry; `errata_eqposdef1_major_symmetry_disproof`).
2. Equation `\eqref{eqpossemidef1}` (`pos_cor_1_2509.tex:2094-2095`) likewise omits major
   symmetry (`C = K₀ * ·` satisfies `⟨C H, H⟩ = 0 ≥ 0` for all `H` yet lacks major symmetry;
   `errata_eqpossemidef1_major_symmetry_disproof`).
-/

public section

namespace Papers.arxiv_2409_19707

open scoped Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

/-! ### Internal Linear and Inner-Product Helpers -/

private lemma coe_smul_sym3 (r : ℝ) (S : Sym3) : ((r • S : Sym3) : Mat3) = r • (S : Mat3) := rfl

private lemma sym3_coe_ne_zero {S : Sym3} (hS : S ≠ 0) : (S : Mat3) ≠ 0 :=
  fun h0 ↦ hS (Subtype.ext h0)

private lemma coe_sum_sym3 {ι : Type*} (s : Finset ι) (f : ι → Sym3) :
    ((∑ i ∈ s, f i : Sym3) : Mat3) = ∑ i ∈ s, (f i : Mat3) :=
  map_sum (AddSubgroup.subtype (selfAdjoint Mat3)) f s

private lemma frobenius_inner_smul_left_real (r : ℝ) (X Y : Mat3) :
    ⟪r • X, Y⟫_ℝ = r * ⟪X, Y⟫_ℝ := by
  simpa using Matrix.frobenius_inner_smul_left r X Y

private lemma frobenius_inner_smul_right_real (X : Mat3) (r : ℝ) (Y : Mat3) :
    ⟪X, r • Y⟫_ℝ = r * ⟪X, Y⟫_ℝ := by
  rw [real_inner_comm, frobenius_inner_smul_left_real, real_inner_comm]

private lemma mat3_eq_sum_single (X : Mat3) :
    X = ∑ k : Fin 3, ∑ m : Fin 3, X k m • Matrix.single k m (1 : ℝ) := by
  ext i j
  rw [Matrix.sum_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]

private lemma frobenius_inner_single_right (A : Mat3) (i j : Fin 3) :
    ⟪A, Matrix.single i j (1 : ℝ)⟫_ℝ = A i j := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.single_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]

private lemma frobenius_inner_infinitesimalStrain_left (X : Mat3) (S : Sym3) :
    ⟪Matrix.infinitesimalStrain X, (S : Mat3)⟫_ℝ = ⟪X, (S : Mat3)⟫_ℝ := by
  rw [frobenius_inner_mat3_eq_trace_mul_transpose, frobenius_inner_mat3_eq_trace_mul_transpose,
    sym3_coe_transpose, Matrix.infinitesimalStrain_def, Matrix.smul_mul, Matrix.add_mul,
    Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
  have htr : (Xᵀ * (S : Mat3)).trace = (X * (S : Mat3)).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      sym3_coe_transpose, Matrix.trace_mul_comm]
  rw [htr]; ring

private lemma frobenius_inner_skew_mul_self {K : Mat3} (hK : Kᵀ = -K) (H : Mat3) :
    ⟪K * H, H⟫_ℝ = 0 := by
  have htr : ⟪K * H, H⟫_ℝ = -⟪K * H, H⟫_ℝ := by
    rw [frobenius_inner_mat3_eq_trace_mul_transpose]
    calc ((K * H) * Hᵀ).trace
        = (((K * H) * Hᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (H * (Hᵀ * Kᵀ)).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (H * (Hᵀ * (-K))).trace := by rw [hK]
      _ = -((H * Hᵀ * K).trace) := by
          simp only [Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_assoc]
      _ = -((K * H * Hᵀ).trace) := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  linarith

/-! ### General 9D Fourth-Order Symmetries and Minor Symmetrization -/

/-- Minor symmetrization `X ↦ sym (C (sym X))` of a linear map `C : Mat3 →ₗ[ℝ] Mat3`. -/
noncomputable def minorSym4 (C : Mat3 →ₗ[ℝ] Mat3) : Mat3 →ₗ[ℝ] Mat3 where
  toFun X := Matrix.infinitesimalStrain (C (Matrix.infinitesimalStrain X))
  map_add' X Y := by
    rw [Matrix.infinitesimalStrain_add, map_add, Matrix.infinitesimalStrain_add]
  map_smul' r X := by
    have hsmul (M : Mat3) :
        Matrix.infinitesimalStrain (r • M) = r • Matrix.infinitesimalStrain M := by
      ext i j
      simp only [Matrix.infinitesimalStrain_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hsmul, map_smul, hsmul, RingHom.id_apply]

theorem minorSym4_def (C : Mat3 →ₗ[ℝ] Mat3) :
    (minorSym4 C : Mat3 → Mat3) =
      fun X ↦ Matrix.infinitesimalStrain (C (Matrix.infinitesimalStrain X)) := by rfl

@[simp, grind =] theorem minorSym4_apply (C : Mat3 →ₗ[ℝ] Mat3) (X : Mat3) :
    minorSym4 C X = Matrix.infinitesimalStrain (C (Matrix.infinitesimalStrain X)) := by rfl

/-- For every `C : Mat3 →ₗ[ℝ] Mat3`, `minorSym4 C` is minor symmetric. -/
theorem isMinorSymmetric_minorSym4 (C : Mat3 →ₗ[ℝ] Mat3) : IsMinorSymmetric (minorSym4 C) :=
  (isMinorSymmetric_iff (minorSym4 C)).mpr fun X ↦ by
    rw [minorSym4_apply, minorSym4_apply,
      Matrix.infinitesimalStrain_eq_self_of_isSymm (Matrix.isSymm_infinitesimalStrain X),
      Matrix.infinitesimalStrain_eq_self_of_isSymm (Matrix.isSymm_infinitesimalStrain _)]

/-- A linear map `C : Mat3 →ₗ[ℝ] Mat3` is minor symmetric iff `minorSym4 C = C`. -/
theorem isMinorSymmetric_iff_minorSym4_eq (C : Mat3 →ₗ[ℝ] Mat3) :
    IsMinorSymmetric C ↔ minorSym4 C = C :=
  ⟨fun h ↦ LinearMap.ext fun X ↦ ((isMinorSymmetric_iff C).mp h X).symm,
    fun h ↦ (isMinorSymmetric_iff C).mpr fun X ↦ by
      calc C X = minorSym4 C X := by rw [h]
        _ = Matrix.infinitesimalStrain (C (Matrix.infinitesimalStrain X)) := minorSym4_apply C X⟩

/-- Minor symmetrization `minorSym4` is idempotent. -/
theorem minorSym4_idempotent (C : Mat3 →ₗ[ℝ] Mat3) :
    minorSym4 (minorSym4 C) = minorSym4 C :=
  (isMinorSymmetric_iff_minorSym4_eq (minorSym4 C)).mp (isMinorSymmetric_minorSym4 C)

/-- Index-notation characterization of minor symmetry: `C_{ijkm} = C_{jikm} = C_{ijmk}`. -/
theorem isMinorSymmetric_iff_index (C : Mat3 →ₗ[ℝ] Mat3) :
    IsMinorSymmetric C ↔ ∀ i j k m : Fin 3,
      C (Matrix.single k m 1) i j = C (Matrix.single k m 1) j i ∧
      C (Matrix.single k m 1) i j = C (Matrix.single m k 1) i j := by
  refine ⟨fun h i j k m ↦ ?_, fun h ↦ (isMinorSymmetric_iff_mapsTo_and_skew_eq_zero C).mpr ?_⟩
  · have hsymm : (C (Matrix.single k m 1)).IsSymm := by
      rw [(isMinorSymmetric_iff C).mp h (Matrix.single k m 1)]
      exact Matrix.isSymm_infinitesimalStrain _
    have hskew : (Matrix.single k m (1 : ℝ) - Matrix.single m k 1)ᵀ =
        -(Matrix.single k m (1 : ℝ) - Matrix.single m k 1) := by
      rw [Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single, neg_sub]
    have hzero : C (Matrix.single k m 1 - Matrix.single m k 1) = 0 :=
      ((isMinorSymmetric_iff_mapsTo_and_skew_eq_zero C).mp h).2 _ hskew
    have hkm : C (Matrix.single k m 1) = C (Matrix.single m k 1) := sub_eq_zero.mp <| by
      rwa [← map_sub]
    exact ⟨(hsymm.apply i j).symm, by rw [hkm]⟩
  · refine ⟨fun S _ ↦ ?_, fun Ω hΩ ↦ ?_⟩
    · rw [mat3_eq_sum_single S]
      simp only [map_sum, map_smul]
      ext i j
      simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      rw [(h j i k m).1]
    · ext i j
      have hΩ' : ∀ k m : Fin 3, Ω m k = -Ω k m := fun k m ↦ by
        have := congrFun (congrFun hΩ k) m
        simpa [Matrix.transpose_apply] using this
      have hexp : C Ω i j = ∑ k : Fin 3, ∑ m : Fin 3, Ω k m * C (Matrix.single k m 1) i j := by
        conv_lhs => rw [mat3_eq_sum_single Ω]
        simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have hswap : (∑ k : Fin 3, ∑ m : Fin 3, Ω k m * C (Matrix.single k m 1) i j) =
          ∑ k : Fin 3, ∑ m : Fin 3, Ω m k * C (Matrix.single m k 1) i j :=
        Finset.sum_comm
      have hneg : ∑ k : Fin 3, ∑ m : Fin 3, Ω m k * C (Matrix.single m k 1) i j =
          -(∑ k : Fin 3, ∑ m : Fin 3, Ω k m * C (Matrix.single k m 1) i j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [hΩ' k m, ← (h i j k m).2]
        ring
      have h2 : C Ω i j = -(C Ω i j) := by
        conv_lhs => rw [hexp, hswap, hneg, ← hexp]
      rw [Matrix.zero_apply]
      linarith

/-- Major symmetry (Frobenius self-adjointness) on all of `Mat3`. -/
def IsMajorSymmetric9 (C : Mat3 →ₗ[ℝ] Mat3) : Prop :=
  ∀ X Y : Mat3, ⟪C X, Y⟫_ℝ = ⟪C Y, X⟫_ℝ

theorem isMajorSymmetric9_def (C : Mat3 →ₗ[ℝ] Mat3) :
    IsMajorSymmetric9 C = ∀ X Y : Mat3, ⟪C X, Y⟫_ℝ = ⟪C Y, X⟫_ℝ := by rfl

@[simp, grind =] theorem isMajorSymmetric9_iff (C : Mat3 →ₗ[ℝ] Mat3) :
    IsMajorSymmetric9 C ↔ ∀ X Y : Mat3, ⟪C X, Y⟫_ℝ = ⟪C Y, X⟫_ℝ := by rfl

/-- Index-notation characterization of 9D major symmetry: `C_{ijkm} = C_{kmij}`. -/
theorem isMajorSymmetric9_iff_index (C : Mat3 →ₗ[ℝ] Mat3) :
    IsMajorSymmetric9 C ↔ ∀ i j k m : Fin 3,
      C (Matrix.single k m 1) i j = C (Matrix.single i j 1) k m := by
  refine ⟨fun h i j k m ↦ ?_, fun h X Y ↦ ?_⟩
  · rw [← frobenius_inner_single_right (C (Matrix.single k m 1)) i j,
      ← frobenius_inner_single_right (C (Matrix.single i j 1)) k m]
    exact h _ _
  · conv_lhs => rw [mat3_eq_sum_single X, mat3_eq_sum_single Y]
    conv_rhs => rw [mat3_eq_sum_single X, mat3_eq_sum_single Y]
    simp only [map_sum, map_smul, sum_inner, inner_sum, frobenius_inner_smul_right_real,
      frobenius_inner_single_right, Matrix.smul_apply, smul_eq_mul]
    conv_lhs => enter [2, k]; rw [Finset.sum_comm]
    conv_lhs => enter [2, k, 2, i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => enter [2, i]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [h i j k m]
    ring

/-- Strict positive-definiteness `0 < ⟨C H, H⟩` on nonzero `3 × 3` matrices. -/
def IsPosDefMat9 (C : Mat3 →ₗ[ℝ] Mat3) : Prop :=
  ∀ H : Mat3, H ≠ 0 → 0 < ⟪C H, H⟫_ℝ

theorem isPosDefMat9_def (C : Mat3 →ₗ[ℝ] Mat3) :
    IsPosDefMat9 C = ∀ H : Mat3, H ≠ 0 → 0 < ⟪C H, H⟫_ℝ := by rfl

@[simp, grind =] theorem isPosDefMat9_iff (C : Mat3 →ₗ[ℝ] Mat3) :
    IsPosDefMat9 C ↔ ∀ H : Mat3, H ≠ 0 → 0 < ⟪C H, H⟫_ℝ := by rfl

/-- Positive-semidefiniteness `0 ≤ ⟨C H, H⟩` on all `3 × 3` matrices. -/
def IsPosSemidefMat9 (C : Mat3 →ₗ[ℝ] Mat3) : Prop :=
  ∀ H : Mat3, 0 ≤ ⟪C H, H⟫_ℝ

theorem isPosSemidefMat9_def (C : Mat3 →ₗ[ℝ] Mat3) :
    IsPosSemidefMat9 C = ∀ H : Mat3, 0 ≤ ⟪C H, H⟫_ℝ := by rfl

@[simp, grind =] theorem isPosSemidefMat9_iff (C : Mat3 →ₗ[ℝ] Mat3) :
    IsPosSemidefMat9 C ↔ ∀ H : Mat3, 0 ≤ ⟪C H, H⟫_ℝ := by rfl

/-- Membership in `Sym_4^{++}(9)`: major symmetric and positive definite on `Mat3`. -/
def InSym4PosDef9 (C : Mat3 →ₗ[ℝ] Mat3) : Prop :=
  IsMajorSymmetric9 C ∧ IsPosDefMat9 C

theorem inSym4PosDef9_def (C : Mat3 →ₗ[ℝ] Mat3) :
    InSym4PosDef9 C = (IsMajorSymmetric9 C ∧ IsPosDefMat9 C) := by rfl

@[simp, grind =] theorem inSym4PosDef9_iff (C : Mat3 →ₗ[ℝ] Mat3) :
    InSym4PosDef9 C ↔ IsMajorSymmetric9 C ∧ IsPosDefMat9 C := by rfl

/-- Repaired characterization of `Sym_4^{++}(9)` restoring `H ≠ 0` and major symmetry. -/
theorem inSym4PosDef9_iff_forall (C : Mat3 →ₗ[ℝ] Mat3) :
    InSym4PosDef9 C ↔ IsMajorSymmetric9 C ∧ ∀ H : Mat3, H ≠ 0 → 0 < ⟪C H, H⟫_ℝ :=
  Iff.rfl

/-- Membership in `Sym_4^+(9)`: major symmetric and positive semidefinite on `Mat3`. -/
def InSym4PosSemidef9 (C : Mat3 →ₗ[ℝ] Mat3) : Prop :=
  IsMajorSymmetric9 C ∧ IsPosSemidefMat9 C

theorem inSym4PosSemidef9_def (C : Mat3 →ₗ[ℝ] Mat3) :
    InSym4PosSemidef9 C = (IsMajorSymmetric9 C ∧ IsPosSemidefMat9 C) := by rfl

@[simp, grind =] theorem inSym4PosSemidef9_iff (C : Mat3 →ₗ[ℝ] Mat3) :
    InSym4PosSemidef9 C ↔ IsMajorSymmetric9 C ∧ IsPosSemidefMat9 C := by rfl

/-- Repaired characterization of `Sym_4^+(9)` restoring major symmetry. -/
theorem inSym4PosSemidef9_iff_forall (C : Mat3 →ₗ[ℝ] Mat3) :
    InSym4PosSemidef9 C ↔ IsMajorSymmetric9 C ∧ ∀ H : Mat3, 0 ≤ ⟪C H, H⟫_ℝ :=
  Iff.rfl

/-- Restriction and symmetric projection of `C : Mat3 →ₗ[ℝ] Mat3` to `Sym3 →ₗ[ℝ] Sym3`. -/
noncomputable def restrictSym3 (C : Mat3 →ₗ[ℝ] Mat3) : Sym3 →ₗ[ℝ] Sym3 :=
  symPartCLM.toLinearMap.comp (C.comp (selfAdjoint.submodule ℝ Mat3).subtype)

theorem restrictSym3_def (C : Mat3 →ₗ[ℝ] Mat3) :
    restrictSym3 C =
      symPartCLM.toLinearMap.comp (C.comp (selfAdjoint.submodule ℝ Mat3).subtype) := by rfl

@[simp, grind =] theorem restrictSym3_apply (C : Mat3 →ₗ[ℝ] Mat3) (S : Sym3) :
    restrictSym3 C S = symPartSym3 (C (S : Mat3)) := by
  rw [restrictSym3_def]
  change symPartCLM (C (S : Mat3)) = symPartSym3 (C (S : Mat3))
  rw [symPartCLM_apply]

theorem coe_restrictSym3 (C : Mat3 →ₗ[ℝ] Mat3) (S : Sym3) :
    (restrictSym3 C S : Mat3) = Matrix.infinitesimalStrain (C (S : Mat3)) := by
  rw [restrictSym3_apply, coe_symPartSym3]

theorem coe_restrictSym3_of_isMinorSymmetric {C : Mat3 →ₗ[ℝ] Mat3} (hC : IsMinorSymmetric C)
    (S : Sym3) : (restrictSym3 C S : Mat3) = C (S : Mat3) := by
  rw [coe_restrictSym3]
  have hS := (isMinorSymmetric_iff C).mp hC (S : Mat3)
  rw [Matrix.infinitesimalStrain_eq_self_of_isSymm (sym3_coe_isSymm S)] at hS
  exact hS.symm

theorem inner_restrictSym3 (C : Mat3 →ₗ[ℝ] Mat3) (S₁ S₂ : Sym3) :
    ⟪(restrictSym3 C S₁ : Mat3), (S₂ : Mat3)⟫_ℝ = ⟪C (S₁ : Mat3), (S₂ : Mat3)⟫_ℝ := by
  rw [coe_restrictSym3, frobenius_inner_infinitesimalStrain_left]

/-- Every minor-symmetric operator annihilates skew matrices and therefore cannot lie in
`Sym_4^{++}(9)` (motivating the restriction to `Sym_4^{++}(6)`). -/
theorem not_isPosDefMat9_of_isMinorSymmetric {C : Mat3 →ₗ[ℝ] Mat3} (hC : IsMinorSymmetric C) :
    ¬ IsPosDefMat9 C := by
  intro hpos
  let Ω : Mat3 := !![(0 : ℝ), 1, 0; -1, 0, 0; 0, 0, 0]
  have hΩ_ne : Ω ≠ 0 := fun h0 ↦ by
    have h01 := congrFun (congrFun h0 0) 1
    simp [Ω] at h01
  have hΩ_skew : Ωᵀ = -Ω := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ω]
  have hCΩ : C Ω = 0 := ((isMinorSymmetric_iff_mapsTo_and_skew_eq_zero C).mp hC).2 Ω hΩ_skew
  have hgt := hpos Ω hΩ_ne
  rw [hCΩ, inner_zero_left] at hgt
  exact lt_irrefl 0 hgt

theorem not_inSym4PosDef9_of_isMinorSymmetric {C : Mat3 →ₗ[ℝ] Mat3} (hC : IsMinorSymmetric C) :
    ¬ InSym4PosDef9 C :=
  fun h ↦ not_isPosDefMat9_of_isMinorSymmetric hC h.2

private lemma inner_eq_inner_restrictSym3_of_isMinorSymmetric {C : Mat3 →ₗ[ℝ] Mat3}
    (hC : IsMinorSymmetric C) (A B : Mat3) :
    ⟪C A, B⟫_ℝ = ⟪(restrictSym3 C (symPartSym3 A) : Mat3), (symPartSym3 B : Mat3)⟫_ℝ := by
  rw [coe_restrictSym3_of_isMinorSymmetric hC, coe_symPartSym3]
  have h1 : ⟪C A, B⟫_ℝ = ⟪(symPartSym3 (C (Matrix.infinitesimalStrain A)) : Mat3), B⟫_ℝ := by
    rw [coe_symPartSym3, ← (isMinorSymmetric_iff C).mp hC A]
  rw [h1, real_inner_comm, ← frobenius_inner_infinitesimalStrain_left B _,
    real_inner_comm, coe_symPartSym3, ← coe_symPartSym3 B,
    frobenius_inner_infinitesimalStrain_left]

/-- Under minor symmetry, 9D major symmetry reduces to major symmetry of `restrictSym3 C`. -/
theorem isMajorSymmetric9_iff_isMajorSymmetric_restrictSym3_of_isMinorSymmetric
    {C : Mat3 →ₗ[ℝ] Mat3} (hC : IsMinorSymmetric C) :
    IsMajorSymmetric9 C ↔ IsMajorSymmetric (restrictSym3 C) := by
  rw [isMajorSymmetric9_iff, isMajorSymmetric_iff]
  refine ⟨fun h S₁ S₂ ↦ ?_, fun h X Y ↦ ?_⟩
  · rw [inner_restrictSym3, inner_restrictSym3]
    exact h (S₁ : Mat3) (S₂ : Mat3)
  · rw [inner_eq_inner_restrictSym3_of_isMinorSymmetric hC X Y,
      inner_eq_inner_restrictSym3_of_isMinorSymmetric hC Y X]
    exact h (symPartSym3 X) (symPartSym3 Y)

/-- Under minor symmetry, 9D positive semidefiniteness reduces to `IsPosSemidefSym4` of
`restrictSym3 C`. -/
theorem isPosSemidefMat9_iff_isPosSemidefSym4_restrictSym3_of_isMinorSymmetric
    {C : Mat3 →ₗ[ℝ] Mat3} (hC : IsMinorSymmetric C) :
    IsPosSemidefMat9 C ↔ IsPosSemidefSym4 (restrictSym3 C) := by
  rw [isPosSemidefMat9_iff, isPosSemidefSym4_iff]
  refine ⟨fun h S ↦ ?_, fun h H ↦ ?_⟩
  · rw [inner_restrictSym3]
    exact h (S : Mat3)
  · rw [inner_eq_inner_restrictSym3_of_isMinorSymmetric hC H H]
    exact h (symPartSym3 H)

/-- Under minor symmetry, membership in `Sym_4^+(9)` matches membership in `Sym_4^+(6)` for
`restrictSym3 C`. -/
theorem inSym4PosSemidef9_iff_inSym4PosSemidef_restrictSym3_of_isMinorSymmetric
    {C : Mat3 →ₗ[ℝ] Mat3} (hC : IsMinorSymmetric C) :
    InSym4PosSemidef9 C ↔ InSym4PosSemidef (restrictSym3 C) := by
  rw [inSym4PosSemidef9_iff, inSym4PosSemidef_iff,
    isMajorSymmetric9_iff_isMajorSymmetric_restrictSym3_of_isMinorSymmetric hC,
    isPosSemidefMat9_iff_isPosSemidefSym4_restrictSym3_of_isMinorSymmetric hC]

/-! ### Cyclic Voigt Convention (`Sym(3) ≃ ℝ⁶`) and 6D Symmetrization -/

/-- Cyclic six-component Voigt vector `(H₀₀, H₁₁, H₂₂, H₀₁, H₁₂, H₂₀)` of `H : Sym3`. -/
def sym6Vec (H : Sym3) : Fin 6 → ℝ :=
  ![(H : Mat3) 0 0, (H : Mat3) 1 1, (H : Mat3) 2 2,
    (H : Mat3) 0 1, (H : Mat3) 1 2, (H : Mat3) 2 0]

theorem sym6Vec_def : sym6Vec = fun H : Sym3 ↦
    ![(H : Mat3) 0 0, (H : Mat3) 1 1, (H : Mat3) 2 2,
      (H : Mat3) 0 1, (H : Mat3) 1 2, (H : Mat3) 2 0] := by rfl

@[simp, grind =] theorem sym6Vec_apply_zero (H : Sym3) : sym6Vec H 0 = (H : Mat3) 0 0 := by rfl
@[simp, grind =] theorem sym6Vec_apply_one (H : Sym3) : sym6Vec H 1 = (H : Mat3) 1 1 := by rfl
@[simp, grind =] theorem sym6Vec_apply_two (H : Sym3) : sym6Vec H 2 = (H : Mat3) 2 2 := by rfl
@[simp, grind =] theorem sym6Vec_apply_three (H : Sym3) : sym6Vec H 3 = (H : Mat3) 0 1 := by rfl
@[simp, grind =] theorem sym6Vec_apply_four (H : Sym3) : sym6Vec H 4 = (H : Mat3) 1 2 := by rfl
@[simp, grind =] theorem sym6Vec_apply_five (H : Sym3) : sym6Vec H 5 = (H : Mat3) 2 0 := by rfl

/-- Reconstruction of a symmetric `3 × 3` matrix in `Sym3` from cyclic Voigt coordinates. -/
def sym6VecInv (v : Fin 6 → ℝ) : Sym3 :=
  ⟨!![v 0, v 3, v 5; v 3, v 1, v 4; v 5, v 4, v 2], mem_selfAdjoint_mat3_iff.mpr <| by
    ext i j; fin_cases i <;> fin_cases j <;> rfl⟩

theorem sym6VecInv_def : sym6VecInv = fun v : Fin 6 → ℝ ↦
    ⟨!![v 0, v 3, v 5; v 3, v 1, v 4; v 5, v 4, v 2], mem_selfAdjoint_mat3_iff.mpr <| by
      ext i j; fin_cases i <;> fin_cases j <;> rfl⟩ := by rfl

@[simp, grind =] theorem coe_sym6VecInv (v : Fin 6 → ℝ) :
    (sym6VecInv v : Mat3) = !![v 0, v 3, v 5; v 3, v 1, v 4; v 5, v 4, v 2] := by rfl

@[simp, grind =] theorem sym6Vec_sym6VecInv (v : Fin 6 → ℝ) :
    sym6Vec (sym6VecInv v) = v := by
  ext k
  fin_cases k <;> rfl

@[simp, grind =] theorem sym6VecInv_sym6Vec (H : Sym3) :
    sym6VecInv (sym6Vec H) = H := Subtype.ext <| by
  have hsym := sym3_coe_isSymm H
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact (hsym.apply _ _).symm

/-- Linear equivalence `Sym3 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 6)` induced by `sym6Vec`. -/
noncomputable def sym6VecEquiv : Sym3 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 6) where
  toFun H := WithLp.toLp 2 (sym6Vec H)
  invFun w := sym6VecInv (WithLp.ofLp w)
  map_add' _ _ := by ext k; fin_cases k <;> rfl
  map_smul' _ _ := by ext k; fin_cases k <;> rfl
  left_inv := sym6VecInv_sym6Vec
  right_inv w := by ext k; fin_cases k <;> rfl

theorem sym6VecEquiv_def (H : Sym3) : sym6VecEquiv H = WithLp.toLp 2 (sym6Vec H) := by rfl

@[simp, grind =] theorem sym6VecEquiv_apply (H : Sym3) :
    sym6VecEquiv H = WithLp.toLp 2 (sym6Vec H) := by rfl

@[simp, grind =] theorem sym6VecEquiv_symm_apply (w : EuclideanSpace ℝ (Fin 6)) :
    sym6VecEquiv.symm w = sym6VecInv (WithLp.ofLp w) := by rfl

/-- The cyclic Voigt vector `sym6Vec` differs from `sym6Coord` by swapping coordinates `4` and
`5`. -/
theorem sym6Vec_eq_sym6Coord_comp_swap (H : Sym3) :
    sym6Vec H = sym6Coord H ∘ Equiv.swap 4 5 := by
  have hsym := sym3_coe_isSymm H
  ext k
  fin_cases k
  · change sym6Vec H 0 = sym6Coord H ((Equiv.swap (4 : Fin 6) 5) 0)
    rw [show (Equiv.swap (4 : Fin 6) 5) 0 = 0 from by decide,
      sym6Vec_apply_zero, sym6Coord_apply_zero]
  · change sym6Vec H 1 = sym6Coord H ((Equiv.swap (4 : Fin 6) 5) 1)
    rw [show (Equiv.swap (4 : Fin 6) 5) 1 = 1 from by decide,
      sym6Vec_apply_one, sym6Coord_apply_one]
  · change sym6Vec H 2 = sym6Coord H ((Equiv.swap (4 : Fin 6) 5) 2)
    rw [show (Equiv.swap (4 : Fin 6) 5) 2 = 2 from by decide,
      sym6Vec_apply_two, sym6Coord_apply_two]
  · change sym6Vec H 3 = sym6Coord H ((Equiv.swap (4 : Fin 6) 5) 3)
    rw [show (Equiv.swap (4 : Fin 6) 5) 3 = 3 from by decide,
      sym6Vec_apply_three, sym6Coord_apply_three]
  · change sym6Vec H 4 = sym6Coord H ((Equiv.swap (4 : Fin 6) 5) 4)
    rw [show (Equiv.swap (4 : Fin 6) 5) 4 = 5 from by decide,
      sym6Vec_apply_four, sym6Coord_apply_five]
  · change sym6Vec H 5 = sym6Coord H ((Equiv.swap (4 : Fin 6) 5) 5)
    rw [show (Equiv.swap (4 : Fin 6) 5) 5 = 4 from by decide,
      sym6Vec_apply_five, sym6Coord_apply_four, hsym.apply 2 0]

private lemma sym6Vec_add (X Y : Sym3) : sym6Vec (X + Y) = sym6Vec X + sym6Vec Y := by
  ext k; fin_cases k <;> rfl

private lemma sym6Vec_smul (c : ℝ) (X : Sym3) : sym6Vec (c • X) = c • sym6Vec X := by
  ext k; fin_cases k <;> rfl

private lemma sym6VecInv_add (u v : Fin 6 → ℝ) :
    sym6VecInv (u + v) = sym6VecInv u + sym6VecInv v := Subtype.ext <| by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma sym6VecInv_smul (c : ℝ) (v : Fin 6 → ℝ) :
    sym6VecInv (c • v) = c • sym6VecInv v := Subtype.ext <| by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma sym6VecInv_sum {ι : Type*} (s : Finset ι) (f : ι → Fin 6 → ℝ) :
    sym6VecInv (∑ i ∈ s, f i) = ∑ i ∈ s, sym6VecInv (f i) :=
  map_sum (AddMonoidHom.mk' sym6VecInv sym6VecInv_add) f s

private lemma sym6Vec_eq_zero_iff (H : Sym3) : sym6Vec H = 0 ↔ H = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; ext k; fin_cases k <;> rfl⟩
  rw [← sym6VecInv_sym6Vec H, h]
  exact Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> rfl)

/-- Matrix `C̃ ∈ ℝ^{6×6}` representing the bilinear form `⟪C X, Y⟫_ℝ` in cyclic Voigt
coordinates. -/
noncomputable def sym6VecMat (C : Sym3 →ₗ[ℝ] Sym3) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun p q ↦
    ⟪(C (sym6VecInv (Pi.single q 1)) : Mat3), (sym6VecInv (Pi.single p 1) : Mat3)⟫_ℝ

theorem sym6VecMat_def (C : Sym3 →ₗ[ℝ] Sym3) :
    sym6VecMat C = Matrix.of fun p q ↦
      ⟪(C (sym6VecInv (Pi.single q 1)) : Mat3), (sym6VecInv (Pi.single p 1) : Mat3)⟫_ℝ := by rfl

@[simp, grind =] theorem sym6VecMat_apply (C : Sym3 →ₗ[ℝ] Sym3) (p q : Fin 6) :
    sym6VecMat C p q =
      ⟪(C (sym6VecInv (Pi.single q 1)) : Mat3), (sym6VecInv (Pi.single p 1) : Mat3)⟫_ℝ := by rfl

private lemma mulVec_sym6VecMat_apply (C : Sym3 →ₗ[ℝ] Sym3) (v : Fin 6 → ℝ) (p : Fin 6) :
    (sym6VecMat C *ᵥ v) p =
      ⟪(C (sym6VecInv v) : Mat3), (sym6VecInv (Pi.single p 1) : Mat3)⟫_ℝ := by
  have hv : v = ∑ q : Fin 6, v q • Pi.single q (1 : ℝ) := by
    ext q; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [sym6VecInv_sum, map_sum, coe_sum_sym3, sum_inner, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [sym6VecMat_apply, sym6VecInv_smul, map_smul, coe_smul_sym3,
    frobenius_inner_smul_left_real, mul_comm]

/-- Bilinear-form identity on `ℝ⁶` for `sym6VecMat C` in cyclic Voigt coordinates. -/
theorem dotProduct_mulVec_sym6VecMat_coord (C : Sym3 →ₗ[ℝ] Sym3) (u v : Fin 6 → ℝ) :
    dotProduct u (sym6VecMat C *ᵥ v) =
      ⟪(C (sym6VecInv v) : Mat3), (sym6VecInv u : Mat3)⟫_ℝ := by
  have hu : u = ∑ p : Fin 6, u p • Pi.single p (1 : ℝ) := by
    ext p; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hu]
  rw [sym6VecInv_sum, coe_sum_sym3, inner_sum, dotProduct]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [mulVec_sym6VecMat_apply, sym6VecInv_smul, coe_smul_sym3, frobenius_inner_smul_right_real]

/-- Quadratic-form identity `⟨C̃ h, h⟩_{ℝ⁶} = ⟨C H, H⟩_{Sym(3)}` in cyclic Voigt coordinates. -/
theorem dotProduct_mulVec_sym6VecMat (C : Sym3 →ₗ[ℝ] Sym3) (H : Sym3) :
    dotProduct (sym6Vec H) (sym6VecMat C *ᵥ sym6Vec H) = ⟪(C H : Mat3), (H : Mat3)⟫_ℝ := by
  rw [dotProduct_mulVec_sym6VecMat_coord, sym6VecInv_sym6Vec]

/-- Bilinear-form identity `⟨C̃ (vec X), vec Y⟩_{ℝ⁶} = ⟨C X, Y⟩_{Sym(3)}`. -/
theorem dotProduct_mulVec_sym6VecMat_pair (C : Sym3 →ₗ[ℝ] Sym3) (X Y : Sym3) :
    dotProduct (sym6Vec Y) (sym6VecMat C *ᵥ sym6Vec X) = ⟪(C X : Mat3), (Y : Mat3)⟫_ℝ := by
  rw [dotProduct_mulVec_sym6VecMat_coord, sym6VecInv_sym6Vec, sym6VecInv_sym6Vec]

/-- Frobenius adjoint `Cᵀ : Sym3 →ₗ[ℝ] Sym3` constructed explicitly via `(sym6VecMat C)ᵀ` and
inverse metric weights `diag(1, 1, 1, 1/2, 1/2, 1/2)`. -/
noncomputable def sym3Adjoint (C : Sym3 →ₗ[ℝ] Sym3) : Sym3 →ₗ[ℝ] Sym3 where
  toFun X := sym6VecInv
    (Matrix.diagonal ![1, 1, 1, (1 / 2 : ℝ), 1 / 2, 1 / 2] *ᵥ
      ((sym6VecMat C)ᵀ *ᵥ sym6Vec X))
  map_add' X Y := by
    rw [sym6Vec_add, Matrix.mulVec_add, Matrix.mulVec_add, sym6VecInv_add]
  map_smul' r X := by
    rw [RingHom.id_apply, sym6Vec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, sym6VecInv_smul]

theorem sym3Adjoint_def (C : Sym3 →ₗ[ℝ] Sym3) :
    (sym3Adjoint C : Sym3 → Sym3) = fun X ↦ sym6VecInv
      (Matrix.diagonal ![1, 1, 1, (1 / 2 : ℝ), 1 / 2, 1 / 2] *ᵥ
        ((sym6VecMat C)ᵀ *ᵥ sym6Vec X)) := by rfl

@[simp, grind =] theorem sym3Adjoint_apply (C : Sym3 →ₗ[ℝ] Sym3) (X : Sym3) :
    sym3Adjoint C X = sym6VecInv
      (Matrix.diagonal ![1, 1, 1, (1 / 2 : ℝ), 1 / 2, 1 / 2] *ᵥ
        ((sym6VecMat C)ᵀ *ᵥ sym6Vec X)) := by rfl

private lemma sym6VecMat_id :
    sym6VecMat (LinearMap.id : Sym3 →ₗ[ℝ] Sym3) = Matrix.diagonal ![1, 1, 1, (2 : ℝ), 2, 2] := by
  ext p q
  rw [sym6VecMat_apply, LinearMap.id_apply, Matrix.frobenius_real_inner_eq_sum_mul]
  fin_cases p <;> fin_cases q <;>
    simp [coe_sym6VecInv, Fin.sum_univ_three] <;> norm_num

/-- Defining Frobenius adjoint property `⟨sym3Adjoint C X, Y⟩ = ⟨X, C Y⟩`. -/
theorem inner_sym3Adjoint_left (C : Sym3 →ₗ[ℝ] Sym3) (X Y : Sym3) :
    ⟪(sym3Adjoint C X : Mat3), (Y : Mat3)⟫_ℝ = ⟪(X : Mat3), (C Y : Mat3)⟫_ℝ := by
  have hid : sym6VecMat (LinearMap.id : Sym3 →ₗ[ℝ] Sym3) *
      Matrix.diagonal ![1, 1, 1, (1 / 2 : ℝ), 1 / 2, 1 / 2] = 1 := by
    rw [sym6VecMat_id, Matrix.diagonal_mul_diagonal]
    ext p q
    fin_cases p <;> fin_cases q <;> simp
  have h1 : ⟪(sym3Adjoint C X : Mat3), (Y : Mat3)⟫_ℝ =
      dotProduct (sym6Vec Y) ((sym6VecMat C)ᵀ *ᵥ sym6Vec X) := by
    rw [sym3Adjoint_apply]
    conv_lhs =>
      rw [← LinearMap.id_apply (R := ℝ)
        (sym6VecInv (Matrix.diagonal ![1, 1, 1, (1 / 2 : ℝ), 1 / 2, 1 / 2] *ᵥ
          ((sym6VecMat C)ᵀ *ᵥ sym6Vec X))),
        ← sym6VecInv_sym6Vec Y, ← dotProduct_mulVec_sym6VecMat_coord LinearMap.id]
    rw [Matrix.mulVec_mulVec, hid, Matrix.one_mulVec]
  rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm,
    dotProduct_mulVec_sym6VecMat_pair, real_inner_comm]

theorem inner_sym3Adjoint_right (C : Sym3 →ₗ[ℝ] Sym3) (X Y : Sym3) :
    ⟪(X : Mat3), (sym3Adjoint C Y : Mat3)⟫_ℝ = ⟪(C X : Mat3), (Y : Mat3)⟫_ℝ := by
  rw [real_inner_comm, inner_sym3Adjoint_left, real_inner_comm]

theorem eq_sym3Adjoint_iff (C D : Sym3 →ₗ[ℝ] Sym3) :
    D = sym3Adjoint C ↔ ∀ X Y : Sym3,
      ⟪(D X : Mat3), (Y : Mat3)⟫_ℝ = ⟪(X : Mat3), (C Y : Mat3)⟫_ℝ := by
  refine ⟨fun h X Y ↦ h ▸ inner_sym3Adjoint_left C X Y, fun h ↦ LinearMap.ext fun X ↦ ?_⟩
  apply Subtype.ext
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  have hpair := h X (D X - sym3Adjoint C X)
  have hadj := inner_sym3Adjoint_left C X (D X - sym3Adjoint C X)
  calc ⟪((D X - sym3Adjoint C X : Sym3) : Mat3), ((D X - sym3Adjoint C X : Sym3) : Mat3)⟫_ℝ
      = ⟪(D X : Mat3) - (sym3Adjoint C X : Mat3),
          ((D X - sym3Adjoint C X : Sym3) : Mat3)⟫_ℝ := by rw [AddSubgroup.coe_sub]
    _ = ⟪(D X : Mat3), ((D X - sym3Adjoint C X : Sym3) : Mat3)⟫_ℝ -
          ⟪(sym3Adjoint C X : Mat3), ((D X - sym3Adjoint C X : Sym3) : Mat3)⟫_ℝ :=
          inner_sub_left _ _ _
    _ = 0 := by rw [hpair, hadj, sub_self]

theorem sym6VecMat_sym3Adjoint (C : Sym3 →ₗ[ℝ] Sym3) :
    sym6VecMat (sym3Adjoint C) = (sym6VecMat C)ᵀ := by
  ext p q
  rw [Matrix.transpose_apply, sym6VecMat_apply, sym6VecMat_apply,
    inner_sym3Adjoint_left, real_inner_comm]

theorem sym3Adjoint_sym3Adjoint (C : Sym3 →ₗ[ℝ] Sym3) :
    sym3Adjoint (sym3Adjoint C) = C :=
  ((eq_sym3Adjoint_iff (sym3Adjoint C) C).mpr fun X Y ↦
    (inner_sym3Adjoint_right C X Y).symm).symm

theorem isMajorSymmetric_iff_sym3Adjoint_eq (C : Sym3 →ₗ[ℝ] Sym3) :
    IsMajorSymmetric C ↔ sym3Adjoint C = C := by
  rw [isMajorSymmetric_iff]
  refine ⟨fun h ↦ ((eq_sym3Adjoint_iff C C).mpr fun X Y ↦ ?_).symm, fun h X Y ↦ ?_⟩
  · calc ⟪(C X : Mat3), (Y : Mat3)⟫_ℝ
        = ⟪(C Y : Mat3), (X : Mat3)⟫_ℝ := h X Y
      _ = ⟪(X : Mat3), (C Y : Mat3)⟫_ℝ := real_inner_comm _ _
  · calc ⟪(C X : Mat3), (Y : Mat3)⟫_ℝ
        = ⟪(sym3Adjoint C X : Mat3), (Y : Mat3)⟫_ℝ := by rw [h]
      _ = ⟪(X : Mat3), (C Y : Mat3)⟫_ℝ := inner_sym3Adjoint_left C X Y
      _ = ⟪(C Y : Mat3), (X : Mat3)⟫_ℝ := real_inner_comm _ _

/-- Major symmetrization `bfsym C = (1 / 2) • (C + sym3Adjoint C)` on `Sym3 →ₗ[ℝ] Sym3`. -/
noncomputable def bfsym4 (C : Sym3 →ₗ[ℝ] Sym3) : Sym3 →ₗ[ℝ] Sym3 :=
  (1 / 2 : ℝ) • (C + sym3Adjoint C)

theorem bfsym4_def (C : Sym3 →ₗ[ℝ] Sym3) :
    bfsym4 C = (1 / 2 : ℝ) • (C + sym3Adjoint C) := by rfl

@[simp, grind =] theorem bfsym4_apply (C : Sym3 →ₗ[ℝ] Sym3) (X : Sym3) :
    bfsym4 C X = (1 / 2 : ℝ) • (C X + sym3Adjoint C X) := by rfl

/-- The cyclic Voigt matrix of `bfsym4 C` equals the symmetric part of `sym6VecMat C`. -/
theorem sym6VecMat_bfsym4 (C : Sym3 →ₗ[ℝ] Sym3) :
    sym6VecMat (bfsym4 C) = Matrix.infinitesimalStrain (sym6VecMat C) := by
  ext p q
  calc sym6VecMat (bfsym4 C) p q
      = (1 / 2 : ℝ) * (⟪(C (sym6VecInv (Pi.single q 1)) : Mat3),
            (sym6VecInv (Pi.single p 1) : Mat3)⟫_ℝ +
          ⟪(sym6VecInv (Pi.single q 1) : Mat3),
            (C (sym6VecInv (Pi.single p 1)) : Mat3)⟫_ℝ) := by
          rw [sym6VecMat_apply, bfsym4_apply, coe_smul_sym3, AddSubgroup.coe_add,
            frobenius_inner_smul_left_real, inner_add_left, inner_sym3Adjoint_left]
    _ = (1 / 2 : ℝ) * (sym6VecMat C p q + sym6VecMat C q p) := by
          rw [sym6VecMat_apply C p q, sym6VecMat_apply C q p]
          congr 2
          exact real_inner_comm _ _
    _ = Matrix.infinitesimalStrain (sym6VecMat C) p q :=
          (Matrix.infinitesimalStrain_apply (sym6VecMat C) p q).symm

/-- For every `C : Sym3 →ₗ[ℝ] Sym3`, `bfsym4 C` is major symmetric. -/
theorem isMajorSymmetric_bfsym4 (C : Sym3 →ₗ[ℝ] Sym3) : IsMajorSymmetric (bfsym4 C) :=
  (isMajorSymmetric_iff (bfsym4 C)).mpr fun X Y ↦ by
    simp only [bfsym4_apply, coe_smul_sym3, AddSubgroup.coe_add,
      frobenius_inner_smul_left_real, inner_add_left, inner_sym3Adjoint_left]
    rw [real_inner_comm (X : Mat3) (C Y : Mat3), real_inner_comm (C X : Mat3) (Y : Mat3)]
    ring

/-- Major symmetrization preserves the quadratic form `⟨bfsym4 C H, H⟩ = ⟨C H, H⟩`. -/
theorem inner_bfsym4_self (C : Sym3 →ₗ[ℝ] Sym3) (H : Sym3) :
    ⟪(bfsym4 C H : Mat3), (H : Mat3)⟫_ℝ = ⟪(C H : Mat3), (H : Mat3)⟫_ℝ := by
  rw [bfsym4_apply, coe_smul_sym3, AddSubgroup.coe_add, frobenius_inner_smul_left_real,
    inner_add_left, inner_sym3Adjoint_left, real_inner_comm (H : Mat3)]
  ring

/-- Major symmetry of `C : Sym3 →ₗ[ℝ] Sym3` is equivalent to symmetry of `sym6VecMat C`. -/
theorem isMajorSymmetric_iff_isSymm_sym6VecMat (C : Sym3 →ₗ[ℝ] Sym3) :
    IsMajorSymmetric C ↔ (sym6VecMat C).IsSymm := by
  rw [isMajorSymmetric_iff]
  refine ⟨fun h ↦ ?_, fun h X Y ↦ ?_⟩
  · ext p q
    rw [Matrix.transpose_apply, sym6VecMat_apply, sym6VecMat_apply]
    exact h _ _
  · calc ⟪(C X : Mat3), (Y : Mat3)⟫_ℝ
        = dotProduct (sym6Vec Y) (sym6VecMat C *ᵥ sym6Vec X) :=
            (dotProduct_mulVec_sym6VecMat_pair C X Y).symm
      _ = dotProduct (sym6Vec Y) ((sym6VecMat C)ᵀ *ᵥ sym6Vec X) := by rw [h.eq]
      _ = dotProduct (sym6Vec Y ᵥ* (sym6VecMat C)ᵀ) (sym6Vec X) :=
            Matrix.dotProduct_mulVec _ _ _
      _ = dotProduct (sym6VecMat C *ᵥ sym6Vec Y) (sym6Vec X) := by rw [Matrix.vecMul_transpose]
      _ = dotProduct (sym6Vec X) (sym6VecMat C *ᵥ sym6Vec Y) := dotProduct_comm _ _
      _ = ⟪(C Y : Mat3), (X : Mat3)⟫_ℝ := dotProduct_mulVec_sym6VecMat_pair C Y X

/-- Membership of `C : Sym3 →ₗ[ℝ] Sym3` in `Sym_4^{++}(6)` is equivalent to positive
definiteness of its `6 × 6` cyclic Voigt matrix `sym6VecMat C`. -/
theorem inSym4PosDef_iff_posDef_sym6VecMat (C : Sym3 →ₗ[ℝ] Sym3) :
    InSym4PosDef C ↔ (sym6VecMat C).PosDef := by
  rw [inSym4PosDef_iff, isPosDefSym4_iff, Matrix.posDef_iff_dotProduct_mulVec,
    isMajorSymmetric_iff_isSymm_sym6VecMat, Matrix.isHermitian_iff_isSymm]
  refine ⟨fun ⟨hsym, hpos⟩ ↦ ⟨hsym, fun v hv ↦ ?_⟩, fun ⟨hsym, hpos⟩ ↦ ⟨hsym, fun D hD ↦ ?_⟩⟩
  · have hD : sym6VecInv v ≠ 0 := fun h0 ↦
      hv (by rw [← sym6Vec_sym6VecInv v, h0]; ext k; fin_cases k <;> rfl)
    simpa only [star_trivial, dotProduct_mulVec_sym6VecMat_coord] using hpos (sym6VecInv v) hD
  · rw [← dotProduct_mulVec_sym6VecMat]
    simpa only [star_trivial] using hpos (mt (sym6Vec_eq_zero_iff D).mp hD)

/-- Membership of `C : Sym3 →ₗ[ℝ] Sym3` in `Sym_4^+(6)` is equivalent to positive
semidefiniteness of its `6 × 6` cyclic Voigt matrix `sym6VecMat C`. -/
theorem inSym4PosSemidef_iff_posSemidef_sym6VecMat (C : Sym3 →ₗ[ℝ] Sym3) :
    InSym4PosSemidef C ↔ (sym6VecMat C).PosSemidef := by
  rw [inSym4PosSemidef_iff, isPosSemidefSym4_iff, Matrix.posSemidef_iff_dotProduct_mulVec,
    isMajorSymmetric_iff_isSymm_sym6VecMat, Matrix.isHermitian_iff_isSymm]
  refine ⟨fun ⟨hsym, hpsd⟩ ↦ ⟨hsym, fun v ↦ ?_⟩, fun ⟨hsym, hpsd⟩ ↦ ⟨hsym, fun D ↦ ?_⟩⟩
  · simpa only [star_trivial, dotProduct_mulVec_sym6VecMat_coord] using hpsd (sym6VecInv v)
  · rw [← dotProduct_mulVec_sym6VecMat]
    simpa only [star_trivial] using hpsd (sym6Vec D)

/-! ### Case-1 Source Discrepancy Counterexamples -/

/-- Counterexample for the literal `∀ H : Mat3` quantifier in the 9D positive-definiteness
criterion: `id ∈ Sym_4^{++}(9)`, yet `0 < ⟨id 0, 0⟩` fails at `H = 0`. -/
theorem errata_eqposdef1_zero_disproof :
    InSym4PosDef9 (LinearMap.id : Mat3 →ₗ[ℝ] Mat3) ∧
      ¬ (∀ H : Mat3, 0 < ⟪(LinearMap.id : Mat3 →ₗ[ℝ] Mat3) H, H⟫_ℝ) := by
  refine ⟨⟨(isMajorSymmetric9_iff _).mpr fun X Y ↦ by
        rw [LinearMap.id_apply, LinearMap.id_apply, real_inner_comm],
      (isPosDefMat9_iff _).mpr fun H hH ↦ by
        rw [LinearMap.id_apply]; exact real_inner_self_pos.mpr hH⟩, fun h ↦ ?_⟩
  have h0 := h 0
  rw [LinearMap.id_apply, inner_zero_left] at h0
  exact lt_irrefl 0 h0

/-- Counterexample for the missing major-symmetry assumption in the 9D positive-definiteness
criterion: `C = id + K₀ * ·` satisfies `0 < ⟨C H, H⟩` for all `H ≠ 0`, yet `C` lacks major
symmetry and does not belong to `Sym_4^{++}(9)`. -/
theorem errata_eqposdef1_major_symmetry_disproof :
    let K₀ : Mat3 := !![(0 : ℝ), 1, 0; -1, 0, 0; 0, 0, 0]
    let C : Mat3 →ₗ[ℝ] Mat3 := LinearMap.id + LinearMap.mulLeft ℝ K₀
    (∀ H : Mat3, H ≠ 0 → 0 < ⟪C H, H⟫_ℝ) ∧ ¬ IsMajorSymmetric9 C ∧ ¬ InSym4PosDef9 C := by
  intro K₀ C
  have hK₀_skew : K₀ᵀ = -K₀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K₀]
  have hK₀_orth := frobenius_inner_skew_mul_self hK₀_skew
  have hpos : ∀ H : Mat3, H ≠ 0 → 0 < ⟪C H, H⟫_ℝ := fun H hH ↦ by
    dsimp only [C, LinearMap.add_apply, LinearMap.id_apply, LinearMap.mulLeft_apply]
    rw [inner_add_left, hK₀_orth H, add_zero]
    exact real_inner_self_pos.mpr hH
  have hnot_sym : ¬ IsMajorSymmetric9 C := fun hsym ↦ by
    have heq := (isMajorSymmetric9_iff C).mp hsym 1 K₀
    have h1 : ⟪C 1, K₀⟫_ℝ = 2 := by
      dsimp only [C, LinearMap.add_apply, LinearMap.id_apply, LinearMap.mulLeft_apply]
      rw [Matrix.mul_one, inner_add_left, Matrix.frobenius_real_inner_eq_sum_mul,
        Matrix.frobenius_real_inner_eq_sum_mul]
      simp [K₀, Fin.sum_univ_three]
      norm_num
    have h2 : ⟪C K₀, 1⟫_ℝ = -2 := by
      dsimp only [C, LinearMap.add_apply, LinearMap.id_apply, LinearMap.mulLeft_apply]
      rw [inner_add_left, frobenius_inner_mat3_one_right, frobenius_inner_mat3_one_right]
      simp [K₀, Matrix.trace, Fin.sum_univ_three]
      norm_num
    linarith
  exact ⟨hpos, hnot_sym, fun h ↦ hnot_sym h.1⟩

/-- Counterexample for the missing major-symmetry assumption in the 9D positive-semidefiniteness
criterion: `C = K₀ * ·` satisfies `0 ≤ ⟨C H, H⟩` for all `H`, yet `C` lacks major symmetry and
does not belong to `Sym_4^+(9)`. -/
theorem errata_eqpossemidef1_major_symmetry_disproof :
    let K₀ : Mat3 := !![(0 : ℝ), 1, 0; -1, 0, 0; 0, 0, 0]
    let C : Mat3 →ₗ[ℝ] Mat3 := LinearMap.mulLeft ℝ K₀
    (∀ H : Mat3, 0 ≤ ⟪C H, H⟫_ℝ) ∧ ¬ IsMajorSymmetric9 C ∧ ¬ InSym4PosSemidef9 C := by
  intro K₀ C
  have hK₀_skew : K₀ᵀ = -K₀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K₀]
  have hK₀_orth := frobenius_inner_skew_mul_self hK₀_skew
  have hpsd : ∀ H : Mat3, 0 ≤ ⟪C H, H⟫_ℝ := fun H ↦ by
    dsimp only [C, LinearMap.mulLeft_apply]
    rw [hK₀_orth H]
  have hnot_sym : ¬ IsMajorSymmetric9 C := fun hsym ↦ by
    have heq := (isMajorSymmetric9_iff C).mp hsym 1 K₀
    have h1 : ⟪C 1, K₀⟫_ℝ = 2 := by
      dsimp only [C, LinearMap.mulLeft_apply]
      rw [Matrix.mul_one, Matrix.frobenius_real_inner_eq_sum_mul]
      simp [K₀, Fin.sum_univ_three]
      norm_num
    have h2 : ⟪C K₀, 1⟫_ℝ = -2 := by
      dsimp only [C, LinearMap.mulLeft_apply]
      rw [frobenius_inner_mat3_one_right]
      simp [K₀, Matrix.trace, Fin.sum_univ_three]
      norm_num
    linarith
  exact ⟨hpsd, hnot_sym, fun h ↦ hnot_sym h.1⟩

end Papers.arxiv_2409_19707
