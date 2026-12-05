module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zarina Shermatova, "Transposed Poisson
   structures on the extended Schr\"odinger-Virasoro and the original deformative
   Schr\"odinger-Virasoro algebras", arXiv:2408.14160, https://arxiv.org/abs/2408.14160v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_14160/README.md.
-/

public import PaperLib.Algebra.Virasoro.HalfDerivations
public import Papers.arxiv_2408_14160.DeformativeFamilies
public import Papers.arxiv_2408_14160.Preliminaries

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $\frac{1}{2}$-Derivations and Transposed Poisson Structures on $\widetilde{L_{1,\mu}}^4$

Formalizes the classification of $\frac{1}{2}$-derivations and transposed Poisson algebra
structures on `DeformativeSV4 K mu` ($\widetilde{L_{1,\mu}}^4$) for $\mu = t - 2^{-1}$
($t \in \mathbb{Z}$) over any field `K` of characteristic zero (`main.tex:815-827, 855,
1152-1163`), including the Erratum 4 disproof of Theorem `\ref{maini4}` and confirmation of its
transposed Poisson rigidity Corollary on `DeformativeSV4`.
-/

public section

namespace Papers.arxiv_2408_14160

open scoped DirectSum

section Helpers

private lemma algebraMap_inv_two {K : Type*} [Field K] [CharZero K] :
    algebraMap ℚ K (2⁻¹) = (2 : K)⁻¹ := by rw [map_inv₀, map_ofNat]

private lemma two_smul_half {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    {φ : L →ₗ[K] L} (hφ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ) (x y : L) :
    (2 : K) • φ ⁅x, y⁆ = ⁅φ x, y⁆ + ⁅x, φ y⁆ :=
  (isDeltaDerivation_inv_two_iff two_ne_zero).mp hφ x y

private lemma sv4_two_mul_mu {K : Type*} [Field K] [CharZero K] (t : ℤ) :
    (2 : K) * ((t : K) - (2 : K)⁻¹) = 2 * (t : K) - 1 := by
  linear_combination -(mul_inv_cancel₀ (two_ne_zero : (2 : K) ≠ 0))

private lemma sv4_LM_scalar {K : Type*} [Field K] [CharZero K] (t m n : ℤ) :
    (n : K) - 1 * (m : K) + 2 * ((t : K) - (2 : K)⁻¹) = ((n - m + 2 * t - 1 : ℤ) : K) := by
  push_cast; rw [sv4_two_mul_mu]; ring

private lemma sv4_LY_scalar {K : Type*} [Field K] [CharZero K] (t m n : ℤ) :
    (n : K) + (2 : K)⁻¹ - (1 + 1) * (2 : K)⁻¹ * (m : K) + ((t : K) - (2 : K)⁻¹) =
      ((n - m + t : ℤ) : K) := by
  push_cast; linear_combination (m : K) * mul_inv_cancel₀ (two_ne_zero : (2 : K) ≠ 0)

private lemma sv4_central_coeff_id {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (m n : ℤ) : (2 : K) * (-12 * if m + n = 0 then
      algebraMap ℚ K (LieAlgebra.Virasoro.centralCoeff m) else 0) =
      -(if (n : K) + m = 0 then -((n : K) * ((n : K) ^ 2 - 1)) else 0) +
        if (m : K) + n = 0 then -((m : K) * ((m : K) ^ 2 - 1)) else 0 := by
  by_cases hmn : m + n = 0
  · obtain rfl : n = -m := by omega
    have h12 : (12 : K) ≠ 0 := by norm_num
    simp only [hmn, ↓reduceIte, show ((-m : ℤ) : K) + m = 0 by push_cast; ring,
      show (m : K) + ((-m : ℤ) : K) = 0 by push_cast; ring,
      LieAlgebra.Virasoro.centralCoeff_def, map_div₀, map_sub, map_pow, map_intCast, map_ofNat]
    push_cast; field_simp; ring
  · simp [hmn, show (m : K) + n ≠ 0 by exact_mod_cast hmn,
      show (n : K) + m ≠ 0 by exact_mod_cast (by omega : n + m ≠ 0)]

private lemma dfCentral_modes_eq_zero {K Z : Type*} [Field K] [CharZero K] [AddCommGroup Z]
    [Module K Z] {lam mu : K} (hlam : lam ≠ 0) (κ : DeformativeCocycle K lam mu Z)
    {ψ : DeformativeExt κ →ₗ[K] DeformativeExt κ}
    (hψ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) ψ) (z : Z) :
    (ψ (dfCentral κ z)).modeL = 0 ∧ (ψ (dfCentral κ z)).modeM = 0 ∧
      (ψ (dfCentral κ z)).modeY = 0 :=
  (mem_center_iff_of_lam_ne_zero hlam).mp
    (mem_center_of_mem_inv_two two_ne_zero hψ (dfCentral_mem_center z))

private lemma int_mul_eq_zero {K : Type*} [Field K] [CharZero K] {k : ℤ} {a : K}
    (hk : k ≠ 0) (h : (k : K) * a = 0) : a = 0 :=
  (mul_eq_zero.mp h).resolve_left (Int.cast_ne_zero.mpr hk)

private lemma int_mul_sub_eq_zero {K : Type*} [Field K] [CharZero K] {k : ℤ} {a b : K}
    (hk : k ≠ 0) (h : (k : K) * (a - b) = 0) : a = b := sub_eq_zero.mp (int_mul_eq_zero hk h)

private lemma df_skew_bilin_eq_zero {K Z M : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup Z]
    [Module K Z] [AddCommGroup M] [Module K M] {lam mu : K} (κ : DeformativeCocycle K lam mu Z)
    (B : DeformativeExt κ →ₗ[K] DeformativeExt κ →ₗ[K] M) (hsk : ∀ x y, B y x = -B x y)
    (hC : ∀ z x, B (dfCentral κ z) x = 0) (hLL : ∀ m n, B (dfL κ m) (dfL κ n) = 0)
    (hLM : ∀ m n, B (dfL κ m) (dfM κ n) = 0) (hLY : ∀ m n, B (dfL κ m) (dfY κ n) = 0)
    (hMM : ∀ m n, B (dfM κ m) (dfM κ n) = 0) (hMY : ∀ m n, B (dfM κ m) (dfY κ n) = 0)
    (hYY : ∀ m n, B (dfY κ m) (dfY κ n) = 0) : B = 0 :=
  have sk {x y} (h : B x y = 0) : B y x = 0 := by rw [hsk, h, neg_zero]
  linearMap_ext (fun _ ↦ linearMap_ext (hLL _) (hLM _) (hLY _) fun _ ↦ sk (hC _ _))
    (fun _ ↦ linearMap_ext (fun _ ↦ sk (hLM _ _)) (hMM _) (hMY _) fun _ ↦ sk (hC _ _))
    (fun _ ↦ linearMap_ext (fun _ ↦ sk (hLY _ _)) (fun _ ↦ sk (hMY _ _)) (hYY _)
      fun _ ↦ sk (hC _ _))
    (fun z ↦ linearMap_ext (fun _ ↦ hC z _) (fun _ ↦ hC z _) (fun _ ↦ hC z _) (fun _ ↦ hC z _))

private lemma sv4_eq_of_sub_generators_mem_center {K : Type*} [Field K] [CharZero K] {lam mu : K}
    (κ : DeformativeCocycle K lam mu (K × K × K))
    (hder : LieAlgebra.derivedSeries K (DeformativeExt κ) 1 = ⊤)
    {ψ ψ₀ : DeformativeExt κ →ₗ[K] DeformativeExt κ}
    (hψ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) ψ)
    (hψ₀ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) ψ₀)
    (hL : ∀ n, ψ (dfL κ n) - ψ₀ (dfL κ n) ∈ LieAlgebra.center K (DeformativeExt κ))
    (hM : ∀ n, ψ (dfM κ n) - ψ₀ (dfM κ n) ∈ LieAlgebra.center K (DeformativeExt κ))
    (hY : ∀ n, ψ (dfY κ n) - ψ₀ (dfY κ n) ∈ LieAlgebra.center K (DeformativeExt κ)) :
    ψ = ψ₀ := by
  refine sub_eq_zero.mp (eq_zero_of_isDeltaDerivation_of_range_subset_center_of_derived_eq_top
    two_ne_zero hder (hψ.sub hψ₀) fun x ↦ ?_)
  let C := LieAlgebra.center K (DeformativeExt κ)
  rw [eq_sum_generators x, Finsupp.sum, Finsupp.sum, Finsupp.sum]
  simp only [map_add, map_sum, map_smul]
  exact C.add_mem (C.add_mem (C.add_mem (C.sum_mem fun n _ ↦ C.smul_mem _ (hL n))
    (C.sum_mem fun n _ ↦ C.smul_mem _ (hM n))) (C.sum_mem fun n _ ↦ C.smul_mem _ (hY n)))
    (mem_center_of_mem_inv_two two_ne_zero (hψ.sub hψ₀) (dfCentral_mem_center x.central))

private lemma isDeltaDerivation_of_generators {K Z : Type*} [Field K] [CharZero K]
    [AddCommGroup Z] [Module K Z] {lam mu : K} (κ : DeformativeCocycle K lam mu Z)
    (φ : DeformativeExt κ →ₗ[K] DeformativeExt κ)
    (hLL : ∀ m n, (2 : K) • φ ⁅dfL κ m, dfL κ n⁆ =
      ⁅φ (dfL κ m), dfL κ n⁆ + ⁅dfL κ m, φ (dfL κ n)⁆)
    (hLM : ∀ m n, (2 : K) • φ ⁅dfL κ m, dfM κ n⁆ =
      ⁅φ (dfL κ m), dfM κ n⁆ + ⁅dfL κ m, φ (dfM κ n)⁆)
    (hLY : ∀ m n, (2 : K) • φ ⁅dfL κ m, dfY κ n⁆ =
      ⁅φ (dfL κ m), dfY κ n⁆ + ⁅dfL κ m, φ (dfY κ n)⁆)
    (hMM : ∀ m n, (2 : K) • φ ⁅dfM κ m, dfM κ n⁆ =
      ⁅φ (dfM κ m), dfM κ n⁆ + ⁅dfM κ m, φ (dfM κ n)⁆)
    (hMY : ∀ m n, (2 : K) • φ ⁅dfM κ m, dfY κ n⁆ =
      ⁅φ (dfM κ m), dfY κ n⁆ + ⁅dfM κ m, φ (dfY κ n)⁆)
    (hYY : ∀ m n, (2 : K) • φ ⁅dfY κ m, dfY κ n⁆ =
      ⁅φ (dfY κ m), dfY κ n⁆ + ⁅dfY κ m, φ (dfY κ n)⁆)
    (hC : ∀ z, φ (dfCentral κ z) ∈ LieAlgebra.center K (DeformativeExt κ)) :
    LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ := by
  rw [isDeltaDerivation_inv_two_iff two_ne_zero]
  let B := LinearMap.mk₂ K
    (fun x y : DeformativeExt κ ↦ (2 : K) • φ ⁅x, y⁆ - (⁅φ x, y⁆ + ⁅x, φ y⁆))
    (fun _ _ _ ↦ by simp only [add_lie, map_add, smul_add]; abel)
    (fun _ _ _ ↦ by simp only [smul_lie, map_smul, smul_comm (2 : K), smul_sub, smul_add])
    (fun _ _ _ ↦ by simp only [lie_add, map_add, smul_add]; abel)
    (fun _ _ _ ↦ by simp only [lie_smul, map_smul, smul_comm (2 : K), smul_sub, smul_add])
  have hB : B = 0 := df_skew_bilin_eq_zero κ B
    (fun x y ↦ by
      simp only [B, LinearMap.mk₂_apply]
      rw [← lie_skew y x, ← lie_skew y (φ x), ← lie_skew (φ y) x, map_neg, smul_neg]; abel)
    (fun z x ↦ by
      have hz := hC z; rw [LieModule.mem_maxTrivSubmodule] at hz
      simp only [B, LinearMap.mk₂_apply, df_lie_central_left, map_zero, smul_zero]
      rw [← lie_skew (φ (dfCentral κ z)) x, hz x]; simp)
    (fun _ _ ↦ sub_eq_zero.mpr (hLL _ _)) (fun _ _ ↦ sub_eq_zero.mpr (hLM _ _))
    (fun _ _ ↦ sub_eq_zero.mpr (hLY _ _)) (fun _ _ ↦ sub_eq_zero.mpr (hMM _ _))
    (fun _ _ ↦ sub_eq_zero.mpr (hMY _ _)) (fun _ _ ↦ sub_eq_zero.mpr (hYY _ _))
  exact fun x y ↦ sub_eq_zero.mp (LinearMap.congr_fun (LinearMap.congr_fun hB x) y)

end Helpers

/-! ### 1. Nontrivial `2⁻¹`-Derivations `sv4Phi` and `sv4Psi` -/

section SV4PhiPsi

variable (K : Type*) [Field K] [CharZero K] [DecidableEq K] (t : ℤ)

/-- Non-scalar `(2 : K)⁻¹`-derivation of degree `1 - 2 * t` on
`DeformativeSV4 K ((t : K) - 2⁻¹)`, sending `L_n ↦ Y_{n-t}`, `Y_n ↦ M_{n-t+1}`, `C_L ↦ -12 C_{LY}`,
and `C_{LY} ↦ C_M`. -/
noncomputable def sv4Phi :
    DeformativeSV4 K ((t : K) - (2 : K)⁻¹) →ₗ[K] DeformativeSV4 K ((t : K) - (2 : K)⁻¹) where
  toFun x := ⟨0, x.modeY.mapDomain (· + (1 - t)), x.modeL.mapDomain (· - t),
    (0, (-12 : K) * x.central.1, x.central.2.1)⟩
  map_add' _ _ := by ext <;> simp [Finsupp.mapDomain_add, mul_add]
  map_smul' _ _ := by ext <;> simp [Finsupp.mapDomain_smul, mul_left_comm]

/-- Definitional evaluation formula for `sv4Phi`. -/
theorem sv4Phi_apply (x : DeformativeSV4 K ((t : K) - (2 : K)⁻¹)) :
    sv4Phi K t x = ⟨0, x.modeY.mapDomain (· + (1 - t)), x.modeL.mapDomain (· - t),
      (0, (-12 : K) * x.central.1, x.central.2.1)⟩ := by rfl

/-- Non-scalar `(2 : K)⁻¹`-derivation of degree `2 - 4 * t` on
`DeformativeSV4 K ((t : K) - 2⁻¹)`, equal to `sv4Phi K t ∘ₗ sv4Phi K t`. -/
noncomputable def sv4Psi :
    DeformativeSV4 K ((t : K) - (2 : K)⁻¹) →ₗ[K] DeformativeSV4 K ((t : K) - (2 : K)⁻¹) where
  toFun x := ⟨0, x.modeL.mapDomain (· + (1 - 2 * t)), 0, (0, 0, (-12 : K) * x.central.1)⟩
  map_add' _ _ := by ext <;> simp [Finsupp.mapDomain_add, mul_add]
  map_smul' _ _ := by ext <;> simp [Finsupp.mapDomain_smul, mul_left_comm]

/-- Definitional evaluation formula for `sv4Psi`. -/
theorem sv4Psi_apply (x : DeformativeSV4 K ((t : K) - (2 : K)⁻¹)) :
    sv4Psi K t x =
      ⟨0, x.modeL.mapDomain (· + (1 - 2 * t)), 0, (0, 0, (-12 : K) * x.central.1)⟩ := by rfl

variable {K t}

@[simp, grind =] theorem sv4Phi_dfL (n : ℤ) :
    sv4Phi K t (dfL (cocycleSV4 K ((t : K) - (2 : K)⁻¹)) n) =
      dfY (cocycleSV4 K ((t : K) - (2 : K)⁻¹)) (n - t) := by rw [sv4Phi_apply]; ext <;> simp
@[simp, grind =] theorem sv4Phi_dfM (n : ℤ) :
    sv4Phi K t (dfM (cocycleSV4 K ((t : K) - (2 : K)⁻¹)) n) = 0 := by
  rw [sv4Phi_apply]; ext <;> simp
@[simp, grind =] theorem sv4Phi_dfY (n : ℤ) :
    sv4Phi K t (dfY (cocycleSV4 K ((t : K) - (2 : K)⁻¹)) n) =
      dfM (cocycleSV4 K ((t : K) - (2 : K)⁻¹)) (n - t + 1) := by
  rw [sv4Phi_apply]; ext <;> simp [show n + (1 - t) = n - t + 1 by omega]
@[simp, grind =] theorem sv4Phi_dfCentral (z : K × K × K) :
    sv4Phi K t (dfCentral (cocycleSV4 K ((t : K) - (2 : K)⁻¹)) z) =
      dfCentral (cocycleSV4 K ((t : K) - (2 : K)⁻¹)) (0, (-12 : K) * z.1, z.2.1) := by
  rw [sv4Phi_apply]; ext <;> simp
@[simp, grind =] theorem sv4Psi_dfL (n : ℤ) :
    sv4Psi K t (dfL (cocycleSV4 K ((t : K) - (2 : K)⁻¹)) n) =
      dfM (cocycleSV4 K ((t : K) - (2 : K)⁻¹)) (n + 1 - 2 * t) := by
  rw [sv4Psi_apply]; ext <;> simp [show n + (1 - 2 * t) = n + 1 - 2 * t by omega]
@[simp, grind =] theorem sv4Psi_dfM (n : ℤ) :
    sv4Psi K t (dfM (cocycleSV4 K ((t : K) - (2 : K)⁻¹)) n) = 0 := by
  rw [sv4Psi_apply]; ext <;> simp
@[simp, grind =] theorem sv4Psi_dfY (n : ℤ) :
    sv4Psi K t (dfY (cocycleSV4 K ((t : K) - (2 : K)⁻¹)) n) = 0 := by
  rw [sv4Psi_apply]; ext <;> simp
@[simp, grind =] theorem sv4Psi_dfCentral (z : K × K × K) :
    sv4Psi K t (dfCentral (cocycleSV4 K ((t : K) - (2 : K)⁻¹)) z) =
      dfCentral (cocycleSV4 K ((t : K) - (2 : K)⁻¹)) (0, 0, (-12 : K) * z.1) := by
  rw [sv4Psi_apply]; ext <;> simp

/-- `sv4Phi K t` squares to `sv4Psi K t`. -/
@[simp, grind =] theorem sv4Phi_comp_sv4Phi : sv4Phi K t ∘ₗ sv4Phi K t = sv4Psi K t :=
  linearMap_ext (fun n ↦ by simp [show n - t - t + 1 = n + 1 - 2 * t by omega])
    (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)


/-- `sv4Phi K t` is a `(2 : K)⁻¹`-derivation on `DeformativeSV4 K ((t : K) - 2⁻¹)`. -/
theorem isDeltaDerivation_sv4Phi : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) (sv4Phi K t) := by
  have h2inv : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
  refine isDeltaDerivation_of_generators _ (sv4Phi K t) (fun m n ↦ ?_)
    (fun _ _ ↦ by simp [cocycleSV4_LM, cocycleSV4_MY, Prod.mk_zero_zero]) (fun m n ↦ ?_)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp [cocycleSV4_MY])
    (fun _ _ ↦ by simp [cocycleSV4_YY, cocycleSV4_MY, Prod.mk_zero_zero])
    (fun z ↦ by rw [sv4Phi_dfCentral]; exact dfCentral_mem_center _)
  · simp only [df_lie_L_L, map_add, map_smul, sv4Phi_dfL, sv4Phi_dfCentral, smul_add, smul_smul,
      df_lie_Y_L, df_lie_L_Y, neg_add_rev, cocycleSV4_LL, cocycleSV4_LY, algebraMap_inv_two]
    refine DeformativeExt.ext (by simp) (by simp) (Finsupp.ext fun k ↦ ?_)
      (Prod.ext (by simp) (Prod.ext ?_ (by simp)))
    · simp only [add_modeY, smul_modeY, dfCentral_modeY, neg_modeY, dfY_modeY, Finsupp.add_apply,
        Finsupp.smul_apply, Finsupp.zero_apply, Finsupp.neg_apply, add_zero,
        show n + (m - t) = m + n - t by omega, show m + (n - t) = m + n - t by omega]
      push_cast
      linear_combination (Finsupp.single (m + n - t) (1 : K) k) * ((m : K) - n) * h2inv
    · have ha (a b : ℤ) : (a : K) + ((b - t : ℤ) : K) + ((t : K) - (2 : K)⁻¹) + (2 : K)⁻¹ =
          (a : K) + b := by push_cast; ring
      simp only [add_central, smul_central, dfY_central, dfCentral_central, neg_central, smul_zero,
        neg_zero, add_zero, zero_add, Prod.fst_add, Prod.snd_add, Prod.snd_neg, Prod.fst_neg,
        Prod.smul_snd, Prod.smul_fst, smul_eq_mul, ha n m, ha m n]; exact sv4_central_coeff_id m n
  · simp only [df_lie_L_Y, map_add, map_smul, sv4Phi_dfL, sv4Phi_dfY, sv4Phi_dfCentral, smul_add,
      smul_smul, df_lie_Y_Y, df_lie_L_M, cocycleSV4_LY, cocycleSV4_YY, cocycleSV4_LM,
      algebraMap_inv_two]
    refine DeformativeExt.ext (by simp) (Finsupp.ext fun k ↦ ?_) (by simp)
      (Prod.ext (by simp) (Prod.ext (by simp) ?_))
    · simp only [add_modeM, smul_modeM, dfCentral_modeM, dfM_modeM, Finsupp.add_apply,
        Finsupp.smul_apply, Finsupp.zero_apply, add_zero,
        show m - t + n + 1 = m + n - t + 1 by omega, show m + (n - t + 1) = m + n - t + 1 by omega]
      push_cast
      linear_combination (Finsupp.single (m + n - t + 1) (1 : K) k) * (2 * (n : K) + m) * h2inv
    · have h1 : ((m - t : ℤ) : K) + n + 2 * ((t : K) - (2 : K)⁻¹) + 1 = (m : K) + n + t := by
        push_cast; linear_combination -h2inv
      have h2 : (m : K) + ((n - t + 1 : ℤ) : K) + 2 * ((t : K) - (2 : K)⁻¹) =
          (m : K) + n + t := by push_cast; linear_combination -h2inv
      simp only [add_central, smul_central, dfM_central, dfCentral_central, smul_zero,
        Prod.snd_add, Prod.smul_snd, Prod.snd_zero, smul_eq_mul, h1, h2,
        show (m : K) + n + ((t : K) - (2 : K)⁻¹) + (2 : K)⁻¹ = (m : K) + n + t by ring]
      by_cases h : (m : K) + n + t = 0
      · simp only [h, ↓reduceIte,
          show ((m - t : ℤ) : K) + ((t : K) - (2 : K)⁻¹) + (2 : K)⁻¹ = m by push_cast; ring]; ring
      · simp [h]

/-- `sv4Phi K t` is homogeneous of degree `1 - 2 * t` for `sv4Grading`. -/
theorem isHomogeneousDeltaDerivation_sv4Phi :
    LieAlgebra.IsHomogeneousDeltaDerivation (sv4Grading K ((t : K) - (2 : K)⁻¹))
      ((2 : K)⁻¹) (1 - 2 * t) (sv4Phi K t) := by
  refine ⟨isDeltaDerivation_sv4Phi, fun g x hx ↦ ?_⟩
  rw [mem_extGrading_iff] at hx ⊢
  have h1 := intDegOffset_eq (by rw [algebraMap_inv_two]; ring :
    ((t : K) - (2 : K)⁻¹) + algebraMap ℚ K (2⁻¹) = (t : K))
  have h2 := intDegOffset_eq (by rw [sv4_two_mul_mu]; push_cast; ring :
    2 * ((t : K) - (2 : K)⁻¹) = ((2 * t - 1 : ℤ) : K))
  have hZ := hx.2.2
  rw [sv4CentralGrading_def, h1, h2, mem_prodGrading_iff, mem_prodGrading_iff] at hZ ⊢
  refine ⟨fun m hm ↦ ⟨by simp [sv4Phi_apply], ?_⟩, fun m hm ↦ ?_, by simp [sv4Phi_apply], ?_, ?_⟩
  · rw [sv4Phi_apply]; dsimp
    rw [show (· + (1 - t)) = (Equiv.addRight (1 - t) : ℤ → ℤ) from rfl,
      Finsupp.mapDomain_equiv_apply]; exact hx.2.1 _ (by dsimp; omega)
  · rw [sv4Phi_apply]; dsimp
    rw [show (· - t) = (Equiv.subRight t : ℤ → ℤ) from rfl, Finsupp.mapDomain_equiv_apply]
    exact (hx.1 _ (by simp only [Equiv.subRight_symm_apply]; omega)).1
  · by_cases hg : g = 0
    · subst hg; simp [sv4Phi_apply, scalarGrading_self]
    · rw [scalarGrading_of_ne K hg, Submodule.mem_bot] at hZ; simp [sv4Phi_apply, hZ.1]
  · by_cases hg : g = 1 - 2 * t
    · subst hg; simp [sv4Phi_apply, show 1 - 2 * t + (1 - 2 * t) = -2 * (2 * t - 1) by omega,
        scalarGrading_self]
    · rw [scalarGrading_of_ne K hg, Submodule.mem_bot] at hZ; simp [sv4Phi_apply, hZ.2.1]

/-- `sv4Psi K t` is a `(2 : K)⁻¹`-derivation on `DeformativeSV4 K ((t : K) - 2⁻¹)`. -/
theorem isDeltaDerivation_sv4Psi : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) (sv4Psi K t) := by
  have h2inv : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
  refine isDeltaDerivation_of_generators _ (sv4Psi K t) (fun m n ↦ ?_)
    (fun _ _ ↦ by simp [cocycleSV4_LM, Prod.mk_zero_zero])
    (fun _ _ ↦ by simp [cocycleSV4_LY, cocycleSV4_MY, Prod.mk_zero_zero]) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp [cocycleSV4_MY]) (fun _ _ ↦ by simp [cocycleSV4_YY, Prod.mk_zero_zero])
    (fun z ↦ by rw [sv4Psi_dfCentral]; exact dfCentral_mem_center _)
  simp only [df_lie_L_L, map_add, map_smul, sv4Psi_dfL, sv4Psi_dfCentral, smul_add, smul_smul,
    df_lie_M_L, df_lie_L_M, neg_add_rev, cocycleSV4_LL, cocycleSV4_LM]
  refine DeformativeExt.ext (by simp) (Finsupp.ext fun k ↦ ?_) (by simp)
    (Prod.ext (by simp) (Prod.ext (by simp) ?_))
  · simp only [add_modeM, smul_modeM, neg_modeM, dfCentral_modeM, dfM_modeM, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.zero_apply, add_zero,
      show n + (m + 1 - 2 * t) = m + n + 1 - 2 * t by omega,
      show m + (n + 1 - 2 * t) = m + n + 1 - 2 * t by omega]
    push_cast
    linear_combination (Finsupp.single (m + n + 1 - 2 * t) (1 : K) k) * (2 * ((n : K) - m)) * h2inv
  · have ha (a b : ℤ) : (a : K) + ((b + 1 - 2 * t : ℤ) : K) + 2 * ((t : K) - (2 : K)⁻¹) =
        (a : K) + b := by push_cast; linear_combination -h2inv
    simp only [add_central, smul_central, dfM_central, dfCentral_central, neg_central, smul_zero,
      neg_zero, add_zero, zero_add, Prod.snd_add, Prod.snd_neg, Prod.smul_snd, smul_eq_mul,
      ha n m, ha m n]; exact sv4_central_coeff_id m n

/-- `sv4Psi K t` is homogeneous of degree `2 - 4 * t` for `sv4Grading`. -/
theorem isHomogeneousDeltaDerivation_sv4Psi :
    LieAlgebra.IsHomogeneousDeltaDerivation (sv4Grading K ((t : K) - (2 : K)⁻¹))
      ((2 : K)⁻¹) (2 - 4 * t) (sv4Psi K t) := by
  refine ⟨isDeltaDerivation_sv4Psi, fun g x hx ↦ ?_⟩
  rw [← sv4Phi_comp_sv4Phi, LinearMap.comp_apply,
    show 2 - 4 * t + g = (1 - 2 * t) + ((1 - 2 * t) + g) by omega]
  exact isHomogeneousDeltaDerivation_sv4Phi.map_mem
    (isHomogeneousDeltaDerivation_sv4Phi.map_mem hx)

end SV4PhiPsi

/-! ### 2. Perfectness of `DeformativeSV4` -/

section SV4Perfect

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The repaired type-4 central extension `DeformativeSV4 K ((t : K) - 2⁻¹)` is perfect:
`derivedSeries K _ 1 = ⊤`. -/
theorem sv4_derivedSeries_one_eq_top (t : ℤ) :
    LieAlgebra.derivedSeries K (DeformativeSV4 K ((t : K) - (2 : K)⁻¹)) 1 = ⊤ := by
  let mu : K := (t : K) - (2 : K)⁻¹; let κ := cocycleSV4 K mu
  let D := LieAlgebra.derivedSeries K (DeformativeSV4 K mu) 1
  have hmem (a b : DeformativeSV4 K mu) : ⁅a, b⁆ ∈ D := by
    change ⁅a, b⁆ ∈ D.toSubmodule
    rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq]
    exact Submodule.subset_span ⟨a, b, rfl⟩
  have hsm (c : K) (u x : DeformativeSV4 K mu) (hc : c ≠ 0) (hu : u ∈ D) (h : u = c • x) :
      x ∈ D :=
    (show x = c⁻¹ • u by rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]) ▸ D.smul_mem _ hu
  have hLM (m n : ℤ) : ⁅dfL κ m, dfM κ n⁆ = ((n - m + 2 * t - 1 : ℤ) : K) • dfM κ (m + n) +
      dfCentral κ (κ.LM m n) := by rw [df_lie_L_M]; dsimp only [κ, mu]; rw [sv4_LM_scalar]
  have hLY (m n : ℤ) : ⁅dfL κ m, dfY κ n⁆ = ((n - m + t : ℤ) : K) • dfY κ (m + n) +
      dfCentral κ (κ.LY m n) := by rw [df_lie_L_Y]; dsimp only [κ, mu]; rw [sv4_LY_scalar]
  have hL (n : ℤ) : dfL κ n ∈ D := by
    by_cases hn : n = 0
    · subst hn; refine hsm 2 _ _ two_ne_zero (hmem (dfL κ (-1)) (dfL κ 1)) ?_
      rw [df_lie_L_L]; simp [κ, cocycleSV4_LL, LieAlgebra.Virasoro.centralCoeff_neg_one,
        Prod.mk_zero_zero]
    · refine hsm n _ _ (Int.cast_ne_zero.mpr hn) (hmem (dfL κ 0) (dfL κ n)) ?_
      rw [df_lie_L_L]; simp [κ, cocycleSV4_LL, LieAlgebra.Virasoro.centralCoeff_zero,
        Prod.mk_zero_zero]
  have hM1 (m k : ℤ) (hm : m ^ 2 = 1) (hne : k - 2 * m + 2 * t - 1 ≠ 0) : dfM κ k ∈ D := by
    refine hsm ((k - 2 * m + 2 * t - 1 : ℤ) : K) _ _ (Int.cast_ne_zero.mpr hne)
      (hmem (dfL κ m) (dfM κ (k - m))) ?_
    rw [hLM, show k - m - m + 2 * t - 1 = k - 2 * m + 2 * t - 1 by omega,
      show m + (k - m) = k by omega]
    simp [κ, cocycleSV4_LM, show (m : K) ^ 2 - 1 = 0 by exact_mod_cast (by omega : m ^ 2 - 1 = 0),
      Prod.mk_zero_zero]
  have hM (k : ℤ) : dfM κ k ∈ D :=
    if hk : k = 3 - 2 * t then hM1 (-1) k rfl (by omega) else hM1 1 k rfl (by omega)
  have hY1 (m k : ℤ) (hm : m ^ 2 = 1) (hne : k - 2 * m + t ≠ 0) : dfY κ k ∈ D := by
    refine hsm ((k - 2 * m + t : ℤ) : K) _ _ (Int.cast_ne_zero.mpr hne)
      (hmem (dfL κ m) (dfY κ (k - m))) ?_
    rw [hLY, show k - m - m + t = k - 2 * m + t by omega, show m + (k - m) = k by omega]
    simp [κ, cocycleSV4_LY, show (m : K) ^ 2 - 1 = 0 by exact_mod_cast (by omega : m ^ 2 - 1 = 0),
      Prod.mk_zero_zero]
  have hY (k : ℤ) : dfY κ k ∈ D :=
    if hk : k = 2 - t then hY1 (-1) k rfl (by omega) else hY1 1 k rfl (by omega)
  have hCL : dfCentral κ (1, 0, 0) ∈ D := by
    refine hsm (2 : K)⁻¹ _ _ (inv_ne_zero two_ne_zero)
      (D.add_mem (hmem (dfL κ 2) (dfL κ (-2))) (D.smul_mem 4 (hL 0))) ?_
    rw [df_lie_L_L, show (2 : ℤ) + -2 = 0 by omega,
      show κ.LL 2 (-2) = ((2 : K)⁻¹ • (1, 0, 0) : K × K × K) by
        simp [κ, cocycleSV4_LL, LieAlgebra.Virasoro.centralCoeff_two, map_ofNat],
      dfCentral_smul, add_assoc]; push_cast; module
  have hCLY : dfCentral κ (0, 1, 0) ∈ D := by
    have hc : ((-2 : ℤ) : K) + ((2 - t : ℤ) : K) + mu + algebraMap ℚ K (2⁻¹) = 0 := by
      simp only [mu, algebraMap_inv_two]; push_cast; ring
    refine hsm 6 _ _ (by norm_num)
      (D.sub_mem (hmem (dfL κ (-2)) (dfY κ (2 - t))) (D.smul_mem 4 (hY (-t)))) ?_
    rw [hLY]; dsimp only [κ, mu]; rw [cocycleSV4_LY, ite_eq_left_iff.mpr fun h ↦ absurd hc h,
      show (-2 : ℤ) + (2 - t) = -t by omega, show (2 - t - (-2 : ℤ) + t : ℤ) = 4 by omega]
    exact DeformativeExt.ext (by simp) (by simp) (by simp) (by ext <;> simp; ring)
  have hCM : dfCentral κ (0, 0, 1) ∈ D := by
    have hc : ((-2 : ℤ) : K) + ((3 - 2 * t : ℤ) : K) + 2 * mu = 0 := by
      simp only [mu]; rw [sv4_two_mul_mu]; push_cast; ring
    refine hsm 6 _ _ (by norm_num)
      (D.sub_mem (hmem (dfL κ (-2)) (dfM κ (3 - 2 * t))) (D.smul_mem 4 (hM (1 - 2 * t)))) ?_
    rw [hLM]; dsimp only [κ, mu]; rw [cocycleSV4_LM, ite_eq_left_iff.mpr fun h ↦ absurd hc h,
      show (-2 : ℤ) + (3 - 2 * t) = 1 - 2 * t by omega,
      show (3 - 2 * t - (-2 : ℤ) + 2 * t - 1 : ℤ) = 4 by omega]
    exact DeformativeExt.ext (by simp) (by simp) (by simp) (by ext <;> simp; ring)
  rw [eq_top_iff]; intro x _; rw [eq_sum_generators x, Finsupp.sum, Finsupp.sum, Finsupp.sum]
  refine D.add_mem (D.add_mem (D.add_mem (sum_mem fun n _ ↦ D.smul_mem _ (hL n))
    (sum_mem fun n _ ↦ D.smul_mem _ (hM n))) (sum_mem fun n _ ↦ D.smul_mem _ (hY n))) ?_
  rcases x.central with ⟨z₁, z₂, z₃⟩
  rw [show (z₁, z₂, z₃) = z₁ • (1, 0, 0) + z₂ • (0, 1, 0) + z₃ • (0, 0, 1) by ext <;> simp,
    dfCentral_add, dfCentral_add, dfCentral_smul, dfCentral_smul, dfCentral_smul]
  exact D.add_mem (D.add_mem (D.smul_mem _ hCL) (D.smul_mem _ hCLY)) (D.smul_mem _ hCM)

end SV4Perfect

/-! ### 3. Full Classification of `2⁻¹`-Derivations and Erratum 4 Disproof of `maini4` -/

section SV4Derivations

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {t : ℤ}

private lemma sv4_central_proj {mu : K} {ψ : DeformativeSV4 K mu →ₗ[K] DeformativeSV4 K mu}
    (hψ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) ψ) :
    ∃ c₀ : K, ∀ n : ℤ, (ψ (dfL (cocycleSV4 K mu) n)).modeL = c₀ • Finsupp.single n 1 := by
  let projL : DeformativeSV4 K mu →ₗ[K] LieAlgebra.Virasoro K :=
    ⟨⟨fun x ↦ ⟨x.modeL, x.central.1⟩, fun _ _ ↦ LieAlgebra.Virasoro.ext rfl rfl⟩,
      fun _ _ ↦ LieAlgebra.Virasoro.ext rfl rfl⟩
  have hpL (m : ℤ) : projL (dfL (cocycleSV4 K mu) m) = LieAlgebra.Virasoro.d K m :=
    LieAlgebra.Virasoro.ext (by simp [projL]) (by simp [projL])
  have hpC (z : K × K × K) : projL (dfCentral (cocycleSV4 K mu) z) =
      z.1 • LieAlgebra.Virasoro.c K := LieAlgebra.Virasoro.ext (by simp [projL]) (by simp [projL])
  have hpM (m : ℤ) : projL (dfM (cocycleSV4 K mu) m) = 0 :=
    LieAlgebra.Virasoro.ext (by simp [projL]) (by simp [projL])
  have hpY (m : ℤ) : projL (dfY (cocycleSV4 K mu) m) = 0 :=
    LieAlgebra.Virasoro.ext (by simp [projL]) (by simp [projL])
  have hproj (x y : DeformativeSV4 K mu) : projL ⁅x, y⁆ = ⁅projL x, projL y⁆ := by
    let B := LinearMap.mk₂ K (fun x y : DeformativeSV4 K mu ↦ projL ⁅x, y⁆ - ⁅projL x, projL y⁆)
      (fun _ _ _ ↦ by simp [add_lie]; abel) (fun _ _ _ ↦ by simp [smul_lie, smul_sub])
      (fun _ _ _ ↦ by simp [lie_add]; abel) (fun _ _ _ ↦ by simp [lie_smul, smul_sub])
    have hB : B = 0 := df_skew_bilin_eq_zero (cocycleSV4 K mu) B
      (fun x y ↦ by
        simp only [B, LinearMap.mk₂_apply]
        rw [← lie_skew y x, ← lie_skew (projL y) (projL x), map_neg]; abel)
      (fun z x ↦ by simp [B, hpC, LieAlgebra.Virasoro.lie_c_left])
      (fun m n ↦ by
        simp only [B, LinearMap.mk₂_apply, df_lie_L_L, map_add, map_smul, hpL, hpC,
          cocycleSV4_LL, LieAlgebra.Virasoro.lie_d, sub_eq_zero]
        split_ifs <;> simp only [zero_smul, add_zero, Int.cast_smul_eq_zsmul])
      (fun _ _ ↦ by simp [B, hpL, hpM, hpC, cocycleSV4_LM])
      (fun _ _ ↦ by simp [B, hpL, hpY, hpC, cocycleSV4_LY]) (fun _ _ ↦ by simp [B, hpM])
      (fun _ _ ↦ by simp [B, hpM, hpY, cocycleSV4_MY])
      (fun _ _ ↦ by simp [B, hpM, hpY, hpC, cocycleSV4_YY, -smul_eq_zero])
    exact sub_eq_zero.mp (LinearMap.congr_fun (LinearMap.congr_fun hB x) y)
  let liftL : LieAlgebra.Virasoro K →ₗ⁅K⁆ DeformativeSV4 K mu :=
    (sv4VirSubalgebra K mu).incl.comp (sv4VirSubalgebraEquiv K mu).symm.toLieHom
  have hpl : projL ∘ₗ liftL.toLinearMap = LinearMap.id := LieAlgebra.Virasoro.linearMap_ext_d_c
    (fun n ↦ by simp [liftL, LieHom.coe_toLinearMap, hpL])
    (by simp [liftL, LieHom.coe_toLinearMap, sv4CL_def, hpC])
  have hpl' (w : LieAlgebra.Virasoro K) : projL (liftL w) = w := LinearMap.congr_fun hpl w
  let Φ : LieAlgebra.Virasoro K →ₗ[K] LieAlgebra.Virasoro K := projL ∘ₗ ψ ∘ₗ liftL.toLinearMap
  obtain ⟨c₀, hΦc⟩ := LieAlgebra.Virasoro.exists_eq_smul_id_of_isDeltaDerivation_inv_two
    (φ := Φ) fun u v ↦ by
      simp only [Φ, LinearMap.comp_apply, LieHom.coe_toLinearMap, LieHom.map_lie,
        hψ (liftL u) (liftL v), map_smul, map_add, hproj, hpl']
  exact ⟨c₀, fun n ↦ by
    simpa [projL, Φ, liftL, LieHom.coe_toLinearMap] using
      congrArg LieAlgebra.Virasoro.mode (LinearMap.congr_fun hΦc (LieAlgebra.Virasoro.d K n))⟩

private lemma sv4_modeShape_even {mu : K} {k : ℤ} {x : DeformativeSV4 K mu}
    (hx : x ∈ sv4Grading K mu (2 * k)) :
    x = x.modeL k • dfL (cocycleSV4 K mu) k + x.modeM k • dfM (cocycleSV4 K mu) k +
      dfCentral (cocycleSV4 K mu) x.central := by
  obtain ⟨hLM, hY, _⟩ := (mem_extGrading_iff _ _ _ _).mp hx
  refine DeformativeExt.ext
    (Finsupp.ext fun m ↦ by by_cases hm : m = k <;> simp [hm, fun h ↦ (hLM m (by omega)).1])
    (Finsupp.ext fun m ↦ by by_cases hm : m = k <;> simp [hm, fun h ↦ (hLM m (by omega)).2])
    (Finsupp.ext fun m ↦ by simp [hY m (by omega)]) (by simp)

private lemma sv4_modeShape_odd_Y {mu : K} {k : ℤ} {x : DeformativeSV4 K mu}
    (hx : x ∈ sv4Grading K mu (2 * k + 1)) :
    x = x.modeY k • dfY (cocycleSV4 K mu) k + dfCentral (cocycleSV4 K mu) x.central := by
  obtain ⟨hLM, hY, _⟩ := (mem_extGrading_iff _ _ _ _).mp hx
  refine DeformativeExt.ext (Finsupp.ext fun m ↦ by simp [(hLM m (by omega)).1])
    (Finsupp.ext fun m ↦ by simp [(hLM m (by omega)).2])
    (Finsupp.ext fun m ↦ by by_cases hm : m = k <;> simp [hm, fun h ↦ hY m (by omega)]) (by simp)

private lemma sv4_homog_even {j : ℤ}
    {ψ : DeformativeSV4 K ((t : K) - (2 : K)⁻¹) →ₗ[K] DeformativeSV4 K ((t : K) - (2 : K)⁻¹)}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (sv4Grading K ((t : K) - (2 : K)⁻¹))
      ((2 : K)⁻¹) (2 * j) ψ) :
    (j ≠ 0 → j ≠ 1 - 2 * t → ψ = 0) ∧ (j = 0 → ∃ c : K, ψ = c • LinearMap.id) ∧
      (j = 1 - 2 * t → ∃ b : K, ψ = b • sv4Psi K t) := by
  classical
  let mu : K := (t : K) - (2 : K)⁻¹; let κ := cocycleSV4 K mu
  have h2ψ := two_smul_half hψ.1; have hmu := sv4_two_mul_mu (K := K) t
  have h2inv : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
  have hcm := dfCentral_modes_eq_zero (one_ne_zero : (1 : K) ≠ 0) κ hψ.1
  have hL_mem (n : ℤ) : ψ (dfL κ n) ∈ sv4Grading K mu (2 * (n + j)) :=
    (show 2 * (n + j) = 2 * j + 2 * n by omega) ▸ hψ.map_mem (dfL_mem_extGrading κ _ _ _ n)
  obtain ⟨c₀, hcL⟩ := sv4_central_proj hψ.1
  have hc₀_ne : j ≠ 0 → c₀ = 0 := fun hj ↦ by
    have h0 := ((mem_extGrading_iff κ _ _ _).mp (hL_mem 0)).1 0 (by omega)
    have h0L := congrArg (fun f : ℤ →₀ K ↦ f 0) (hcL 0); rw [h0.1] at h0L; simpa using h0L.symm
  let α : ℤ → K := fun n ↦ (ψ (dfL κ n)).modeM (n + j)
  let β : ℤ → K := fun n ↦ (ψ (dfM κ n)).modeL (n + j)
  let δ : ℤ → K := fun n ↦ (ψ (dfM κ n)).modeM (n + j)
  let σ : ℤ → K := fun n ↦ (ψ (dfY κ n)).modeY (n + j)
  have hL_sh (n : ℤ) : ψ (dfL κ n) =
      c₀ • dfL κ n + α n • dfM κ (n + j) + dfCentral κ (ψ (dfL κ n)).central := by
    have hs := sv4_modeShape_even (hL_mem n)
    have h1 : (ψ (dfL κ n)).modeL (n + j) • dfL κ (n + j) = c₀ • dfL κ n := by
      by_cases hj : j = 0
      · subst hj; rw [Int.add_zero, show (ψ (dfL κ n)).modeL n = c₀ by
          simpa using congrArg (fun f : ℤ →₀ K ↦ f n) (hcL n)]
      · rw [show (ψ (dfL κ n)).modeL (n + j) = 0 by
            simpa [Finsupp.single_eq_of_ne (by omega : n + j ≠ n)] using
              congrArg (fun f : ℤ →₀ K ↦ f (n + j)) (hcL n),
          hc₀_ne hj, zero_smul, zero_smul]
    rwa [h1] at hs
  have hM_sh (n : ℤ) : ψ (dfM κ n) = β n • dfL κ (n + j) + δ n • dfM κ (n + j) +
      dfCentral κ (ψ (dfM κ n)).central := sv4_modeShape_even <|
    (show 2 * (n + j) = 2 * j + 2 * n by omega) ▸ hψ.map_mem (dfM_mem_extGrading κ _ _ _ n)
  have hY_sh (n : ℤ) : ψ (dfY κ n) = σ n • dfY κ (n + j) + dfCentral κ (ψ (dfY κ n)).central :=
    sv4_modeShape_odd_Y <| (show 2 * (n + j) + 1 = 2 * j + (2 * n + 1) by omega) ▸
      hψ.map_mem (dfY_mem_extGrading κ _ _ _ n)
  have hβ (k : ℤ) : β k = 0 := by
    obtain ⟨m, n, hmn, _⟩ : ∃ m n : ℤ, m + n + 1 = k ∧ m ≠ n :=
      if hk : k = 1 then ⟨1, -1, by omega, by omega⟩ else ⟨0, k - 1, by omega, by omega⟩
    have hbr := h2ψ (dfY κ m) (dfY κ n)
    rw [df_lie_Y_Y, hmn, map_add, map_smul, hM_sh k, hY_sh m, hY_sh n] at hbr
    have hm : 2 * (((n : K) - m) * β k) = 0 := by
      simpa [-mul_eq_zero, add_lie, smul_lie, lie_add, lie_smul, (hcm _).1] using
        congrArg (fun u : DeformativeSV4 K mu ↦ u.modeL (k + j)) hbr
    exact int_mul_eq_zero (by omega : 2 * (n - m) ≠ 0) (by push_cast at hm ⊢; linear_combination hm)
  have hLL_m (m n : ℤ) : 2 * ((n : K) - m) * α (m + n) =
      ((n : K) - m + j + 2 * t - 1) * α n - ((m : K) - n + j + 2 * t - 1) * α m := by
    have hbr := h2ψ (dfL κ m) (dfL κ n)
    rw [df_lie_L_L, map_add, map_smul, hL_sh (m + n)] at hbr
    conv_rhs at hbr => rw [hL_sh m, hL_sh n]
    have hm : 2 * (((n : K) - m) * α (m + n)) = -(α m * (2 * mu)) +
        -(α m * ((m : K) + j - n)) + (α n * ((n : K) + j - m) + α n * (2 * mu)) := by
      simpa [add_lie, smul_lie, lie_add, lie_smul, (hcm _).2.1,
        show n + (m + j) = m + n + j by omega, show m + (n + j) = m + n + j by omega] using
        congrArg (fun u : DeformativeSV4 K mu ↦ u.modeM (m + n + j)) hbr
    rw [hmu] at hm; linear_combination hm
  have hα_const (n : ℤ) : α n = α 0 := by
    have hne (k : ℤ) (hk : k ≠ j + 2 * t - 1) : α k = α 0 :=
      int_mul_sub_eq_zero (by omega : k - j - 2 * t + 1 ≠ 0)
        (by have h := hLL_m 0 k; rw [zero_add] at h; push_cast at h ⊢; linear_combination h)
    by_cases hn : n = j + 2 * t - 1
    · subst hn
      let m : ℤ := 1 + max (2 * (j + 2 * t - 1)) (-(2 * (j + 2 * t - 1)))
      have h1 := hLL_m m (j + 2 * t - 1); rw [hne _ (by omega), hne m (by omega)] at h1
      exact int_mul_sub_eq_zero (by omega : 2 * (j + 2 * t - 1) - m ≠ 0)
        (by push_cast at h1 ⊢; linear_combination -h1)
    · exact hne n hn
  have hα_ne : j ≠ 1 - 2 * t → α 0 = 0 := fun hj ↦ by
    let S : ℤ := 1 - 2 * t - j
    have hid (m n : ℤ) (hmn : m + n = S) : 2 * ((n : K) - m) * (ψ (dfL κ S)).central.2.2 =
        α 0 * ((n : K) * ((n : K) ^ 2 - 1) - (m : K) * ((m : K) ^ 2 - 1)) := by
      have hcm1 : (n : K) + ((m : K) + j) + 2 * mu = 0 := by
        dsimp only [mu]; rw [hmu]
        exact_mod_cast (by dsimp [S] at hmn; omega : n + (m + j) + (2 * t - 1) = 0)
      have hbr := h2ψ (dfL κ m) (dfL κ n)
      rw [df_lie_L_L, hmn, show κ.LL m n = 0 by simp [κ, cocycleSV4_LL,
        show m + n ≠ 0 by dsimp [S] at hmn; omega], dfCentral_zero, add_zero, map_smul] at hbr
      conv_rhs at hbr => rw [hL_sh m, hL_sh n, hα_const m, hα_const n]
      have hc : 2 * (((n : K) - m) * (ψ (dfL κ S)).central.2.2) =
          -(α 0 * -((n : K) * ((n : K) ^ 2 - 1))) + α 0 * -((m : K) * ((m : K) ^ 2 - 1)) := by
        dsimp only [κ] at hbr
        simpa [add_lie, smul_lie, lie_add, lie_smul, hcm1,
          show (m : K) + ((n : K) + j) + 2 * mu = 0 by linear_combination hcm1] using
          congrArg (fun u : DeformativeSV4 K mu ↦ u.central.2.2) hbr
      linear_combination hc
    have h0S := hid 0 S (by omega); have h1S := hid 1 (S - 1) (by omega)
    have hm1S := hid (-1) (S + 1) (by omega)
    exact int_mul_eq_zero (by dsimp [S]; omega : 6 * S ≠ 0)
      (by push_cast at h0S h1S hm1S ⊢; linear_combination 2 * h0S - h1S - hm1S)
  have hLM_eq (m n : ℤ) : 2 * ((n : K) - m + 2 * t - 1) * δ (m + n) =
      c₀ * ((n : K) - m + 2 * t - 1) + ((n : K) + j - m + 2 * t - 1) * δ n := by
    have hbr := h2ψ (dfL κ m) (dfM κ n)
    rw [df_lie_L_M, map_add, map_smul, hM_sh (m + n), hL_sh m, hM_sh n, hβ, zero_smul, zero_add,
      hβ, zero_smul, zero_add] at hbr
    have hm := congrArg (fun u : DeformativeSV4 K mu ↦ u.modeM (m + n + j)) hbr
    simp only [add_lie, smul_lie, lie_add, lie_smul, df_lie_L_M, df_lie_M_M,
      df_lie_central_left, df_lie_central_right, (hcm _).2.1, add_modeM, smul_modeM, dfM_modeM,
      dfCentral_modeM, zero_modeM, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.zero_apply,
      Finsupp.single_apply, smul_eq_mul, mul_zero, add_zero,
      show m + (n + j) = m + n + j by omega] at hm
    by_cases hj : j = 0
    · subst hj; simp only [add_zero, ↓reduceIte, Int.cast_zero] at hm ⊢
      rw [hmu] at hm; linear_combination hm
    · simp only [↓reduceIte, hc₀_ne hj, zero_mul, zero_add] at hm ⊢
      rw [hmu] at hm; push_cast at hm; linear_combination hm
  have hδ (n : ℤ) : δ n = if j = 0 then c₀ else 0 := by
    let c' : K := if j = 0 then c₀ else 0
    have hc' : c₀ = c' := by by_cases hj : j = 0 <;> simp [c', hj, hc₀_ne]
    have hjc' : (j : K) * c' = 0 := by by_cases hj : j = 0 <;> simp [c', hj]
    have hne (k : ℤ) (hk : k ≠ j + 1 - 2 * t) : δ k = c' := by
      have h := hLM_eq 0 k; rw [zero_add, hc'] at h
      exact int_mul_sub_eq_zero (by omega : k - j + 2 * t - 1 ≠ 0)
        (by push_cast at h ⊢; linear_combination h + hjc')
    by_cases hn : n = j + 1 - 2 * t
    · subst hn
      have h1 := hLM_eq 1 (j + 1 - 2 * t); rw [hne _ (by omega), hc'] at h1
      exact int_mul_sub_eq_zero (by omega : 2 * j - 1 ≠ 0)
        (by push_cast at h1 ⊢; linear_combination -h1 - hjc')
    · exact hne n hn
  have hYY_eq (m n : ℤ) : 2 * ((n : K) - m) * δ (m + n + 1) =
      ((n : K) - m - j) * σ m + ((n : K) - m + j) * σ n := by
    have hbr := h2ψ (dfY κ m) (dfY κ n)
    rw [df_lie_Y_Y, map_add, map_smul, hM_sh (m + n + 1), hβ, zero_smul, zero_add, hY_sh m,
      hY_sh n] at hbr
    have hm : 2 * (((n : K) - m) * δ (m + n + 1)) =
        σ m * ((n : K) - (m + j)) + σ n * ((n : K) + j - m) := by
      simpa [add_lie, smul_lie, lie_add, lie_smul, (hcm _).2.1,
        show m + n + 1 + j = m + n + j + 1 by omega, show m + j + n + 1 = m + n + j + 1 by omega,
        show m + (n + j) + 1 = m + n + j + 1 by omega] using
        congrArg (fun u : DeformativeSV4 K mu ↦ u.modeM (m + n + j + 1)) hbr
    linear_combination hm
  have hσ (m : ℤ) : σ m = if j = 0 then c₀ else 0 := by
    by_cases hj : j = 0
    · subst hj; simp only [↓reduceIte]
      have hsum (p q : ℤ) (hpq : p ≠ q) : σ p + σ q = 2 * c₀ := by
        have h := hYY_eq p q; rw [hδ (p + q + 1), ite_eq_left_iff.mpr fun e ↦ absurd rfl e] at h
        exact sub_eq_zero.mp (int_mul_eq_zero (by omega : q - p ≠ 0)
          (by push_cast at h ⊢; linear_combination -h))
      exact sub_eq_zero.mp (int_mul_eq_zero (by norm_num : (2 : ℤ) ≠ 0) (by
        push_cast; linear_combination hsum m (m + 1) (by omega) -
          hsum (m + 1) (m + 2) (by omega) + hsum m (m + 2) (by omega)))
    · simp only [hj, ↓reduceIte]; have h := hYY_eq m (m - j)
      rw [hδ (m + (m - j) + 1), ite_eq_right_iff.mpr (fun e ↦ absurd e hj), mul_zero] at h
      exact int_mul_eq_zero (by omega : -2 * j ≠ 0) (by push_cast at h ⊢; linear_combination -h)
  have hder : LieAlgebra.derivedSeries K (DeformativeExt κ) 1 = ⊤ := sv4_derivedSeries_one_eq_top t
  refine ⟨fun hj0 hj1 ↦ ?_, fun hj ↦ ?_, fun hj ↦ ?_⟩
  · refine sv4_eq_of_sub_generators_mem_center κ hder hψ.1 (fun _ _ ↦ by simp)
      (fun n ↦ by rw [hL_sh n, hc₀_ne hj0, hα_const n, hα_ne hj1]; simp)
      (fun n ↦ by rw [hM_sh n, hβ n, hδ n]; simp [hj0])
      (fun n ↦ by rw [hY_sh n, hσ n]; simp [hj0])
  · subst hj; refine ⟨c₀, sv4_eq_of_sub_generators_mem_center κ hder hψ.1
      (LieAlgebra.IsDeltaDerivation.smul_id_of_two_mul_eq_one h2inv c₀)
      (fun n ↦ by
        rw [hL_sh n, hα_const n, hα_ne (by omega), zero_smul, add_zero, LinearMap.smul_apply,
          LinearMap.id_apply, add_sub_cancel_left]; exact dfCentral_mem_center _)
      (fun n ↦ by rw [hM_sh n, hβ n, hδ n]; simp [LinearMap.smul_apply])
      (fun n ↦ by rw [hY_sh n, hσ n]; simp [LinearMap.smul_apply])⟩
  · subst hj; have hne0 : 1 - 2 * t ≠ 0 := by omega
    refine ⟨α 0, sv4_eq_of_sub_generators_mem_center κ hder hψ.1
      (isDeltaDerivation_sv4Psi.smul (α 0)) (fun n ↦ ?_)
      (fun n ↦ by rw [hM_sh n, hβ n, hδ n]; dsimp only [κ, mu]; simp [hne0])
      (fun n ↦ by rw [hY_sh n, hσ n]; dsimp only [κ, mu]; simp [hne0])⟩
    rw [hL_sh n, hc₀_ne hne0, hα_const n, zero_smul, zero_add,
      show n + (1 - 2 * t) = n + 1 - 2 * t by omega, LinearMap.smul_apply]
    dsimp only [κ, mu]; rw [sv4Psi_dfL, add_sub_cancel_left]; exact dfCentral_mem_center _

private lemma sv4_homog_odd {j : ℤ}
    {ψ : DeformativeSV4 K ((t : K) - (2 : K)⁻¹) →ₗ[K] DeformativeSV4 K ((t : K) - (2 : K)⁻¹)}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (sv4Grading K ((t : K) - (2 : K)⁻¹))
      ((2 : K)⁻¹) (2 * j + 1) ψ) :
    (j ≠ -t → ψ = 0) ∧ (j = -t → ∃ a : K, ψ = a • sv4Phi K t) := by
  classical
  let mu : K := (t : K) - (2 : K)⁻¹; let κ := cocycleSV4 K mu
  have h2ψ := two_smul_half hψ.1; have hmu := sv4_two_mul_mu (K := K) t
  have hcm := dfCentral_modes_eq_zero (one_ne_zero : (1 : K) ≠ 0) κ hψ.1
  let α : ℤ → K := fun n ↦ (ψ (dfL κ n)).modeY (n + j)
  let β : ℤ → K := fun n ↦ (ψ (dfM κ n)).modeY (n + j)
  let γ : ℤ → K := fun n ↦ (ψ (dfY κ n)).modeL (n + j + 1)
  let δ : ℤ → K := fun n ↦ (ψ (dfY κ n)).modeM (n + j + 1)
  have hL_sh (n : ℤ) : ψ (dfL κ n) = α n • dfY κ (n + j) + dfCentral κ (ψ (dfL κ n)).central :=
    sv4_modeShape_odd_Y <| (show 2 * (n + j) + 1 = (2 * j + 1) + 2 * n by omega) ▸
      hψ.map_mem (dfL_mem_extGrading κ _ _ _ n)
  have hM_sh (n : ℤ) : ψ (dfM κ n) = β n • dfY κ (n + j) + dfCentral κ (ψ (dfM κ n)).central :=
    sv4_modeShape_odd_Y <| (show 2 * (n + j) + 1 = (2 * j + 1) + 2 * n by omega) ▸
      hψ.map_mem (dfM_mem_extGrading κ _ _ _ n)
  have hY_sh (n : ℤ) : ψ (dfY κ n) = γ n • dfL κ (n + j + 1) + δ n • dfM κ (n + j + 1) +
      dfCentral κ (ψ (dfY κ n)).central := sv4_modeShape_even <|
    (show 2 * (n + j + 1) = (2 * j + 1) + (2 * n + 1) by omega) ▸
      hψ.map_mem (dfY_mem_extGrading κ _ _ _ n)
  have hcomm (n : ℤ) (hn1 : n ≠ -j - 1) (hn2 : n ≠ -j - 2 * t) (x : DeformativeSV4 K mu) :
      ψ ⁅x, dfY κ n⁆ = ⁅ψ x, dfY κ n⁆ ∧ ψ ⁅x, dfY κ n⁆ = ⁅x, ψ (dfY κ n)⁆ := by
    have hΘ := isHomogeneousDeltaDerivation_commutator_ad (sv4Grading K mu)
      (dfY_mem_extGrading κ _ _ _ n) hψ
    rw [show (2 * j + 1) + (2 * n + 1) = 2 * (j + n + 1) by omega] at hΘ
    have hqx := LinearMap.congr_fun ((sv4_homog_even hΘ).1 (by omega) (by omega)) x
    rw [commutator_ad_apply, LinearMap.zero_apply, sub_eq_zero] at hqx
    refine ⟨hqx, add_left_cancel (by have h2 := h2ψ x (dfY κ n); rwa [← hqx, two_smul] at h2)⟩
  have hpick (B : ℤ) : ∃ n : ℤ, n ≠ -j - 1 ∧ n ≠ -j - 2 * t ∧ B < n ∧ 0 < n :=
    ⟨1 + max 0 (max (-j - 1) (max (-j - 2 * t) B)), by omega, by omega, by omega, by omega⟩
  have hβ (m : ℤ) : β m = 0 := by
    obtain ⟨n, hn1, hn2, hnB, _⟩ := hpick (m + j)
    have h1 := (hcomm n hn1 hn2 (dfM κ m)).1
    rw [df_lie_M_Y, cocycleSV4_MY, dfCentral_zero, map_zero, hM_sh m] at h1
    have hm : 0 = β m * ((n : K) - (m + j)) := by
      simpa [-zero_eq_mul, -mul_eq_zero, add_lie, smul_lie] using
        congrArg (fun u : DeformativeSV4 K mu ↦ u.modeM (m + j + n + 1)) h1
    exact int_mul_eq_zero (by omega : n - (m + j) ≠ 0)
      (by push_cast at hm ⊢; linear_combination -hm)
  have hγ (m : ℤ) : γ m = 0 := by
    obtain ⟨n, hn1, hn2, hnB, _⟩ := hpick (m + j + 1 - t)
    have h1 := (hcomm n hn1 hn2 (dfY κ m)).1
    rw [df_lie_Y_Y, map_add, map_smul, hM_sh (m + n + 1), hβ, zero_smul, zero_add, hY_sh m] at h1
    have hy := congrArg (fun u : DeformativeSV4 K mu ↦ u.modeY (m + j + 1 + n)) h1
    simp only [add_lie, smul_lie, df_lie_L_Y, df_lie_M_Y, df_lie_central_left, add_zero, smul_add,
      add_modeY, smul_modeY, dfY_modeY, dfCentral_modeY, (hcm _).2.2, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.zero_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hy
    dsimp only [mu] at hy; rw [sv4_LY_scalar] at hy
    exact int_mul_eq_zero (by omega : n - (m + j + 1) + t ≠ 0) (by linear_combination -hy)
  have hLY (m n : ℤ) (hn1 : n ≠ -j - 1) (hn2 : n ≠ -j - 2 * t) :
      ((n - m + t : ℤ) : K) * δ (m + n) = ((n + j - m + 2 * t : ℤ) : K) * δ n ∧
      ((n - m + t : ℤ) : K) * δ (m + n) = α m * ((n - m - j : ℤ) : K) := by
    obtain ⟨h1, h2⟩ := hcomm n hn1 hn2 (dfL κ m)
    have hLHS : (ψ ⁅dfL κ m, dfY κ n⁆).modeM (m + n + j + 1) =
        ((n - m + t : ℤ) : K) * δ (m + n) := by
      rw [df_lie_L_Y]; dsimp only [mu]
      rw [sv4_LY_scalar, map_add ψ, map_smul ψ, hY_sh (m + n), hγ, zero_smul, zero_add]
      simp [(hcm _).2.1]
    have hm1 : ((n - m + t : ℤ) : K) * δ (m + n) = α m * ((n : K) - (m + j)) := by
      have h1m := congrArg (fun u : DeformativeSV4 K mu ↦ u.modeM (m + n + j + 1)) h1
      rw [hLHS, hL_sh m] at h1m
      simpa [add_lie, smul_lie, show m + j + n + 1 = m + n + j + 1 by omega] using h1m
    have hm2 : ((n - m + t : ℤ) : K) * δ (m + n) =
        δ n * ((n : K) + j + 1 - m) + δ n * (2 * mu) := by
      have h2m := congrArg (fun u : DeformativeSV4 K mu ↦ u.modeM (m + n + j + 1)) h2
      rw [hLHS, hY_sh n, hγ n, zero_smul, zero_add] at h2m
      simpa [lie_add, lie_smul, show m + (n + j + 1) = m + n + j + 1 by omega] using h2m
    push_cast at hm1 hm2 ⊢; rw [hmu] at hm2
    exact ⟨by linear_combination hm2, by linear_combination hm1⟩
  have hder : LieAlgebra.derivedSeries K (DeformativeExt κ) 1 = ⊤ := sv4_derivedSeries_one_eq_top t
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · have hδ (k : ℤ) : δ k = 0 := by
      obtain ⟨n, hn1, hn2, hnB, hn0⟩ := hpick (k - t)
      have hδn : δ n = 0 := int_mul_eq_zero (by omega : j + t ≠ 0) (by
        have h := (hLY 0 n hn1 hn2).1; rw [zero_add] at h; push_cast at h ⊢; linear_combination -h)
      have h := (hLY (k - n) n hn1 hn2).1
      rw [hδn, mul_zero, show k - n + n = k by omega] at h
      exact int_mul_eq_zero (by omega : n - (k - n) + t ≠ 0) h
    have hα (m : ℤ) : α m = 0 := by
      obtain ⟨n, hn1, hn2, hnB, _⟩ := hpick (m + j)
      have h := (hLY m n hn1 hn2).2; rw [hδ (m + n), mul_zero] at h
      exact int_mul_eq_zero (by omega : n - m - j ≠ 0) (by linear_combination -h)
    refine sv4_eq_of_sub_generators_mem_center κ hder hψ.1 (fun _ _ ↦ by simp)
      (fun n ↦ by rw [hL_sh n, hα n]; simp) (fun n ↦ by rw [hM_sh n, hβ n]; simp)
      (fun n ↦ by rw [hY_sh n, hγ n, hδ n]; simp)
  · subst hj; let n₁ : ℤ := 3 + max t (-t)
    have hδ_eq (k : ℤ) (hk : k ≠ 2 * n₁ + t) : δ k = δ n₁ :=
      int_mul_sub_eq_zero (by omega : 2 * n₁ + t - k ≠ 0) (by
        have h := (hLY (k - n₁) n₁ (by omega) (by omega)).1
        rw [show k - n₁ + n₁ = k by omega, show n₁ - (k - n₁) + t = 2 * n₁ + t - k by omega,
          show n₁ + -t - (k - n₁) + 2 * t = 2 * n₁ + t - k by omega] at h
        push_cast at h ⊢; linear_combination h)
    have hδ_top : δ (2 * n₁ + t) = δ n₁ := by
      have h := (hLY (n₁ + t - 1) (n₁ + 1) (by omega) (by omega)).1
      rw [show n₁ + t - 1 + (n₁ + 1) = 2 * n₁ + t by omega,
        show n₁ + 1 - (n₁ + t - 1) + t = 2 by omega,
        show n₁ + 1 + -t - (n₁ + t - 1) + 2 * t = 2 by omega] at h
      have hδ2 : δ (2 * n₁ + t) = δ (n₁ + 1) := int_mul_sub_eq_zero (by norm_num : (2 : ℤ) ≠ 0)
        (by push_cast at h ⊢; linear_combination h)
      rw [hδ2, hδ_eq (n₁ + 1) (by omega)]
    have hδ_all (k : ℤ) : δ k = δ 0 := by
      have hc (u : ℤ) : δ u = δ n₁ := if hu : u = 2 * n₁ + t then hu ▸ hδ_top else hδ_eq u hu
      rw [hc k, hc 0]
    have hα (m : ℤ) : α m = δ 0 := by
      obtain ⟨n, hn1, hn2, hnB, _⟩ := hpick (m - t)
      have h := (hLY m n hn1 hn2).2; rw [hδ_all (m + n)] at h
      exact (int_mul_sub_eq_zero (by omega : n - m + t ≠ 0)
        (by push_cast at h ⊢; linear_combination h)).symm
    refine ⟨δ 0, sv4_eq_of_sub_generators_mem_center κ hder hψ.1
      (isDeltaDerivation_sv4Phi.smul (δ 0)) (fun n ↦ ?_)
      (fun n ↦ by rw [hM_sh n, hβ n, LinearMap.smul_apply]; dsimp only [κ, mu]; simp)
      (fun n ↦ ?_)⟩
    · rw [hL_sh n, hα n, show n + -t = n - t by omega, LinearMap.smul_apply]
      dsimp only [κ, mu]; rw [sv4Phi_dfL, add_sub_cancel_left]; exact dfCentral_mem_center _
    · rw [hY_sh n, hγ n, hδ_all n, zero_smul, zero_add, show n + -t + 1 = n - t + 1 by omega,
        LinearMap.smul_apply]
      dsimp only [κ, mu]; rw [sv4Phi_dfY, add_sub_cancel_left]; exact dfCentral_mem_center _

/-- **Full classification of `2⁻¹`-derivations on `DeformativeSV4 K ((t : K) - 2⁻¹)`**:
every `(2 : K)⁻¹`-derivation has the form `c • id + a • sv4Phi K t + b • sv4Psi K t`. -/
theorem sv4_isDeltaDerivation_inv_two_iff
    {φ : DeformativeSV4 K ((t : K) - (2 : K)⁻¹) →ₗ[K] DeformativeSV4 K ((t : K) - (2 : K)⁻¹)} :
    LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ ↔
      ∃ c a b : K, φ = c • LinearMap.id + a • sv4Phi K t + b • sv4Psi K t := by
  classical
  refine ⟨fun hφ ↦ ?_, fun ⟨c, a, b, h⟩ ↦ h ▸
    ((LieAlgebra.IsDeltaDerivation.smul_id_of_two_mul_eq_one (mul_inv_cancel₀ two_ne_zero) c).add
      (isDeltaDerivation_sv4Phi.smul a)).add (isDeltaDerivation_sv4Psi.smul b)⟩
  let ℒ := sv4Grading K ((t : K) - (2 : K)⁻¹)
  obtain ⟨S, hS⟩ := exists_finset_lieSpan_eq_top_SV4 K ((t : K) - (2 : K)⁻¹)
  obtain ⟨T, -, hT0, hT⟩ := exists_finset_sum_gradeProj_minimal ℒ hS hφ
  let f := LieAlgebra.gradeProj ℒ φ
  have hzero (g : ℤ) (hg0 : g ≠ 0) (hg1 : g ≠ 1 - 2 * t) (hg2 : g ≠ 2 - 4 * t) : f g = 0 := by
    have hh := hφ.isHomogeneousDeltaDerivation_gradeProj ℒ g
    rcases Int.even_or_odd g with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · dsimp only [f]; rw [← two_mul] at hh ⊢; exact (sv4_homog_even hh).1 (by omega) (by omega)
    · exact (sv4_homog_odd hh).1 (by omega)
  let S₀ : Finset ℤ := {0, 1 - 2 * t, 2 - 4 * t}
  have hsum : φ = f 0 + f (1 - 2 * t) + f (2 - 4 * t) := by
    dsimp only [f]
    nth_rw 1 [hT]
    rw [Finset.sum_subset Finset.subset_union_left (s₂ := T ∪ S₀) fun g _ hg ↦ hT0 g hg,
      ← Finset.sum_subset Finset.subset_union_right (s₁ := S₀) (s₂ := T ∪ S₀) fun g _ hg ↦ by
        simp only [S₀, Finset.mem_insert, Finset.mem_singleton, not_or] at hg
        exact hzero g hg.1 hg.2.1 hg.2.2]
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton, not_or,
      show (0 : ℤ) ≠ 1 - 2 * t by omega, show (0 : ℤ) ≠ 2 - 4 * t by omega,
      show (1 - 2 * t : ℤ) ≠ 2 - 4 * t by omega, not_false_eq_true, and_self,
      Finset.sum_insert, Finset.sum_singleton, add_assoc]
  obtain ⟨c, hc⟩ := (sv4_homog_even (hφ.isHomogeneousDeltaDerivation_gradeProj ℒ 0)).2.1 rfl
  have hh1 := hφ.isHomogeneousDeltaDerivation_gradeProj ℒ (1 - 2 * t)
  rw [show (1 - 2 * t : ℤ) = 2 * (-t) + 1 by omega] at hh1
  obtain ⟨a, ha⟩ := (sv4_homog_odd hh1).2 rfl
  have hh2 := hφ.isHomogeneousDeltaDerivation_gradeProj ℒ (2 - 4 * t)
  rw [show (2 - 4 * t : ℤ) = 2 * (1 - 2 * t) by omega] at hh2
  obtain ⟨b, hb⟩ := (sv4_homog_even hh2).2.2 rfl
  rw [show (2 * (-t) + 1 : ℤ) = 1 - 2 * t by omega] at ha
  rw [show (2 * (1 - 2 * t) : ℤ) = 2 - 4 * t by omega] at hb
  dsimp only [f] at hsum; exact ⟨c, a, b, by rw [hsum, hc, ha, hb]⟩

/-- `sv4Phi K t` is not a scalar multiple of the identity map. -/
theorem sv4Phi_not_eq_smul_id (t : ℤ) :
    ¬ ∃ c : K, sv4Phi K t = c • (LinearMap.id :
      DeformativeSV4 K ((t : K) - (2 : K)⁻¹) →ₗ[K] DeformativeSV4 K ((t : K) - (2 : K)⁻¹)) := by
  rintro ⟨c, hc⟩
  simpa [sv4Phi_dfL] using congrArg (fun u : DeformativeSV4 K ((t : K) - (2 : K)⁻¹) ↦ u.modeY (-t))
    (LinearMap.congr_fun hc (dfL (cocycleSV4 K ((t : K) - (2 : K)⁻¹)) 0))

/-- **Erratum 4 (`main.tex:1153-1155`, Theorem `\ref{maini4}` on `SV4`)**: for every `t : ℤ`,
`DeformativeSV4 K ((t : K) - 2⁻¹)` admits a non-scalar `(2 : K)⁻¹`-derivation, namely
`sv4Phi K t`. -/
theorem sv4_exists_isDeltaDerivation_inv_two_not_smul_id (t : ℤ) :
    ∃ φ : DeformativeSV4 K ((t : K) - (2 : K)⁻¹) →ₗ[K] DeformativeSV4 K ((t : K) - (2 : K)⁻¹),
      LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ ∧ ¬ ∃ c : K, φ = c • LinearMap.id :=
  ⟨sv4Phi K t, isDeltaDerivation_sv4Phi, sv4Phi_not_eq_smul_id t⟩

/-- Non-vacuity of the standing hypotheses for `DeformativeSV4 K ((t : K) - 2⁻¹)`: over `ℚ` with
`t = 0`, the Lie algebra is inhabited and non-abelian. -/
theorem sv4_standing_nonvacuous :
    Nonempty (DeformativeSV4 ℚ (((0 : ℤ) : ℚ) - (2 : ℚ)⁻¹)) ∧
      ∃ x y : DeformativeSV4 ℚ (((0 : ℤ) : ℚ) - (2 : ℚ)⁻¹), ⁅x, y⁆ ≠ 0 :=
  ⟨⟨0⟩, deformativeSV4_nonabelian ℚ _⟩

end SV4Derivations

/-! ### 4. Transposed Poisson Rigidity on `DeformativeSV4` -/

section SV4TransposedPoisson

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {t : ℤ}

/-- Every transposed Poisson multiplication on `DeformativeSV4 K ((t : K) - 2⁻¹)` is identically
zero (`main.tex:1161-1163`). -/
theorem sv4_eq_zero_of_isTransposedPoissonMul
    {mul : DeformativeSV4 K ((t : K) - (2 : K)⁻¹) →ₗ[K]
      DeformativeSV4 K ((t : K) - (2 : K)⁻¹) →ₗ[K] DeformativeSV4 K ((t : K) - (2 : K)⁻¹)}
    (hmul : LieAlgebra.IsTransposedPoissonMul mul) : mul = 0 := by
  let mu : K := (t : K) - (2 : K)⁻¹
  have hderiv : ∀ x, ∃ c a b : K, mul x = c • LinearMap.id + a • sv4Phi K t + b • sv4Psi K t :=
    fun x ↦ sv4_isDeltaDerivation_inv_two_iff.mp
      (isDeltaDerivation_inv_two_mulLeft two_ne_zero hmul x)
  have hCM : mul (dfCentral (cocycleSV4 K mu) (0, 0, 1)) = 0 := by
    obtain ⟨cM, aM, bM, heqM⟩ := hderiv (dfCentral (cocycleSV4 K mu) (0, 0, 1))
    obtain ⟨c₀, a₀, b₀, heq₀⟩ := hderiv (dfL (cocycleSV4 K mu) 0)
    have hc := hmul.mul_comm (dfCentral (cocycleSV4 K mu) (0, 0, 1)) (dfL (cocycleSV4 K mu) 0)
    rw [heqM, heq₀] at hc; dsimp only [mu] at hc
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, sv4Phi_dfL,
      sv4Psi_dfL, sv4Phi_dfCentral, sv4Psi_dfCentral, mul_zero, zero_sub, zero_add] at hc
    rw [heqM, show cM = 0 by simpa using congrArg (·.modeL 0) hc,
      show aM = 0 by simpa using congrArg (·.modeY (-t)) hc,
      show bM = 0 by simpa using congrArg (·.modeM (1 - 2 * t)) hc]; simp
  have hab (x : DeformativeSV4 K mu) : ∃ a b : K, mul x = a • sv4Phi K t + b • sv4Psi K t := by
    obtain ⟨c, a, b, hx⟩ := hderiv x
    have hxc := hmul.mul_comm x (dfCentral (cocycleSV4 K mu) (0, 0, 1))
    rw [hCM, LinearMap.zero_apply, hx] at hxc; dsimp only [mu] at hxc
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, sv4Phi_dfCentral,
      sv4Psi_dfCentral, mul_zero] at hxc
    exact ⟨a, b, by rw [hx, show c = 0 by simpa using congrArg (·.central.2.2) hxc,
      zero_smul, zero_add]⟩
  have hL0 (m : ℤ) : mul (dfL (cocycleSV4 K mu) m) = 0 := by
    obtain ⟨aL, bL, heqL⟩ := hab (dfL (cocycleSV4 K mu) m)
    obtain ⟨aL', bL', heqL'⟩ := hab (dfL (cocycleSV4 K mu) (m + 1))
    have hc := hmul.mul_comm (dfL (cocycleSV4 K mu) m) (dfL (cocycleSV4 K mu) (m + 1))
    rw [heqL, heqL'] at hc; dsimp only [mu] at hc
    simp only [LinearMap.add_apply, LinearMap.smul_apply, sv4Phi_dfL, sv4Psi_dfL] at hc
    have haL : aL = 0 := by
      simpa [Finsupp.single_eq_of_ne (by omega : m - t ≠ m + 1 - t)] using
        congrArg (·.modeY (m + 1 - t)) hc
    have hbL : bL = 0 := by
      simpa [show m + 1 + 1 - 2 * t = m + 2 - 2 * t by omega,
        Finsupp.single_eq_of_ne (by omega : m + 1 - 2 * t ≠ m + 2 - 2 * t)] using
        congrArg (·.modeM (m + 2 - 2 * t)) hc
    rw [heqL, haL, hbL]; simp
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨a, b, hx⟩ := hab x
  have hc := hmul.mul_comm x (dfL (cocycleSV4 K mu) 0)
  rw [hL0 0, LinearMap.zero_apply, hx] at hc; dsimp only [mu] at hc
  simp only [LinearMap.add_apply, LinearMap.smul_apply, sv4Phi_dfL, sv4Psi_dfL,
    zero_sub, zero_add] at hc
  rw [hx, show a = 0 by simpa using congrArg (·.modeY (-t)) hc,
    show b = 0 by simpa using congrArg (·.modeM (1 - 2 * t)) hc]; simp

/-- **Transposed Poisson rigidity of `DeformativeSV4 K ((t : K) - 2⁻¹)`** (`main.tex:1161-1163`):
`DeformativeSV4 K ((t : K) - 2⁻¹)` admits no nontrivial transposed Poisson algebra structure. -/
theorem sv4_not_isTransposedPoissonAlgebra
    (mul : DeformativeSV4 K ((t : K) - (2 : K)⁻¹) →ₗ[K]
      DeformativeSV4 K ((t : K) - (2 : K)⁻¹) →ₗ[K] DeformativeSV4 K ((t : K) - (2 : K)⁻¹)) :
    ¬ LieAlgebra.IsTransposedPoissonAlgebra mul := fun h ↦ by
  rw [LieAlgebra.isTransposedPoissonAlgebra_iff] at h
  exact h.1 (sv4_eq_zero_of_isTransposedPoissonMul h.2.2)

end SV4TransposedPoisson

end Papers.arxiv_2408_14160
